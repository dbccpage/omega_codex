import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.InertiaSubgroup
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums
theorem frobeniusCount_one_holds : C1 := by
  rintro l p _ ka K _ _ _ ⟨hp, hlp, _, _, hK⟩ H N d f s Y hN hf h1 hs ⟨e, b, A, hb, hr, hA, rfl⟩
  have := Fact.mk hp
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hN N.isOpen
  have := LocalFrobenius.fi (H := N.toSubgroup) N.isOpen
  obtain ⟨hF, -⟩ : fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) := by
    obtain ⟨n, -, g, hg⟩ := PlaceFrobeniusOrbits.frEx p hK s hs
    obtain ⟨N, hN, hgN⟩ := Structure₂.pow_mem H hH g
    exact Classical.epsilon_spec (p := fun g => g ∈ H ∧ Fr p g s (dg p H s))
      (Nat.sInf_mem (s := {n | ∃ g ∈ H, Fr p g s n}) ⟨_, _, hgN, FunctionFieldLFunctionRoots₂.isFrobenius_pow hg N (by omega)⟩)
  replace hF := H.inv_mem hF
  generalize (fr p H s)⁻¹ = F at *
  have inj : ∀ X Y : Matrix (Fin e) (Fin e) (PadicAlgClosure₃ l), b * X = b * Y → X = Y := fun X Y h =>
    Matrix.ext_of_mulVec_single fun i => hb (by rw [Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec])
  have pw : ∀ k, f (F ^ k) * b = b * A ^ k := fun k => by
    induction k with
    | zero => simp [hf.1]
    | succ k ih => rw [pow_succ, hf.2 _ (H.pow_mem hF k) _ hF, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc]
  refine ⟨fun x hx => ?_, fun k => ?_⟩
  · obtain ⟨v, h0, hv⟩ := MatrixCongruenceSubgroups.eig hx
    have q : ∀ k, (A ^ k).mulVec v = x ^ k • v := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
    have a := q N.toSubgroup.index
    rw [inj (A ^ N.toSubgroup.index) 1 (by rw [← pw, h1 _ (N.toSubgroup.pow_index_mem F)]; simp), Matrix.one_mulVec] at a
    have a' : x ^ N.toSubgroup.index = 1 := smul_left_injective _ h0 (a.symm.trans (one_smul _ _).symm)
    have := congrArg norm a'
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) Subgroup.FiniteIndex.index_ne_zero] at this
  have t : psm A.charpoly.roots k = (A ^ k).trace := by
    rcases k with _ | k
    · simp [psm, IsAlgClosed.card_roots_eq_natDegree]
    · exact TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow A _ (by omega)
  have ml : ∀ g ∈ H, f g * cs (H ⊓ InertiaGroupAt s) N.toSubgroup f = cs (H ⊓ InertiaGroupAt s) N.toSubgroup fun x => f (g * x) := fun g hg =>
    (cs_map (AddMonoidHom.mulLeft (f g))).trans (cs_cg fun x hx => (hf.2 _ hg _ hx.1).symm)
  have iv : ∀ j, (cs (H ⊓ InertiaGroupAt s) N.toSubgroup f).mulVec (Pi.single j 1) ∈ Set.range b.mulVec := fun j => (hr _).2 fun g hg hi => by
    rw [Matrix.mulVec_mulVec, ml g hg, cs_sh (A := H ⊓ InertiaGroupAt s) (fun x hx a ha ha' => by rw [hf.2 _ hx.1 _ ha.1, h1 _ ha', mul_one])
      ⟨hg, Subgroup.subset_closure hi⟩]
  choose c hc using iv
  have e1 : cs (H ⊓ InertiaGroupAt s) N.toSubgroup f = b * (Matrix.of c).transpose := Matrix.ext_of_mulVec_single fun i => by
    rw [← hc, ← Matrix.mulVec_mulVec]; congr 1; ext; simp
  have e2 : cs (H ⊓ InertiaGroupAt s) N.toSubgroup f * b = N.toSubgroup.relIndex (H ⊓ InertiaGroupAt s) • b := by
    rw [← cs_c]
    refine (cs_map (Matrix.addMonoidHomMulRight b)).trans (cs_cg fun x hx => Matrix.ext_of_mulVec_single fun i => ?_)
    exact (Matrix.mulVec_mulVec _ _ _).symm.trans ((hr _).1 ⟨_, rfl⟩ x hx.1 ((InertiaSubgroupAtPlace.mem_inertia_iff_inertAt s x).1 hx.2))
  have e3 := inj ((Matrix.of c).transpose * b) (N.toSubgroup.relIndex (H ⊓ InertiaGroupAt s) • 1) (by
    rw [← Matrix.mul_assoc, ← e1, e2, Matrix.mul_smul, Matrix.mul_one])
  have e4 := cs_map (A := H ⊓ InertiaGroupAt s) (B := N.toSubgroup) (φ := fun x => f (F ^ k * x)) (Matrix.traceAddMonoidHom _ _)
  simp only [Matrix.traceAddMonoidHom_apply] at e4
  rw [t, inertiaMean_eq_cosetSum_div, ← e4, ← ml _ (H.pow_mem hF k), e1, ← Matrix.mul_assoc, pw, Matrix.trace_mul_comm, ← Matrix.mul_assoc, e3,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
