import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TwistedVectorStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_maximal_independent_family_mod {A : Type} [CommRing A] [IsDomain A] {R q : ℕ} (M0 : Submodule A (Fin R → A))
    (W : Matrix (Fin R) (Fin q) A) (m0 : Fin R → A) (h0 : m0 ∈ M0)
    (hi : ∀ (a : A) (z : Fin q → A), a • m0 + W.mulVec z = 0 → a = 0 ∧ z = 0) :
    ∃ (m : ℕ) (E : Matrix (Fin R) (Fin m) A) (La : Matrix (Fin m) (Fin R) A) (La' : Matrix (Fin q) (Fin R) A)
      (g : A), 0 < m ∧ Inv2 E W La La' g ∧ (∀ j, (fun r => E r j) ∈ M0) ∧
      ∀ v ∈ M0, g • v = E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ E : Matrix (Fin R) (Fin n) A, (∀ j, (fun r => E r j) ∈ M0) ∧
    ∀ y z, E.mulVec y + W.mulVec z = 0 → y = 0 ∧ z = 0
  have hle : ∀ n, Q n → n ≤ R := by
    rintro n ⟨E, -, hE⟩
    have : Function.Injective E.mulVecLin := (injective_iff_map_eq_zero _).2 fun y hy =>
      (hE y 0 (by rw [Matrix.mulVec_zero, add_zero]; exact hy)).1
    simpa using LinearMap.finrank_le_finrank_of_injective this
  have h1 : Q 1 := ⟨fun r _ => m0 r, fun _ => h0, fun y z h => by
    obtain ⟨h1, h2⟩ := hi (y 0) z (by
      rw [← h]; funext r; simp [Matrix.mulVec, dotProduct, mul_comm])
    exact ⟨funext fun i => by rw [Subsingleton.elim i 0]; exact h1, h2⟩⟩
  have hQ : Q (Nat.findGreatest Q R) := Nat.findGreatest_spec (hle 1 h1) h1
  have hpos : 1 ≤ Nat.findGreatest Q R := Nat.le_findGreatest (hle 1 h1) h1
  have hmax : ¬ Q (Nat.findGreatest Q R + 1) := fun h => Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hle _ h) h
  generalize Nat.findGreatest Q R = m at hQ hpos hmax
  obtain ⟨E, hE, hI⟩ := hQ
  let M1 := LinearMap.range (E.mulVecLin.coprod W.mulVecLin)
  have hM1 : ∀ y z, E.mulVec y + W.mulVec z ∈ M1 := fun y z => ⟨(y, z), rfl⟩
  obtain ⟨n, E1, L1, g, -, hg, -, hE1, hv⟩ := exists_maximal_independent_family_leftInverse M1 _ (hM1 (Pi.single ⟨0, hpos⟩ 1) 0) (fun h => by
    simpa using congrFun (hI _ _ h).1 ⟨0, hpos⟩)
  choose yz hyz using hE1
  let Y : Matrix (Fin m) (Fin n) A := fun i j => (yz j).1 i
  let Z : Matrix (Fin q) (Fin n) A := fun i j => (yz j).2 i
  have hYZ : E1 = E * Y + W * Z := Matrix.ext fun r j => (congrFun (hyz j) r).symm
  have hv' : ∀ v ∈ M1, g • v = E.mulVec ((Y * L1).mulVec v) + W.mulVec ((Z * L1).mulVec v) := fun v h => by
    rw [hv v h, hYZ, Matrix.add_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hk : ∀ y z, (Y * L1).mulVec (E.mulVec y + W.mulVec z) = g • y ∧
      (Z * L1).mulVec (E.mulVec y + W.mulVec z) = g • z := fun y z => by
    have := hI ((Y * L1).mulVec (E.mulVec y + W.mulVec z) - g • y)
      ((Z * L1).mulVec (E.mulVec y + W.mulVec z) - g • z) (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_add_sub_comm, ← hv' _ (hM1 y z), Matrix.mulVec_smul,
        Matrix.mulVec_smul, smul_add, sub_self])
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  have ext : ∀ {a b : ℕ} {M N : Matrix (Fin a) (Fin b) A}, (∀ y, M.mulVec y = N.mulVec y) → M = N :=
    fun h => Matrix.mulVec_injective (funext h)
  refine ⟨m, E, Y * L1, Z * L1, g, hpos, ⟨hg, ext fun y => ?_, ext fun z => ?_, ext fun y => ?_, ext fun z => ?_⟩,
    hE, fun v hvM => ?_⟩
  · simpa [Matrix.smul_mulVec] using (hk y 0).1
  · simpa using (hk 0 z).1
  · simpa using (hk y 0).2
  · simpa [Matrix.smul_mulVec] using (hk 0 z).2
  · by_contra hn
    refine hmax ⟨fun r => Fin.cons (v r) (E r), fun j => ?_, fun y z h => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      exacts [hvM, hE j]
    · have h2 : y 0 • v + (E.mulVec (Fin.tail y) + W.mulVec z) = 0 := by
        rw [← h, ← add_assoc]
        congr 1
        funext r
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail, mul_comm]
      have h3 : y 0 = 0 := by
        by_contra h3
        apply hn
        have h4 := hv' (y 0 • v) (by rw [eq_neg_of_add_eq_zero_left h2]; exact neg_mem (hM1 _ _))
        simp only [Matrix.mulVec_smul] at h4
        rw [smul_comm, ← smul_add] at h4
        exact smul_right_injective _ h3 h4
      rw [h3, zero_smul, zero_add] at h2
      obtain ⟨h5, h6⟩ := hI _ _ h2
      exact ⟨funext fun i => Fin.cases h3 (fun i => congrFun h5 i) i, h6⟩

theorem mem_of_chi_pow_smul_sub_mem₂ (hp : 3 ≤ p) {n : ℕ} {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (S : Submodule ℂ_[p] (Fin n → ℂ_[p])) (hst : ∀ σ ∈ H, ∀ f ∈ S, (fun y => σ • f y) ∈ S) {k : ℕ} (hk : k ≠ 0)
    (x : Fin n → ℂ_[p]) (hx : ∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ k • (fun y => σ • x y) - x ∈ S) : x ∈ S := by
  classical
  have hd : ∀ (σ : padicInertiaSubgroup p) (f s : Fin n → ℂ_[p]),
      σ • (f ⬝ᵥ s) = (fun y => σ • f y) ⬝ᵥ fun y => σ • s y := fun σ f s =>
    RingHom.map_dotProduct (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f s
  let N : Submodule ℂ_[p] (Fin n → ℂ_[p]) :=
    { carrier := {f | ∀ s ∈ S, f ⬝ᵥ s = 0}
      add_mem' := fun ha hb s hs => by rw [add_dotProduct, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ => zero_dotProduct s
      smul_mem' := fun a f hf s hs => by rw [smul_dotProduct, hf s hs, smul_zero] }
  have hN := le_span_fixed_vectors_of_stable₂ p H N fun σ hσ f hf s hs => by
    have h1 := congrArg (σ • ·) (hf _ (hst σ⁻¹ (H.inv_mem hσ) s hs))
    simp only [hd, inertia_smul_zero₄] at h1
    rwa [show (fun y => σ • σ⁻¹ • s y) = s from funext fun y => smul_inv_smul σ (s y)] at h1
  have hN2 : ∀ f ∈ N, f ⬝ᵥ x = 0 := fun f hf => by
    refine Submodule.span_induction (p := fun f _ => f ⬝ᵥ x = 0) ?_ (zero_dotProduct x)
      (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
      (fun a f _ hf => by rw [smul_dotProduct, hf, smul_zero]) (hN hf)
    rintro f ⟨hf, hfix⟩
    refine tate_eq_zero_of_weight_ne_zero p hp hH (k := k) (by exact_mod_cast hk) fun σ hσ => ?_
    have h1 := hf _ (hx σ hσ)
    rw [dotProduct_sub, dotProduct_smul, sub_eq_zero, smul_eq_mul] at h1
    rw [hd, funext (hfix σ hσ), ← chi_pow_eq_cyclotomicCharPow, h1]
  by_contra hn
  obtain ⟨φ, h1, h2⟩ := S.exists_le_ker_of_notMem hn
  have hφ : ∀ s, φ s = (fun i => φ (Pi.single i 1)) ⬝ᵥ s := fun s => by
    rw [LinearMap.pi_apply_eq_sum_univ φ s]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  exact h1 ((hφ x).trans (hN2 _ fun s hs => (hφ s).symm.trans (h2 hs)))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
