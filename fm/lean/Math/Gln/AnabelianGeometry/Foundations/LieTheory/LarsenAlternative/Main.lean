import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.EquivariantMaps
import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.TangentVectors
import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.InfiniteImage
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.VariableIndexSet
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.LevelCardinality
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.LarsenTangentAlgebra
open LarsenMatrixCoefficients LarsenEquivariantMaps LarsenFirstOrderApproach VariableIndexSet
variable {r : ℕ} [Fact r.Prime] {G : Type} [Group G] {N : ℕ} {d : Fin N → ℕ}
  (ρ : (i : Fin N) → G →* Matrix (Fin (d i)) (Fin (d i)) (PadicAlgCl r))

def TangentVectorsOfSubgroup (V : Subgroup G) : Set ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) (PadicAlgCl r)) :=
  {X | ∃ (c : ℕ → PadicAlgCl r) (g : ℕ → G), IsNonvanishingNullSequence c ∧ (∀ n, g n ∈ V) ∧ ∀ i, Tendsto (fun n => (c n)⁻¹ • (ρ i (g n) - 1)) atTop (𝓝 (X i))}

theorem tn {n : ℕ} {c : ℕ → PadicAlgCl r} {x : ℕ → Matrix (Fin n) (Fin n) (PadicAlgCl r)} {A X} (h : Tendsto (fun m => (c m)⁻¹ • (x m - A)) atTop (𝓝 X)) (a b) :
    TendstoFirstOrder c (fun m => x m a b) (A a b) (X a b) :=
  (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) b).congr fun m => by simp [div_eq_inv_mul]

theorem ad_mem_Ta (V : Subgroup G) [hV : V.Normal] (h : G) : ∀ X ∈ TangentVectorsOfSubgroup ρ V, ad ρ h X ∈ TangentVectorsOfSubgroup ρ V := by
  rintro X ⟨c, g, hc, hg, hX⟩
  refine ⟨c, fun n => h * g n * h⁻¹, hc, fun n => hV.conj_mem _ (hg n) h, fun i => ?_⟩
  refine (((hX i).const_mul (ρ i h)).mul_const (ρ i h⁻¹)).congr fun n => ?_
  simp [mul_sub, sub_mul, ← map_mul]

theorem log_exists_mem_Ta_eq_zero_imp_eq_one (hE : ∃ E : IntermediateField ℚ_[r] (PadicAlgCl r), FiniteDimensional ℚ_[r] E ∧ ∀ i g a b, ρ i g a b ∈ E)
    (V : Subgroup G) (g : G) (hg : g ∈ V) (h : ∀ i a b, ‖(ρ i g - 1) a b‖ < ‖(r : PadicAlgCl r)‖) :
    ∃ X ∈ TangentVectorsOfSubgroup ρ V, ∀ i, X i = 0 → ρ i g = 1 := by
  obtain ⟨E, hf, hE⟩ := hE
  have hr : (r : PadicAlgCl r) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : r.Prime).ne_zero
  have : FiniteDimensional ℚ_[r] E.toSubalgebra.toSubmodule := hf
  have : ProperSpace E.toSubalgebra.toSubmodule := FiniteDimensional.proper ℚ_[r] _
  have hK := (isCompact_closedBall (0 : E.toSubalgebra.toSubmodule) 1).image continuous_subtype_val
  have hP := isCompact_univ_pi fun _ : MatrixVariableIndex d => hK
  obtain ⟨Y, -, φ, hφ, hl⟩ := hP.tendsto_subseq (x := fun m (x : MatrixVariableIndex d) => (ρ x.1 g ^ r ^ m - 1) x.2.1 x.2.2 / (r : PadicAlgCl r) ^ m) (by
    rintro m ⟨i, a, b⟩ -
    refine ⟨⟨_, ?_⟩, ?_, rfl⟩
    · refine E.div_mem ?_ (pow_mem (natCast_mem E r) _)
      rw [← map_pow, ← map_one (ρ i)]
      exact E.sub_mem (hE _ _ _ _) (hE _ _ _ _)
    · rw [mem_closedBall_zero_iff]; exact bound _ r hr (h i) m a b)
  have hl' := tendsto_pi_nhds.1 hl
  have h1 : ‖(r : PadicAlgCl r)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[r] (PadicAlgCl r)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  refine ⟨fun i => Matrix.of fun a b => Y ⟨i, a, b⟩, ⟨fun m => (r : PadicAlgCl r) ^ φ m, fun m => g ^ r ^ φ m,
    ⟨fun m => pow_ne_zero _ hr, (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).comp hφ.tendsto_atTop⟩, fun m => V.pow_mem hg _, fun i => ?_⟩, fun i hi => ?_⟩
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => (hl' ⟨i, a, b⟩).congr fun m => ?_
    simp [div_eq_inv_mul]
  · refine eq_one _ r hr (h i) φ fun a b => ?_
    have := hl' ⟨i, a, b⟩
    rwa [show Y ⟨i, a, b⟩ = 0 from congrFun (congrFun hi a) b] at this

theorem sum_mul_eval_pderiv_eq_zero (V : Subgroup G) (F : MvPolynomial (MatrixVariableIndex d) (PadicAlgCl r)) (hF : ∀ g ∈ V, MvPolynomial.eval (fun x : MatrixVariableIndex d => ρ x.1 g x.2.1 x.2.2) F = 0)
    (h : G) (hh : h ∈ V) : ∀ X ∈ Submodule.span (PadicAlgCl r) (TangentVectorsOfSubgroup ρ V),
      ∑ v : MatrixVariableIndex d, (ρ v.1 h * X v.1) v.2.1 v.2.2 * MvPolynomial.eval (fun x : MatrixVariableIndex d => ρ x.1 h x.2.1 x.2.2) (MvPolynomial.pderiv v F) = 0 := by
  intro X hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨c, g, hc, hg, hX⟩ := hX
    refine (poly hc (fun n (x : MatrixVariableIndex d) => ρ x.1 (h * g n) x.2.1 x.2.2) _ _ (fun v => tn (((hX v.1).const_mul (ρ v.1 h)).congr fun n => ?_) _ _) F).zero fun n => ?_
    · simp [mul_sub]
    · rw [hF _ hh, hF _ (V.mul_mem hh (hg n))]
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx => simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
end PadicSections.G.FunctionFieldLanglands.LarsenTangentAlgebra
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open LarsenMatrixCoefficients LarsenEquivariantMaps LarsenFirstOrderApproach VariableIndexSet LarsenTangentAlgebra
theorem larsen_alternative_holds : Lar := by
  intro r _ G _ _ _ _ N d ρ hc hE hd hw U F hU hF
  have hs : ∀ (k : ℕ) (w : Fin k → Fin N), IsSemisimpleRing (Algebra.adjoin (PadicAlgCl r) (Set.range (wd ρ w))) := fun k w => (hw k w).1
  have hr : ∀ k ≤ 12, ∀ w : Fin k → Fin N, Module.finrank (PadicAlgCl r) (Subalgebra.centralizer (PadicAlgCl r) (Set.range (wd ρ w))) =
      Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w} := fun k hk w => (hw k w).2 hk
  let V : Subgroup G := U.normalCore ⊓ ⨅ i, (Matrix.detMonoidHom.comp (ρ i)).ker
  have hVn : V.Normal := by
    have := Subgroup.normal_iInf_normal fun i => (Matrix.detMonoidHom.comp (ρ i)).normal_ker
    infer_instance
  have hVd : ∀ g ∈ V, ∀ i, (ρ i g).det = 1 := fun g hg i => Subgroup.mem_iInf.1 hg.2 i
  have hVo : ∀ᶠ g in 𝓝 (1 : G), g ∈ V := by
    have := U.quotient_finite_of_isOpen hU
    have := U.finiteIndex_of_finite_quotient
    have h1 := U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
    have h2 : ∀ i, ∀ᶠ g in 𝓝 (1 : G), (ρ i g).det = 1 := by
      intro i
      have h3 := (((hd i).sdiff (t := {1})).isClosed.isOpen_compl.preimage (hc i).matrix_det).mem_nhds (x := 1) (by simp)
      filter_upwards [h3] with g hg
      simpa using hg
    filter_upwards [h1.mem_nhds U.normalCore.one_mem, eventually_all.2 h2] with g h h'
    exact ⟨h, Subgroup.mem_iInf.2 h'⟩
  have hfull := full ρ hd hs (hr 2 (by norm_num)) (Submodule.span _ (TangentVectorsOfSubgroup ρ V))
    (fun g X hX => Submodule.span_le.2 (fun X hX => Submodule.mem_comap.2 (Submodule.subset_span (ad_mem_Ta ρ V g X hX))) hX)
    (fun X hX i => by
      induction hX using Submodule.span_induction with
      | mem X hX =>
        obtain ⟨c, g, hc, hg, hX⟩ := hX
        exact trace_zero hc _ _ (tn (hX i)) fun m => hVd _ (hg m) i
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx])
  have hn : ∀ i, ∃ X ∈ Submodule.span (PadicAlgCl r) (TangentVectorsOfSubgroup ρ V), X i ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds r inferInstance
    refine LarsenInfiniteImage.not_fin io ρ i (fun k hk => ?_) (Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_))
    · rw [hr k hk, Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun s : Equiv.Perm (Fin k) => (fun _ => i) ∘ s = fun _ => i) fun _ => rfl), Nat.card_perm]; simp
    · have h2 : ∀ᶠ g in 𝓝 (1 : G), ∀ i a b, ‖(ρ i g - 1) a b‖ < ‖(r : PadicAlgCl r)‖ := by
        refine eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 fun b => ?_
        refine (((hc i).sub continuous_const).matrix_elem a b).norm.continuousAt.eventually_lt continuousAt_const ?_
        simpa using (Fact.out : r.Prime).ne_zero
      filter_upwards [hVo, h2] with g h h'
      obtain ⟨X, hX, h3⟩ := log_exists_mem_Ta_eq_zero_imp_eq_one ρ hE V g h h'
      exact h3 i (hcon X (Submodule.subset_span hX))
  let I : Ideal (MvPolynomial (MatrixVariableIndex d) (PadicAlgCl r)) := ⨅ g ∈ V, RingHom.ker (MvPolynomial.eval fun x : MatrixVariableIndex d => ρ x.1 g x.2.1 x.2.2)
  have hI : ∀ F, F ∈ I ↔ ∀ g ∈ V, MvPolynomial.eval (fun x : MatrixVariableIndex d => ρ x.1 g x.2.1 x.2.2) F = 0 := by
    intro F; simp [I, RingHom.mem_ker]
  refine CompactMatrixGroups.c4_holds _ N d I (fun F hF => ?_) (fun F hF i a b hab => (hI _).2 fun h hh => ?_) F ((hI F).2 fun g hg => hF g (U.normalCore_le hg.1))
  · simpa [one_apply] using (hI F).1 hF 1 V.one_mem
  · rw [← sum_mul_eval_pderiv_eq_zero ρ V F ((hI F).1 hF) h hh _ (hfull i (hn i) (single a b 1) (by simp [hab])), Fintype.sum_sigma, Finset.sum_eq_single i, Fintype.sum_prod_type, map_sum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro e _ he; simp [he]
      · simp
    · intro j _ hj; simp [hj]
    · simp
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
