import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinUnipotentCosets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k]

abbrev NN (k : Type) [Field k] (m : ℕ) : Subgroup (GL (Fin m) k) := Subgroup.closure {y : GL (Fin m) k | Uni y}

theorem unipotent_one₄ (hm : ReductionTheory.St_mat) (m : ℕ) : Uni (1 : GL (Fin m) k) := ((hm k m).z0 1).1.2 ((hm k m).qs 0).1
theorem unipotent_mul₂ (hm : ReductionTheory.St_mat) {m : ℕ} {g h : GL (Fin m) k} (a : Uni g) (b : Uni h) : Uni (g * h) :=
  ((hm k m).z0 _).1.2 (((hm k m).qs 0).2.1 g h (((hm k m).z0 g).1.1 a) (((hm k m).z0 h).1.1 b))
theorem unipotent_inv₃ (hm : ReductionTheory.St_mat) {m : ℕ} {g : GL (Fin m) k} (a : Uni g) : Uni g⁻¹ :=
  ((hm k m).z0 _).1.2 (((hm k m).qs 0).2.2 g (((hm k m).z0 g).1.1 a))

theorem mem_unipotentSubgroup_iff (hm : ReductionTheory.St_mat) {m : ℕ} (g : GL (Fin m) k) : g ∈ NN k m ↔ Uni g := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact unipotent_one₄ hm m
    | mul x y _ _ a b => exact unipotent_mul₂ hm a b
    | inv x _ a => exact unipotent_inv₃ hm a
  · intro h
    exact Subgroup.subset_closure h

theorem mkEq (hm : ReductionTheory.St_mat) {m : ℕ} (a b : GL (Fin m) k) :
    (Quotient.mk (QuotientGroup.rightRel (NN k m)) a = Quotient.mk _ b) ↔ Uni (b * a⁻¹) := by
  rw [Quotient.eq, ← mem_unipotentSubgroup_iff hm]
  exact QuotientGroup.rightRel_apply

theorem exists_unipotent_out_eq_mul (hm : ReductionTheory.St_mat) {m : ℕ} (a : GL (Fin m) k) :
    ∃ u, Uni u ∧ (Quotient.mk (QuotientGroup.rightRel (NN k m)) a).out = u * a := by
  refine ⟨(Quotient.mk (QuotientGroup.rightRel (NN k m)) a).out * a⁻¹, ?_, by group⟩
  exact (mkEq hm _ _).1 (Quotient.out_eq _).symm

theorem uniUp (hm : ReductionTheory.St_mat) {p : ℕ} (a : GL (Fin p) k) : Uni (up p.le_succ a) ↔ Uni a := by
  rw [((hm k _).z0 _).1, ((hm k _).z0 a).1]
  exact ((hm k (p + 1)).up p p.le_succ a).2.1 0 (Nat.zero_le _)

theorem subgroup_condition_of_upper_embedding (hm : ReductionTheory.St_mat) {p : ℕ} (a : GL (Fin p) k) : IsUnipotentFromRow p (up p.le_succ a) :=
  (((hm k (p + 1)).up p p.le_succ a).2.1 p le_rfl).2 ((hm k p).z0 a).2.2.2.2.1

theorem qsU {m : ℕ} (p : ℕ) {u : GL (Fin m) k} (h : Uni u) : IsUnipotentFromRow p u := fun a b _ hb => h a b hb

def ff (k : Type) [Field k] (p : ℕ) (x : NonzeroVector k (p + 1) × RationalUnipotentCosets k p) : RationalUnipotentCosets k (p + 1) :=
  Quotient.mk _ (up p.le_succ x.2.out * rep x.1.1)

theorem cosetMap_injective (hm : ReductionTheory.St_mat) (hr : ReductionTheory.St_rep) (p : ℕ) : Function.Injective (ff k p) := by
  rintro ⟨ξ, γ⟩ ⟨ξ', γ'⟩ h
  have h1 := (mkEq hm _ _).1 h
  simp only at h1
  set a := γ.out
  set a' := γ'.out
  set u := up p.le_succ a' * rep ξ'.1 * (up p.le_succ a * rep ξ.1)⁻¹ with hu
  obtain ⟨ζ, -, hz⟩ := (hr k (p + 1) (p + 1) le_rfl p.succ_pos).2 (up p.le_succ a' * rep ξ'.1) ((hm k _).z0 _).2.2.2.2.1
  have e1 : ξ' = ζ := by
    apply hz
    rw [(hm k (p + 1)).reductionTheoryField1.1]
    simpa using subgroup_condition_of_upper_embedding hm a'
  have e2 : ξ = ζ := by
    apply hz
    rw [(hm k (p + 1)).reductionTheoryField1.1]
    have : up p.le_succ a' * rep ξ'.1 * (rep ξ.1)⁻¹ = u * up p.le_succ a := by rw [hu]; group
    rw [this]
    simpa using ((hm k (p + 1)).qs p).2.1 _ _ (qsU p h1) (subgroup_condition_of_upper_embedding hm a)
  have e : ξ = ξ' := e2.trans e1.symm
  subst e
  have h2 : u = up p.le_succ (a' * a⁻¹) := by rw [hu, map_mul, map_inv]; group
  rw [h2, uniUp hm] at h1
  have h3 := (mkEq hm _ _).2 h1
  rw [Quotient.out_eq, Quotient.out_eq] at h3
  rw [h3]

theorem cosetMap_surjective (hm : ReductionTheory.St_mat) (hr : ReductionTheory.St_rep) (p : ℕ) : Function.Surjective (ff k p) := by
  intro q
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  obtain ⟨ξ, hξ, -⟩ := (hr k (p + 1) (p + 1) le_rfl p.succ_pos).2 g ((hm k _).z0 _).2.2.2.2.1
  rw [(hm k (p + 1)).reductionTheoryField1.1] at hξ
  simp only [Nat.add_sub_cancel] at hξ
  obtain ⟨y, a, hy, e⟩ := ((hm k (p + 1)).qz p p.le_succ _).1 hξ
  obtain ⟨v, hv, ev⟩ := exists_unipotent_out_eq_mul hm a
  refine ⟨(ξ, Quotient.mk _ a), ?_⟩
  refine (mkEq hm _ _).2 ?_
  simp only
  rw [ev]
  have : g * (up p.le_succ (v * a) * rep ξ.1)⁻¹ = y * (up p.le_succ v)⁻¹ := by
    have : g = y * up p.le_succ a * rep ξ.1 := by rw [← e]; group
    rw [this, map_mul]; group
  rw [this]
  exact unipotent_mul₂ hm hy.1 (unipotent_inv₃ hm ((uniUp hm v).2 hv))

theorem main : ReductionTheory.St_mat → ReductionTheory.St_rep → UnipotentCosetRowBijection := by
  intro hm hr k _ _ p
  refine ⟨Equiv.ofBijective (ff k p) ⟨cosetMap_injective hm hr p, cosetMap_surjective hm hr p⟩, fun ξ γ => ?_⟩
  obtain ⟨u, hu, e⟩ := exists_unipotent_out_eq_mul hm (up p.le_succ γ.out * rep ξ.1)
  exact ⟨u, hu, by rw [mul_assoc]; exact e⟩

end GeneralLinearForms.Proofs₂.EisensteinUnipotentCosets
