import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.CompactOpenSets.Products

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem card_sd {n : ℕ} (A I : Finset (Fin n)) : ((A ∆ I).card : ℤ) = A.card + I.card - 2 * (A ∩ I).card := by
  have h1 : (A ∆ I).card = (A \ I).card + (I \ A).card := by
    rw [Finset.symmDiff_def, ← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := Finset.card_sdiff_add_card_inter A I
  have h3 := Finset.card_sdiff_add_card_inter I A
  rw [Finset.inter_comm] at h3
  omega

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
variable (hq : 1 < q v) {θ r r' : ℤ} {g g' : SpinorGL (kv v) n}

theorem norm_prod_ite_sq (u : (kv v)ˣ) (e : ℤ) (hu : ‖u.val‖ ^ 2 = q v ^ e) (A I : Finset (Fin n)) :
    ‖∏ i ∈ A, ((if i ∈ I then u else 1 : (kv v)ˣ)).val‖ ^ 2 = q v ^ (e * (A ∩ I).card) := by
  have h : ∀ i, ‖((if i ∈ I then u else 1 : (kv v)ˣ)).val‖ = if i ∈ I then ‖u.val‖ else 1 := fun i => by
    split_ifs
    · rfl
    · rw [Units.val_one, norm_one]
  rw [norm_prod]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, ← pow_mul, mul_comm, pow_mul, hu,
    ← zpow_natCast, ← _root_.zpow_mul]

include hq
theorem Kv_mul_card_lv_dg_mul_wI (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (hM : LeviEmbeddingProperties (kv v) n) (hW : WeylElementProperties (kv v) n) (t : (kv v)ˣ)
    (I : Finset (Fin n)) (ht : od t.val = θ) : Kv θ (θ * I.card) (SpinorDefinitions.lv (dg fun i => if i ∈ I then t else 1) * wI _ I) := by
  constructor
  · intro A B
    rw [Units.val_mul, hM.dg, Matrix.diagonal_mul, Equiv.symm_apply_apply, norm_mul, mul_pow,
      norm_prod_ite_sq t _ (nsq hq hod t) A I]
    obtain ⟨s, hs, e⟩ := hW.ent I A B
    rw [e]
    split_ifs with hB
    · have : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
      rw [this, one_pow, mul_one, hB, card_sd, ht]
      exact (qmono hq (by linarith)).trans le_rfl
    · rw [norm_zero]; simpa using (qp hq _).le
  · intro A B
    have e1 : (SpinorDefinitions.lv (dg fun i => if i ∈ I then t else 1) : SpinorGL (kv v) n)⁻¹ = SpinorDefinitions.lv (dg fun i => if i ∈ I then t⁻¹ else 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← hM.mul.2, ← hM.mul.1]; congr 1
      refine Units.ext ?_
      rw [Units.val_mul]
      simp only [dg, Matrix.diagonal_mul_diagonal]
      rw [Units.val_one, ← Matrix.diagonal_one]; congr 1; funext i
      split_ifs <;> simp
    rw [_root_.mul_inv_rev, Units.val_mul, e1, (hW.val I).2, hM.dg, Matrix.mul_diagonal, Equiv.symm_apply_apply, norm_mul, mul_pow,
      norm_prod_ite_sq t⁻¹ _ (norm_inv_sq_eq_zpow_two_mul_ord hq hod t) B I, Matrix.transpose_apply]
    obtain ⟨s, hs, e⟩ := hW.ent I B A
    rw [e]
    split_ifs with hB
    · have : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
      rw [this, one_pow, one_mul, hB, card_sd, ht]
      exact (qmono hq (by linarith)).trans le_rfl
    · rw [norm_zero]; simpa using (qp hq _).le

theorem Kv_lv_dg_mul_mm_one {d : Bool} (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (hM : LeviEmbeddingProperties (kv v) n) (hW : WeylElementProperties (kv v) n) (hR : Rel (kv v) n)
    (hT : Rot (kv v) n d) (t : (kv v)ˣ) (α : RadicalRoot d n) (ht : od t.val = θ) (hα : α.1.1 = α.1.2) :
    Kv θ θ (SpinorDefinitions.lv (dg fun i => if i = α.1.1 then t else 1) * mm α 1) := by
  have h0 := Kv_mul_card_lv_dg_mul_wI hq hod hM hW t {α.1.1} ht
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at h0
  set D : SpinorGL (kv v) n := SpinorDefinitions.lv (dg fun i => if i = α.1.1 then t else 1)
  have e1 : (D * mm α 1).val = -((D * wI _ {α.1.1}).val * pM (kv v) n) := by
    rw [Units.val_mul, hT.m1 α hα, Units.val_mul, mul_neg, mul_assoc]
  have e2 : ((D * mm α 1)⁻¹).val = -(pM (kv v) n * ((D * wI _ {α.1.1})⁻¹).val) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [e1, neg_mul_neg, mul_assoc, ← mul_assoc (pM (kv v) n), hR.pm.1, one_mul, Units.mul_inv]
  refine ⟨?_, ?_⟩
  · rw [e1]; simpa using bd_neg (bd_mul hq h0.1 (bd_p hq))
  · rw [e2]; simpa using bd_neg (bd_mul hq (bd_p hq) h0.2)

omit hq in
theorem bound_zero_zero_iff_norm_le_one (A : SpinorMatrix (kv v) n) : bd 0 0 A ↔ ∀ a b, ‖A a b‖ ≤ 1 := by
  constructor
  · intro h a b
    have := h ((ix n).symm a) ((ix n).symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, zero_mul, sub_zero, zpow_zero] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · intro h I J
    rw [zero_mul, sub_zero, zpow_zero]
    exact pow_le_one₀ (norm_nonneg _) (h _ _)

omit hq in
theorem Kv_zero_zero_iff_mem_KO (hC : AdelicGLComponentProperties k (2 ^ n)) (g : SpinorGL (kv v) n) : Kv 0 0 g ↔ g ∈ KO v _ := by
  rw [hC.ko v g, Kv, neg_zero, bound_zero_zero_iff_norm_le_one, bound_zero_zero_iff_norm_le_one]
  exact ⟨fun h a b => ⟨h.1 a b, h.2 a b⟩, fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩⟩

theorem odd_up (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (A : SpinorMatrix (kv v) n) (h : bd 0 r A) (hr : ¬ Even r) : bd 0 (r + 1) A := by
  intro I J
  by_cases h0 : A (ix n I) (ix n J) = 0
  · rw [h0, norm_zero]; simpa using (qp hq _).le
  · have h1 := h I J
    have h2 := nsq hq hod (Units.mk0 _ h0)
    rw [Units.val_mk0] at h2
    rw [h2] at h1 ⊢
    have h3 := qle hq h1
    obtain ⟨m, hm⟩ := Int.not_even_iff_odd.1 hr
    exact qmono hq (by omega)

theorem even_of_Kv_zero (hod : ∀ c : (kv v)ˣ, ‖c.val‖ = q v ^ (-od c.val)) (h : Kv 0 r g) : Even r := by
  by_contra hr
  have a := odd_up hq hod _ h.1 hr
  have b := odd_up hq hod _ h.2 (by rwa [even_neg])
  have c := bd_mul hq a b
  rw [Units.mul_inv] at c
  have := one_bd hq c
  omega

end GeneralLinearForms.Proofs₂.SphericalCompactOpenSets
