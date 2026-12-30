import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.VanishingOrder
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
theorem val_pow_one {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {f : L} (hf : Val W f 1) (hm : f ∈ W.1) :
    ∀ K : ℕ, Val W (f ^ K) 1
  | 0 => by unfold Val PadicSections.V.IsValueAtPlace; simp
  | K + 1 => by rw [pow_succ]; exact val_mul_one (val_pow_one hf hm K) hf hm
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def cst (u : F) (c : b.O) : IntegralClosureSubalgebra.I b u := ⟨algebraMap Ω F c, IntegralClosureSubalgebra.mem_c u c⟩
theorem rh_cst_eq_algebraMap (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) (c : b.O) :
    rh M hM1 hu i (cst u c) = algebraMap κ (M.Fb i) (b.r c) := red_alg M i c
theorem rh_mem_of_red_mem (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (w : M.SpecialFibrePlace) (hw : M.red w.1 u ∈ w.2.1) (x : IntegralClosureSubalgebra.I b u) :
    rh M hM1 hu w.1 x ∈ w.2.1 :=
  reg M hu (itV M hM1 hu x.2 w.1) x.2 w.2 hw
theorem exists_val_one_and_val_zero_of_separated (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w w' : M.SpecialFibrePlace} (hw' : M.red w'.1 u ∈ w'.2.1)
    (h : ∃ a ∈ IntegralOverChart b u, ∃ c, Val w.2 (M.red w.1 a) c ∧ ¬ Val w'.2 (M.red w'.1 a) c) :
    ∃ x : IntegralClosureSubalgebra.I b u, Val w.2 (rh M hM1 hu w.1 x) 1 ∧ Val w'.2 (rh M hM1 hu w'.1 x) 0 := by
  obtain ⟨a, ha, c, hc, hnc⟩ := h
  let A : IntegralClosureSubalgebra.I b u := ⟨a, ha⟩
  have hA' : rh M hM1 hu w'.1 A ∈ w'.2.1 := rh_mem_of_red_mem M hM1 hu w' hw' A
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨c', hc'⟩ := val_ex (M.rd w'.1).1 w'.2 hA'
  have hne : c - c' ≠ 0 := by
    intro h0; rw [sub_eq_zero.1 h0] at hnc; exact hnc hc'
  obtain ⟨d, hd⟩ := b.ok.2.1 c'
  obtain ⟨e, he⟩ := b.ok.2.1 (c - c')⁻¹
  refine ⟨(A - cst u d) * cst u e, ?_, ?_⟩
  · have hE : (algebraMap κ (M.Fb w.1) c - algebraMap κ (M.Fb w.1) c') * algebraMap κ (M.Fb w.1) (c - c')⁻¹ = 1 := by
      rw [← map_sub, ← map_mul, mul_inv_cancel₀ hne, map_one]
    have e1 : (M.red w.1 a - algebraMap κ _ c') * algebraMap κ _ (c - c')⁻¹ - 1 =
        (M.red w.1 a - algebraMap κ _ c) * algebraMap κ _ (c - c')⁻¹ := by linear_combination hE
    have hx : rh M hM1 hu w.1 ((A - cst u d) * cst u e) = (M.red w.1 a - algebraMap κ _ c') * algebraMap κ _ (c - c')⁻¹ := by
      rw [map_mul, map_sub, rh_cst_eq_algebraMap, rh_cst_eq_algebraMap, hd, he]; rfl
    unfold Val PadicSections.V.IsValueAtPlace at hc ⊢
    rw [hx, map_one, e1, map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul' (le_refl _) (vle (w.2.2.1 ((c - c')⁻¹)))) hc
  · have hx : rh M hM1 hu w'.1 ((A - cst u d) * cst u e) = (rh M hM1 hu w'.1 A - algebraMap κ _ c') * algebraMap κ _ (c - c')⁻¹ := by
      rw [map_mul, map_sub, rh_cst_eq_algebraMap, rh_cst_eq_algebraMap, hd, he]
    unfold Val PadicSections.V.IsValueAtPlace at hc' ⊢
    rw [hx, map_zero, sub_zero, map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul' (le_refl _) (vle (w'.2.2.1 ((c - c')⁻¹)))) hc'
theorem sep_all (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w : M.SpecialFibrePlace} (hw : M.red w.1 u ∈ w.2.1) :
    ∀ S : Finset M.SpecialFibrePlace, (∀ w' ∈ S, M.red w'.1 u ∈ w'.2.1 ∧ ∃ a ∈ IntegralOverChart b u, ∃ c, Val w.2 (M.red w.1 a) c ∧ ¬ Val w'.2 (M.red w'.1 a) c) →
    ∃ y : IntegralClosureSubalgebra.I b u, Val w.2 (rh M hM1 hu w.1 y) 1 ∧ ∀ w' ∈ S, Val w'.2 (rh M hM1 hu w'.1 y) 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨1, by unfold Val PadicSections.V.IsValueAtPlace; simp, by simp⟩
  | insert w'' S hns ih =>
    intro hS
    obtain ⟨y, hy1, hy0⟩ := ih (fun w' h => hS w' (Finset.mem_insert_of_mem h))
    obtain ⟨h1, h3⟩ := hS w'' (Finset.mem_insert_self _ _)
    obtain ⟨x, hx1, hx0⟩ := exists_val_one_and_val_zero_of_separated M hM1 hu h1 h3
    refine ⟨y * x, ?_, ?_⟩
    · rw [map_mul]; exact val_mul_one hy1 hx1 (rh_mem_of_red_mem M hM1 hu w hw x)
    · intro w' hw'
      rw [map_mul]
      rcases Finset.mem_insert.1 hw' with rfl | h
      · rw [mul_comm]; exact val_mul_zero hx0 (rh_mem_of_red_mem M hM1 hu w' h1 y)
      · exact val_mul_zero (hy0 w' h) (rh_mem_of_red_mem M hM1 hu w' (hS w' (Finset.mem_insert_of_mem h)).1 x)
theorem eps (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w : M.SpecialFibrePlace} (hw : M.red w.1 u ∈ w.2.1) (S : Finset M.SpecialFibrePlace)
    (hS : ∀ w' ∈ S, M.red w'.1 u ∈ w'.2.1 ∧ ∃ a ∈ IntegralOverChart b u, ∃ c, Val w.2 (M.red w.1 a) c ∧ ¬ Val w'.2 (M.red w'.1 a) c) (K : ℕ) :
    ∃ e : IntegralClosureSubalgebra.I b u, VanishesToOrder₃ w.2 K (rh M hM1 hu w.1 e - 1) ∧ ∀ w' ∈ S, VanishesToOrder₃ w'.2 K (rh M hM1 hu w'.1 e) := by
  obtain ⟨y, hy1, hy0⟩ := sep_all M hM1 hu hw S hS
  refine ⟨1 - (1 - y ^ K) ^ K, ?_, ?_⟩
  · have hv : Val w.2 (rh M hM1 hu w.1 y ^ K) 1 := val_pow_one hy1 (rh_mem_of_red_mem M hM1 hu w hw y) K
    have hlt : w.2.1.valuation (1 - rh M hM1 hu w.1 y ^ K) < 1 := by
      unfold Val PadicSections.V.IsValueAtPlace at hv; rw [map_one] at hv; rwa [← Valuation.map_neg, neg_sub]
    have e : rh M hM1 hu w.1 (1 - (1 - y ^ K) ^ K) - 1 = -((1 - rh M hM1 hu w.1 y ^ K) ^ K) := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow]; ring
    rw [e]; exact vanishesToOrder_neg₂ (vanishesToOrder_pow hlt)
  · intro w' hw'
    have hw'r := (hS w' hw').1
    have hY : w'.2.1.valuation (rh M hM1 hu w'.1 y) < 1 := by
      have := hy0 w' hw'; unfold Val PadicSections.V.IsValueAtPlace at this; simpa using this
    have hYm : rh M hM1 hu w'.1 y ∈ w'.2.1 := rh_mem_of_red_mem M hM1 hu w' hw'r y
    have e : rh M hM1 hu w'.1 (1 - (1 - y ^ K) ^ K) =
        rh M hM1 hu w'.1 y ^ K * ∑ j ∈ Finset.range K, (1 - rh M hM1 hu w'.1 y ^ K) ^ j := by
      rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow]
      have := geom_sum_mul (1 - rh M hM1 hu w'.1 y ^ K) K
      linear_combination this
    rw [e]
    exact vanishesToOrder_mul_right (vanishesToOrder_pow hY) (sum_mem fun j _ => pow_mem (sub_mem (one_mem _) (pow_mem hYm K)) j)
theorem approx (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {w : M.SpecialFibrePlace} (π : IntegralClosureSubalgebra.I b u)
    (hπ : IsUnif w.2 (rh M hM1 hu w.1 π)) {f : M.Fb w.1} (hf : f ∈ w.2.1) :
    ∀ K : ℕ, ∃ P : IntegralClosureSubalgebra.I b u, VanishesToOrder₃ w.2 K (f - rh M hM1 hu w.1 P) := by
  intro K
  induction K with
  | zero => exact ⟨0, by rw [map_zero, sub_zero]; exact vanishesToOrder_zero_of_mem hf⟩
  | succ K ih =>
    obtain ⟨P, hP⟩ := ih
    have hv0 : w.2.1.valuation (rh M hM1 hu w.1 π) ≠ 0 := valuation_ne_zero_of_isUnif₄ hπ
    have hp0 : rh M hM1 hu w.1 π ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have hz : (f - rh M hM1 hu w.1 P) / rh M hM1 hu w.1 π ^ K ∈ w.2.1 := by
      apply (w.2.1.valuation_le_one_iff _).1
      rw [map_div₀, map_pow]
      exact (div_le_one₀ (pow_pos (zero_lt_iff.2 hv0) K)).2 (hP _ hπ)
    have := residueField_isAlgClosed_of_constants b
    obtain ⟨c, hc⟩ := val_ex (M.rd w.1).1 w.2 hz
    obtain ⟨c0, hc0⟩ := b.ok.2.1 c
    refine ⟨P + cst u c0 * π ^ K, fun s hs => ?_⟩
    have hzK : rh M hM1 hu w.1 π ^ K * ((f - rh M hM1 hu w.1 P) / rh M hM1 hu w.1 π ^ K) = f - rh M hM1 hu w.1 P :=
      mul_div_cancel₀ _ (pow_ne_zero K hp0)
    have e : f - rh M hM1 hu w.1 (P + cst u c0 * π ^ K) =
        rh M hM1 hu w.1 π ^ K * ((f - rh M hM1 hu w.1 P) / rh M hM1 hu w.1 π ^ K - algebraMap κ _ c) := by
      rw [map_add, map_mul, map_pow, rh_cst_eq_algebraMap, hc0]; linear_combination -hzK
    unfold Val PadicSections.V.IsValueAtPlace at hc
    rw [e, map_mul, map_pow, unif_eq hs hπ, pow_succ]
    exact mul_le_mul' (le_refl _) (hπ.2 _ hc)
end M
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
