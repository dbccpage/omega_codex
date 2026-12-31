import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.UnitValues
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels

section W1
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem norm_coeff_one_sub_C_mul_X_le_one {γ : S} (hγ : ‖γ‖ ≤ 1) : ∀ n, ‖(1 - C γ * X : S[X]).coeff n‖ ≤ 1 := by
  intro n
  rw [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
  rcases n with _ | _ | n <;> simp [hγ]

theorem norm_coeff_prod_one_sub_C_mul_X_le_one (W : Multiset S) (hW : ∀ γ ∈ W, ‖γ‖ ≤ 1) :
    ∀ n, ‖((W.map fun γ => (1 - C γ * X : S[X])).prod).coeff n‖ ≤ 1 := by
  induction W using Multiset.induction_on with
  | empty => intro n; rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a W ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact norm_coeff_mul_le_one₅ _ _ (norm_coeff_one_sub_C_mul_X_le_one (hW a (Multiset.mem_cons_self _ _)))
      (ih fun γ hγ => hW γ (Multiset.mem_cons_of_mem hγ))

theorem coeff_zero_prod_one_sub_C_mul_X (W : Multiset S) : ((W.map fun γ => (1 - C γ * X : S[X])).prod).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
  simp

theorem exists_root_norm_lt_one [IsAlgClosed S] (p : S[X]) (hp : ∃ n, ‖p.coeff 0‖ < ‖p.coeff n‖) : ∃ β, p.IsRoot β ∧ ‖β‖ < 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨n, hn⟩ := hp
  have h0 : p.coeff 0 ≠ 0 := fun h => by
    have hr0 : p.IsRoot 0 := by simp [IsRoot.def, ← coeff_zero_eq_eval_zero, h]
    have := hno 0 hr0; rw [norm_zero] at this; norm_num at this
  have hr : ∀ β ∈ p.roots, β ≠ 0 := fun β hβ h => by
    have hb := hno β (isRoot_of_mem_roots hβ); rw [h, norm_zero] at hb; norm_num at hb
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have hX : (p.roots.map fun a => X - C a) = p.roots.map fun β => C (-β) * (1 - C β⁻¹ * X) := by
    refine Multiset.map_congr rfl fun β hβ => ?_
    have hm : (-β) * β⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ (hr β hβ)]
    symm
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, hm]
    simp only [map_neg, map_one]
    ring
  have hC : (p.roots.map fun β => C (-β)).prod = C ((p.roots.map fun β => -β).prod) := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  rw [hX, Multiset.prod_map_mul, hC] at hfac
  set W := p.roots.map (fun β => β⁻¹) with hW
  set R : S[X] := (W.map fun γ => (1 - C γ * X : S[X])).prod with hR
  set a := p.leadingCoeff * (p.roots.map ((fun β => -β))).prod with ha
  have hpa : p = C a * R := by
    rw [hR, hW, Multiset.map_map, ha, C_mul, mul_assoc]
    simp only [Function.comp_def]
    exact hfac.symm
  have hc0 : p.coeff 0 = a := by rw [hpa, coeff_C_mul, hR, coeff_zero_prod_one_sub_C_mul_X, mul_one]
  have hRb : ∀ m, ‖R.coeff m‖ ≤ 1 := norm_coeff_prod_one_sub_C_mul_X_le_one W (fun γ hγ => by
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hγ
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hno β (isRoot_of_mem_roots hβ)))
  have hb : ‖p.coeff n‖ ≤ ‖p.coeff 0‖ := by
    rw [hc0, hpa, coeff_C_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hRb n)
  exact absurd hn (not_lt.2 hb)
end W1
end PadicSections.G.LocalCurveModels
