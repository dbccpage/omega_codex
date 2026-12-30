import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ValueAtPlace

namespace PadicSections
namespace G

open PadicSections.B

theorem tangentReducesToDualPoint_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) : TangentReducesToDualPoint k F p := by
  intro y g Z B0 W δ H hG hδ x s hs
  have : IsAlgClosed k := H.2.1
  have : CharP k p := H.2.2.1
  have hp : p.Prime := H.2.2.2.1
  obtain ⟨q, hq⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ H.1 x
  have hq0 : q ≠ 0 := fun h => Voc_unif_ne_zero x hq (by rw [h, map_zero])
  have hvq0 : x.1.valuation q ≠ 0 := Voc_unif_ne_zero x hq
  obtain ⟨n, hn⟩ : ∃ n, n = (B0 + W) x := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q ^ n := ⟨_, rfl⟩
  have hX0 : X ≠ 0 := by rw [hX]; exact zpow_ne_zero _ hq0
  let b : Fin 3 → F := ![1, y, g]
  have hb : ∀ i, InL (B0 + W) (b i) := by
    have h0 : 0 ≤ B0 + W := add_nonneg H.2.2.2.2.2.2.2.2.1.1 hG.1.1
    intro i
    fin_cases i
    · exact inL_one_of_nonneg₂ h0
    · exact fst_mem_riemannRochSpace H hG
    · exact snd_mem_riemannRochSpace H hG
  have hO : ∀ i, x.1.valuation (X * b i) ≤ 1 := by
    intro i
    rw [map_mul, hX, map_zpow₀]
    calc x.1.valuation q ^ n * x.1.valuation (b i) ≤ x.1.valuation q ^ n * x.1.valuation q ^ (-n) :=
          mul_le_mul_right (by have := hb i x q hq; rw [hn]; exact this) _
      _ = 1 := by rw [← zpow_add₀ hvq0]; simp
  choose a' ha' ha'v using fun i => exists_derivation_eq_mul_uniformizer hp H.1 δ hq (hO i)
  have hd1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ H.1 x
  choose α hα using fun i => degreeOnePlace_res x hd1 _ ((x.1.valuation_le_one_iff _).1 (hO i))
  choose β hβ using fun i => degreeOnePlace_res x hd1 _ ((x.1.valuation_le_one_iff _).1 (ha'v i))
  have hdq := derivation_uniformizer_ne_zero₃ hp H.1 δ hq hδ
  have lin : ∀ r : Fin 3 → k, X * NetLinearMap y g r = algebraMap k F (r 0) * (X * b 0) +
      algebraMap k F (r 1) * (X * b 1) + algebraMap k F (r 2) * (X * b 2) := by
    intro r
    simp only [netLinearMap_apply, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have dlin : ∀ r : Fin 3 → k, δ (X * NetLinearMap y g r) = (algebraMap k F (r 0) * a' 0 +
      algebraMap k F (r 1) * a' 1 + algebraMap k F (r 2) * a' 2) * δ q := by
    intro r
    rw [lin r]
    simp only [map_add, Derivation.leibniz, Derivation.map_algebraMap, ha', smul_eq_mul]
    ring
  have rA : ∀ r : Fin 3 → k, HasValueAt x (X * NetLinearMap y g r) (r 0 * α 0 + r 1 * α 1 + r 2 * α 2) := by
    intro r
    rw [lin r]
    exact hasValueAt_add₃ (hasValueAt_add₃ (hasValueAt_const₂ _ (hα 0)) (hasValueAt_const₂ _ (hα 1)))
      (hasValueAt_const₂ _ (hα 2))
  have rB : ∀ r : Fin 3 → k, HasValueAt x (algebraMap k F (r 0) * a' 0 + algebraMap k F (r 1) * a' 1 +
      algebraMap k F (r 2) * a' 2) (r 0 * β 0 + r 1 * β 1 + r 2 * β 2) := fun r =>
    hasValueAt_add₃ (hasValueAt_add₃ (hasValueAt_const₂ _ (hβ 0)) (hasValueAt_const₂ _ (hβ 1)))
      (hasValueAt_const₂ _ (hβ 2))
  have vphi : ∀ r D, IsNetMember y g (B0 + W) r D →
      x.1.valuation (X * NetLinearMap y g r) = x.1.valuation q ^ D x := by
    intro r D hr
    rw [map_mul, hX, map_zpow₀, netLinearMap_apply, hr x q hq, ← zpow_add₀ hvq0]
    congr 1
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    omega
  obtain ⟨D, hm, hD2⟩ := hs.2
  have vs := vphi s D hm
  obtain ⟨hF, hFd⟩ : ∃ hF, hF = X * NetLinearMap y g s * (q * q)⁻¹ := ⟨_, rfl⟩
  have eF : X * NetLinearMap y g s = q * (q * hF) := by rw [hFd]; field_simp
  have hFv : x.1.valuation hF ≤ 1 := by
    rw [hFd, map_mul, map_inv₀, vs, map_mul]
    have h2 : x.1.valuation q ^ D x ≤ x.1.valuation q ^ (2 : ℤ) := (valuation_unif_zpow_le_iff₂ hq).2 hD2
    rw [zpow_two] at h2
    exact (mul_le_mul_left h2 _).trans (le_of_eq (mul_inv_cancel₀ (mul_ne_zero hvq0 hvq0)))
  obtain ⟨h', eh', vh'⟩ := exists_derivation_eq_mul_uniformizer hp H.1 δ hq hFv
  have eS : algebraMap k F (s 0) * a' 0 + algebraMap k F (s 1) * a' 1 + algebraMap k F (s 2) * a' 2
      = q * (q * h' + hF + hF) := by
    apply mul_right_cancel₀ hdq
    rw [← dlin s, eF]
    simp only [Derivation.leibniz, eh', smul_eq_mul]
    ring
  have hsβ : s 0 * β 0 + s 1 * β 1 + s 2 * β 2 = 0 := by
    refine (hasValueAt_zero (rB s)).1 ?_
    rw [eS, map_mul]
    refine mul_lt_one_of_lt_of_le hq.1 ?_
    refine (x.1.valuation.map_add _ _).trans (max_le ((x.1.valuation.map_add _ _).trans
      (max_le ?_ hFv)) hFv)
    rw [map_mul]
    exact mul_le_one' (le_of_lt hq.1) vh'
  have hsα : s 0 * α 0 + s 1 * α 1 + s 2 * α 2 = 0 := by
    refine (hasValueAt_zero (rA s)).1 ?_
    rw [vs]
    have := (valuation_unif_zpow_le_iff₂ hq (m := D x) (n := 1)).2 (by omega)
    rw [zpow_one] at this
    exact lt_of_le_of_lt this hq.1
  obtain ⟨r, Dr, hr, hDr⟩ := hG.2.2.2.2.2.2 x
  have vr := vphi r Dr hr
  rw [hDr, zpow_one] at vr
  obtain ⟨hR, hRd⟩ : ∃ hR, hR = X * NetLinearMap y g r * q⁻¹ := ⟨_, rfl⟩
  have eR : X * NetLinearMap y g r = q * hR := by rw [hRd]; field_simp
  have hRv : x.1.valuation hR = 1 := by
    rw [hRd, map_mul, map_inv₀, vr, mul_inv_cancel₀ hvq0]
  obtain ⟨hR', ehR', vhR'⟩ := exists_derivation_eq_mul_uniformizer hp H.1 δ hq hRv.le
  have eSr : algebraMap k F (r 0) * a' 0 + algebraMap k F (r 1) * a' 1 + algebraMap k F (r 2) * a' 2
      = q * hR' + hR := by
    apply mul_right_cancel₀ hdq
    rw [← dlin r, eR]
    simp only [Derivation.leibniz, ehR', smul_eq_mul]
    ring
  have hrβ : r 0 * β 0 + r 1 * β 1 + r 2 * β 2 ≠ 0 := by
    intro h0
    have h1 := (hasValueAt_zero (rB r)).2 h0
    rw [eSr] at h1
    have h2 : x.1.valuation (q * hR') < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le hq.1 vhR'
    have h3 : x.1.valuation hR < 1 := by
      have : hR = (q * hR' + hR) - q * hR' := by ring
      rw [this]
      exact lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt h1 h2)
    rw [hRv] at h3
    exact lt_irrefl _ h3
  have hrα : r 0 * α 0 + r 1 * α 1 + r 2 * α 2 = 0 := by
    refine (hasValueAt_zero (rA r)).1 ?_
    rw [vr]; exact hq.1
  obtain ⟨s0, D0, -, h0m, hD0⟩ := netBasePointFree_holds k F p y g Z B0 W H hG x
  have hα0 : s0 0 * α 0 + s0 1 * α 1 + s0 2 * α 2 ≠ 0 := by
    intro h
    have := (hasValueAt_zero (rA s0)).2 h
    rw [vphi s0 D0 h0m, hD0, zpow_zero] at this
    exact lt_irrefl _ this
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hα0 (by rw [hc 0, hc 1, hc 2]; ring)
  have he : ¬ (α 1 * β 2 - α 2 * β 1 = 0 ∧ α 2 * β 0 - α 0 * β 2 = 0 ∧ α 0 * β 1 - α 1 * β 0 = 0) := by
    rintro ⟨e0, e1, e2⟩
    have par := eq_div_mul_of_cross_product_eq_zero α β e0 e1 e2 j hj
    apply hrβ
    rw [par 0, par 1, par 2]
    linear_combination (β j / α j) * hrα
  let E : Fin 3 → k := ![α 1 * β 2 - α 2 * β 1, α 2 * β 0 - α 0 * β 2, α 0 * β 1 - α 1 * β 0]
  obtain ⟨j', hj'⟩ : ∃ j', E j' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact he ⟨by simpa [E] using hc 0, by simpa [E] using hc 1, by simpa [E] using hc 2⟩
  have par2 := eq_div_mul_of_cross_product_eq_zero E s
    (by simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination β 0 * hsα - α 0 * hsβ)
    (by simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination β 1 * hsα - α 1 * hsβ)
    (by simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linear_combination β 2 * hsα - α 2 * hsβ) j' hj'
  have d0 : a' 0 * δ q = δ X := by rw [← ha' 0]; simp [b]
  have d1 : a' 1 * δ q = X + y * δ X := by
    rw [← ha' 1]; show δ (X * y) = _; rw [Derivation.leibniz, hδ, smul_eq_mul, smul_eq_mul]; ring
  have d2 : a' 2 * δ q = X * δ g + g * δ X := by
    rw [← ha' 2]; show δ (X * g) = _; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have b0 : b 0 = 1 := rfl
  have b1 : b 1 = y := rfl
  have b2 : b 2 = g := rfl
  have w0 : δ q * ((X * b 1) * a' 2 - (X * b 2) * a' 1) = X ^ 2 * (-(g - y * δ g)) := by
    rw [b1, b2]; linear_combination (X * y) * d2 - (X * g) * d1
  have w1 : δ q * ((X * b 2) * a' 0 - (X * b 0) * a' 2) = X ^ 2 * (-(δ g)) := by
    rw [b0, b2]; linear_combination (X * g) * d0 - X * d2
  have w2 : δ q * ((X * b 0) * a' 1 - (X * b 1) * a' 0) = X ^ 2 * 1 := by
    rw [b0, b1]; linear_combination X * d1 - (X * y) * d0
  obtain ⟨l, hl⟩ : ∃ l, l = s j' / E j' := ⟨_, rfl⟩
  refine ⟨algebraMap k F l * (X ^ 2 * (δ q)⁻¹), ?_⟩
  have fin : ∀ (w v : F) (e : k) (i : Fin 3), δ q * w = X ^ 2 * v → HasValueAt x w e → s i = l * e →
      x.1.valuation (algebraMap k F l * (X ^ 2 * (δ q)⁻¹) * v - algebraMap k F (s i)) < 1 := by
    intro w v e i hw hR hs'
    have : algebraMap k F l * (X ^ 2 * (δ q)⁻¹) * v = algebraMap k F l * w := by
      have h1 : algebraMap k F l * (X ^ 2 * (δ q)⁻¹) * v =
          algebraMap k F l * ((δ q * w) * (δ q)⁻¹) := by rw [hw]; ring
      rw [h1, mul_comm (δ q) w, mul_assoc w, mul_inv_cancel₀ hdq, mul_one]
    rw [this, hs']
    exact hasValueAt_const₂ l hR
  intro i
  fin_cases i
  · exact fin _ _ _ 0 w0 (hasValueAt_sub (hasValueAt_mul₃ (hα 1) (hβ 2)) (hasValueAt_mul₃ (hα 2) (hβ 1)))
      (by rw [par2 0, hl]; rfl)
  · exact fin _ _ _ 1 w1 (hasValueAt_sub (hasValueAt_mul₃ (hα 2) (hβ 0)) (hasValueAt_mul₃ (hα 0) (hβ 2)))
      (by rw [par2 1, hl]; rfl)
  · exact fin _ _ _ 2 w2 (hasValueAt_sub (hasValueAt_mul₃ (hα 0) (hβ 1)) (hasValueAt_mul₃ (hα 1) (hβ 0)))
      (by rw [par2 2, hl]; rfl)

end G
end PadicSections
