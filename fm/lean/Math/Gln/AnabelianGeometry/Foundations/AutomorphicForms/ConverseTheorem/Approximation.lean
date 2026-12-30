import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CongruenceColumns
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.RayClassCharacters
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
namespace Approximation₂
open ConverseTheoremMatrixIdentities WhittakerUnfolding GoodLocalData B2 FunctionFieldLFunctionRoots RayClassCharacters
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
def idZ (Z : Finset (P ka K)) (a : P ka K → Kˣ) : Ide ka K := ⟨fun V => if V ∈ Z then a V else 1, Z.finite_toSet.subset fun V hV => by
  by_contra h
  exact hV (by simp [show V ∉ Z from h])⟩
theorem pa (r3 : R3) (or : RankinSelbergZerosPolesLocation) [Finite ka] (hK : B.IsFunField ka K) {pi : P ka K → Kˣ} (hp : ∀ V, B.IsUnif V (pi V : K)) (Z T : Finset (P ka K))
    {I : Type} [Fintype I] (t : I → P ka K → K) (δ : P ka K → Kˣ) : ∃ (d : P ka K → Kˣ) (y : I → Kˣ) (x : I → P ka K), ∀ i, x i ∉ T ∧
      (∀ V ∈ Z, (y i - t i V) / δ V ∈ V.1) ∧ ∀ V ∉ Z, V.1.valuation (d V * y i / if V = x i then (pi V : K) else 1) = 1 := by
  have hB := base_holds ka K hK
  have := infPl_holds ka K hK
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset Z
  have : ∀ i V, ∃ a : Kˣ, (a - t i V) / δ V ∈ V.1 := fun i V => by
    by_cases h : t i V = 0
    · exact ⟨δ V, by simp [h]⟩
    · exact ⟨Units.mk0 _ h, by simp⟩
  choose a ha using this
  choose E hE using fun i => hB.2.2.2.2.2.2.2.2 (idZ Z (a i)⁻¹)
  choose E' hE' using fun i => hB.2.2.2.2.2.2.2.2 (idZ Z (δ / a i))
  obtain ⟨d₀, h⟩ := prr r3 or hK hp (M := ∑ i, E' i ⊔ 0) (Finset.sum_nonneg fun _ _ => le_sup_right) (T ∪ Z)
  obtain ⟨n, hn⟩ := (insert 0 (Finset.univ.image fun i => d₀ - (E i).deg)).bddAbove
  have n0 : 0 ≤ n := hn (by simp)
  choose x hx b hb hu using fun i => h _ _ (ideleDivisor₂_isMul (hE i) (ideleDivisor₂_isPiE hp (Finsupp.single w n))) (by
    have : d₀ - (E i).deg ≤ n := hn (by simp)
    have : (1 : ℤ) ≤ w.deg := by exact_mod_cast (hB.2.2.2.2.2.2.1 w).1
    rw [deg_add, deg_single]; nlinarith)
  choose y hy using hb
  refine ⟨(piE pi (Finsupp.single w n)).1, y, x, fun i => ⟨fun e => hx i (by simp [e]), fun V hV => ?_, fun V hV => ?_⟩⟩
  · have e := (FunctionFieldLFunctionRoots₂.mem_UD_iff.1 (hu i)).2 V _ (hp V)
    have e1 : V ≠ x i := fun e => hx i (by simp [← e, hV])
    have e2 : V ≠ w := ne_of_mem_of_not_mem hV hw
    have e3 := hE' i V _ (hp V)
    have e4 : E' i V ≤ (∑ i, E' i ⊔ 0 :) V := (le_sup_left.trans (Finset.single_le_sum (f := fun i => E' i ⊔ 0) (fun _ _ => le_sup_right) (Finset.mem_univ i))) V
    replace e := e.trans (zpow_le_zpow_right_of_le_one₀ (by simp [zero_lt_iff]) (hp V).1.le e4)
    simp [ideleComponentFamily, idZ, hV, piE, e1, e2, hy, -map_div₀] at e e3
    rw [← e3, ← div_le_one₀ (by simp [zero_lt_iff]), ← map_div₀, V.1.valuation_le_one_iff] at e
    convert add_mem e (ha i V) using 1
    field_simp; ring
  · rw [← (FunctionFieldLFunctionRoots₂.mem_UD_iff.1 (hu i)).1 V]
    by_cases e : V = x i
    · simp [idZ, hV, piE, hy, ← e, div_eq_mul_inv]
    · simp [idZ, hV, piE, hy, e]
theorem vec (r3 : R3) (or : RankinSelbergZerosPolesLocation) {F : AdditiveCharacterFrame ka K Om} (hF : F.IsAdmissibleAdditiveCharacterFrame) {N : ℤ} (hN : 0 < N) (T : Finset (P ka K)) (γ : GL (Fin (k + 2)) K) {g : Fam ka K (k + 2)} (hg : IsAdelicFamily g) :
    ∃ s : Fin (k + 2) → K, (∀ z ∈ F.T, IsCongruentLastBasisVector z N s) ∧ ∀ a, a = 1 ∨ a = γ → ∃ x ∉ T, ∀ V ∉ F.T, ∀ i j,
      (if V = x then (F.pi V : K) else 1) * (a * g V).val (Fin.last _) i * (((g V)⁻¹.val *ᵥ s) j / (a.val *ᵥ s) (Fin.last _)) ∈ V.1 := by
  have := hF.1.1
  have hp := hF.2.1
  have hB := base_holds ka K hF.1.2.1
  obtain ⟨β, hβ⟩ := basis (Fin.last (k + 1)) γ
  choose! c j hβ using hβ
  obtain ⟨Z, hZ⟩ := (((((F.T.finite_toSet.union hg).union (ad_cst hB γ)).union (ad_cst hB β)).union (fin_int hB (c 1))).union (fin_int hB (c γ))).exists_finset_coe
  choose w hw using fun V : P ka K => rows V.1 _ _ (row_ne (1 * g V) (Fin.last _)) (row_ne (γ * g V) (Fin.last _))
  choose b b0 hb using fun V : P ka K => den V.1 fun p : Fin (k + 2) × Fin (k + 2) => (β * off F g V)⁻¹.val p.1 p.2
  let w0 := fun V => if V ∈ F.T then Pi.single (Fin.last _) 1 else w V
  obtain ⟨d, y, x, h⟩ := pa r3 or hF.1.2.1 hp Z T (fun i V => ((β * off F g V).val *ᵥ w0 V) i) fun V => Units.mk0 _ (b0 V) * F.pi V ^ N
  let s := β⁻¹.val *ᵥ fun i => (y i : K)
  have pe : ∀ (V x : P ka K), (if V = x then (F.pi V : K) else 1) ∈ V.1 ∧ (if V = x then (F.pi V : K) else 1) ≠ 0 := fun V x => by
    split_ifs
    · exact ⟨(V.1.valuation_le_one_iff _).1 (hp V).1.le, Units.ne_zero _⟩
    · simp
  have k1 : ∀ V ∈ Z, ∀ i, V.1.valuation (((off F g V)⁻¹.val *ᵥ s) i - w0 V i) ≤ V.1.valuation (F.pi V) ^ N := fun V hV i => by
    have : (off F g V)⁻¹.val *ᵥ s - w0 V = (β * off F g V)⁻¹.val *ᵥ ((fun i => (y i : K)) - (β * off F g V).val *ᵥ w0 V) := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, _root_.mul_inv_rev, Units.val_mul]
    rw [← Pi.sub_apply, this, mulVec, dotProduct]
    refine V.1.valuation.map_sum_le fun a _ => ?_
    rw [← map_zpow₀, ← div_le_one₀ (by simp [zero_lt_iff, zpow_ne_zero]), ← map_div₀, V.1.valuation_le_one_iff]
    convert mul_mem (hb V (i, a)) ((h a).2.1 V hV) using 1
    have := b0 V
    simp only [Units.val_mul (Units.mk0 _ _), Units.val_mk0, Units.val_zpow_eq_zpow_val, Pi.sub_apply]
    field_simp
  refine ⟨s, fun z hz t ht i => ?_, fun a ha => ⟨x (j a), (h _).1, fun V hV i i' => ?_⟩⟩
  · simpa [off, w0, hz, unif_eq ht (hp z)] using k1 z (Finset.mem_coe.1 (by simp [hZ, hz])) i
  by_cases e : V ∈ Z
  · have := hw V ((g V)⁻¹.val *ᵥ s) (fun i => by
      simpa only [off, w0, if_neg hV] using (k1 V e i).trans_lt (zpow_lt_one₀ (by simp [zero_lt_iff]) (hp V).1 hN)) i i'
    have e2 : (a.val *ᵥ s) (Fin.last _) = (a * g V).val (Fin.last _) ⬝ᵥ ((g V)⁻¹.val *ᵥ s) := by
      change _ = ((a * g V).val *ᵥ _) _
      rw [mulVec_mulVec s, ← Units.val_mul, mul_inv_cancel_right]
    rw [e2, mul_assoc, ← mul_div_assoc]
    refine mul_mem (pe _ _).1 ?_
    rcases ha with rfl | rfl
    exacts [this.1, this.2]
  have e' := e
  rw [← Finset.mem_coe, hZ] at e'
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at e'
  obtain ⟨⟨⟨⟨⟨-, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := e'
  have a1 : a ∈ Kx _ V ∧ c a ∈ V.1 := by rcases ha with rfl | rfl; exacts [⟨one_mem _, g4⟩, ⟨g2, g5⟩]
  have a2 := hβ a ha s
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at a2
  have a3 : d V * ((g V)⁻¹.val *ᵥ s) i' ∈ V.1 := by
    rw [mulVec_mulVec, ← Units.val_mul, mulVec, dotProduct, Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    convert mul_mem ((mem_Kg_iff_integral_and_inv_integral.1 (mul_mem (inv_mem g1) (inv_mem g3))).1 i' l) (mul_mem ((V.1.valuation_le_one_iff _).1 ((h l).2.2 V e).le) (pe V (x l)).1) using 1
    rw [div_mul_cancel₀ _ (pe _ _).2, mul_left_comm]; rfl
  have a4 : (d V * y (j a) / if V = x (j a) then (F.pi V : K) else 1)⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, (h _).2.2 V e, inv_one]
  convert mul_mem (mul_mem ((mem_Kg_iff_integral_and_inv_integral.1 (mul_mem a1.1 g1)).1 (Fin.last _) i) a3) (mul_mem a1.2 a4) using 1
  have a5 := mul_ne_zero_iff.1 (a2 ▸ (y (j a)).ne_zero)
  have := a5.1
  have := a5.2
  rw [a2]; field_simp
end Approximation₂
open Approximation₂ WhittakerUnfolding in
theorem w67_of : CuspFormHypothesesConjunction → ProPSurfaceGroupDuality := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r3, or, -⟩ ka K Om _ _ _ _ F k hF - N T γ g hN hγ hg
  have := hF.1.1
  have n0 : (0 : ℤ) < N := by omega
  obtain ⟨s, h1, h2⟩ := vec r3 or hF n0 T γ hg
  have c1 := fun z hz => (h1 z hz).col n0 (hF.2.1 z)
  have c2 := fun z hz => ((h1 z hz).mul (hγ z hz)).col n0 (hF.2.1 z)
  have gd : ∀ a, a = 1 ∨ a = γ → (a.val *ᵥ s) (Fin.last _) ≠ 0 → Good F T (cst (col (uu (a.val *ᵥ s)) * a) * g) := fun a ha a0 => by
    obtain ⟨x, hx, h⟩ := h2 a ha
    refine GoodLocalData.good F T _ x (ad_mul (RayClassCharacters.ad_cst (FunctionFieldLFunctionRoots.base_holds ka K hF.1.2.1) _) hg) hx fun V hV i j => ?_
    rw [Pi.mul_apply, cst, mul_assoc (col _), col_row, _root_.mul_inv_rev, mul_inv_col_uu_apply_last a0, mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact h V hV i j
  refine ⟨uu s, uu (γ.val *ᵥ s), col (uu (γ.val *ᵥ s)) * γ * (col (uu s))⁻¹, fun z hz => (c1 z hz).2, fun z hz => (c2 z hz).2,
    fun z hz => cong_mul (cong_mul (c2 z hz).2 (hγ z hz)) (cong_inv (c1 z hz).2), fun a => ?_, by simp, ?_, gd γ (.inr rfl) (c2 _ vT).1⟩
  · rw [mul_inv_col_uu_apply_last (c1 _ vT).1, Units.val_mul, ← mulVec_mulVec, col_uu_mulVec_castSucc_eq_zero (c2 _ vT).1, zero_div]
  · simpa using gd 1 (.inl rfl) (by simpa using (c1 _ vT).1)
end PadicSections.G.FunctionFieldLanglands.Cv
