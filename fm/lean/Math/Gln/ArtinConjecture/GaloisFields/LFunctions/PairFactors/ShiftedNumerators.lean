import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.DerivativeLowerBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorSameGroup
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

theorem prod_diff {α : Type} (l : List α) (f : α → ℂ → ℂ) {S : Set ℂ} (h : ∀ a ∈ l, DifferentiableOn ℂ (f a) S) :
    DifferentiableOn ℂ (fun w => (l.map fun a => f a w).prod) S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

theorem prod_bd {α : Type} (l : List α) (f : α → ℂ) {b : ℝ} {n : ℕ} (hn : l.length ≤ n) (hb : 1 ≤ b)
    (h : ∀ a ∈ l, ‖f a‖ ≤ b) : ‖(l.map f).prod‖ ≤ b ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ hb hn)
  clear hn
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb])) (norm_nonneg _) (by linarith)

theorem prod_mul {α : Type} (l : List α) (f g : α → ℂ) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih]; ring

theorem prod_inv {α : Type} (l : List α) (f : α → ℂ) : (l.map fun a => (f a)⁻¹).prod = ((l.map f).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, mul_inv]

theorem prod_swap {α β : Type} (l : List α) (l' : List β) (f : α → β → ℂ) :
    (l.map fun a => (l'.map (f a)).prod).prod = (l'.map fun b => (l.map fun a => f a b).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, prod_mul]

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def num (W : TowerWithFamilies B) (a b : Ptc B) (w : ℂ) : ℂ :=
  W.DL (B.star a.1) b.1 (-a.2 - b.2 - 2 * w) * W.DL a.1 (B.star b.1) (a.2 + b.2 + 2 * w)

theorem DH_mems_hmL_eq_prod_prod (hW : W.Ax c) (ξ ξ₁ : KindPoint B) : ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) 0 =
    ((kindPointMembers ξ).map fun a => ((kindPointMembers ξ₁).map fun b => W.DL a.1 b.1 (a.2 - b.2)).prod).prod := by
  simp [ContinuedListDirichletProduct, hmL, List.map_map, Function.comp_def, (hW.a4.star _).1, sub_eq_add_neg]

theorem groupPairFactor_shift_eq_prod_num_mul_inv (hW : W.Ax c) (κ κ₁ : Kind B) (s s₁ w : ℂ) : pfG W 0 (κ, s + w) (κ₁, s₁ + w) =
    ((kindPointMembers (κ, s)).map fun a => ((kindPointMembers (κ₁, s₁)).map fun b => num W a b w).prod).prod *
      ((ContinuedListDirichletProduct W (kindPointMembers (κ, s)) (hmL (κ₁, s₁)) 0)⁻¹ * (ContinuedListDirichletProduct W (kindPointMembers (κ₁, s₁)) (hmL (κ, s)) 0)⁻¹) := by
  rw [DH_mems_hmL_eq_prod_prod hW, DH_mems_hmL_eq_prod_prod hW, prod_swap (kindPointMembers (κ₁, s₁)), ← prod_inv, ← prod_inv, ← prod_mul, ← prod_mul]
  simp only [pfG, mems_add_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [← prod_inv, ← prod_inv, ← prod_mul, ← prod_mul]
  simp only [Function.comp_def]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [TowerWithFamilies.pf, num]
  rw [show 0 - (a.2 + w) - (b.2 + w) = -a.2 - b.2 - 2 * w by ring,
    show 0 + (a.2 + w) + (b.2 + w) = a.2 + b.2 + 2 * w by ring,
    show 0 + (a.2 + w) - (b.2 + w) = a.2 - b.2 by ring,
    show 0 + (b.2 + w) - (a.2 + w) = b.2 - a.2 by ring]
  ring

def OpenNumeratorStrip (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Set ℂ := {w | -W.ι i / 2 < w.re ∧ w.re < 3 / 2 * c.y}

theorem ne_of_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun h0 => h (by rw [h0]; rfl)

theorem wt_diff (hW : W.Ax c) (hχ : Differentiable ℂ (W.χ c i)) (hB : Big W c i) {M : Set B.Form} {ξ : KindPoint B}
    (hξ : OnC W c i M ξ) : DifferentiableOn ℂ (fun w => wt W c i (ξ.1, ξ.2 + w)) (OpenNumeratorStrip W c i) := by
  obtain ⟨κ, s⟩ := ξ
  have hm := members_bounds_of_onC hW hB hξ
  have hι := hB.ιpos; have hy := hB.ιy
  have hf : ∀ a ∈ kindPointMembers (κ, s), DifferentiableOn ℂ (fun w => W.ω i a.1 (a.2 + w) * W.χ c i (a.2 + w)) (OpenNumeratorStrip W c i) := by
    intro a ha w hw
    obtain ⟨hp, h1, h2, -⟩ := hm a ha
    obtain ⟨hw1, hw2⟩ := hw
    have hd : DifferentiableAt ℂ (fun w : ℂ => a.2 + w) w := differentiableAt_id.const_add _
    have ho : DifferentiableAt ℂ (W.ω i a.1) (a.2 + w) :=
      (hW.a5.ωhol i a.1 hp.1 _ (by simp only [Set.mem_ofPred_eq, Complex.add_re]; constructor <;> linarith)).differentiableAt
    exact ((ho.comp w hd).mul ((hχ _).comp w hd)).differentiableWithinAt
  rcases κ with π | ⟨π, π', z⟩
  · exact hf (π, s) (by simp [kindPointMembers])
  · have hc : Couple W c i π π' z := hξ.1.1
    have h5 := hc.2.2.2.2.1
    have hzr := couple_re hW hc
    have hl5 := hB.l5
    obtain ⟨-, h1, h2, -⟩ := hm (π, s) (by simp [kindPointMembers])
    have hst := hW.a4.star
    intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    have hw0 : w ∈ OpenNumeratorStrip W c i := ⟨hw1, hw2⟩
    have h3 := hf (π', s - z) (by simp [kindPointMembers]) w hw0
    have h4 := hf (π, s) (by simp [kindPointMembers]) w hw0
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => -(s + w) - (s + w - z)) w := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => (s + w) + (s + w - z)) w := by fun_prop
    have e1 : (-(s + w) - (s + w - z)).re = -2 * s.re - 2 * w.re + z.re := by simp; ring
    have e2 : ((s + w) + (s + w - z)).re = 2 * s.re + 2 * w.re - z.re := by simp; ring
    have hD1 := differentiableAt_DL_of_ne_zero hW (π := B.star π) (π' := π') (by rw [(hst π).2.1]; exact hc.2.1.1) hc.2.2.1.1
      (z := -(s + w) - (s + w - z)) (by rw [e1]; linarith [hB.th, hB.ypos]) (ne_of_re (by rw [e1]; intro; linarith))
    have hD2 := differentiableAt_DL_of_ne_zero hW (π := π) (π' := B.star π') hc.2.1.1 (by rw [(hst π').2.1]; exact hc.2.2.1.1)
      (z := (s + w) + (s + w - z)) (by rw [e2]; linarith [hB.th, hB.ypos]) (ne_of_re (by rw [e2]; intro; linarith))
    have k3 : DifferentiableWithinAt ℂ (fun w => W.ω i π' (s + w - z) * W.χ c i (s + w - z)) (OpenNumeratorStrip W c i) w := by
      simpa only [sub_add_eq_add_sub] using h3
    have k1 : DifferentiableWithinAt ℂ (fun w => W.DL (B.star π) π' (-(s + w) - (s + w - z))) (OpenNumeratorStrip W c i) w :=
      (DifferentiableAt.comp (g := W.DL (B.star π) π') w hD1 hd1).differentiableWithinAt
    have k2 : DifferentiableWithinAt ℂ (fun w => W.DL π (B.star π') (s + w + (s + w - z))) (OpenNumeratorStrip W c i) w :=
      (DifferentiableAt.comp (g := W.DL π (B.star π')) w hD2 hd2).differentiableWithinAt
    have k4 : DifferentiableWithinAt ℂ (fun w => W.ω i π (s + w) * W.χ c i (s + w)) (OpenNumeratorStrip W c i) w := h4
    exact ((((k4.mul k3).mul k1).mul k2).mul_const ((W.DL π' π (-z))⁻¹)).mul_const ((deriv (W.DD π π') z)⁻¹)

theorem num_diff (hW : W.Ax c) (hB : Big W c i) {a b : Ptc B} (ha : W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re ≤ 3 / 2 * W.ι i)
    (hb : W.Pool c i b.1 ∧ W.ι i ≤ b.2.re ∧ b.2.re ≤ 3 / 2 * W.ι i) : DifferentiableOn ℂ (num W a b) (OpenNumeratorStrip W c i) := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  have := hB.ιpos; have := hB.ιy; have := hB.th
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => -a.2 - b.2 - 2 * w) w := by fun_prop
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => a.2 + b.2 + 2 * w) w := by fun_prop
  have e1 : (-a.2 - b.2 - 2 * w).re = -a.2.re - b.2.re - 2 * w.re := by simp
  have e2 : (a.2 + b.2 + 2 * w).re = a.2.re + b.2.re + 2 * w.re := by simp
  have hD1 := differentiableAt_DL_of_ne_zero hW (π := B.star a.1) (π' := b.1) (by rw [(hW.a4.star _).2.1]; exact ha.1.1) hb.1.1
    (z := -a.2 - b.2 - 2 * w) (by rw [e1]; linarith [ha.2, hb.2]) (ne_of_re (by rw [e1]; intro; linarith [ha.2, hb.2]))
  have hD2 := differentiableAt_DL_of_ne_zero hW (π := a.1) (π' := B.star b.1) ha.1.1 (by rw [(hW.a4.star _).2.1]; exact hb.1.1)
    (z := a.2 + b.2 + 2 * w) (by rw [e2]; linarith [ha.2, hb.2]) (ne_of_re (by rw [e2]; intro; linarith [ha.2, hb.2]))
  exact ((hD1.comp w hd1).mul (hD2.comp w hd2)).differentiableWithinAt

theorem pool_star (hW : W.Ax c) {π : B.Form} (h : W.Pool c i π) : W.Pool c i (B.star π) := by
  obtain ⟨-, h1, h2, -⟩ := hW.a4.star π
  exact ⟨h1 ▸ h.1, h2 ▸ h.2⟩

end ArtinGaloisProofs.FactorSameGroup
