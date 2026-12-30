import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.FamilySumPowerBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.LoneShiftedBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.LoneResidue

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {m r n : ℕ} {d : Dg m r n} {l : Fin r}

theorem other_legs_notMem_comp (hl : d.LoneTrue l) :
    (∀ j, j ≠ l → d.cL j ∉ d.comp (d.cL l)) ∧ ∀ k, d.cM k ∉ d.comp (d.cL l) := by
  obtain ⟨-, -, h⟩ := hl
  unfold Dg.legs at h
  have h0 : d.cL l ∈ d.comp (d.cL l) := SimpleGraph.Reachable.refl _
  refine ⟨fun j hj hc => ?_, fun k hc => ?_⟩
  · have : 2 ≤ {j | d.cL j ∈ d.comp (d.cL l)}.ncard := by
      rw [← Set.ncard_pair hj]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro x (rfl | rfl) <;> assumption
    omega
  · have h1 : 0 < {j | d.cL j ∈ d.comp (d.cL l)}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨l, h0⟩
    have h2 : 0 < {k | d.cM k ∈ d.comp (d.cL l)}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨k, hc⟩
    omega

theorem shift_and_re_nonneg_of_notMem_comp (hs : Sm W c i) (hv : d.Valid) {a : Fin m} (ha : a ∉ d.comp (d.cL l)) (w : ℂ) (θ : d.s → ℝ) :
    Shift W i (av W i d l w θ a) ∧ 0 ≤ (av W i d l w θ a).re := by
  have := hs.ι0
  rcases av_eq_zero_or_on_fixed_line (W := W) (i := i) l a hv ha w θ with ⟨-, e⟩ | ⟨j, -, x, e, -⟩ <;> rw [e]
  · exact ⟨Or.inl rfl, by simp⟩
  · exact ⟨Or.inr ⟨by simp; linarith, by simp; linarith⟩, by simp; linarith⟩

variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable {κ : Fin m → Kind B}

theorem norm_shiftedIntegrand_le (X : Ctx W c i e₁ M a₀ med lg) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a)) (hρ : ∀ a, 0 < rho W (κ a))
    (hv : d.Valid) (hl : d.LoneTrue l) (hm : m ≤ c.R) (hr : r ≤ c.R) {nB : ℕ} (hn : n ≤ nB) {b q Km K₀ : ℝ}
    (hb : 1 ≤ b) (hq : 1 ≤ q) (hsrc : Source W c i nB e₁ a₀)
    (hreg : ∀ α ξ, |Complex.re α| ≤ 1 → Bdd W c i ξ → (∀ ξ₁, Bdd W c i ξ₁ → ‖regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖ ≤ b) ∧
      ∀ a, Source W c i nB e₁ a → ‖srcReg W (W.T i ^ e₁) a α ξ‖ ≤ b)
    (hsing : ∀ α, Shift W i α → ∀ ξ, OnC W c i M ξ → (∀ ξ₁, OnC W c i M ξ₁ → ‖pfG W α ξ ξ₁‖ ≤ b) ∧
      ‖src W a₀ α ξ‖ ≤ b)
    (hwt : ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ b / rho W ξ.1)
    (hlg : ∀ j κ, IsAdmissibleKind W c i M κ → ∀ t β, 0 ≤ Complex.re β → ‖pr (lg j) (sh (chG W (pt W i M κ t)) β)‖ ≤ b)
    (hmed : ∀ k κ, IsAdmissibleKind W c i M κ → ∀ t β, 0 ≤ Complex.re β → ‖pr (med k) (sh (chG W (pt W i M κ t)) β)‖ ≤ q)
    (ha₀ : ∀ p, ‖a₀ p‖ ≤ K₀ * (nm p : ℝ) ^ (-c.ϑ / 2)) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hch : ∀ κ, IsAdmissibleKind W c i M κ → ∀ t α, -(2 * c.y) ≤ Complex.re α → ∀ p,
      ‖sh (chG W (pt W i M κ t)) α p‖ ≤ K₁ * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hmean : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ (K₀ + c.R * K₁) * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.placewiseMean i 1 a‖ ≤ Km)
    {w : ℂ} (hw : w.re = -c.y) (z : Pt' d) (hz : ∀ a, z.2 a ∈ rng W c i (κ a)) :
    ‖FlippedIntegrand l W c i e₁ M a₀ med lg d κ w z‖ ≤
      (2 * b) ^ (c.R * c.R) * (2 * b) ^ c.R * b ^ c.R * q ^ nB * b ^ c.R * Km * ∏ a, (rho W (κ a))⁻¹ := by
  have hs := X.sm
  have := hs.ι0; have := hs.ιy
  have hw1 : -c.y ≤ w.re := hw.ge
  have hw2 : w.re ≤ 4 * W.ι i := by linarith
  set ξ := xv W i M κ z
  set α := av W i d l w z.1 with hα
  have hon : ∀ a, OnC W c i M (ξ a) := onC hκ z hz
  have hbd : ∀ a, Bdd W c i (ξ a) := fun a => bdd_pt X.ax hs (hκ a) _
  have hre : ∀ a a', |(gam W i d l w z.1 a a').re| ≤ 1 ∧ |(α a).re| ≤ 1 := gam_re X l hw1 hw2 z.1
  obtain ⟨hoL, hoM⟩ := other_legs_notMem_comp hl
  have hb0 : 0 ≤ b := by linarith
  have hbb : b ≤ 2 * b := by linarith
  have h2 : 1 ≤ 2 * b := by linarith
  have hm' : Fintype.card (Fin m) ≤ c.R := by simpa using hm
  have hP : ‖∏ a, ∏ a', if a < a' then
      (if (a, a') ∈ d.Edges₂ then pfG W (gam W i d l w z.1 a a') (ξ a) (ξ a') -
        regularPairFactor W (W.T i ^ e₁) (gam W i d l w z.1 a a') (ξ a) (ξ a')
      else regularPairFactor W (W.T i ^ e₁) (gam W i d l w z.1 a a') (ξ a) (ξ a')) else 1‖ ≤ (2 * b) ^ (c.R * c.R) := by
    rw [pow_mul]
    refine IdlePieceBound.prod_bd _ (one_le_pow₀ h2) hm' fun a => IdlePieceBound.prod_bd _ h2 hm' fun a' => ?_
    by_cases hlt : a < a'
    · rw [if_pos hlt]
      have hR := (hreg _ _ (hre a a').1 (hbd a)).1 _ (hbd a')
      split_ifs with hE
      · have hsh : Shift W i (gam W i d l w z.1 a a') := by
          obtain ⟨e, e'⟩ := gam_edge (W := W) (i := i) l hv hE hlt.ne w z.1
          rw [e]
          rcases e' with e' | e' | e'
          · exact Or.inl e'
          · exact Or.inr (by rw [e']; constructor <;> linarith)
          · exact Or.inr (by rw [e']; constructor <;> linarith)
        have hG := (hsing _ hsh _ (hon a)).1 _ (hon a')
        exact (norm_sub_le _ _).trans (by linarith)
      · exact hR.trans hbb
    · rw [if_neg hlt]; simpa using h2
  have hS : ‖∏ a, if a ∈ d.MarkedVertices then src W a₀ (α a) (ξ a) - srcReg W (W.T i ^ e₁) a₀ (α a) (ξ a)
      else srcReg W (W.T i ^ e₁) a₀ (α a) (ξ a)‖ ≤ (2 * b) ^ c.R := by
    refine IdlePieceBound.prod_bd _ h2 hm' fun a => ?_
    have hR := (hreg _ _ (hre a a).2 (hbd a)).2 _ hsrc
    split_ifs with hSe
    · have hG := (hsing _ (shift_and_re_nonneg_of_notMem_comp hs hv (fun ha => (hl.2.1 a ha).2 hSe) w z.1).1 _ (hon a)).2
      exact (norm_sub_le _ _).trans (by linarith)
    · exact hR.trans hbb
  have hL : ‖∏ j, pr (lg j) (sh (chG W (ξ (d.cL j))) (if j ∈ insert l d.s then 0 else α (d.cL j)))‖ ≤ b ^ c.R := by
    refine IdlePieceBound.prod_bd _ hb (by simpa using hr) fun j => hlg j _ (hκ _) _ _ ?_
    split_ifs with hj
    · simp
    · exact (shift_and_re_nonneg_of_notMem_comp hs hv (hoL j fun e => hj (e.symm ▸ Finset.mem_insert_self l d.s)) w z.1).2
  have hM : ‖∏ k, pr (med k) (sh (chG W (ξ (d.cM k))) (α (d.cM k)))‖ ≤ q ^ nB :=
    IdlePieceBound.prod_bd _ hq (by simpa using hn) fun k => hmed k _ (hκ _) _ _ (shift_and_re_nonneg_of_notMem_comp hs hv (hoM k) w z.1).2
  have hρ0 : 0 ≤ ∏ a, (rho W (κ a))⁻¹ := Finset.prod_nonneg fun a _ => inv_nonneg.2 (hρ a).le
  have hW : ‖∏ a, wt W c i (ξ a)‖ ≤ b ^ c.R * ∏ a, (rho W (κ a))⁻¹ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hwt _ (hon a)).trans ?_
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hm) hρ0
  have hK : ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a))‖ ≤ Km := by
    refine hmean _ fun p => ?_
    rw [Pi.add_apply, Finset.sum_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ha₀ p) ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun a _ => hch _ (hκ a) _ _ (neg_le_re_av X l (by linarith) z.1 a) p).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  have hKm : 0 ≤ Km := (norm_nonneg _).trans hK
  unfold FlippedIntegrand diagramIntegrand
  simp only [integral_prod_members_eq_one X, mul_one, norm_mul]
  calc _ ≤ (2 * b) ^ (c.R * c.R) * (2 * b) ^ c.R * b ^ c.R * q ^ nB * (b ^ c.R * ∏ a, (rho W (κ a))⁻¹) * Km := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hP hS ?_ ?_) hL ?_ ?_) hM ?_ ?_) hW ?_ ?_) hK
          (norm_nonneg _) ?_
        all_goals positivity
    _ = _ := by ring

end ArtinGaloisProofs.LoneShiftedBound
