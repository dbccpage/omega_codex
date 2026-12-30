import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.AbstractBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.ConfigurationIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.LegLinearity
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) {m r n : ℕ}
  (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (α : Fin m → ℂ)

def pairF (x y : Fin m) (ζ ζ' : KindPoint B) : ℂ :=
  let γ := if d.g x = d.g y then 0 else α x + α y
  if (x, y) ∈ d.Edges₂ then pfG W γ ζ ζ' - regularPairFactor W (W.T i ^ e₁) γ ζ ζ' else regularPairFactor W (W.T i ^ e₁) γ ζ ζ'
def srcF (a : Fin m) (ζ : KindPoint B) : ℂ :=
  if a ∈ d.MarkedVertices then src W a₀ (α a) ζ - srcReg W (W.T i ^ e₁) a₀ (α a) ζ else srcReg W (W.T i ^ e₁) a₀ (α a) ζ
def legDataAndShift : Fin r ⊕ Fin n → (B.P → ℂ) × ℂ
  | .inl l => (lg l, if l ∈ d.s then 0 else α (d.cL l))
  | .inr k => (med k, α (d.cM k))
def legFactor (j : Fin r ⊕ Fin n) (ζ : KindPoint B) : ℂ := pr (legDataAndShift med lg d α j).1 (sh (chG W ζ) (legDataAndShift med lg d α j).2)

theorem tint_eq_prod (ξ : Fin m → KindPoint B) : diagramIntegrand W c i e₁ a₀ med lg d ξ α =
    (∏ a, ∏ b, if a < b then pairF W i e₁ d α a b (ξ a) (ξ b) else 1) * (∏ a, srcF W i e₁ a₀ d α a (ξ a)) *
      (∏ j, legFactor W med lg d α j (ξ (car d j))) * (∏ a, wt W c i (ξ a)) *
      (W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)) * ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i) := by
  simp only [diagramIntegrand, Fintype.prod_sum_type, car, Sum.elim_inl, Sum.elim_inr, legFactor, legDataAndShift, pairF, srcF]
  ring

theorem perTheta (hvd : d.Valid) (hR : d.Rest) (S : Fin r ⊕ Fin n → Finset B.P) (Bp Kw Km κ₀ : ℝ) (hBp : 1 ≤ Bp)
    (hκ₀ : 0 ≤ κ₀) (hKw : 0 ≤ Kw) (hKm : 0 ≤ Km) (hrg : ∀ k, MeasurableSet (rng W c i k))
    (hpair : ∀ x y ζ ζ', OnC W c i M ζ → OnC W c i M ζ' → ‖pairF W i e₁ d α x y ζ ζ'‖ ≤ Bp)
    (hpI1 : ∀ x y, (x, y) ∈ d.Edges₂ → ∀ ζ, OnC W c i M ζ →
      ArtinGalois.A6.im W c i M (fun ζ' => ‖pairF W i e₁ d α x y ζ ζ'‖) ≤ ENNReal.ofReal κ₀)
    (hpI2 : ∀ x y, (x, y) ∈ d.Edges₂ → ∀ ζ', OnC W c i M ζ' →
      ArtinGalois.A6.im W c i M (fun ζ => ‖pairF W i e₁ d α x y ζ ζ'‖) ≤ ENNReal.ofReal κ₀)
    (hsrc : ∀ a ζ, OnC W c i M ζ → ‖srcF W i e₁ a₀ d α a ζ‖ ≤ Bp)
    (hsI : ∀ a ∈ d.MarkedVertices, ArtinGalois.A6.im W c i M (fun ζ => ‖srcF W i e₁ a₀ d α a ζ‖) ≤ ENNReal.ofReal κ₀)
    (hleg : ∀ j ζ, OnC W c i M ζ → ‖legFactor W med lg d α j ζ‖ ≤ Bp)
    (hlegEq : ∀ j ζ, legFactor W med lg d α j ζ =
      ArtinGalois.A6.ev (gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)) (hv W (hmL ζ)) -
      ArtinGalois.A6.ev (gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)) (hv W (kindPointMembers ζ)))
    (hhalf : ∀ j, ∀ h : KindPoint B → List (Ptc B), (h = kindPointMembers ∨ h = hmL) →
      ArtinGalois.A6.im W c i M (fun ζ => ‖ArtinGalois.A6.ev (gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)) (hv W (h ζ))‖ ^ 2) ≤
        ENNReal.ofReal κ₀)
    (hwt : ∀ ζ, OnC W c i M ζ → ‖wt W c i ζ‖ ≤ Kw / rho W ζ.1 ∧ 0 < rho W ζ.1)
    (hmean : ∀ ξ : Fin m → KindPoint B, (∀ a, OnC W c i M (ξ a)) → ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a))‖ ≤ Km)
    (hΩ : ∀ ξ : Fin m → KindPoint B, ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i = 1)
    (pair_of_pair_cover : ∀ x y (k k' : Kind B), IsAdmissibleKind W c i M k → IsAdmissibleKind W c i M k' → (rng W c i k).Nonempty →
      (rng W c i k').Nonempty → Measurable fun z : ℝ × ℝ => pairF W i e₁ d α x y (pt W i M k z.1) (pt W i M k' z.2))
    (msrc : ∀ a (k : Kind B), IsAdmissibleKind W c i M k → (rng W c i k).Nonempty →
      Measurable fun t => srcF W i e₁ a₀ d α a (pt W i M k t))
    (mhalf : ∀ j, ∀ h : KindPoint B → List (Ptc B), (h = kindPointMembers ∨ h = hmL) → ∀ k : Kind B,
      Measurable fun t => ArtinGalois.A6.ev (gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)) (hv W (h (pt W i M k t)))) :
    ‖∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
      ∫ t in Set.univ.pi fun a => rng W c i (κ a), diagramIntegrand W c i e₁ a₀ med lg d (fun a => pt W i M (κ a) (t a)) α‖ ≤
      (Bp ^ (m * m + m) * Bp ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * κ₀) ^ m) * (Km * Kw ^ m) := by
  set K := {k : Kind B // IsAdmissibleKind W c i M k}
  set ν : K → Measure ℝ := fun k => volume.restrict (rng W c i k.1) with hν
  set On : K × ℝ → Prop := fun ξ => ξ.2 ∈ rng W c i ξ.1.1 with hOn
  set P : K × ℝ → KindPoint B := fun ξ => pt W i M ξ.1.1 ξ.2 with hP
  have hOnC : ∀ ξ, On ξ → OnC W c i M (P ξ) := fun ξ h => ⟨ξ.1.2, ξ.2, h, rfl⟩
  set g := fun j => gL (legDataAndShift med lg d α j).1 (legDataAndShift med lg d α j).2 (S j)
  set p : Fin m → Fin m → K × ℝ → K × ℝ → ℝ :=
    fun x y ξ η => if On ξ ∧ On η then ‖pairF W i e₁ d α x y (P ξ) (P η)‖ else 0 with hp
  set q : Fin m → K × ℝ → ℝ := fun a ξ => if On ξ then ‖srcF W i e₁ a₀ d α a (P ξ)‖ else 0 with hq
  set ℓ : Fin r ⊕ Fin n → K × ℝ → ℝ := fun j ξ => if On ξ then ‖legFactor W med lg d α j (P ξ)‖ else 0 with hℓ
  set u : Fin r ⊕ Fin n → K × ℝ → ℝ := fun j ξ => if On ξ then ‖ArtinGalois.A6.ev (g j) (hv W (hmL (P ξ)))‖ else 0 with hu
  set v : Fin r ⊕ Fin n → K × ℝ → ℝ := fun j ξ => if On ξ then ‖ArtinGalois.A6.ev (g j) (hv W (kindPointMembers (P ξ)))‖ else 0 with hvv
  set w : K × ℝ → ℝ := fun ξ => if On ξ then (rho W ξ.1.1)⁻¹ else 0 with hw
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ => by
    simp only [hw]; split_ifs with h
    · exact inv_nonneg.2 (hwt _ (hOnC ξ h)).2.le
    · exact le_rfl
  have hPhi1 : ∀ (H : KindPoint B → ℝ) (F : K × ℝ → ℝ), (∀ ξ, On ξ → F ξ = H (P ξ)) →
      TsumLIntegral ν (fun ξ => ENNReal.ofReal (F ξ * w ξ)) = ArtinGalois.A6.im W c i M H := by
    intro H F hF
    unfold TsumLIntegral ArtinGalois.A6.im
    congr 1; funext k
    refine setLIntegral_congr_fun (hrg _) fun t ht => ?_
    have h : On (k, t) := ht
    simp only [hw, if_pos h, hF (k, t) h, div_eq_mul_inv, hP]
  have hPhi1z : ∀ (F : K × ℝ → ℝ), (∀ ξ, On ξ → F ξ = 0) → TsumLIntegral ν (fun ξ => ENNReal.ofReal (F ξ * w ξ)) = 0 := by
    intro F hF
    unfold TsumLIntegral
    refine ENNReal.tsum_eq_zero.2 fun k => ?_
    show ∫⁻ x in rng W c i k.1, ENNReal.ofReal (F (k, x) * w (k, x)) = 0
    have : ∫⁻ x in rng W c i k.1, ENNReal.ofReal (F (k, x) * w (k, x)) = ∫⁻ _ in rng W c i k.1, 0 :=
      setLIntegral_congr_fun (hrg _) fun t ht => by rw [hF (k, t) ht, zero_mul, ENNReal.ofReal_zero]
    rw [this]; simp
  have hmeasOn : ∀ k : K, MeasurableSet {t : ℝ | On (k, t)} := fun k => hrg k.1
  have key := step6 ν hvd hR p q ℓ u v w Bp κ₀ hBp hκ₀
    (fun x y ξ η => by
      simp only [hp]; split_ifs with h
      · exact ⟨norm_nonneg _, hpair x y _ _ (hOnC _ h.1) (hOnC _ h.2)⟩
      · exact ⟨le_rfl, zero_le_one.trans hBp⟩)
    (fun a ξ => by
      simp only [hq]; split_ifs with h
      · exact ⟨norm_nonneg _, hsrc a _ (hOnC _ h)⟩
      · exact ⟨le_rfl, zero_le_one.trans hBp⟩)
    (fun j ξ => by
      simp only [hℓ, hu, hvv]; split_ifs with h
      · refine ⟨norm_nonneg _, hleg j _ (hOnC _ h), ?_⟩
        rw [hlegEq]
        have key : ∀ A B' : ℂ, ‖A - B'‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B'‖ ^ 2) := fun A B' => by
          have := norm_sub_le A B'
          nlinarith [norm_nonneg A, norm_nonneg B', norm_nonneg (A - B'), sq_nonneg (‖A‖ - ‖B'‖)]
        exact key _ _
      · exact ⟨le_rfl, zero_le_one.trans hBp, by norm_num⟩)
    hw0
    (fun x y hE ξ => by
      by_cases h : On ξ
      · rw [hPhi1 (fun ζ' => ‖pairF W i e₁ d α x y (P ξ) ζ'‖) _ (fun η hη => by simp only [hp, if_pos (And.intro h hη)])]
        exact hpI1 x y hE _ (hOnC _ h)
      · rw [hPhi1z _ (fun η _ => by simp only [hp, h, false_and, if_false])]; exact zero_le')
    (fun x y hE η => by
      by_cases h : On η
      · rw [hPhi1 (fun ζ => ‖pairF W i e₁ d α x y ζ (P η)‖) _ (fun ξ hξ => by simp only [hp, if_pos (And.intro hξ h)])]
        exact hpI2 x y hE _ (hOnC _ h)
      · rw [hPhi1z _ (fun ξ _ => by simp only [hp, h, and_false, if_false])]; exact zero_le')
    (fun a ha => by
      rw [hPhi1 (fun ζ => ‖srcF W i e₁ a₀ d α a ζ‖) _ (fun ξ hξ => by simp only [hq, if_pos hξ])]
      exact hsI a ha)
    (fun j => by
      rw [hPhi1 (fun ζ => ‖ArtinGalois.A6.ev (g j) (hv W (hmL ζ))‖ ^ 2) _ (fun ξ hξ => by simp only [hu, if_pos hξ])]
      exact hhalf j hmL (Or.inr rfl))
    (fun j => by
      rw [hPhi1 (fun ζ => ‖ArtinGalois.A6.ev (g j) (hv W (kindPointMembers ζ))‖ ^ 2) _ (fun ξ hξ => by simp only [hvv, if_pos hξ])]
      exact hhalf j kindPointMembers (Or.inl rfl))
    (fun x y k k' => by
      by_cases hk : (rng W c i k.1).Nonempty
      · by_cases hk' : (rng W c i k'.1).Nonempty
        · simp only [hp]
          exact Measurable.ite (((hmeasOn k).preimage measurable_fst).inter ((hmeasOn k').preimage measurable_snd))
            (pair_of_pair_cover x y k.1 k'.1 k.2 k'.2 hk hk').norm measurable_const
        · rw [Set.not_nonempty_iff_eq_empty] at hk'
          have : (fun z : ℝ × ℝ => p x y (k, z.1) (k', z.2)) = fun _ => 0 := by
            funext z; simp only [hp, hOn, hk', Set.mem_empty_iff_false, and_false, if_false]
          rw [this]; exact measurable_const
      · rw [Set.not_nonempty_iff_eq_empty] at hk
        have : (fun z : ℝ × ℝ => p x y (k, z.1) (k', z.2)) = fun _ => 0 := by
          funext z; simp only [hp, hOn, hk, Set.mem_empty_iff_false, false_and, if_false]
        rw [this]; exact measurable_const)
    (fun a k => by
      by_cases hk : (rng W c i k.1).Nonempty
      · simp only [hq]
        exact Measurable.ite (hmeasOn k) (msrc a k.1 k.2 hk).norm measurable_const
      · rw [Set.not_nonempty_iff_eq_empty] at hk
        have : (fun t => q a (k, t)) = fun _ => 0 := by
          funext t; simp only [hq, hOn, hk, Set.mem_empty_iff_false, if_false]
        rw [this]; exact measurable_const)
    (fun j k => by
      simp only [hu]
      exact Measurable.ite (hmeasOn k) (mhalf j hmL (Or.inr rfl) k.1).norm measurable_const)
    (fun j k => by
      simp only [hvv]
      exact Measurable.ite (hmeasOn k) (mhalf j kindPointMembers (Or.inl rfl) k.1).norm measurable_const)
    (fun k => by
      simp only [hw]
      exact Measurable.ite (hmeasOn k) measurable_const measurable_const)
  set Prod : (Fin m → K × ℝ) → ℝ := fun ξ => (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) *
      (∏ j, ℓ j (ξ (car d j))) * ∏ a, w (ξ a) with hPartsDef24
  have hProd0 : ∀ ξ, 0 ≤ Prod ξ := fun ξ => by
    simp only [hPartsDef24]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (Finset.prod_nonneg fun a _ => hw0 _)
    · exact Finset.prod_nonneg fun x _ => Finset.prod_nonneg fun y _ => by
        simp only [hp]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl | exact zero_le_one
    · exact Finset.prod_nonneg fun a _ => by simp only [hq]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
    · exact Finset.prod_nonneg fun j _ => by simp only [hℓ]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
  have hF := finsum_le_Phi (KP := IsAdmissibleKind W c i M) (rg := rng W c i) hrg
    (C := fun κ : Fin m → Kind B => (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R) (fun κ h => h.1)
    (fun κ t => diagramIntegrand W c i e₁ a₀ med lg d (fun a => pt W i M (κ a) (t a)) α)
  have hpt : ∀ ξ : Fin m → K × ℝ, (if ∀ a, (ξ a).2 ∈ rng W c i (ξ a).1.1 then
      ‖diagramIntegrand W c i e₁ a₀ med lg d (fun a => pt W i M (ξ a).1.1 (ξ a).2) α‖ₑ else 0) ≤
      ENNReal.ofReal (Prod ξ) * ENNReal.ofReal (Km * Kw ^ m) := by
    intro ξ
    split_ifs with hall
    swap; · exact zero_le'
    have hOnA : ∀ a, On (ξ a) := hall
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (hProd0 ξ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tint_eq_prod]
    simp only [norm_mul]
    have e1 : ‖∏ x, ∏ y, if x < y then pairF W i e₁ d α x y (pt W i M (ξ x).1.1 (ξ x).2) (pt W i M (ξ y).1.1 (ξ y).2)
        else 1‖ = ∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1 := by
      rw [norm_prod]; refine Finset.prod_congr rfl fun x _ => ?_
      rw [norm_prod]; refine Finset.prod_congr rfl fun y _ => ?_
      split_ifs
      · simp only [hp, if_pos (And.intro (hOnA x) (hOnA y)), hP]
      · exact norm_one
    have e2 : ‖∏ a, srcF W i e₁ a₀ d α a (pt W i M (ξ a).1.1 (ξ a).2)‖ = ∏ a, q a (ξ a) := by
      rw [norm_prod]; refine Finset.prod_congr rfl fun a _ => ?_
      simp only [hq, if_pos (hOnA a), hP]
    have e3 : ‖∏ j, legFactor W med lg d α j (pt W i M (ξ (car d j)).1.1 (ξ (car d j)).2)‖ = ∏ j, ℓ j (ξ (car d j)) := by
      rw [norm_prod]; refine Finset.prod_congr rfl fun j _ => ?_
      simp only [hℓ, if_pos (hOnA _), hP]
    have e4 : ‖∏ a, wt W c i (pt W i M (ξ a).1.1 (ξ a).2)‖ ≤ Kw ^ m * ∏ a, w (ξ a) := by
      rw [norm_prod]
      calc ∏ a, ‖wt W c i (pt W i M (ξ a).1.1 (ξ a).2)‖ ≤ ∏ a, (Kw * w (ξ a)) := by
            refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
            have := hwt _ (hOnC _ (hOnA a))
            simp only [hw, if_pos (hOnA a)]
            exact this.1.trans_eq (div_eq_mul_inv _ _)
        _ = Kw ^ m * ∏ a, w (ξ a) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e5 : ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (pt W i M (ξ a).1.1 (ξ a).2)) (α a))‖ ≤ Km :=
      hmean _ fun a => hOnC _ (hOnA a)
    have e6 : ‖∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (pt W i M (ξ a).1.1 (ξ a).2)) o ∂W.μΩ i‖ = 1 := by
      rw [hΩ]; exact norm_one
    rw [e1, e2, e3, e6, mul_one]
    have h0 : 0 ≤ (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) * ∏ j, ℓ j (ξ (car d j)) := by
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · exact Finset.prod_nonneg fun x _ => Finset.prod_nonneg fun y _ => by
          simp only [hp]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl | exact zero_le_one
      · exact Finset.prod_nonneg fun a _ => by simp only [hq]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
      · exact Finset.prod_nonneg fun j _ => by simp only [hℓ]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
    calc (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) * (∏ j, ℓ j (ξ (car d j))) *
          ‖∏ a, wt W c i (pt W i M (ξ a).1.1 (ξ a).2)‖ *
          ‖W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (pt W i M (ξ a).1.1 (ξ a).2)) (α a))‖
        ≤ (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) * (∏ j, ℓ j (ξ (car d j))) *
          (Kw ^ m * ∏ a, w (ξ a)) * Km :=
          mul_le_mul (mul_le_mul_of_nonneg_left e4 h0) e5 (norm_nonneg _)
            (mul_nonneg h0 (mul_nonneg (pow_nonneg hKw _) (Finset.prod_nonneg fun a _ => hw0 _)))
      _ = Prod ξ * (Km * Kw ^ m) := by simp only [hPartsDef24]; ring
  have hBp0 : 0 ≤ Bp := zero_le_one.trans hBp
  have hbd : 0 ≤ Bp ^ (m * m + m) * Bp ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * κ₀) ^ m := by positivity
  have h1 : ‖∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
      ∫ t in Set.univ.pi fun a => rng W c i (κ a), diagramIntegrand W c i e₁ a₀ med lg d (fun a => pt W i M (κ a) (t a)) α‖ₑ ≤
      ENNReal.ofReal ((Bp ^ (m * m + m) * Bp ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * κ₀) ^ m) *
        (Km * Kw ^ m)) := by
    refine hF.trans ((Phi_mono ν hpt).trans ?_)
    rw [Phi_mul_const ν _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hbd]
    exact mul_le_mul_of_nonneg_right key zero_le'
  rw [← toReal_enorm]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (le_of_eq ?_)
  exact ENNReal.toReal_ofReal (mul_nonneg hbd (mul_nonneg hKm (pow_nonneg hKw _)))
end ArtinGaloisProofs.A6Rest
