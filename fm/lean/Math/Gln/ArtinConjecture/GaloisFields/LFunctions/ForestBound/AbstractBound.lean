import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.ForestFactors
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.LabelledConfigurationBounds ArtinGalois.LabelledConfigurationBounds.Dg

section sum
variable {K : Type*} (ν : K → Measure ℝ)
theorem Phi_sum {m : ℕ} {ι : Type*} (s : Finset ι) (G : ι → (Fin m → K × ℝ) → ℝ≥0∞)
    (hG : ∀ i (κ : Fin m → K), Measurable fun t : Fin m → ℝ => G i (fun a => (κ a, t a))) :
    Phi ν m (fun ξ => ∑ i ∈ s, G i ξ) = ∑ i ∈ s, Phi ν m (G i) := by
  unfold Phi
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1; funext κ
  exact lintegral_finsetSum s fun i _ => hG i κ
end sum

variable {m r n : ℕ} {d : Dg m r n} {X : Type*}

theorem pointwise (hv : d.Valid) (hR : d.Rest) (p : Fin m → Fin m → X → X → ℝ) (q : Fin m → X → ℝ)
    (ℓ u v : Fin r ⊕ Fin n → X → ℝ) (w : X → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hp : ∀ x y ξ η, 0 ≤ p x y ξ η ∧ p x y ξ η ≤ B) (hq : ∀ a ξ, 0 ≤ q a ξ ∧ q a ξ ≤ B)
    (hl : ∀ j ξ, 0 ≤ ℓ j ξ ∧ ℓ j ξ ≤ B ∧ ℓ j ξ ^ 2 ≤ 2 * (u j ξ ^ 2 + v j ξ ^ 2)) (hw : ∀ ξ, 0 ≤ w ξ)
    (ξ : Fin m → X) :
    (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) * (∏ j, ℓ j (ξ (car d j))) * ∏ a, w (ξ a)
      ≤ B ^ (m * m + m) * B ^ (r + n) * ∑ β : Set (Fin m) → Fin 4, ∏ a, ForestVertexFactor hR p q u v w β a ξ := by
  set Pr := ∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1
  have hPr : 0 ≤ Pr := Finset.prod_nonneg fun x _ => Finset.prod_nonneg fun y _ => by
    split_ifs; exacts [(hp _ _ _ _).1, zero_le_one]
  have hQ : 0 ≤ ∏ a, q a (ξ a) := Finset.prod_nonneg fun a _ => (hq _ _).1
  have hW : 0 ≤ ∏ a, w (ξ a) := Finset.prod_nonneg fun a _ => hw _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL := legs_le hR ℓ B hB (fun j ζ => ⟨(hl j ζ).1, (hl j ζ).2.1⟩) ξ
  have hL2 : (∏ S ∈ SL d, if h : ∃ x, IsLegPairIn d S x then
      ℓ (Classical.choose h).1 (ξ (car d (Classical.choose h).1)) * ℓ (Classical.choose h).2 (ξ (car d (Classical.choose h).2))
      else 1) ≤ ∏ S ∈ SL d, ∑ b : Fin 4, 2 * ChosenHalfLegSquareAtCarrier d u v S b ξ := by
    refine Finset.prod_le_prod₀ (fun S hS => ?_) (fun S hS => ?_)
    · have hx := SL_pair hR hS
      rw [dif_pos hx]
      exact mul_nonneg (hl _ _).1 (hl _ _).1
    · have hx := SL_pair hR hS
      rw [dif_pos hx]
      exact pair_le_Z ℓ u v (fun j ζ => ⟨(hl j ζ).1, (hl j ζ).2.2⟩) ξ hx
  have hL3 := beta_expand (SL d) (fun S b => 2 * ChosenHalfLegSquareAtCarrier d u v S b ξ) (fun S b => mul_nonneg zero_le_two (zero_le_Zc _ _ _))
  have hLeg : ∏ j, ℓ j (ξ (car d j)) ≤ (∑ β : Set (Fin m) → Fin 4, ∏ S ∈ SL d, 2 * ChosenHalfLegSquareAtCarrier d u v S (β S) ξ) * B ^ (r + n) :=
    hL.trans (mul_le_mul_of_nonneg_right (hL2.trans hL3) (pow_nonneg hB0 _))
  calc Pr * (∏ a, q a (ξ a)) * (∏ j, ℓ j (ξ (car d j))) * ∏ a, w (ξ a)
      ≤ Pr * (∏ a, q a (ξ a)) * ((∑ β : Set (Fin m) → Fin 4, ∏ S ∈ SL d, 2 * ChosenHalfLegSquareAtCarrier d u v S (β S) ξ) * B ^ (r + n)) *
          ∏ a, w (ξ a) := by gcongr
    _ = B ^ (r + n) * ∑ β : Set (Fin m) → Fin 4,
          Pr * (∏ a, q a (ξ a)) * (∏ S ∈ SL d, 2 * ChosenHalfLegSquareAtCarrier d u v S (β S) ξ) * ∏ a, w (ξ a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        ring
    _ ≤ B ^ (r + n) * ∑ β : Set (Fin m) → Fin 4, B ^ (m * m + m) * ∏ a, ForestVertexFactor hR p q u v w β a ξ := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => integrand_le_prod_forest_factor hv hR β p q u v w B hB hp hq hw ξ)
          (pow_nonneg hB0 _)
    _ = _ := by rw [← Finset.mul_sum]; ring

section phi
variable {K : Type*} (ν : K → Measure ℝ)

theorem majorant_nonneg₅ (hR : d.Rest) (p : Fin m → Fin m → K × ℝ → K × ℝ → ℝ) (q : Fin m → K × ℝ → ℝ)
    (u v : Fin r ⊕ Fin n → K × ℝ → ℝ) (w : K × ℝ → ℝ) (hp : ∀ x y ξ η, 0 ≤ p x y ξ η) (hq : ∀ a ξ, 0 ≤ q a ξ)
    (hw : ∀ ξ, 0 ≤ w ξ) (β : Set (Fin m) → Fin 4) (a : Fin m) (ξ : Fin m → K × ℝ) :
    0 ≤ ForestVertexFactor hR p q u v w β a ξ := by
  unfold ForestVertexFactor
  refine mul_nonneg ?_ (hw _)
  split_ifs
  · exact hq _ _
  · exact mul_nonneg zero_le_two (zero_le_Zr _ _ _)
  · exact hp _ _ _ _

theorem Fb_congr_of_eq_on_lower_rank (hR : d.Rest) (p : Fin m → Fin m → K × ℝ → K × ℝ → ℝ) (q : Fin m → K × ℝ → ℝ)
    (u v : Fin r ⊕ Fin n → K × ℝ → ℝ) (w : K × ℝ → ℝ) (β : Set (Fin m) → Fin 4) (a : Fin m) (ξ ξ' : Fin m → K × ℝ)
    (H : ∀ b, b = a ∨ rk d (componentRoot d β) b < rk d (componentRoot d β) a → ξ b = ξ' b) :
    ForestVertexFactor hR p q u v w β a ξ = ForestVertexFactor hR p q u v w β a ξ' := by
  have h1 := H a (Or.inl rfl)
  unfold ForestVertexFactor
  by_cases hra : componentRoot d β a = a
  · simp only [if_pos hra, h1]
  · simp only [if_neg hra]
    have h2 := H (par d (componentRoot d β) (roots_componentRoot hR β) a) (Or.inr (par_spec (roots_componentRoot hR β) hra).2.2)
    unfold edge
    split_ifs <;> simp only [h1, h2]

theorem tsumLIntegral_Fb_le (hR : d.Rest) (hv : d.Valid) (p : Fin m → Fin m → K × ℝ → K × ℝ → ℝ) (q : Fin m → K × ℝ → ℝ)
    (u v : Fin r ⊕ Fin n → K × ℝ → ℝ) (w : K × ℝ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (he1 : ∀ x y, (x, y) ∈ d.Edges₂ → ∀ ξ, TsumLIntegral ν (fun η => ENNReal.ofReal (p x y ξ η * w η)) ≤ ENNReal.ofReal κ)
    (he2 : ∀ x y, (x, y) ∈ d.Edges₂ → ∀ η, TsumLIntegral ν (fun ξ => ENNReal.ofReal (p x y ξ η * w ξ)) ≤ ENNReal.ofReal κ)
    (hs : ∀ a ∈ d.MarkedVertices, TsumLIntegral ν (fun ξ => ENNReal.ofReal (q a ξ * w ξ)) ≤ ENNReal.ofReal κ)
    (hu : ∀ j, TsumLIntegral ν (fun ξ => ENNReal.ofReal (u j ξ ^ 2 * w ξ)) ≤ ENNReal.ofReal κ)
    (hv' : ∀ j, TsumLIntegral ν (fun ξ => ENNReal.ofReal (v j ξ ^ 2 * w ξ)) ≤ ENNReal.ofReal κ)
    (β : Set (Fin m) → Fin 4) (a : Fin m) (ξ : Fin m → K × ℝ) :
    TsumLIntegral ν (fun x => ENNReal.ofReal (ForestVertexFactor hR p q u v w β a (Function.update ξ a x))) ≤ ENNReal.ofReal (2 * κ) := by
  have hk2 : ENNReal.ofReal κ ≤ ENNReal.ofReal (2 * κ) := ENNReal.ofReal_le_ofReal (by linarith)
  have two : ∀ G : K × ℝ → ℝ, TsumLIntegral ν (fun x => ENNReal.ofReal (G x)) ≤ ENNReal.ofReal κ →
      TsumLIntegral ν (fun x => ENNReal.ofReal (2 * G x)) ≤ ENNReal.ofReal (2 * κ) := by
    intro G h
    have e : (fun x => ENNReal.ofReal (2 * G x)) = fun x => ENNReal.ofReal (G x) * ENNReal.ofReal 2 := by
      funext x; rw [ENNReal.ofReal_mul zero_le_two, mul_comm]
    rw [e, tsumLIntegral_mul_const ν _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul zero_le_two, mul_comm]
    exact mul_le_mul_right h _
  unfold ForestVertexFactor
  simp only [Function.update_self]
  by_cases hra : componentRoot d β a = a
  · simp only [if_pos hra]
    by_cases hsrc : HasSrc d (d.comp a)
    · simp only [if_pos hsrc]
      have ha : a ∈ d.MarkedVertices := by
        have hh := hra
        simp only [componentRoot, if_pos hsrc, srcPt, dif_pos hsrc] at hh
        have := (Classical.choose_spec hsrc).2
        rwa [hh] at this
      exact (hs a ha).trans hk2
    · simp only [if_neg hsrc, ChosenHalfLegSquare]
      split_ifs with hx hb
      · simp only [mul_assoc]
        exact two _ (hu _)
      · simp only [mul_assoc]
        exact two _ (hv' _)
      · simp [TsumLIntegral]
  · simp only [if_neg hra]
    have hr := roots_componentRoot hR β
    have hE := edge_mem hv hr hra
    have hne : par d (componentRoot d β) hr a ≠ a := (par_spec hr hra).1.ne.symm
    unfold edge at hE ⊢
    split_ifs with hlt
    · rw [if_pos hlt] at hE
      simp only [Function.update_self, Function.update_of_ne hne]
      exact (he1 _ _ hE.1 _).trans hk2
    · rw [if_neg hlt] at hE
      simp only [Function.update_self, Function.update_of_ne hne]
      exact (he2 _ _ hE.1 _).trans hk2

theorem measurable_Fb (hR : d.Rest) (p : Fin m → Fin m → K × ℝ → K × ℝ → ℝ) (q : Fin m → K × ℝ → ℝ)
    (u v : Fin r ⊕ Fin n → K × ℝ → ℝ) (w : K × ℝ → ℝ)
    (mp : ∀ x y k k', Measurable fun z : ℝ × ℝ => p x y (k, z.1) (k', z.2))
    (mq : ∀ a k, Measurable fun t => q a (k, t)) (mu : ∀ j k, Measurable fun t => u j (k, t))
    (mv : ∀ j k, Measurable fun t => v j (k, t)) (mw : ∀ k, Measurable fun t => w (k, t))
    (β : Set (Fin m) → Fin 4) (a : Fin m) (κ : Fin m → K) :
    Measurable fun t : Fin m → ℝ => ForestVertexFactor hR p q u v w β a (fun b => (κ b, t b)) := by
  unfold ForestVertexFactor
  refine Measurable.mul ?_ ((mw (κ a)).comp (measurable_pi_apply a))
  split_ifs
  · exact (mq a (κ a)).comp (measurable_pi_apply a)
  · unfold ChosenHalfLegSquare
    split_ifs
    · exact measurable_const.mul (((mu _ _).comp (measurable_pi_apply a)).pow_const 2)
    · exact measurable_const.mul (((mv _ _).comp (measurable_pi_apply a)).pow_const 2)
    · exact measurable_const
  · set E := edge d (componentRoot d β) (roots_componentRoot hR β) a
    have h1 : Measurable fun t : Fin m → ℝ => (t E.1, t E.2) := by fun_prop
    exact (mp E.1 E.2 (κ E.1) (κ E.2)).comp h1

variable [∀ k, SigmaFinite (ν k)]

theorem step6 (hv : d.Valid) (hR : d.Rest) (p : Fin m → Fin m → K × ℝ → K × ℝ → ℝ) (q : Fin m → K × ℝ → ℝ)
    (ℓ u v : Fin r ⊕ Fin n → K × ℝ → ℝ) (w : K × ℝ → ℝ) (B κ : ℝ) (hB : 1 ≤ B) (hκ : 0 ≤ κ)
    (hp : ∀ x y ξ η, 0 ≤ p x y ξ η ∧ p x y ξ η ≤ B) (hq : ∀ a ξ, 0 ≤ q a ξ ∧ q a ξ ≤ B)
    (hl : ∀ j ξ, 0 ≤ ℓ j ξ ∧ ℓ j ξ ≤ B ∧ ℓ j ξ ^ 2 ≤ 2 * (u j ξ ^ 2 + v j ξ ^ 2)) (hw : ∀ ξ, 0 ≤ w ξ)
    (he1 : ∀ x y, (x, y) ∈ d.Edges₂ → ∀ ξ, TsumLIntegral ν (fun η => ENNReal.ofReal (p x y ξ η * w η)) ≤ ENNReal.ofReal κ)
    (he2 : ∀ x y, (x, y) ∈ d.Edges₂ → ∀ η, TsumLIntegral ν (fun ξ => ENNReal.ofReal (p x y ξ η * w ξ)) ≤ ENNReal.ofReal κ)
    (hs : ∀ a ∈ d.MarkedVertices, TsumLIntegral ν (fun ξ => ENNReal.ofReal (q a ξ * w ξ)) ≤ ENNReal.ofReal κ)
    (hu : ∀ j, TsumLIntegral ν (fun ξ => ENNReal.ofReal (u j ξ ^ 2 * w ξ)) ≤ ENNReal.ofReal κ)
    (hv' : ∀ j, TsumLIntegral ν (fun ξ => ENNReal.ofReal (v j ξ ^ 2 * w ξ)) ≤ ENNReal.ofReal κ)
    (mp : ∀ x y k k', Measurable fun z : ℝ × ℝ => p x y (k, z.1) (k', z.2))
    (mq : ∀ a k, Measurable fun t => q a (k, t)) (mu : ∀ j k, Measurable fun t => u j (k, t))
    (mv : ∀ j k, Measurable fun t => v j (k, t)) (mw : ∀ k, Measurable fun t => w (k, t)) :
    Phi ν m (fun ξ => ENNReal.ofReal ((∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) *
      (∏ j, ℓ j (ξ (car d j))) * ∏ a, w (ξ a))) ≤
      ENNReal.ofReal (B ^ (m * m + m) * B ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * κ) ^ m) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  set Cst := B ^ (m * m + m) * B ^ (r + n)
  have hC : 0 ≤ Cst := by positivity
  have hFb := majorant_nonneg₅ hR p q u v w (fun x y ξ η => (hp x y ξ η).1) (fun a ξ => (hq a ξ).1) hw
  refine (Phi_mono ν fun ξ => ENNReal.ofReal_le_ofReal (pointwise hv hR p q ℓ u v w B hB hp hq hl hw ξ)).trans ?_
  have e : (fun ξ : Fin m → K × ℝ => ENNReal.ofReal (Cst * ∑ β : Set (Fin m) → Fin 4, ∏ a, ForestVertexFactor hR p q u v w β a ξ)) =
      fun ξ => (∑ β : Set (Fin m) → Fin 4, ∏ a, ENNReal.ofReal (ForestVertexFactor hR p q u v w β a ξ)) * ENNReal.ofReal Cst := by
    funext ξ
    rw [ENNReal.ofReal_mul hC, mul_comm, ENNReal.ofReal_sum_of_nonneg (fun β _ => Finset.prod_nonneg fun a _ => hFb _ _ _)]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun a _ => hFb _ _ _)]
  rw [e, Phi_mul_const ν _ _ ENNReal.ofReal_ne_top]
  rw [Phi_sum ν Finset.univ _ (fun β κ' => Finset.measurable_prod _ fun a _ =>
    ENNReal.measurable_ofReal.comp (measurable_Fb hR p q u v w mp mq mu mv mw β a κ'))]
  have hβ : ∀ β : Set (Fin m) → Fin 4, Phi ν m (fun ξ => ∏ a, ENNReal.ofReal (ForestVertexFactor hR p q u v w β a ξ)) ≤
      ENNReal.ofReal (2 * κ) ^ m := by
    intro β
    have := forest ν (ENNReal.ofReal (2 * κ)) ENNReal.ofReal_ne_top m (fun a ξ => ENNReal.ofReal (ForestVertexFactor hR p q u v w β a ξ))
      (rk d (componentRoot d β)) (fun a ξ ξ' H => by rw [Fb_congr_of_eq_on_lower_rank hR p q u v w β a ξ ξ' H]) (fun _ _ => ENNReal.ofReal_ne_top)
      (fun a ξ => tsumLIntegral_Fb_le ν hR hv p q u v w κ hκ he1 he2 hs hu hv' β a ξ)
    simpa using this
  calc (∑ β : Set (Fin m) → Fin 4, Phi ν m (fun ξ => ∏ a, ENNReal.ofReal (ForestVertexFactor hR p q u v w β a ξ))) * ENNReal.ofReal Cst
      ≤ (∑ _β : Set (Fin m) → Fin 4, ENNReal.ofReal (2 * κ) ^ m) * ENNReal.ofReal Cst := by
        gcongr with β; exact hβ β
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_pow (by linarith),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
end phi
end ArtinGaloisProofs.A6Rest
