import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.LineWeight
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def IsContinuousBoundedIterated (ρ σ Bd : ℝ) : (k : ℕ) → (P : Type) → [TopologicalSpace P] → Set ℂ → Set P →
    (ℂ × P → List (Grp B) → ℂ) → Prop
  | 0, _, _, U₀, V₀, Ψ => ContinuousOn (fun z => Ψ z []) (U₀ ×ˢ V₀) ∧ ∀ z ∈ U₀ ×ˢ V₀, ‖Ψ z []‖ ≤ Bd
  | k + 1, P, _, U₀, V₀, Ψ => ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
      IsContinuousBoundedIterated ρ σ Bd k (P × ℝ × (Fin m → ℝ)) U₀ (V₀ ×ˢ (Set.univ ×ˢ box W c i m))
        (fun q gs => Ψ (q.1, q.2.1) (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs))

def IteratedHolomorphyFirstVariable (ρ σ : ℝ) : (k : ℕ) → (P : Type) → [TopologicalSpace P] → Set ℂ → Set P →
    (ℂ × P → List (Grp B) → ℂ) → Prop
  | 0, _, _, U₀, V₀, Ψ => ∀ p ∈ V₀, DifferentiableOn ℂ (fun w => Ψ (w, p) []) U₀
  | k + 1, P, _, U₀, V₀, Ψ => ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
      IteratedHolomorphyFirstVariable ρ σ k (P × ℝ × (Fin m → ℝ)) U₀ (V₀ ×ˢ (Set.univ ×ˢ box W c i m))
        (fun q gs => Ψ (q.1, q.2.1) (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs))

variable {W c i}

lemma nu_le {σ Kν : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (Φ : List (Ptc B) → ℂ) (b : ℝ) (hb0 : 0 ≤ b)
    (h : ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → k ≤ c.R → ∀ t ∈ box W c i k,
      ‖Φ (lineConfiguration σ π t)‖ ≤ b) : ‖W.nu c i σ Φ‖ ≤ Kν * b := by
  rw [nu_cut X.hH σ Φ]
  apply X.mass
  intro cf hcf
  by_cases hr : rkL cf ≤ c.R
  · obtain ⟨k, π, hπ, hk, t, ht, he⟩ := cut_pos X hr fun ξ h => (hcf ξ h).1
    rw [he]; exact h k π hπ hk t ht
  · rw [cut_zero hr, norm_zero]; exact hb0

theorem continuousOn_auxAt_and_norm_le {Y ρ σ Kν Lk : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk)
    (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹) (k : ℕ) :
    ∀ (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (U : Set ℂ) (V : Set P)
      (Ψ : ℂ × P → List (Grp B) → ℂ) (Bd : ℝ), 0 ≤ Bd → IsContinuousBoundedIterated W c i ρ σ Bd k P U V Ψ →
      ContinuousOn (fun z => auxAt W c i Y ρ σ k (Ψ z)) (U ×ˢ V) ∧
      ∀ z ∈ U ×ˢ V, ‖auxAt W c i Y ρ σ k (Ψ z)‖ ≤ Bd * (Kν * Lk) ^ k := by
  induction k with
  | zero =>
    intro P _ _ U V Ψ Bd _ h
    simpa [auxAt, IsContinuousBoundedIterated] using h
  | succ k ih =>
    intro P _ _ U V Ψ Bd hBd h
    have hK := X.Kn
    set G : (ℂ × P) × ℝ → ℂ := fun q => W.nu c i σ fun cf =>
      auxAt W c i Y ρ σ k fun gs => Ψ q.1 (((ρ : ℂ) + q.2 * I, cf) :: gs) with hGdef
    have hin : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
        ContinuousOn (fun q : ((ℂ × P) × ℝ) × (Fin m → ℝ) =>
          auxAt W c i Y ρ σ k fun gs => Ψ q.1.1 (((ρ : ℂ) + q.1.2 * I, lineConfiguration σ π q.2) :: gs))
          (((U ×ˢ V) ×ˢ Set.univ) ×ˢ box W c i m) ∧
        ∀ q : ((ℂ × P) × ℝ) × (Fin m → ℝ), q ∈ ((U ×ˢ V) ×ˢ Set.univ) ×ˢ box W c i m →
          ‖auxAt W c i Y ρ σ k fun gs => Ψ q.1.1 (((ρ : ℂ) + q.1.2 * I, lineConfiguration σ π q.2) :: gs)‖ ≤
            Bd * (Kν * Lk) ^ k := by
      intro m π hπ hm
      obtain ⟨hc, hb⟩ := ih (P × ℝ × (Fin m → ℝ)) U (V ×ˢ (Set.univ ×ˢ box W c i m))
        (fun q gs => Ψ (q.1, q.2.1) (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs)) Bd hBd (h m π hπ hm)
      let e : ((ℂ × P) × ℝ) × (Fin m → ℝ) → ℂ × (P × ℝ × (Fin m → ℝ)) :=
        fun q => (q.1.1.1, (q.1.1.2, q.1.2, q.2))
      have he : Continuous e := by fun_prop
      have hmaps : Set.MapsTo e (((U ×ˢ V) ×ˢ Set.univ) ×ˢ box W c i m)
          (U ×ˢ (V ×ˢ (Set.univ ×ˢ box W c i m))) := by
        rintro ⟨⟨⟨w, p⟩, θ⟩, t⟩ ⟨⟨⟨hw, hp⟩, -⟩, ht⟩
        exact ⟨hw, hp, Set.mem_univ _, ht⟩
      exact ⟨hc.comp he.continuousOn hmaps, fun q hq => hb (e q) (hmaps hq)⟩
    have hGc : ContinuousOn G ((U ×ˢ V) ×ˢ Set.univ) :=
      nu_cont X _ _ fun m π hπ hm => (hin m π hπ hm).1
    have hGb : ∀ q : (ℂ × P) × ℝ, q ∈ (U ×ˢ V) ×ˢ (Set.univ : Set ℝ) → ‖G q‖ ≤ Kν * (Bd * (Kν * Lk) ^ k) := by
      intro q hq
      apply nu_le X _ _ (by positivity)
      intro m π hπ hm t ht
      exact (hin m π hπ hm).2 (q, t) ⟨hq, ht⟩
    have hGθ : ∀ z ∈ U ×ˢ V, Continuous fun θ : ℝ => G (z, θ) := fun z hz =>
      hGc.comp_continuous (continuous_const.prodMk continuous_id) fun θ => ⟨hz, Set.mem_univ _⟩
    set BG := Kν * (Bd * (Kν * Lk) ^ k)
    have hBG : 0 ≤ BG := by positivity
    have hint : Integrable (fun θ : ℝ => Lk * (1 + θ ^ 2)⁻¹ * BG) :=
      (integrable_inv_one_add_sq.const_mul Lk).mul_const BG
    have hcont : ContinuousOn (fun z => ∫ θ : ℝ, kY Y ρ θ * G (z, θ)) (U ×ˢ V) := by
      apply continuousOn_of_dominated (bound := fun θ => Lk * (1 + θ ^ 2)⁻¹ * BG)
      · intro z hz; exact (hkc.mul (hGθ z hz)).aestronglyMeasurable
      · intro z hz; refine Eventually.of_forall fun θ => ?_
        rw [norm_mul]
        exact mul_le_mul (hkb θ) (hGb _ ⟨hz, Set.mem_univ _⟩) (norm_nonneg _) (by positivity)
      · exact hint
      · refine Eventually.of_forall fun θ => continuousOn_const.mul ?_
        exact hGc.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨hz, Set.mem_univ _⟩
    refine ⟨continuousOn_const.mul hcont, fun z hz => ?_⟩
    show ‖(2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kY Y ρ t * G (z, t)‖ ≤ _
    rw [norm_mul]
    have h1 : ‖∫ t : ℝ, kY Y ρ t * G (z, t)‖ ≤ ∫ θ : ℝ, Lk * (1 + θ ^ 2)⁻¹ * BG := by
      apply norm_integral_le_of_norm_le hint
      refine Eventually.of_forall fun θ => ?_
      rw [norm_mul]
      exact mul_le_mul (hkb θ) (hGb _ ⟨hz, Set.mem_univ _⟩) (norm_nonneg _) (by positivity)
    have h2 : ∫ θ : ℝ, Lk * (1 + θ ^ 2)⁻¹ * BG = Lk * Real.pi * BG := by
      rw [integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq]
    have h3 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv]; norm_cast; rw [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    rw [h3]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, kY Y ρ t * G (z, t)‖ ≤ (2 * Real.pi)⁻¹ * (Lk * Real.pi * BG) := by
          rw [← h2]; gcongr
      _ ≤ Bd * (Kν * Lk) ^ (k + 1) := by
          have hp := Real.pi_pos
          rw [pow_succ]
          have : (2 * Real.pi)⁻¹ * (Lk * Real.pi * BG) = Lk * BG / 2 := by field_simp
          rw [this]
          have : Lk * BG = Bd * (Kν * Lk) ^ k * (Kν * Lk) := by ring
          rw [this]
          have : 0 ≤ Bd * (Kν * Lk) ^ k * (Kν * Lk) := by positivity
          linarith

theorem differentiableOn_auxAt {Y ρ σ Kν Lk : ℝ} (X : MeasureLineHypotheses W c i σ Kν) (hkc : Continuous (kY Y ρ)) (hLk : 0 ≤ Lk)
    (hkb : ∀ θ, ‖kY Y ρ θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹) (k : ℕ) :
    ∀ (P : Type) [TopologicalSpace P] [FirstCountableTopology P] (U : Set ℂ) (V : Set P)
      (Ψ : ℂ × P → List (Grp B) → ℂ) (Bd : ℝ), IsOpen U → 0 ≤ Bd → IsContinuousBoundedIterated W c i ρ σ Bd k P U V Ψ →
      IteratedHolomorphyFirstVariable W c i ρ σ k P U V Ψ → ∀ p ∈ V, DifferentiableOn ℂ (fun w => auxAt W c i Y ρ σ k (Ψ (w, p))) U := by
  induction k with
  | zero =>
    intro P _ _ U V Ψ Bd _ _ _ hd p hp
    simpa [auxAt, IteratedHolomorphyFirstVariable] using hd p hp
  | succ k ih =>
    intro P _ _ U V Ψ Bd hU hBd ha hd p hp
    have hK := X.Kn
    let Ψ'' : ∀ (m : ℕ) (π : Fin m → B.Form), ℂ × (P × ℝ × (Fin m → ℝ)) → List (Grp B) → ℂ :=
      fun m π q gs => Ψ (q.1, q.2.1) (((ρ : ℂ) + q.2.2.1 * I, lineConfiguration σ π q.2.2.2) :: gs)
    have hA : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
        ContinuousOn (fun z => auxAt W c i Y ρ σ k (Ψ'' m π z)) (U ×ˢ (V ×ˢ (Set.univ ×ˢ box W c i m))) ∧
        ∀ z ∈ U ×ˢ (V ×ˢ (Set.univ ×ˢ box W c i m)), ‖auxAt W c i Y ρ σ k (Ψ'' m π z)‖ ≤ Bd * (Kν * Lk) ^ k :=
      fun m π hπ hm => continuousOn_auxAt_and_norm_le X hkc hLk hkb k _ U _ _ Bd hBd (ha m π hπ hm)
    have hD : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
        ∀ q ∈ V ×ˢ (Set.univ ×ˢ box W c i m), DifferentiableOn ℂ (fun w => auxAt W c i Y ρ σ k (Ψ'' m π (w, q))) U :=
      fun m π hπ hm => ih _ U _ _ Bd hU hBd (ha m π hπ hm) (hd m π hπ hm)
    set BG := Kν * (Bd * (Kν * Lk) ^ k)
    have hBG : 0 ≤ BG := by positivity
    let G : ℂ → ℝ → ℂ := fun w θ => W.nu c i σ fun cf =>
      auxAt W c i Y ρ σ k fun gs => Ψ (w, p) (((ρ : ℂ) + θ * I, cf) :: gs)
    have hGb : ∀ w ∈ U, ∀ θ : ℝ, ‖G w θ‖ ≤ BG := by
      intro w hw θ
      apply nu_le X _ _ (by positivity)
      intro m π hπ hm t ht
      exact (hA m π hπ hm).2 (w, (p, θ, t)) ⟨hw, hp, Set.mem_univ _, ht⟩
    have hGθ : ∀ w ∈ U, Continuous (G w) := by
      intro w hw
      rw [← continuousOn_univ]
      apply nu_cont X (Set.univ : Set ℝ)
      intro m π hπ hm
      refine (hA m π hπ hm).1.comp (by fun_prop : Continuous fun q : ℝ × (Fin m → ℝ) => (w, (p, q.1, q.2))).continuousOn ?_
      rintro ⟨θ, t⟩ ⟨-, ht⟩
      exact ⟨hw, hp, Set.mem_univ _, ht⟩
    have hGw : ∀ θ : ℝ, DifferentiableOn ℂ (fun w => G w θ) U := by
      intro θ
      apply nu_diff X U hU
      · intro m π hπ hm
        refine (hA m π hπ hm).1.comp (by fun_prop : Continuous fun q : ℂ × (Fin m → ℝ) => (q.1, (p, θ, q.2))).continuousOn ?_
        rintro ⟨w, t⟩ ⟨hw, ht⟩
        exact ⟨hw, hp, Set.mem_univ _, ht⟩
      · intro m π hπ hm t ht
        exact hD m π hπ hm (p, θ, t) ⟨hp, Set.mem_univ _, ht⟩
      · refine ⟨Bd * (Kν * Lk) ^ k, fun w hw m π hπ hm t ht => ?_⟩
        exact (hA m π hπ hm).2 (w, (p, θ, t)) ⟨hw, hp, Set.mem_univ _, ht⟩
    have hint : Integrable (fun θ : ℝ => Lk * (1 + θ ^ 2)⁻¹ * BG) :=
      (integrable_inv_one_add_sq.const_mul Lk).mul_const BG
    have := diffOn_integral (μ := volume) hU (F := fun w θ => kY Y ρ θ * G w θ) hint
      (fun w hw => (hkc.mul (hGθ w hw)).aestronglyMeasurable)
      (fun w hw θ => by
        rw [norm_mul]
        exact mul_le_mul (hkb θ) (hGb w hw θ) (norm_nonneg _) (by positivity))
      (fun θ => (hGw θ).const_mul _)
    exact this.const_mul _

end ArtinGaloisProofs.A6High
