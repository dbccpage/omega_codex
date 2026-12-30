import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [FiniteDimensional ℚ_[p] U] {h ζ : U → Qbar}

open Components in
theorem IsMoment.exists_components (hh : IsMoment p h) : ∃ (r : ℕ) (F : Fin r → U → Qbar),
    (∀ i, IsFraction p (F i)) ∧ (∀ i, ∀ᶠ y in conull U, F i y ≠ 0) ∧
    (∀ᶠ y in conull U, h y = ∑ i, F i y) ∧
    ∀ᵐ σ : Embedding, ∃ ω : Fin r → Curvature p U, ω.Injective ∧
      (∀ η, (component η fun y => σ (h y)) ≠ 0 ↔ η ∈ Set.range ω) ∧
      ∀ i, HasLimit σ (F i) (component (ω i) fun y => σ (h y)) := by
  obtain ⟨r, F, hF, hσ⟩ := exists_fractions hh
  refine ⟨r, F, hF, fun i => (hF i).eq_zero_or_ne_zero.resolve_left fun h0 => ?_, ?_, ?_⟩
  · obtain ⟨σ, S, ω, hS, hω⟩ := hσ.exists
    exact (hS _).1 (ω i).2 (funext ((hω i).eq_zero h0))
  · by_contra hne
    obtain ⟨σ, ⟨S, ω, hS, hω⟩, h1, hne⟩ := (hσ.and (hh.ae_isAlmostNil.and <|
      (hh.isFraction.sub (.sum (s := .univ) fun i _ => hF i)).ae_limit_ne_zero
        (by simpa [sub_eq_zero] using hne))).exists
    obtain ⟨y, hy⟩ := (hne _ ((hasNilLimit_sum_part h1 hS).sub (.sum .univ hω)).2).exists
    rw [← Finset.sum_coe_sort, ← ω.sum_comp] at hy
    exact hy (sub_self _)
  · filter_upwards [hσ] with σ ⟨S, ω, hS, hω⟩
    exact ⟨Subtype.val ∘ ω, Subtype.val_injective.comp ω.injective,
      fun η => (hS η).symm.trans (by simp), fun i => (hω i).2⟩

variable (p) in
def IsPureFraction (f : U → Qbar) : Prop :=
  IsFraction p f ∧ ∀ᵐ σ, ∃ (ω : Curvature p U) (F : U → ℂ), IsNilsequence ω F ∧ HasLimit σ f F

theorem IsMoment.exists_isPureFraction (hh : IsMoment p h) : ∃ (r : ℕ) (F : Option (Fin r) → U → Qbar),
    (∀ i, IsPureFraction p (F i)) ∧ ∀ᵐ σ, ∃ H, HasNilLimit p σ h H ∧
      ∀ ω : Curvature p U, ∃ i, HasNilLimit p σ (F i) (component ω H) := by
  obtain ⟨r, F, hF, -, -, hσ⟩ := hh.exists_components
  refine ⟨r, (Option.elim · 0 F), Option.forall.2
    ⟨⟨isFraction_const p 0, .of_forall fun _ => ⟨0, _, isNilsequence_zero 0, (HasNilLimit.zero (p := p)).2⟩⟩,
      fun i => ⟨hF i, hσ.mono fun σ ⟨ω, _, _, h⟩ => ⟨_, _, isNilsequence_component _ _, h i⟩⟩⟩, ?_⟩
  filter_upwards [hσ, hh.ae_isAlmostNil] with σ ⟨ω, _, hω, hF⟩ hσ
  refine ⟨_, hasNilLimit_nilPart hσ, fun η => ?_⟩
  rw [component_nilPart hσ]
  by_cases h0 : (component η fun y => σ (h y)) = 0
  · exact ⟨none, h0 ▸ .zero⟩
  obtain ⟨i, rfl⟩ := (hω η).1 h0
  exact ⟨some i, (isNilsequence_component _ _).isNil, hF i⟩

theorem IsFraction.exists_hasRelation (hζ : IsFraction p ζ) (h : ∃ᵐ σ, IsRatioAt p σ ζ) :
    ∃ f : Fin 2 → U → Qbar, (∀ l, IsPureFraction p (f l)) ∧
      (∀ᶠ y in conull U, f 1 y ≠ 0 ∧ ζ y = f 0 y / f 1 y) ∧ HasRelation f fun _ => () := by
  obtain ⟨P, Q, hP, hQ, he⟩ := hζ.exists_eq_div
  obtain ⟨r, A, hA, hσA⟩ := hP.exists_isPureFraction
  obtain ⟨s, B, hB, hσB⟩ := hQ.exists_isPureFraction
  have : ∃ᵐ σ, ∃ i j, (∀ᶠ y in conull U, B j y ≠ 0 ∧ ζ y = A i y / B j y) ∧
      ∃ (ω : Curvature p U) (G : Fin 2 → U → ℂ), (∀ l, IsNilsequence ω (G l)) ∧
        ∀ l, HasNilLimit p σ (![A i, B j] l) (G l) := by
    refine h.mp ?_
    filter_upwards [hσA, hσB, hQ.isFraction.ae_limit_ne_zero (he.mono fun _ => And.left).frequently,
      hQ.ae_isAlmostNil, eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
        ((hP.isFraction.mul (hB j).1).sub ((hA i).1.mul hQ.isFraction)).ae_limit_ne_zero]
      with σ ⟨P', hP', hPA⟩ ⟨Q', hQ', hQB⟩ hQ0 hQb hne ⟨ω, F, G, hF, hG, hG0, hlim⟩
    have e : (fun y => G y * P' y) = fun y => F y * Q' y := by
      refine eq_of_tendsto_sub (hG.isNil.mul hP'.1) (hF.isNil.mul hQ'.1) ?_
      have := ((tendsto_mul_bounded hlim hQb.1).add (tendsto_mul_bounded hQ'.2 hF.bounded)).sub
        (tendsto_mul_bounded hP'.2 hG.bounded)
      rw [add_zero, sub_zero] at this
      refine this.congr' (he.mono fun y h => ?_)
      simp only [← (eq_div_iff h.1).1 h.2, map_mul]
      ring
    obtain ⟨η, hη⟩ : ∃ η : Curvature p U, component η Q' ≠ 0 := by
      by_contra! h
      obtain ⟨y, hy⟩ := (hQ0 _ hQ'.2).exists
      exact hy (congrFun (hQ'.1.eq_of_component (isNilsequence_zero 0).isNil fun η =>
        (h η).trans (isNilsequence_zero η).component_self.symm) y)
    have e' := congrArg (component (η + ω)) e
    rw [component_mul hG hP'.1.isAlmostNil, component_mul hF hQ'.1.isAlmostNil, add_sub_cancel_right] at e'
    obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (hPA η) (hQB η)
    refine ⟨i, j, ?_, η, fun l => component η (![P', Q'] l), fun _ => isNilsequence_component _ _,
      Fin.forall_fin_two.2 ⟨hi, hj⟩⟩
    have h0 : ∀ᶠ y in conull U, P y * B j y - A i y * Q y = 0 := by_contra fun h => hG0 <|
      eq_of_mul_eq_mul hG.isNil (isNilsequence_zero 0).isNil
        (hne i j (not_eventually.1 h) _ ((hP'.mul hj).sub (hi.mul hQ')).2) fun y => by
          rw [Pi.zero_apply]
          linear_combination component η Q' y * congrFun e y - Q' y * congrFun e' y
    filter_upwards [he, h0, (hB j).1.eq_zero_or_ne_zero.resolve_left fun h => hη (funext (hj.eq_zero h))]
      with y he h0 hB
    exact ⟨hB, he.2.trans ((div_eq_div_iff he.1 hB).2 (sub_eq_zero.1 h0))⟩
  obtain ⟨i, this⟩ := frequently_exists.1 this
  obtain ⟨j, this⟩ := frequently_exists.1 this
  have hf : ∀ l, IsPureFraction p (![A i, B j] l) := Fin.forall_fin_two.2 ⟨hA i, hB j⟩
  exact ⟨_, hf, this.exists.choose_spec.1, hasRelation_of_card_lt (fun l => (hf l).1) _ <|
    this.mono fun σ ⟨_, ω, G, hG, h⟩ => ⟨{ω}, fun _ => G, by simp, by simpa using hG, by simpa using h⟩⟩

theorem IsFraction.hasAdditionTheorem (hζ : IsFraction p ζ) (h : ∃ᵐ σ, IsRatioAt p σ ζ) :
    HasAdditionTheorem ζ :=
  let ⟨_, _, he, hr⟩ := hζ.exists_hasRelation h
  hr.hasAdditionTheorem hζ he

theorem IsFraction.exists_denominator (hζ : IsFraction p ζ) (h : ∃ᵐ σ, IsRatioAt p σ ζ) :
    ∃ Q, IsFraction p Q ∧ (∀ᶠ y in conull U, Q y ≠ 0) ∧
      ∀ᵐ σ : Embedding, ∃ (ω : Curvature p U) (F G : U → ℂ), IsNilsequence ω F ∧ IsNilsequence ω G ∧
        HasLimit σ (fun y => ζ y * Q y) F ∧ HasLimit σ Q G := by
  obtain ⟨f, hf, he, hr⟩ := hζ.exists_hasRelation h
  have hlim : ∀ᵐ σ, ∃ g : Fin 2 → U → ℂ, (∀ l, HasNilLimit p σ (f l) (g l)) ∧
      ∃ ω : Fin 2 → Curvature p U, ∀ l, IsNilsequence (ω l) (g l) := by
    filter_upwards [eventually_all.2 fun l => (hf l).2] with σ h
    choose ω g hω hg using h
    exact ⟨g, fun l => ⟨(hω l).isNil, hg l⟩, ω, hω⟩
  obtain ⟨L, ⟨l, hl⟩, hL⟩ := hr.exists_expansion (fun l => (hf l).1)
    (hlim.mono fun _ h => h.imp fun _ => And.left).frequently
  obtain ⟨s, c, -, hc, h0, hσ⟩ := hL l hl 1 rfl
  refine ⟨f 1, (hf 1).1, he.mono fun _ => And.left, ?_⟩
  filter_upwards [hlim, (hc l).ae_limit_ne_zero h0] with σ ⟨g, hg, ω, hω⟩ h0
  obtain ⟨C, hC, e⟩ := hσ σ g hg
  have hother : ∀ l k : Fin 2, k ≠ l → k = l + 1 := by decide
  have this (k) : IsNilsequence (ω (l + 1)) (g k) := by
    obtain rfl | hk := eq_or_ne k l
    swap
    · exact hother l k hk ▸ hω k
    by_cases hne : ω k = ω (k + 1)
    · exact hne ▸ hω k
    convert isNilsequence_zero (ω (k + 1)) using 1
    refine eq_of_mul_eq_mul (hg k).1 (isNilsequence_zero 0).isNil (h0 _ (hC k).2) fun y => ?_
    rw [← (hω k).component_self, e, mul_zero, neg_eq_zero]
    exact Finset.sum_eq_zero fun l hl => by
      simp [hother k l (Finset.ne_of_mem_erase hl), (hω _).component_of_ne hne]
  exact ⟨_, _, _, this 0, this 1, Tendsto.congr' (he.mono fun y h => by simp only [(eq_div_iff h.1).1 h.2])
    (hg 0).2, (hg 1).2⟩

theorem IsFraction.ae_isRatioAt (hζ : IsFraction p ζ) (h : ∃ᵐ σ, IsRatioAt p σ ζ) :
    ∀ᵐ σ, IsRatioAt p σ ζ := by
  obtain ⟨Q, hQ, h0, h⟩ := hζ.exists_denominator h
  filter_upwards [h, hQ.ae_limit_ne_zero h0.frequently, hζ.ae_boundedInDensity]
    with σ ⟨ω, F, G, hF, hG, h1, h2⟩ h0 hb
  refine ⟨ω, F, G, hF, hG, Function.ne_iff.2 (h0 G h2).exists, ?_⟩
  exact sub_zero (0 : ℂ) ▸ (Tendsto.sub h1 (hb.tendsto_mul h2)).congr fun y => by rw [map_mul]; ring

end MainClauses.AnabelianReciprocity.Forms.Theta
