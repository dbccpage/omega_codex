import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.BumpConeIntersection
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def InTranslatedOpenCone (X : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (y : X.H) (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
    (t : Fin (Fintype.card X.ι) → ℝ) : Prop :=
  ∃ g : GL (Fin N) K, (∀ i, 0 < t i) ∧ y = Lin X (ArtinGalois.SmallTriangulationOrientation.tr X g σ) t ∧ X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = a

def coordinateTent {n : ℕ} (t₀ : Fin n → ℝ) (ρ : ℝ) (t : Fin n → ℝ) : ℝ := max 0 (ρ - dist t t₀)

theorem continuous_bet₂ {n : ℕ} (t₀ : Fin n → ℝ) (ρ : ℝ) : Continuous (coordinateTent t₀ ρ) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

theorem zero_le_bet {n : ℕ} (t₀ : Fin n → ℝ) (ρ : ℝ) (t : Fin n → ℝ) : 0 ≤ coordinateTent t₀ ρ t := le_max_left _ _

theorem mem_ball_of_coordinateTent_ne_zero {n : ℕ} {t₀ : Fin n → ℝ} {ρ : ℝ} {t : Fin n → ℝ} (h : coordinateTent t₀ ρ t ≠ 0) : t ∈ ball t₀ ρ := by
  rw [mem_ball]
  by_contra hc
  apply h
  unfold coordinateTent
  exact max_eq_left (by linarith [not_lt.1 hc])

theorem coordinateTent_pos {n : ℕ} {t₀ : Fin n → ℝ} {ρ : ℝ} {t : Fin n → ℝ} (h : t ∈ ball t₀ ρ) : 0 < coordinateTent t₀ ρ t := by
  rw [mem_ball] at h
  unfold coordinateTent
  exact lt_max_of_lt_right (by linarith)

def fv (X : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (t₀ : Fin (Fintype.card X.ι) → ℝ) (ρ : ℝ) (z : X.Z) : ℝ :=
  if h : ∃ t, InTranslatedOpenCone X σ z.1 z.2 t then coordinateTent t₀ ρ h.choose else 0

section main
variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}
  {σ : Fin (Fintype.card X.ι) → X.Z} {t₀ : Fin (Fintype.card X.ι) → ℝ} {ρ : ℝ}

theorem tag_tr (hpos : 0 < Fintype.card X.ι) (g : GL (Fin N) K) (τ : Fin (Fintype.card X.ι) → X.Z) :
    X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g τ) = iK K N g • X.tag τ := by
  rw [Setup.tag, Setup.tag, dif_pos hpos, dif_pos hpos]
  rfl

theorem Lin_tr (g : GL (Fin N) K) (τ : Fin (Fintype.card X.ι) → X.Z) (t : Fin (Fintype.card X.ι) → ℝ) :
    Lin X (ArtinGalois.SmallTriangulationOrientation.tr X g τ) t = X.act g (Lin X τ t) := by
  rw [Lin, Lin, act_sum]
  rfl

theorem tr_mul (g h : GL (Fin N) K) (τ : Fin (Fintype.card X.ι) → X.Z) :
    ArtinGalois.SmallTriangulationOrientation.tr X (h * g) τ = ArtinGalois.SmallTriangulationOrientation.tr X h (ArtinGalois.SmallTriangulationOrientation.tr X g τ) :=
  funext fun i => ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂ X h g (τ i)

theorem tr_one (τ : Fin (Fintype.card X.ι) → X.Z) : ArtinGalois.SmallTriangulationOrientation.tr X 1 τ = τ :=
  funext fun i => ArtinGaloisProofs.RelativeCycle.vertexAction_one X (τ i)

variable (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) (hσ : σ ∈ T)
include hT hpos hσ

theorem Wit_uniq {y : X.H} {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {t t' : Fin (Fintype.card X.ι) → ℝ}
    (h : InTranslatedOpenCone X σ y a t) (h' : InTranslatedOpenCone X σ y a t') : t = t' := by
  obtain ⟨g, ht, hy, ha⟩ := h
  obtain ⟨g', ht', hy', ha'⟩ := h'
  exact (faceToFace_unique hT hpos (hT.inv g σ hσ) (hT.inv g' σ hσ) (ha.trans ha'.symm) (fun i => (ht i).le) ht'
    (hy.symm.trans hy')).1

theorem coneBump_eq_coordinateTent {y : X.H} {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} {t : Fin (Fintype.card X.ι) → ℝ} (hw : InTranslatedOpenCone X σ y a t) :
    fv X σ t₀ ρ (y, a) = coordinateTent t₀ ρ t := by
  have h : ∃ t, InTranslatedOpenCone X σ (y, a).1 (y, a).2 t := ⟨t, hw⟩
  unfold fv
  rw [dif_pos h, Wit_uniq hT hpos hσ h.choose_spec hw]

omit hT hσ hpos in
theorem coneBump_eq_zero {y : X.H} {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (h : ¬ ∃ t, InTranslatedOpenCone X σ y a t) : fv X σ t₀ ρ (y, a) = 0 := by
  unfold fv
  exact dif_neg h

omit hT hσ in
theorem Wit_act (h : GL (Fin N) K) {z : X.Z} {t : Fin (Fintype.card X.ι) → ℝ} (hw : InTranslatedOpenCone X σ z.1 z.2 t) :
    InTranslatedOpenCone X σ (X.vertexAction₂ h z).1 (X.vertexAction₂ h z).2 t := by
  obtain ⟨g, ht, hy, ha⟩ := hw
  refine ⟨h * g, ht, ?_, ?_⟩
  · rw [tr_mul, Lin_tr, ← hy]; rfl
  · rw [tr_mul, tag_tr hpos, ha]; rfl

theorem coneBump_vertexAction (h : GL (Fin N) K) (z : X.Z) : fv X σ t₀ ρ (X.vertexAction₂ h z) = fv X σ t₀ ρ z := by
  by_cases hw : ∃ t, InTranslatedOpenCone X σ z.1 z.2 t
  · obtain ⟨t, ht⟩ := hw
    have e1 := coneBump_eq_coordinateTent (t₀ := t₀) (ρ := ρ) hT hpos hσ (Wit_act hpos h ht)
    have e2 := coneBump_eq_coordinateTent (t₀ := t₀) (ρ := ρ) hT hpos hσ ht
    exact e1.trans e2.symm
  · have hw' : ¬ ∃ t, InTranslatedOpenCone X σ (X.vertexAction₂ h z).1 (X.vertexAction₂ h z).2 t := by
      rintro ⟨t, ht⟩
      apply hw
      refine ⟨t, ?_⟩
      have := Wit_act hpos h⁻¹ ht
      rwa [← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, inv_mul_cancel, ArtinGaloisProofs.RelativeCycle.vertexAction_one] at this
    exact (coneBump_eq_zero hw').trans (coneBump_eq_zero hw).symm

theorem fv_eq_zero_of_ne_translate {σ' : Fin (Fintype.card X.ι) → X.Z} (hσ' : σ' ∈ T) (hne : ∀ g, σ' ≠ ArtinGalois.SmallTriangulationOrientation.tr X g σ)
    {y : X.H} (hy : y ∈ X.openSimplexCone σ') : fv X σ t₀ ρ (y, X.tag σ') = 0 := by
  apply coneBump_eq_zero
  rintro ⟨t, g, ht, hyt, ha⟩
  obtain ⟨t', ht', hy'⟩ := hy
  have := faceToFace_unique hT hpos (hT.inv g σ hσ) hσ' ha (fun i => (ht i).le) ht' (hyt.symm.trans hy')
  exact hne g this.2.symm

end main
end ArtinGaloisProofs.v6_bump
