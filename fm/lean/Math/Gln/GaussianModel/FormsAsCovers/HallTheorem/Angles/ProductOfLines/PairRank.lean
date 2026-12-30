import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Gln.GaussianModel.Ramanujan.Stability.Straightening.Main

namespace FormsAsCovers.Hall.Angles.OnLines

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  {ρ : Slicing D} {σ : Stability D} {τ : Stability T} {U₀ U₁ : D ⥤ T} [U₀.CommShift ℤ] [U₀.IsTriangulated] [U₁.CommShift ℤ] [U₁.IsTriangulated]
  {a₀ a₁ φ₀ φ₁ θ : ℝ} {X Y : D} (h : σ.IsPair τ U₀.obj U₁.obj a₀ a₁ φ₀ φ₁)

include h

theorem proj_pair (E) : σ.proj θ E = a₁ * τ.proj (θ - φ₁) (U₁.obj E) - a₀ * τ.proj (θ - φ₀ - π) (U₀.obj E) := by
  rw [Stability.proj_sub_pi]
  simp [Stability.proj, h.Z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_sub, sin_sub]
  ring

variable (l : φ₁ ≤ φ₀ + π) (b₀ : τ.below (θ - φ₀ - π / 2) (U₀.obj X)) (b₁ : τ.below (θ - φ₀ - π / 2) (U₁.obj X))

include l b₀ b₁

theorem rank_pair_le (t₀ : ρ.Turns τ U₀.obj 0) (t₁ : ρ.Turns τ U₁.obj 0) (b : ρ.below (θ - φ₀ - π / 2) X) (p₀ : 0 ≤ a₀) (p₁ : 0 ≤ a₁) (l' : φ₀ ≤ φ₁)
    (u : X ⟶ Y) : a₁ * (τ.rankFn (θ - φ₁)).r (U₁.map u) - a₀ * (τ.rankFn (θ - φ₀ - π)).r (U₀.map u) ≤ σ.rk θ X := by
  obtain ⟨α, hα⟩ : ∃ α, θ - φ₀ - π - π / 2 = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, θ - φ₁ - π / 2 = β := ⟨_, rfl⟩
  obtain ⟨C, _, t⟩ := IsTri.cone (u ≫ ρ.hiπ α Y)
  obtain ⟨J, p, i, e, j, s, q, t⟩ := exists_image t b.mono (ρ.above_hi α Y)
  have k : ρ.Between β (α + π) (ρ.hi β J) := j.2.between_hi β
  have lo := ρ.below_lo α C
  have lo' := ρ.below_lo β J
  have e₀ : τ.proj (θ - φ₀ - π) (U₀.obj (ρ.hi β J)) ≤ (τ.rankFn (θ - φ₀ - π)).r (U₀.map u) := by
    refine le_trans ?_ (RankFn.left _ _ (U₀.map (ρ.hiπ α Y)))
    rw [← U₀.map_comp, ← e, U₀.map_comp, RankFn.comp_inj _ _ (rank_of_above (s.map U₀) (t₀.2 (ρ.above_hi α C))), rank_of_below (t.map U₀) (t₀.1 lo),
      dim_rankFn, τ.rk_cuts (t₀.cuts (ρ.cuts β J)), ← τ.rk_eq_proj (t₀.between k).mono]
    simp
  have e₁ : (τ.rankFn (θ - φ₁)).r (U₁.map u) ≤ τ.proj (θ - φ₁) (U₁.obj (ρ.hi β J)) := by
    rw [← RankFn.comp_inj _ _ (RankFn.inj _ ((ρ.isTri α Y).map U₁) ((dim_rankFn ..).trans (τ.rk_of_below (t₁.1 (ρ.below_lo α Y))))),
      ← U₁.map_comp, ← e, U₁.map_comp]
    grw [RankFn.left, RankFn.le_tgt]
    rw [dim_rankFn, τ.rk_cuts (t₁.cuts (ρ.cuts β J)), τ.rk_of_below (t₁.1 lo'), zero_add, τ.rk_eq_proj (t₁.between k).mono]
  have x : σ.rk θ J ≤ σ.rk θ X := by
    simpa [σ.rk_of_below (θ := θ) (a := θ - π / 2) (h.below (t₀.1 lo).mono (t₁.1 lo).mono)] using σ.rk_le₂ t.isExt θ
  have y : σ.Between (θ - π - π / 2) (θ + π / 2) (ρ.hi β J) := ⟨h.above (t₀.2 k.1).mono (t₁.2 k.1).mono, h.below (t₀.1 k.2).mono (t₁.1 k.2).mono⟩
  have z := σ.proj_nonneg (θ := θ - π) (y.1.between_lo (θ - π / 2)).mono
  grw [e₁, ← e₀, ← proj_pair h, σ.proj_additive θ (σ.isExt (θ - π / 2) _), ← σ.rk_eq_proj (y.2.between_hi _), σ.rk_hi_le]
  have w := σ.rk_le₃ (ρ.isExt β J) θ
  rw [σ.rk_of_below (θ := θ + π) (a := θ + π / 2) (h.below (t₀.1 lo').mono (t₁.1 lo').mono)] at w
  rw [Stability.proj_sub_pi] at z
  linarith

theorem rank_pair_cut : a₁ * (τ.rankFn (θ - φ₁)).r (U₁.map (σ.hiπ (θ - π / 2) X)) -
    a₀ * (τ.rankFn (θ - φ₀ - π)).r (U₀.map (σ.hiπ (θ - π / 2) X)) = σ.rk θ X := by
  have t := σ.isTri (θ - π / 2) X
  have lo := h.of_below (σ.below_lo (θ - π / 2) X)
  have hi := h.of_above (σ.above_hi (θ - π / 2) X)
  have b : σ.below (θ + π / 2) X := h.below b₀.mono b₁.mono
  rw [rank_of_below' (t.map U₁) lo.2, rank_of_below' (t.map U₀) lo.1, dim_rankFn, dim_rankFn,
    τ.rk_eq_proj ⟨hi.2.mono, ((t.map U₁).isExt.below₃ lo.2 b₁).mono⟩, τ.rk_eq_proj ⟨hi.1.mono, ((t.map U₀).isExt.below₃ lo.1 b₀).mono⟩,
    ← proj_pair h, ← σ.rk_eq_proj (b.between_hi _), σ.rk_hi _]

end FormsAsCovers.Hall.Angles.OnLines
