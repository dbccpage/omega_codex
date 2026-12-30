import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
section
noncomputable section
namespace UniformisedCompactification
def realBasis (g : ℕ) : Module.Basis (Fin g × Fin 2) ℝ (Fin g → ℂ) :=
  (Pi.basis fun _ : Fin g => Complex.basisOneI).reindex (Equiv.sigmaEquivProd _ _)
def MinkowskiCovolumeBound : Prop := ∀ g : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (w : Fin g × Fin 2 → (Fin g → ℂ)) (ρ : ℝ), LinearIndependent ℝ w →
  0 < ρ → (∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 → ρ ≤ ‖∑ k, (c k : ℂ) • w k‖) → κ * ρ ^ (2 * g) ≤ |(realBasis g).det w|
end UniformisedCompactification
end
end
section
noncomputable section
namespace UniformisedCompactification
namespace MinkowskiCovolume
open Module

theorem finrank_eq (g : ℕ) : finrank ℝ (Fin g → ℂ) = 2 * g := by
  rw [finrank_eq_card_basis (realBasis g)]
  simp [mul_comm]

end MinkowskiCovolume

open MeasureTheory Module Metric in
theorem minkCov : MinkowskiCovolumeBound := by
  intro g
  classical
  let b₀ := realBasis g
  let μ : Measure (Fin g → ℂ) := b₀.addHaar
  let c : ENNReal := μ (ball 0 1)
  have hc0 : 0 < c := measure_ball_pos μ _ one_pos
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  have hκ : 0 < c.toReal / 2 ^ (2 * g) := div_pos (ENNReal.toReal_pos hc0.ne' hct) (by positivity)
  refine ⟨c.toReal / 2 ^ (2 * g), hκ, ?_⟩
  intro w ρ hw hρ hmin
  by_contra hlt
  push Not at hlt
  let b : Basis (Fin g × Fin 2) ℝ (Fin g → ℂ) :=
    Basis.mk hw (hw.span_eq_top_of_card_eq_finrank' (by
      rw [MinkowskiCovolume.finrank_eq]; simp [mul_comm])).ge
  have hbw : ⇑b = w := Basis.coe_mk _ _
  have hF : μ (ZSpan.fundamentalDomain b) = ENNReal.ofReal |b₀.det w| := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b μ), hbw]
    exact Measure.addHaar_parallelepiped b₀ w
  have hball : μ (ball 0 ρ) = ENNReal.ofReal (ρ ^ (2 * g)) * c := by
    rw [Measure.addHaar_ball_of_pos μ 0 hρ, MinkowskiCovolume.finrank_eq]
  have hvol : μ (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin g → ℂ) < μ (ball 0 ρ) := by
    rw [hF, hball, MinkowskiCovolume.finrank_eq]
    have h2 : (2 : ENNReal) ^ (2 * g) = ENNReal.ofReal (2 ^ (2 * g)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    have hcr : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hct).symm
    rw [h2, hcr, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by
      have := ENNReal.toReal_pos hc0.ne' hct
      positivity)).2 ?_
    have h2p : (0 : ℝ) < 2 ^ (2 * g) := by positivity
    have : c.toReal / 2 ^ (2 * g) * ρ ^ (2 * g) * 2 ^ (2 * g) = ρ ^ (2 * g) * c.toReal := by
      field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_right hlt h2p
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup) (s := ball (0 : Fin g → ℂ) ρ)
    (ZSpan.isAddFundamentalDomain' b μ)
    (fun y hy => by simpa using hy) (convex_ball _ _) hvol
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 x.2
  have hsum : ∑ k, ((z k : ℤ) : ℂ) • w k = (x : Fin g → ℂ) := by
    rw [← hz, hbw]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Int.cast_smul_eq_zsmul ℂ (z k) (w k)
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hx0
    ext1
    simpa using hz.symm
  have := hmin z hz0
  rw [hsum] at this
  have hlt2 : ‖(x : Fin g → ℂ)‖ < ρ := by simpa using hxs
  exact absurd this (not_le.2 hlt2)

end UniformisedCompactification
end
end
section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonGrowthMinkowski
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

abbrev PlacewiseComplexPairs (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → Fin 2 → ℂ

def mxE : (Fin 2 → mixedSpace F) ≃ₗ[ℝ] PlacewiseComplexPairs F where
  toFun y w i := (y i).2 ⟨w, IsTotallyComplex.isComplex w⟩
  invFun v i := (fun _ => 0, fun w => v w.1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    funext i
    refine Prod.ext (funext fun w => ?_) rfl
    exact absurd w.2 (not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  right_inv v := rfl

def embedIntegerPair (x : Fin 2 → 𝓞 F) : PlacewiseComplexPairs F := fun w i => w.embedding (x i : F)

theorem mxE_mixedEmbedding_eq_embedIntegerPair (x : Fin 2 → 𝓞 F) : mxE (fun i => mixedEmbedding F (x i : F)) = embedIntegerPair x := by
  funext w i
  simp [mxE, embedIntegerPair, mixedEmbedding_apply_isComplex]

def bV : Module.Basis (Σ _ : Fin 2, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (PlacewiseComplexPairs F) :=
  (Pi.basis fun _ => latticeBasis F).map mxE

theorem of_mem_span_basis_vectors {y : PlacewiseComplexPairs F} (hy : y ∈ Submodule.span ℤ (Set.range (bV (F := F)))) :
    ∃ x : Fin 2 → 𝓞 F, y = embedIntegerPair x := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hy
    have h1 : latticeBasis F j ∈ Submodule.span ℤ (Set.range (latticeBasis F)) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [mem_span_latticeBasis] at h1
    obtain ⟨o, ho⟩ := h1
    refine ⟨Pi.single i o, ?_⟩
    rw [← mxE_mixedEmbedding_eq_embedIntegerPair]
    simp only [bV, Module.Basis.map_apply, Pi.basis_apply]
    congr 1
    funext a
    by_cases ha : a = i
    · subst ha
      simpa using ho.symm
    · simp [Pi.single_eq_of_ne ha]
  | zero => exact ⟨0, by funext w i; simp [embedIntegerPair]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨x', rfl⟩ := hb
    exact ⟨x + x', by funext w i; simp [embedIntegerPair]⟩
  | smul c a _ ha =>
    obtain ⟨x, rfl⟩ := ha
    exact ⟨c • x, by funext w i; simp [embedIntegerPair]⟩

def placewiseMatrixMap₂ (A : InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ) : PlacewiseComplexPairs F →ₗ[ℂ] PlacewiseComplexPairs F :=
  LinearMap.pi fun w => (Matrix.toLin' (A w) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ∘ₗ LinearMap.proj w

theorem det_placewiseMatrixMap₂ (A : InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.det (placewiseMatrixMap₂ A) = ∏ w, (A w).det := by
  rw [placewiseMatrixMap₂, LinearMap.det_pi]
  simp only [LinearMap.det_toLin']

def flattenRankTwo {g : ℕ} (ε : Fin g ≃ InfinitePlace F × Fin 2) : PlacewiseComplexPairs F ≃ₗ[ℝ] (Fin g → ℂ) where
  toFun v r := v (ε r).1 (ε r).2
  invFun u w i := u (ε.symm (w, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext w i; simp
  right_inv u := by funext r; simp

theorem minkowski_exists_bounded_nonzero_vector : ∃ R : ℝ, 0 < R ∧ ∀ A : InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ, (∀ w, ‖(A w).det‖ = 1) →
    ∃ x : Fin 2 → 𝓞 F, x ≠ 0 ∧ ∀ w i, ‖(A w *ᵥ embedIntegerPair x w) i‖ ≤ R := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = Fintype.card (InfinitePlace F × Fin 2) := ⟨_, rfl⟩
  have ε : Fin g ≃ InfinitePlace F × Fin 2 := (Fintype.equivFinOfCardEq hg.symm).symm
  have hg0 : 0 < g := by rw [hg]; exact Fintype.card_pos
  obtain ⟨κ, hκ, hMk⟩ := minkCov g
  let flat := flattenRankTwo (F := F) ε
  let b1 := (bV (F := F)).map flat
  let idx := b1.indexEquiv (realBasis g)
  let bG : Module.Basis (Fin g × Fin 2) ℝ (Fin g → ℂ) := b1.reindex idx
  set c₀ := |(realBasis g).det bG| with hc₀
  have hc₀0 : 0 ≤ c₀ := abs_nonneg _
  set R : ℝ := max 1 (c₀ / κ + 1) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR0, fun A hA => ?_⟩
  by_contra hno
  push Not at hno
  let T : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
    (flat : PlacewiseComplexPairs F →ₗ[ℝ] (Fin g → ℂ)) ∘ₗ ((placewiseMatrixMap₂ A).restrictScalars ℝ) ∘ₗ (flat.symm : (Fin g → ℂ) →ₗ[ℝ] PlacewiseComplexPairs F)
  have hT : |LinearMap.det T| = 1 := by
    have e : T = (flat : PlacewiseComplexPairs F →ₗ[ℝ] (Fin g → ℂ)) ∘ₗ ((placewiseMatrixMap₂ A).restrictScalars ℝ) ∘ₗ
      (flat.symm : (Fin g → ℂ) →ₗ[ℝ] PlacewiseComplexPairs F) := rfl
    rw [e, LinearMap.det_conj, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_placewiseMatrixMap₂,
      Complex.normSq_eq_norm_sq, norm_prod, Finset.prod_eq_one (fun w _ => hA w)]
    simp
  let W : Fin g × Fin 2 → (Fin g → ℂ) := T ∘ bG
  have hdet : |(realBasis g).det W| = c₀ := by
    have := (realBasis g).det_comp T bG
    change |(realBasis g).det (T ∘ bG)| = _
    rw [this, abs_mul, hT, one_mul]
  have hc₀ne : c₀ ≠ 0 := by
    have hu := ((realBasis g).is_basis_iff_det (v := ⇑bG)).1 ⟨bG.linearIndependent, bG.span_eq⟩
    exact (abs_pos.2 hu.ne_zero).ne'
  have hli : LinearIndependent ℝ W := by
    have hu : IsUnit ((realBasis g).det W) := by
      refine isUnit_iff_ne_zero.2 fun h0 => hc₀ne ?_
      rw [← hdet, h0, abs_zero]
    exact (((realBasis g).is_basis_iff_det).2 hu).1
  have hmin : ∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 → R ≤ ‖∑ k, (c k : ℂ) • W k‖ := by
    intro c hc
    set y : Fin g → ℂ := ∑ k, (c k : ℝ) • bG k with hy
    have e1 : ∑ k, (c k : ℂ) • W k = T y := by
      rw [hy, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      funext r
      simp [W]
    have hy0 : y ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
      have := Fintype.linearIndependent_iff.1 bG.linearIndependent (fun k => (c k : ℝ)) h0 k
      exact hk (by simpa using this)
    have hy' : flat.symm y ∈ Submodule.span ℤ (Set.range (bV (F := F))) := by
      rw [hy, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      have e2 : flat.symm ((c k : ℝ) • bG k) = c k • bV (idx.symm k) := by
        rw [map_smul, Int.cast_smul_eq_zsmul]
        congr 1
        simp [bG, b1, Module.Basis.reindex_apply, Module.Basis.map_apply]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    obtain ⟨x, hx⟩ := of_mem_span_basis_vectors hy'
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hy0
      have : flat.symm y = 0 := by
        rw [hx]; funext w i; simp [embedIntegerPair]
      simpa using this
    obtain ⟨w, i, hlt⟩ := hno x hx0
    rw [e1]
    have e3 : T y (ε.symm (w, i)) = (A w *ᵥ embedIntegerPair x w) i := by
      have : T y = flat (placewiseMatrixMap₂ A (flat.symm y)) := rfl
      rw [this, hx]
      simp [flat, flattenRankTwo, placewiseMatrixMap₂]
    calc R ≤ ‖(A w *ᵥ embedIntegerPair x w) i‖ := hlt.le
      _ = ‖T y (ε.symm (w, i))‖ := by rw [e3]
      _ ≤ ‖T y‖ := norm_le_pi_norm _ _
  have hK := hMk W R hli hR0 hmin
  rw [hdet] at hK
  have h2 : R ≤ R ^ (2 * g) := le_self_pow₀ hR1 (by omega)
  have h3 : c₀ / κ + 1 ≤ R := le_max_right _ _
  have h4 : c₀ / κ < R ^ (2 * g) := by linarith
  rw [div_lt_iff₀ hκ] at h4
  linarith

end PeterssonGrowthMinkowski
end UniformisedCompactification
end
end
section
open NumberField Matrix
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def holomorphicCoframe₂ (Z : Frame₃ F) (v : InfinitePlace F → RankFourIndex → ℂ) : InfinitePlace F × RankFourIndex → ℂ
  | (w, Sum.inl r) => ((fun s => v w (Sum.inl s)) -
      ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) *ᵥ fun s => v w (Sum.inr s)) r
  | (w, Sum.inr r) => ((Z w)ᵀ *ᵥ (Sfm ℂ *ᵥ star (v w))) r
def PhiBd : Prop := ∀ (g : ℕ) (ε : Fin g ≃ InfinitePlace F × RankFourIndex) (bL : Module.Basis (Fin g × Fin 2) ℝ (InfinitePlace F → RankFourIndex → ℂ)),
  ∃ κ : ℝ, 0 < κ ∧ ∀ (Z : Frame₃ F) (M : Matrix (Fin g) (Fin g) ℂ) (ρ : ℝ), IsNeg Z → IsUnit M.det → 0 < ρ →
    (∀ c : Fin g × Fin 2 → ℤ, c ≠ 0 →
      ρ ≤ ‖(Mᵀ)⁻¹ *ᵥ fun r => holomorphicCoframe₂ Z (∑ k, (c k : ℝ) • bL k) (ε r)‖) →
    ‖(∏ w, ((Z w).toRows₂).det) * M.det‖ ≤ κ * ρ⁻¹ ^ g * petF Z
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace BlockDeterminant₂
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def blockAt (z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix RankFourIndex RankFourIndex ℂ :=
  fromBlocks 1 (-(z.toRows₁ * z.toRows₂⁻¹)) z.toRows₂ᴴ z.toRows₁ᴴ

theorem herm_eq (z : Matrix RankFourIndex (Fin 2) ℂ) :
    zᴴ * Sfm ℂ * z = z.toRows₁ᴴ * z.toRows₂ + z.toRows₂ᴴ * z.toRows₁ := by
  conv_lhs => rw [← fromRows_toRows z]
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]

theorem det_lowerRows_ne_zero_of_posDef (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : z.toRows₂.det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := (exists_mulVec_eq_zero_iff).2 h
  have h1 := hz.dotProduct_mulVec_pos hx0
  rw [herm_eq] at h1
  have h2 : star x ⬝ᵥ (z.toRows₂ᴴ *ᵥ (z.toRows₁ *ᵥ x)) = 0 := by
    rw [dotProduct_mulVec, ← star_mulVec, hx, star_zero, zero_dotProduct]
  simp only [neg_mulVec, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, dotProduct_neg, h2, neg_zero] at h1
  exact lt_irrefl _ h1

theorem det_blockAt_mul (z : Matrix RankFourIndex (Fin 2) ℂ) (h : z.toRows₂.det ≠ 0) :
    (blockAt z).det * z.toRows₂.det = (zᴴ * Sfm ℂ * z).det := by
  rw [blockAt, det_fromBlocks_one₁₁, ← det_mul, herm_eq]
  congr 1
  rw [mul_neg, sub_neg_eq_add, add_mul]
  simp [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)]

theorem norm_det_herm (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ‖(zᴴ * Sfm ℂ * z).det‖ = (-(zᴴ * Sfm ℂ * z)).det.re := by
  have hn : (-(zᴴ * Sfm ℂ * z)).det = (zᴴ * Sfm ℂ * z).det := by rw [det_neg]; simp
  rw [← hn]
  obtain ⟨h1, h2⟩ := Complex.lt_def.1 hz.det_pos
  have he : (-(zᴴ * Sfm ℂ * z)).det = (((-(zᴴ * Sfm ℂ * z)).det.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using h2.symm)
  rw [he, Complex.norm_real, Real.norm_of_nonneg (by simpa using h1.le)]
  simp

end BlockDeterminant₂
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BlockDeterminant₂
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def conjHalf : (InfinitePlace F → RankFourIndex → ℂ) →ₗ[ℝ] (InfinitePlace F → RankFourIndex → ℂ) where
  toFun v w i := Sum.elim (fun s => v w (Sum.inl s)) (fun s => star (v w (Sum.inr s))) i
  map_add' x y := by funext w i; cases i <;> simp
  map_smul' c x := by funext w i; cases i <;> simp [Complex.real_smul]

theorem conjHalf_conjHalf : (conjHalf (F := F)) ∘ₗ conjHalf = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  funext w i; cases i <;> simp [conjHalf]

theorem abs_det_conjHalf : |LinearMap.det (conjHalf (F := F))| = 1 := by
  have h := congrArg LinearMap.det (conjHalf_conjHalf (F := F))
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  have h2 : |LinearMap.det (conjHalf (F := F))| * |LinearMap.det (conjHalf (F := F))| = 1 := by
    rw [← abs_mul, h, abs_one]
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (by linarith [abs_nonneg (LinearMap.det (conjHalf (F := F)))])

def blkMap (Z : Frame₃ F) : (InfinitePlace F → RankFourIndex → ℂ) →ₗ[ℂ] (InfinitePlace F → RankFourIndex → ℂ) :=
  LinearMap.pi fun w => (Matrix.toLin' (blockAt (Z w)) : (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ)) ∘ₗ LinearMap.proj w

theorem det_blkMap (Z : Frame₃ F) : LinearMap.det (blkMap Z) = ∏ w, (blockAt (Z w)).det := by
  rw [blkMap, LinearMap.det_pi]
  simp only [LinearMap.det_toLin']

def coLin (Z : Frame₃ F) : (InfinitePlace F → RankFourIndex → ℂ) →ₗ[ℝ] (InfinitePlace F → RankFourIndex → ℂ) :=
  conjHalf ∘ₗ (blkMap Z).restrictScalars ℝ

theorem coLin_apply (Z : Frame₃ F) (v : InfinitePlace F → RankFourIndex → ℂ) (w : InfinitePlace F) (i : RankFourIndex) :
    coLin Z v w i = holomorphicCoframe₂ Z v (w, i) := by
  cases i with
  | inl s =>
    fin_cases s <;>
    simp [coLin, conjHalf, blkMap, blockAt, holomorphicCoframe₂, fromBlocks_mulVec, sub_eq_add_neg, Function.comp_def,
      vecHead, vecTail, add_comm]
  | inr s =>
    simp [coLin, conjHalf, blkMap, blockAt, holomorphicCoframe₂, Sfm, mulVec, dotProduct,
      Fintype.sum_sum_type, mul_comm, add_comm]

end BlockDeterminant₂
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BlockDeterminant₂
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem abs_det_coLin (Z : Frame₃ F) :
    |LinearMap.det (coLin Z)| = ‖∏ w, (blockAt (Z w)).det‖ ^ 2 := by
  rw [coLin, LinearMap.det_comp, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_blkMap,
    abs_mul, abs_det_conjHalf, one_mul, Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]

theorem norm_blk_mul (Z : Frame₃ F) (hZ : IsNeg Z) :
    ‖∏ w, (blockAt (Z w)).det‖ * ‖∏ w, (Z w).toRows₂.det‖ = petF Z := by
  rw [← norm_mul, ← Finset.prod_mul_distrib, norm_prod, petF]
  exact Finset.prod_congr rfl fun w _ => by
    rw [det_blockAt_mul _ (det_lowerRows_ne_zero_of_posDef _ (hZ w)), norm_det_herm _ (hZ w)]

theorem peterssonFactor_pos₅ (Z : Frame₃ F) (hZ : IsNeg Z) : 0 < petF Z :=
  Finset.prod_pos fun w _ => (Complex.lt_def.1 (hZ w).det_pos).1

def flattenRankFour {g : ℕ} (ε : Fin g ≃ InfinitePlace F × RankFourIndex) : (InfinitePlace F → RankFourIndex → ℂ) ≃ₗ[ℝ] (Fin g → ℂ) where
  toFun v r := v (ε r).1 (ε r).2
  invFun u w i := u (ε.symm (w, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext w i; simp
  right_inv u := by funext r; simp

def invMap {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
  ((Matrix.toLin' (Mᵀ)⁻¹ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))).restrictScalars ℝ

theorem abs_det_invMap {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) :
    |LinearMap.det (invMap M)| = (‖M.det‖ ^ 2)⁻¹ := by
  rw [invMap, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_toLin',
    det_nonsing_inv, det_transpose, Ring.inverse_eq_inv', Complex.normSq_inv, Complex.normSq_eq_norm_sq,
    abs_of_nonneg (by positivity)]

def tMap {g : ℕ} (ε : Fin g ≃ InfinitePlace F × RankFourIndex) (M : Matrix (Fin g) (Fin g) ℂ) (Z : Frame₃ F) :
    (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) :=
  invMap M ∘ₗ ((flattenRankFour ε : (InfinitePlace F → RankFourIndex → ℂ) →ₗ[ℝ] (Fin g → ℂ)) ∘ₗ coLin Z ∘ₗ
    ((flattenRankFour ε).symm : (Fin g → ℂ) →ₗ[ℝ] (InfinitePlace F → RankFourIndex → ℂ)))

theorem tMap_flat {g : ℕ} (ε : Fin g ≃ InfinitePlace F × RankFourIndex) (M : Matrix (Fin g) (Fin g) ℂ) (Z : Frame₃ F)
    (v : InfinitePlace F → RankFourIndex → ℂ) : tMap ε M Z (flattenRankFour ε v) = (Mᵀ)⁻¹ *ᵥ fun r => holomorphicCoframe₂ Z v (ε r) := by
  simp [tMap, invMap, flattenRankFour, coLin_apply]

theorem abs_det_tMap {g : ℕ} (ε : Fin g ≃ InfinitePlace F × RankFourIndex) (M : Matrix (Fin g) (Fin g) ℂ) (Z : Frame₃ F) :
    |LinearMap.det (tMap ε M Z)| = (‖M.det‖ ^ 2)⁻¹ * ‖∏ w, (blockAt (Z w)).det‖ ^ 2 := by
  rw [tMap, LinearMap.det_comp, LinearMap.det_conj, abs_mul, abs_det_invMap M, abs_det_coLin]

end BlockDeterminant₂
end UniformisedCompactification
end
end
section
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BlockDeterminant₂ in
theorem phiBd : PhiBd (F := F) := by
  intro g ε bL
  obtain ⟨κ, hκ, hMk⟩ := minkCov g
  set c := (realBasis g).det (fun k => flattenRankFour ε (bL k)) with hc
  have hc0 : c ≠ 0 := by
    have hu := ((realBasis g).is_basis_iff_det (v := ⇑(bL.map (flattenRankFour ε)))).1
      ⟨(bL.map (flattenRankFour ε)).linearIndependent, (bL.map (flattenRankFour ε)).span_eq⟩
    have he : ⇑(bL.map (flattenRankFour ε)) = fun k => flattenRankFour ε (bL k) := by funext k; simp
    rw [he] at hu
    exact hu.ne_zero
  refine ⟨Real.sqrt (|c| / κ), Real.sqrt_pos.2 (div_pos (abs_pos.2 hc0) hκ), ?_⟩
  intro Z M ρ hZ hMu hρ hmin
  set w : Fin g × Fin 2 → (Fin g → ℂ) := fun k => tMap ε M Z (flattenRankFour ε (bL k)) with hw
  have hdet : |(realBasis g).det w| = (‖M.det‖ ^ 2)⁻¹ * ‖∏ v, (blockAt (Z v)).det‖ ^ 2 * |c| := by
    have := (realBasis g).det_comp (tMap ε M Z) (fun k => flattenRankFour ε (bL k))
    rw [hw]
    change |(realBasis g).det (tMap ε M Z ∘ fun k => flattenRankFour ε (bL k))| = _
    rw [this, abs_mul, abs_det_tMap]
  have hd0 : ‖∏ v, (blockAt (Z v)).det‖ ≠ 0 := by
    intro h0
    have := norm_blk_mul Z hZ
    rw [h0, zero_mul] at this
    exact (peterssonFactor_pos₅ Z hZ).ne this
  have ha : 0 < ‖M.det‖ := norm_pos_iff.2 hMu.ne_zero
  have hli : LinearIndependent ℝ w := by
    have hu : IsUnit ((realBasis g).det w) := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      rw [h0, abs_zero] at hdet
      have : 0 < (‖M.det‖ ^ 2)⁻¹ * ‖∏ v, (blockAt (Z v)).det‖ ^ 2 * |c| := by
        have := abs_pos.2 hc0
        have := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)) 2
        positivity
      linarith
    exact (((realBasis g).is_basis_iff_det).2 hu).1
  have hmin' : ∀ c' : Fin g × Fin 2 → ℤ, c' ≠ 0 → ρ ≤ ‖∑ k, (c' k : ℂ) • w k‖ := by
    intro c' hc'
    have h1 := hmin c' hc'
    have h2 : ∑ k, (c' k : ℂ) • w k = tMap ε M Z (flattenRankFour ε (∑ k, (c' k : ℝ) • bL k)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, hw]
      funext r
      simp
    rw [h2, tMap_flat]
    exact h1
  have hK := hMk w ρ hli hρ hmin'
  rw [hdet] at hK
  have hp := norm_blk_mul Z hZ
  have hpet := peterssonFactor_pos₅ Z hZ
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have hr : 0 < ρ ^ g := pow_pos hρ g
  rw [pow_mul'] at hK
  set d := ‖∏ v, (blockAt (Z v)).det‖
  set b := ‖∏ v, (Z v).toRows₂.det‖
  set a := ‖M.det‖
  rw [norm_mul]
  have h1 : κ * (ρ ^ g) ^ 2 * a ^ 2 ≤ d ^ 2 * |c| := by
    have ha2 : 0 < a ^ 2 := by positivity
    calc κ * (ρ ^ g) ^ 2 * a ^ 2 ≤ (a ^ 2)⁻¹ * d ^ 2 * |c| * a ^ 2 := mul_le_mul_of_nonneg_right hK ha2.le
      _ = d ^ 2 * |c| := by field_simp
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
  have hY : 0 ≤ √(|c| / κ) * ρ⁻¹ ^ g * petF Z := by positivity
  refine (sq_le_sq₀ (by positivity) hY).1 ?_
  have key : (√(|c| / κ) * ρ⁻¹ ^ g * petF Z) ^ 2 = |c| * d ^ 2 * b ^ 2 / (κ * (ρ ^ g) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hcpos.le hκ.le), inv_pow, ← hp]
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  nlinarith [h2]
end UniformisedCompactification
end
end
section
open Filter Topology
noncomputable section
namespace UniformisedCompactification.EisensteinNonvanishing

theorem ratio_le {x c : ℂ} (h : ‖x‖ ≤ ‖c‖) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ‖x ^ k * (c ^ k)⁻¹‖ ≤ ‖x‖ ^ k₀ * ‖c‖⁻¹ ^ k₀ := by
  have e : ∀ j : ℕ, ‖x ^ j * (c ^ j)⁻¹‖ = (‖x‖ * ‖c‖⁻¹) ^ j := by
    intro j; rw [norm_mul, norm_inv, norm_pow, norm_pow, mul_pow, inv_pow]
  rw [e, ← mul_pow]
  apply pow_le_pow_of_le_one (by positivity) _ hk
  rcases (norm_nonneg c).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h (norm_nonneg _)

theorem tendsto_concentration_at_minimum {ι : Type*} (b : ι → ℂ) (P : Set ι) (i₀ : ι) (k₀ : ℕ) (h0 : i₀ ∈ P) (hb0 : b i₀ ≠ 0)
    (hs : Summable (P.indicator fun i => ‖b i‖⁻¹ ^ k₀))
    (hmin : ∀ i ∈ P, i ≠ i₀ → ‖b i₀‖ < ‖b i‖) :
    Tendsto (fun k : ℕ => b i₀ ^ k * ∑' i, P.indicator (fun i => (b i ^ k)⁻¹) i) atTop (𝓝 1) := by
  classical
  have e : (fun k : ℕ => b i₀ ^ k * ∑' i, P.indicator (fun i => (b i ^ k)⁻¹) i) =
      fun k => ∑' i, P.indicator (fun i => b i₀ ^ k * (b i ^ k)⁻¹) i := by
    funext k; rw [← tsum_mul_left]; congr 1; funext i
    by_cases hi : i ∈ P <;> simp [hi]
  rw [e, show (1 : ℂ) = ∑' i : ι, (if i = i₀ then (1 : ℂ) else 0) by rw [tsum_ite_eq]]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun i => ‖b i₀‖ ^ k₀ * P.indicator (fun i => ‖b i‖⁻¹ ^ k₀) i) (hs.mul_left _) ?_ ?_
  · intro i
    by_cases hi : i ∈ P
    · by_cases hii : i = i₀
      · rw [hii]
        have hh : ∀ k : ℕ, b i₀ ^ k * (b i₀ ^ k)⁻¹ = 1 := fun k => mul_inv_cancel₀ (pow_ne_zero _ hb0)
        simp only [Set.indicator_of_mem h0, hh, if_true]
        exact tendsto_const_nhds
      · simp only [Set.indicator_of_mem hi, hii, if_false]
        have : (fun k : ℕ => b i₀ ^ k * (b i ^ k)⁻¹) = fun k => (b i₀ / b i) ^ k := by
          funext k; rw [div_pow, div_eq_mul_inv]
        rw [this]; apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        have hbi : 0 < ‖b i‖ := (norm_nonneg _).trans_lt (hmin i hi hii)
        rw [norm_div, div_lt_one hbi]; exact hmin i hi hii
    · have : i ≠ i₀ := fun h => hi (h ▸ h0)
      simp only [Set.indicator_of_notMem hi, this, if_false]
      exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop k₀] with k hk i
    by_cases hi : i ∈ P
    · simp only [Set.indicator_of_mem hi]
      refine ratio_le ?_ hk
      by_cases hii : i = i₀
      · rw [hii]
      · exact (hmin i hi hii).le
    · simp [Set.indicator_of_notMem hi]

theorem vanish {ι : Type*} (c : ι → ℂ) (x : ℂ) (k₀ : ℕ) (hs : Summable fun i => ‖c i‖⁻¹ ^ k₀)
    (hlt : ∀ i, ‖x‖ < ‖c i‖) :
    Tendsto (fun k : ℕ => x ^ k * ∑' i, (c i ^ k)⁻¹) atTop (𝓝 0) := by
  have e : (fun k : ℕ => x ^ k * ∑' i, (c i ^ k)⁻¹) = fun k => ∑' i, (x / c i) ^ k := by
    funext k; rw [← tsum_mul_left]; congr 1; funext i; rw [div_pow, div_eq_mul_inv]
  rw [e, show (0 : ℂ) = ∑' _ : ι, (0 : ℂ) by simp]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖x‖ ^ k₀ * ‖c i‖⁻¹ ^ k₀)
    (hs.mul_left _) (fun i => ?_) ?_
  · apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    have hci : 0 < ‖c i‖ := (norm_nonneg _).trans_lt (hlt i)
    rw [norm_div, div_lt_one hci]; exact hlt i
  · filter_upwards [eventually_ge_atTop k₀] with k hk i
    rw [div_pow, div_eq_mul_inv]; exact ratio_le (hlt i).le hk

theorem blim {ι : Type*} (a : ℕ → ι → ℂ) (b : ι → ℂ) (P : Set ι) (k : ℕ) (hk : 0 < k) (B : ι → ℝ)
    (hB : Summable B) (hdom : ∀ᶠ m in atTop, ∀ i, ‖(a m i ^ k)⁻¹‖ ≤ B i)
    (hP : ∀ i ∈ P, b i ≠ 0 ∧ Tendsto (fun m => a m i) atTop (𝓝 (b i)))
    (hn : ∀ i ∉ P, Tendsto (fun m => ‖a m i‖) atTop atTop) :
    Tendsto (fun m => ∑' i, (a m i ^ k)⁻¹) atTop (𝓝 (∑' i, P.indicator (fun i => (b i ^ k)⁻¹) i)) := by
  refine tendsto_tsum_of_dominated_convergence hB (fun i => ?_) hdom
  by_cases hi : i ∈ P
  · rw [Set.indicator_of_mem hi]
    exact ((hP i hi).2.pow k).inv₀ (pow_ne_zero _ (hP i hi).1)
  · rw [Set.indicator_of_notMem hi, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖(a m i ^ k)⁻¹‖) = fun m => ‖a m i‖⁻¹ ^ k := by
      funext m; rw [norm_inv, norm_pow, inv_pow]
    rw [this]
    have h0 := ((hn i hi).inv_tendsto_atTop).pow k
    rwa [zero_pow hk.ne'] at h0

theorem summable_inv_norm_pow_of_limit {ι : Type*} (a : ℕ → ι → ℂ) (b : ι → ℂ) (P : Set ι) (k : ℕ) (B : ι → ℝ)
    (hB : Summable B) (hdom : ∀ᶠ m in atTop, ∀ i, ‖(a m i ^ k)⁻¹‖ ≤ B i)
    (hP : ∀ i ∈ P, b i ≠ 0 ∧ Tendsto (fun m => a m i) atTop (𝓝 (b i))) :
    Summable (P.indicator fun i => ‖b i‖⁻¹ ^ k) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hB
  · by_cases hi : i ∈ P
    · rw [Set.indicator_of_mem hi]; positivity
    · rw [Set.indicator_of_notMem hi]
  · by_cases hi : i ∈ P
    · rw [Set.indicator_of_mem hi]
      have ht : Tendsto (fun m => ‖(a m i ^ k)⁻¹‖) atTop (𝓝 (‖b i‖⁻¹ ^ k)) := by
        have := (((hP i hi).2.pow k).inv₀ (pow_ne_zero _ (hP i hi).1)).norm
        simpa [norm_inv, norm_pow, inv_pow] using this
      exact le_of_tendsto ht (hdom.mono fun m hm => hm i)
    · rw [Set.indicator_of_notMem hi]
      obtain ⟨m, hm⟩ := hdom.exists
      exact (norm_nonneg _).trans (hm i)

theorem ev_ne (b₀ : ℂ) (S : ℕ → ℂ) (h : Tendsto (fun k => b₀ ^ k * S k) atTop (𝓝 1)) :
    ∃ K : ℕ, ∀ k, K ≤ k → S k ≠ 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually_ne one_ne_zero)
  exact ⟨K, fun k hk h0 => hK k hk (by simp [h0])⟩

end UniformisedCompactification.EisensteinNonvanishing
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification.EisensteinNonvanishing
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def termA (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F)
    (q : Γ ⧸ subspaceStabilizer Γ (spanL L)) : ℂ := planeFramePairing₂ (q.out.1.val * L) Z

theorem poincareEisenstein_eq_tsum (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) :
    poincareEisenstein Γ L k Z = ∑' q, (termA Γ L Z q ^ k)⁻¹ := rfl

def IsConcentratedFamily₂ {ι : Type*} (a : ι → ℂ) (i₀ : ι) (k₀ : ℕ) : Prop :=
  a i₀ ≠ 0 ∧ (Summable fun i => ‖a i‖⁻¹ ^ k₀) ∧ ∀ i, i ≠ i₀ → ‖a i₀‖ < ‖a i‖

theorem tendsto_pow_mul_tsum_inv_pow_one {ι : Type*} {a : ι → ℂ} {i₀ : ι} {k₀ : ℕ} (h : IsConcentratedFamily₂ a i₀ k₀) :
    Tendsto (fun k : ℕ => a i₀ ^ k * ∑' i, (a i ^ k)⁻¹) atTop (𝓝 1) := by
  have := tendsto_concentration_at_minimum a Set.univ i₀ k₀ (Set.mem_univ _) h.1 (by simpa [Set.indicator_univ] using h.2.1)
    (fun i _ hi => h.2.2 i hi)
  simpa [Set.indicator_univ] using this

def InteriorConcentrationData₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ Z, IsNeg Z →
    (∃ L, IsSemi L ∧ ∃ k₀ q₀, IsConcentratedFamily₂ (termA Γ L Z) q₀ k₀) ∧
    ∀ Z', IsNeg Z' → (¬ ∃ γ ∈ Γ, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ.val Z) h) →
      ∃ L L', IsSemi L ∧ IsSemi L' ∧ ∃ k₀ q₀ p₀, ∃ s : ℝ, 0 < s ∧
        IsConcentratedFamily₂ (termA Γ L Z) q₀ k₀ ∧ IsConcentratedFamily₂ (termA Γ L' Z') p₀ k₀ ∧
        (Summable fun q => ‖termA Γ L Z' q‖⁻¹ ^ k₀) ∧ (Summable fun p => ‖termA Γ L' Z p‖⁻¹ ^ k₀) ∧
        (∀ q, ‖termA Γ L Z q₀‖ < s * ‖termA Γ L Z' q‖) ∧ ∀ p, s * ‖termA Γ L' Z' p₀‖ < ‖termA Γ L' Z p‖

def BoundaryLimitData (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ∃ L, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g δ.isSome ∧
      ∃ (b : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℂ) (P : Set (Γ ⧸ subspaceStabilizer Γ (spanL L))) (q₀ : Γ ⧸ subspaceStabilizer Γ (spanL L)),
        q₀ ∈ P ∧
        (∀ q ∈ P, b q ≠ 0 ∧ Tendsto (fun m => termA Γ L (actF g.val (standardFrame₂ (ζ m))) q) atTop (𝓝 (b q))) ∧
        (∀ q ∉ P, Tendsto (fun m => ‖termA Γ L (actF g.val (standardFrame₂ (ζ m))) q‖) atTop atTop) ∧
        (∀ k, IsWt k → ∃ B : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ, Summable B ∧
          ∀ᶠ m in atTop, ∀ q, ‖(termA Γ L (actF g.val (standardFrame₂ (ζ m))) q ^ k)⁻¹‖ ≤ B q) ∧
        ∀ q ∈ P, q ≠ q₀ → ‖b q₀‖ < ‖b q‖

theorem sep_tendsto {ι κ : Type*} (a c : ι → ℂ) (b d : κ → ℂ) (q₀ : ι) (p₀ : κ) (k₀ : ℕ) (s : ℝ)
    (hs : 0 < s) (ha : IsConcentratedFamily₂ a q₀ k₀) (hb : IsConcentratedFamily₂ b p₀ k₀) (hc : Summable fun q => ‖c q‖⁻¹ ^ k₀)
    (hd : Summable fun p => ‖d p‖⁻¹ ^ k₀) (hac : ∀ q, ‖a q₀‖ < s * ‖c q‖)
    (hbd : ∀ p, s * ‖b p₀‖ < ‖d p‖) :
    Tendsto (fun k : ℕ => (a q₀ * b p₀) ^ k * ((∑' q, (a q ^ k)⁻¹) * (∑' p, (b p ^ k)⁻¹) -
      (∑' q, (c q ^ k)⁻¹) * (∑' p, (d p ^ k)⁻¹))) atTop (𝓝 1) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h1 := (tendsto_pow_mul_tsum_inv_pow_one ha).mul (tendsto_pow_mul_tsum_inv_pow_one hb)
  have h2 := (vanish c (a q₀ / s) k₀ hc (fun q => by
    rw [norm_div, hns, div_lt_iff₀ hs, mul_comm]; exact hac q)).mul
    (vanish d (s * b p₀) k₀ hd (fun p => by rw [norm_mul, hns]; exact hbd p))
  have h3 := h1.sub h2
  simp only [mul_one, mul_zero, sub_zero] at h3
  refine h3.congr (fun k => ?_)
  have e : (a q₀ / s) ^ k * ((s : ℂ) * b p₀) ^ k = a q₀ ^ k * b p₀ ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  linear_combination (-((∑' q, (c q ^ k)⁻¹) * (∑' p, (d p ^ k)⁻¹))) * e

theorem interior_nonvanishing_of_data : InteriorConcentrationData₂ F → InteriorNonvanishingSeparation₂ F := by
  intro hD Γ Λ n hA Z hZ
  obtain ⟨⟨L, hL, k₀, q₀, hc⟩, hsep⟩ := hD Γ Λ n hA Z hZ
  refine ⟨⟨L, hL, ?_⟩, fun Z' hZ' hne => ?_⟩
  · obtain ⟨K, hK⟩ := ev_ne _ _ (tendsto_pow_mul_tsum_inv_pow_one hc)
    exact ⟨K, fun k hk _ => by rw [poincareEisenstein_eq_tsum]; exact hK k hk⟩
  · obtain ⟨L, L', hL, hL', k₀, q₀, p₀, s, hs, ha, hb, hc, hd, hac, hbd⟩ := hsep Z' hZ' hne
    obtain ⟨K, hK⟩ := ev_ne _ _ (sep_tendsto _ _ _ _ q₀ p₀ k₀ s hs ha hb hc hd hac hbd)
    refine ⟨L, L', hL, hL', K, fun k hk _ => ?_⟩
    rw [poincareEisenstein_eq_tsum, poincareEisenstein_eq_tsum, poincareEisenstein_eq_tsum, poincareEisenstein_eq_tsum]
    exact sub_ne_zero.1 (hK k hk)

theorem nonvanishing_of_boundaryLimitData : BoundaryLimitData F → TNz F := by
  intro hD Γ Λ n hA g hg ζ δ hζ
  obtain ⟨L, hL, hrad, b, P, q₀, hq₀, hP, hn, hdom, hmin⟩ := hD Γ Λ n hA g hg ζ δ hζ
  obtain ⟨B, hB, hBd⟩ := hdom 14 ⟨by decide, by norm_num⟩
  have hsum := summable_inv_norm_pow_of_limit _ b P 14 B hB hBd hP
  obtain ⟨K, hK⟩ := ev_ne _ _ (tendsto_concentration_at_minimum b P q₀ 14 hq₀ (hP q₀ hq₀).1 hsum hmin)
  refine ⟨L, K, hL, hrad, fun k hk hw h0 => ?_⟩
  obtain ⟨B', hB', hBd'⟩ := hdom k hw
  have hk1 : 0 < k := by have := hw.2; omega
  have hlim := blim _ b P k hk1 B' hB' hBd' hP hn
  simp only [← poincareEisenstein_eq_tsum] at hlim
  exact hK k hk (tendsto_nhds_unique hlim h0)

end UniformisedCompactification.EisensteinNonvanishing
end
end
