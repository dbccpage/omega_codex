import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem peterssonFactor_pos_of_neg_frame₂ {Z : Frame₃ F} (h : IsNeg Z) : 0 < petF Z := by
  unfold petF
  refine Finset.prod_pos fun pl _ => ?_
  have := (h pl).det_pos
  simpa using (Complex.lt_def.1 this).1

theorem semi_act {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) {γ : GL RankFourIndex F} (hγ : IsUni γ) :
    IsSemi (γ.val * L) := by
  refine ⟨fun v v' h => hL.1 ?_, fun w => ?_⟩
  · have h' := congrArg (fun x => γ⁻¹.val *ᵥ x) h
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, MajorantStandardSequence.val_inv_mul] using h'
  · have e1 : ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding =
        (L.map w.embedding)ᴴ * ((γ.val.map w.embedding)ᴴ * Sfm ℂ * γ.val.map w.embedding) *
          L.map w.embedding := by
      rw [Matrix.map_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, MajorantStandardSequence.uni_place hγ w]
    exact hL.2 w

theorem term_ne_zero_and_summable_inv_pow (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) {Γ : Subgroup (GL RankFourIndex F)} {Λ n} (hA : Arith Γ Λ n)
    {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) {Z : Frame₃ F} (hZ : IsNeg Z) (k : ℕ) (hw : IsWt k) :
    (∀ q, termA Γ L Z q ≠ 0) ∧ Summable (fun q => ‖termA Γ L Z q‖⁻¹ ^ k) := by
  obtain ⟨c, hc, hE⟩ := h1
  obtain ⟨hpos, hs'⟩ := h2 Γ Λ n hA L hL k hw Z hZ
  have hp := peterssonFactor_pos_of_neg_frame₂ hZ
  have key : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L),
      c * petF Z * gdet Z (q.out.1.val * L) ≤ ‖termA Γ L Z q‖ ^ 2 := by
    intro q
    have := hE Z hZ _ (semi_act hL (hA.uni _ q.out.2))
    unfold termA; rw [mul_right_comm]; exact this
  refine ⟨fun q h0 => ?_, ?_⟩
  · have h3 := key q
    rw [h0, norm_zero] at h3
    have : 0 < c * petF Z * gdet Z (q.out.1.val * L) := mul_pos (mul_pos hc hp) (hpos q)
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  · refine (hs'.mul_left ((c * petF Z) ^ (k / 2))⁻¹).of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    have hk := key q
    have hX : 0 < c * petF Z * gdet Z (q.out.1.val * L) := mul_pos (mul_pos hc hp) (hpos q)
    calc ‖termA Γ L Z q‖⁻¹ ^ k = ((‖termA Γ L Z q‖ ^ 2) ^ (k / 2))⁻¹ := by
          rw [← pow_mul, inv_pow, Nat.two_mul_div_two_of_even hw.1]
      _ ≤ ((c * petF Z * gdet Z (q.out.1.val * L)) ^ (k / 2))⁻¹ := by
          apply inv_anti₀ (by positivity); exact pow_le_pow_left₀ hX.le hk _
      _ = ((c * petF Z) ^ (k / 2))⁻¹ * (gdet Z (q.out.1.val * L) ^ (k / 2))⁻¹ := by
          rw [mul_pow, mul_inv]

def InteriorPlaneGeometry (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ Z, IsNeg Z →
    (∃ L, IsSemi L ∧ ∃ q₀, ∀ q, q ≠ q₀ → ‖termA Γ L Z q₀‖ < ‖termA Γ L Z q‖) ∧
    ∀ Z', IsNeg Z' → (¬ ∃ γ ∈ Γ, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ.val Z) h) →
      ∃ L L', IsSemi L ∧ IsSemi L' ∧ ∃ q₀ p₀, ∃ s : ℝ, 0 < s ∧
        (∀ q, q ≠ q₀ → ‖termA Γ L Z q₀‖ < ‖termA Γ L Z q‖) ∧
        (∀ p, p ≠ p₀ → ‖termA Γ L' Z' p₀‖ < ‖termA Γ L' Z' p‖) ∧
        (∀ q, ‖termA Γ L Z q₀‖ < s * ‖termA Γ L Z' q‖) ∧ ∀ p, s * ‖termA Γ L' Z' p₀‖ < ‖termA Γ L' Z p‖

theorem interiorData_of_geometry (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (hG : InteriorPlaneGeometry F) : InteriorConcentrationData₂ F := by
  intro Γ Λ n hA Z hZ
  obtain ⟨⟨L, hL, q₀, hm⟩, hsep⟩ := hG Γ Λ n hA Z hZ
  refine ⟨⟨L, hL, 14, q₀, ?_⟩, fun Z' hZ' hne => ?_⟩
  · obtain ⟨hnz, hs⟩ := term_ne_zero_and_summable_inv_pow h1 h2 hA hL hZ 14 ⟨by decide, by norm_num⟩
    exact ⟨hnz q₀, hs, hm⟩
  · obtain ⟨L, L', hL, hL', q₀, p₀, s, hs, hm, hm', hac, hbd⟩ := hsep Z' hZ' hne
    obtain ⟨n1, s1⟩ := term_ne_zero_and_summable_inv_pow h1 h2 hA hL hZ 14 ⟨by decide, by norm_num⟩
    obtain ⟨n2, s2⟩ := term_ne_zero_and_summable_inv_pow h1 h2 hA hL' hZ' 14 ⟨by decide, by norm_num⟩
    exact ⟨L, L', hL, hL', 14, q₀, p₀, s, hs, ⟨n1 q₀, s1, hm⟩, ⟨n2 p₀, s2, hm'⟩,
      (term_ne_zero_and_summable_inv_pow h1 h2 hA hL hZ' 14 ⟨by decide, by norm_num⟩).2,
      (term_ne_zero_and_summable_inv_pow h1 h2 hA hL' hZ 14 ⟨by decide, by norm_num⟩).2, hac, hbd⟩

end UniformisedCompactification.EisensteinNonvanishing

namespace UniformisedCompactification
theorem interiorNonvanishing_of_estimates_of_geometry {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F)
    (hG : EisensteinNonvanishing.InteriorPlaneGeometry F) : InteriorNonvanishingSeparation₂ F :=
  EisensteinNonvanishing.interior_nonvanishing_of_data (EisensteinNonvanishing.interiorData_of_geometry h1 h2 hG)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem det_emb (w : InfinitePlace F) {m : Type} [Fintype m] [DecidableEq m] (a : Matrix m m F) :
    (a.map w.embedding).det = w.embedding a.det := by
  rw [RingHom.map_det]; rfl

def prodEmbeddings (x : F) : ℂ := ∏ w : InfinitePlace F, w.embedding x

theorem cols_lmul (g : Matrix RankFourIndex RankFourIndex ℂ) (A B : Matrix RankFourIndex (Fin 2) ℂ) :
    fromCols (g * A) (g * B) = g * fromCols A B := by
  ext i (j | j) <;> simp [mul_apply, fromCols]

theorem pair_act (g : Matrix RankFourIndex RankFourIndex F) (M : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) :
    planeFramePairing₂ (g * M) (actF g Z) = prodEmbeddings g.det * planeFramePairing₂ M Z := by
  simp only [planeFramePairing₂, prodEmbeddings, actF, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, cols_lmul, det_mul, det_emb]

theorem dom_one : InDom (fun _ : InfinitePlace F => (-1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro w
  have e : -((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = 1 + 1 := by
    rw [conjTranspose_neg, conjTranspose_one, neg_add, neg_neg]
  rw [e]; exact PosDef.one.add PosDef.one

def StandardSequenceRegion (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (ζ : ℕ → PlacewiseMatrixTwo F) δ, IsStandardSeq ζ δ → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ w,
    (-(ζ m w + (ζ m w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C

theorem dom_b (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) (hR : StandardSequenceRegion F) {Γ : Subgroup (GL RankFourIndex F)}
    {Λ n} (hA : Arith Γ Λ n) {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) {g : GL RankFourIndex F} (hg : IsUni g)
    {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (hζ : IsStandardSeq ζ δ) {k : ℕ} (hk : IsWt k) :
    ∃ B : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ, Summable B ∧
      ∀ᶠ m in atTop, ∀ q, ‖(termA Γ L (actF g.val (standardFrame₂ (ζ m))) q ^ k)⁻¹‖ ≤ B q := by
  obtain ⟨c, C, hc, hev⟩ := hR ζ δ hζ
  obtain ⟨κ, hκ, hE4⟩ := h4 c C hc
  have hZ₀ : IsNeg (actF g.val (standardFrame₂ (fun _ : InfinitePlace F => (-1 : Matrix (Fin 2) (Fin 2) ℂ)))) :=
    MajorantStandardSequence.act_neg hg (MajorantStandardSequence.std_neg dom_one)
  obtain ⟨hnz, hs⟩ := term_ne_zero_and_summable_inv_pow h1 h2 hA hL hZ₀ k hk
  refine ⟨fun q => κ⁻¹ ^ k * ‖termA Γ L (actF g.val (standardFrame₂ fun _ => -1)) q‖⁻¹ ^ k, hs.mul_left _, ?_⟩
  filter_upwards [hev] with m hm q
  have key : κ * ‖termA Γ L (actF g.val (standardFrame₂ fun _ => -1)) q‖ ≤
      ‖termA Γ L (actF g.val (standardFrame₂ (ζ m))) q‖ := by
    have hM : IsSemi (g⁻¹.val * (q.out.1.val * L)) :=
      semi_act (semi_act hL (hA.uni _ q.out.2)) (MajorantStandardSequence.uni_inverse hg)
    have eM : q.out.1.val * L = g.val * (g⁻¹.val * (q.out.1.val * L)) := by
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    have h := hE4 (ζ m) (MajorantStandardSequence.std_dom hζ m) hm _ hM
    unfold termA
    rw [eM, pair_act, pair_act, norm_mul, norm_mul]
    calc κ * (‖prodEmbeddings g.val.det‖ * ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ fun _ => -1)‖) =
        ‖prodEmbeddings g.val.det‖ * (κ * ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ fun _ => -1)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hp : 0 < κ * ‖termA Γ L (actF g.val (standardFrame₂ fun _ => -1)) q‖ := mul_pos hκ (norm_pos_iff.2 (hnz q))
  rw [norm_inv, norm_pow, ← inv_pow, ← mul_pow, ← mul_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hp key) k

def BoundaryPlaneGeometry (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ∃ L, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g δ.isSome ∧
      ∃ (b : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℂ) (P : Set (Γ ⧸ subspaceStabilizer Γ (spanL L))) (q₀ : Γ ⧸ subspaceStabilizer Γ (spanL L)),
        q₀ ∈ P ∧
        (∀ q ∈ P, b q ≠ 0 ∧ Tendsto (fun m => termA Γ L (actF g.val (standardFrame₂ (ζ m))) q) atTop (𝓝 (b q))) ∧
        (∀ q ∉ P, Tendsto (fun m => ‖termA Γ L (actF g.val (standardFrame₂ (ζ m))) q‖) atTop atTop) ∧
        ∀ q ∈ P, q ≠ q₀ → ‖b q₀‖ < ‖b q‖

theorem boundaryData_of_geometry (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) (hR : StandardSequenceRegion F) (hG : BoundaryPlaneGeometry F) :
    BoundaryLimitData F := by
  intro Γ Λ n hA g hg ζ δ hζ
  obtain ⟨L, hL, hrad, b, P, q₀, h0, hP, hn, hmin⟩ := hG Γ Λ n hA g hg ζ δ hζ
  exact ⟨L, hL, hrad, b, P, q₀, h0, hP, hn, fun k hk => dom_b h1 h2 h4 hR hA hL hg hζ hk, hmin⟩

end UniformisedCompactification.EisensteinNonvanishing
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem reg_one {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) (c : ℝ)
    (hcμ : c ≤ -(z w).re / 2) :
    ∀ᶠ m in atTop, (-(ζ m w + (ζ m w)ᴴ) - (c : ℂ) • 1).PosDef := by
  have hμ : 0 < -(z w).re := by have := hs.neg w; linarith
  set μ := -(z w).re with hμd
  obtain ⟨C, hC⟩ := hs.bdd
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 w).1
  have h1 : ∀ᶠ m in atTop, 3 * μ / 2 < ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re :=
    (MajorantStandardSequence.q1_lim hs w).eventually_const_lt (by linarith)
  have h0 : ∀ᶠ m in atTop, 4 * C ^ 2 / μ + μ < ((-(ζ m w + (ζ m w)ᴴ)) 0 0).re :=
    (MajorantStandardSequence.q0_top hs w).eventually_gt_atTop _
  filter_upwards [h0, h1] with m hm0 hm1
  have hr := MajorantStandardSequence.r_bound hC m w
  set Q := -(ζ m w + (ζ m w)ᴴ) with hQ
  have hH : Q.IsHermitian := (isHermitian_add_transpose_self _).neg
  refine MajorantStandardSequence.posdef_of_quad (MajorantStandardSequence.herm_sub_smul hH c) fun x hx => ?_
  rw [MajorantStandardSequence.quad_sub_smul, MajorantStandardSequence.quad_herm hH, MajorantStandardSequence.euclideanNormSqTwo]
  have hp : |(star (x 0) * Q 0 1 * x 1).re| ≤ 2 * C * ‖x 0‖ * ‖x 1‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    calc ‖x 0‖ * ‖Q 0 1‖ * ‖x 1‖ ≤ ‖x 0‖ * (2 * C) * ‖x 1‖ := by gcongr
      _ = 2 * C * ‖x 0‖ * ‖x 1‖ := by ring
  set p := (star (x 0) * Q 0 1 * x 1).re
  set u := ‖x 0‖ with hu
  set v := ‖x 1‖ with hv
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have hpos : 0 < u ∨ 0 < v := by
    by_contra hne
    push_neg at hne
    apply hx
    ext i
    fin_cases i
    · exact norm_le_zero_iff.1 hne.1
    · exact norm_le_zero_iff.1 hne.2
  have e00 : μ * (4 * C ^ 2 / μ + μ) = 4 * C ^ 2 + μ ^ 2 := by field_simp
  have ha : (4 * C ^ 2 + μ ^ 2) * u ^ 2 ≤ μ * (Q 0 0).re * u ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg u)
    rw [← e00]; exact mul_le_mul_of_nonneg_left hm0.le hμ.le
  have hb : μ * ((3 * μ / 2) * v ^ 2) ≤ μ * ((Q 1 1).re * v ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1.le (sq_nonneg v)) hμ.le
  have hp' : μ * (-(2 * C * u * v)) ≤ μ * p := mul_le_mul_of_nonneg_left (abs_le.1 hp).1 hμ.le
  have hcu : c * (u ^ 2 + v ^ 2) ≤ μ / 2 * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right hcμ (by positivity)
  have hS : 0 < (2 * C * u - μ * v) ^ 2 + μ ^ 2 / 2 * u ^ 2 := by
    rcases hu0.eq_or_lt with h | h
    · rw [← h]; have hv' : 0 < v := hpos.resolve_left (by rw [← h]; exact lt_irrefl 0)
      have := mul_pos hμ hv'; nlinarith
    · have := mul_pos hμ h; nlinarith
  have hE : 0 < μ * ((Q 0 0).re * u ^ 2 + (Q 1 1).re * v ^ 2 + 2 * p - μ / 2 * (u ^ 2 + v ^ 2)) := by
    nlinarith
  have hE' := pos_of_mul_pos_right hE hμ.le
  linarith

theorem skew_one {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ m in atTop, ∀ i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C' := by
  obtain ⟨C, hC⟩ := hs.bdd
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 w).1
  have h11 : ∀ᶠ m in atTop, ‖ζ m w 1 1‖ < ‖z w‖ + 1 :=
    (hs.lim w).norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨2 * C + 2 * (‖z w‖ + 1), by positivity, ?_⟩
  filter_upwards [h11] with m hm i j
  obtain ⟨c1, c2, c3⟩ := hC m w
  have e : ∀ a b : Fin 2, (ζ m w - (ζ m w)ᴴ) a b = ζ m w a b - star (ζ m w b a) := by
    intro a b; simp [conjTranspose_apply]
  have hz : 0 ≤ ‖z w‖ + 1 := by positivity
  rw [e]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [Complex.star_def, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  · have := norm_sub_le (ζ m w 0 1) (star (ζ m w 1 0))
    rw [norm_star] at this
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    linarith
  · have := norm_sub_le (ζ m w 1 0) (star (ζ m w 0 1))
    rw [norm_star] at this
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    linarith
  · have := norm_sub_le (ζ m w 1 1) (star (ζ m w 1 1))
    rw [norm_star] at this
    simp only [Fin.isValue, Fin.mk_one]
    linarith

theorem regB : StandardSequenceRegion F := by
  intro ζ δ hζ
  cases δ with
  | none =>
    have hs : IsSiegelStandardSeq ζ := hζ
    obtain ⟨C, hC⟩ := hs.bdd
    refine ⟨1, C, one_pos, ?_⟩
    filter_upwards [Filter.eventually_all.2 (fun w => hs.top w 1)] with m hm w
    exact ⟨(hm w).posSemidef, fun i j => hC m w i j⟩
  | some z =>
    have hs : IsKlingenStandardSeq ζ z := hζ
    choose C' hC'0 hC' using fun w => skew_one hs w
    have hμ : ∀ w, 0 < -(z w).re := fun w => by have := hs.neg w; linarith
    have hS0 : 0 < 1 + ∑ w, 2 / (-(z w).re) := by
      have := Finset.sum_nonneg (fun w (_ : w ∈ Finset.univ) => (div_pos two_pos (hμ w)).le)
      linarith
    have hcw : ∀ w, (1 + ∑ w, 2 / (-(z w).re))⁻¹ ≤ -(z w).re / 2 := by
      intro w
      have hS : 2 / (-(z w).re) ≤ 1 + ∑ w, 2 / (-(z w).re) := by
        have := Finset.single_le_sum (f := fun w => 2 / (-(z w).re))
          (fun w _ => (div_pos two_pos (hμ w)).le) (Finset.mem_univ w)
        linarith
      calc (1 + ∑ w, 2 / (-(z w).re))⁻¹ ≤ (2 / (-(z w).re))⁻¹ := inv_anti₀ (div_pos two_pos (hμ w)) hS
        _ = -(z w).re / 2 := by rw [inv_div]
    refine ⟨(1 + ∑ w, 2 / (-(z w).re))⁻¹, ∑ w, C' w, inv_pos.2 hS0, ?_⟩
    filter_upwards [Filter.eventually_all.2 (fun w => reg_one hs w _ (hcw w)),
      Filter.eventually_all.2 hC'] with m h1 h2 w
    exact ⟨(h1 w).posSemidef, fun i j => (h2 w i j).trans
      (Finset.single_le_sum (f := C') (fun w _ => hC'0 w) (Finset.mem_univ w))⟩

end UniformisedCompactification.EisensteinNonvanishing

namespace UniformisedCompactification
theorem nzA {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F)
    (h4 : TermsDominateBasePoint F) (hG : EisensteinNonvanishing.BoundaryPlaneGeometry F) : TNz F :=
  EisensteinNonvanishing.nonvanishing_of_boundaryLimitData (EisensteinNonvanishing.boundaryData_of_geometry h1 h2 h4 EisensteinNonvanishing.regB hG)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def TermLim (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ M : Matrix RankFourIndex (Fin 2) F, IsSemi M → ∀ k : ℕ, 0 < k → ∀ g : GL RankFourIndex F, IsUni g →
    ∃ ℓ : BoundaryDatum F → ℂ, (∀ ζ δ, IsStandardSeq ζ δ →
        Tendsto (fun m => ((planeFramePairing₂ M (actF g.val (standardFrame₂ (ζ m)))) ^ k)⁻¹) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → cuspSubspace₂ g δ.isSome ≤ spanL M

def BoundaryDominantTerm (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ∃ L, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g δ.isSome ∧ ∃ q₀ : Γ ⧸ subspaceStabilizer Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame₂ (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖

theorem boundaryPlaneGeometry_of_dominantTerm (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (hT : TermLim F) (hU : BoundaryDominantTerm F) : BoundaryPlaneGeometry F := by
  intro Γ Λ n hA g hg ζ δ hζ
  obtain ⟨L, hL, hrad, q₀, hq⟩ := hU Γ Λ n hA g hg ζ δ hζ
  have hlim : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), ∃ tq : ℂ,
      Tendsto (fun m => (termA Γ L (actF g.val (standardFrame₂ (ζ m))) q)⁻¹) atTop (𝓝 tq) := by
    intro q
    obtain ⟨ℓ, hℓ, -⟩ := hT _ (semi_act hL (hA.uni _ q.out.2)) 1 one_pos g hg
    exact ⟨ℓ δ, by simpa [termA] using hℓ ζ δ hζ⟩
  choose t ht using hlim
  obtain ⟨h0, hmax⟩ := hq t ht
  have hnz : ∀ m q, termA Γ L (actF g.val (standardFrame₂ (ζ m))) q ≠ 0 := fun m q =>
    (term_ne_zero_and_summable_inv_pow h1 h2 hA hL (MajorantStandardSequence.act_neg hg (MajorantStandardSequence.std_neg (MajorantStandardSequence.std_dom hζ m))) 14
      ⟨by decide, by norm_num⟩).1 q
  refine ⟨L, hL, hrad, fun q => (t q)⁻¹, {q | t q ≠ 0}, q₀, h0, fun q hq => ⟨inv_ne_zero hq, ?_⟩,
    fun q hq => ?_, fun q hq hne => ?_⟩
  · simpa using (ht q).inv₀ hq
  · have htq : t q = 0 := by simpa using hq
    have h3 : Tendsto (fun m => ‖(termA Γ L (actF g.val (standardFrame₂ (ζ m))) q)⁻¹‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have := (ht q).norm; rwa [htq, norm_zero] at this
      · exact norm_pos_iff.2 (inv_ne_zero (hnz m q))
    have h4 := h3.inv_tendsto_nhdsGT_zero
    refine h4.congr fun m => ?_
    simp only [Pi.inv_apply, norm_inv, inv_inv]
  · have hq' : t q ≠ 0 := hq
    rw [norm_inv, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.2 hq') (hmax q hne)

end UniformisedCompactification.EisensteinNonvanishing

namespace UniformisedCompactification
theorem nonvanishing_of_boundaryDominantTerm {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F)
    (h4 : TermsDominateBasePoint F) (hT : EisensteinNonvanishing.TermLim F) (hU : EisensteinNonvanishing.BoundaryDominantTerm F) : TNz F :=
  nzA h1 h2 h4 (EisensteinNonvanishing.boundaryPlaneGeometry_of_dominantTerm h1 h2 hT hU)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def standardIsotropicPlane₂ (F : Type) [Field F] : Matrix RankFourIndex (Fin 2) F := Matrix.of fun i j => if i = Sum.inl j then 1 else 0

theorem standardIsotropicPlane_col₂ (j : Fin 2) : (standardIsotropicPlane₂ F).col j = Pi.single (Sum.inl j) 1 := by
  ext i; simp [Matrix.col, standardIsotropicPlane₂, Pi.single_apply]

theorem standardIsotropicPlane_isotropic : ((standardIsotropicPlane₂ F).map (cmConj F))ᵀ * Sfm F * standardIsotropicPlane₂ F = 0 := by
  ext a b
  simp [standardIsotropicPlane₂, Sfm, Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type]

theorem standardIsotropicPlane_isotropic_place (w : InfinitePlace F) :
    ((standardIsotropicPlane₂ F).map w.embedding)ᴴ * Sfm ℂ * (standardIsotropicPlane₂ F).map w.embedding = 0 := by
  ext a b
  simp [standardIsotropicPlane₂, Sfm, Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type, conjTranspose_apply]

theorem standardIsotropicPlane_semidefinite₂ : IsSemi (standardIsotropicPlane₂ F) := by
  refine ⟨fun v v' h => ?_, fun w => ?_⟩
  · funext j
    have := congrFun h (Sum.inl j)
    simpa [standardIsotropicPlane₂, mulVec, dotProduct] using this
  · rw [standardIsotropicPlane_isotropic_place]; exact PosSemidef.zero

theorem columnSpan_mul₂ (A : Matrix RankFourIndex RankFourIndex F) (M : Matrix RankFourIndex (Fin 2) F) :
    spanL (A * M) = (spanL M).map A.mulVecLin := by
  simp [spanL, Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem columnSpan_standardIsotropicPlane₂ : spanL (standardIsotropicPlane₂ F) = standardIsotropicSubspace₂ F false := by
  rw [spanL, Matrix.range_mulVecLin, standardIsotropicSubspace₂]
  simp only [Bool.false_eq_true, if_false]
  congr 1
  ext v
  simp [standardIsotropicPlane_col₂, Fin.exists_fin_two, eq_comm]

theorem columnSpan_mul_standardIsotropicPlane (g : GL RankFourIndex F) : spanL (g.val * standardIsotropicPlane₂ F) = cuspSubspace₂ g false := by
  rw [columnSpan_mul₂, columnSpan_standardIsotropicPlane₂, cuspSubspace₂]

theorem rad_cusp {g : GL RankFourIndex F} (hg : IsUni g) : planeRadical₂ (g.val * standardIsotropicPlane₂ F) = cuspSubspace₂ g false := by
  have hf : (((g.val * standardIsotropicPlane₂ F).map (cmConj F))ᵀ * Sfm F * (g.val * standardIsotropicPlane₂ F)) = 0 := by
    have hg' : (g.val.map (cmConj F))ᵀ * Sfm F * g.val = Sfm F := hg
    rw [Matrix.map_mul, transpose_mul]
    calc ((standardIsotropicPlane₂ F).map (cmConj F))ᵀ * (g.val.map (cmConj F))ᵀ * Sfm F * (g.val * standardIsotropicPlane₂ F) =
        ((standardIsotropicPlane₂ F).map (cmConj F))ᵀ * ((g.val.map (cmConj F))ᵀ * Sfm F * g.val) * standardIsotropicPlane₂ F := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hg', standardIsotropicPlane_isotropic]
  rw [planeRadical₂, hf, ← columnSpan_mul_standardIsotropicPlane g]
  simp [spanL]

theorem pair_bas (ζ : PlacewiseMatrixTwo F) : planeFramePairing₂ (standardIsotropicPlane₂ F) (standardFrame₂ ζ) = 1 := by
  unfold planeFramePairing₂
  refine Finset.prod_eq_one fun w _ => ?_
  have e : fromCols ((standardIsotropicPlane₂ F).map w.embedding) (standardFrame₂ ζ w) = fromBlocks 1 (ζ w) 0 1 := by
    ext (i | i) (j | j) <;> simp [standardIsotropicPlane₂, standardFrame₂, fromCols, fromBlocks, Matrix.one_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]
  rw [e, det_fromBlocks_zero₂₁]; simp

theorem prodEmbeddings_ne (g : GL RankFourIndex F) : prodEmbeddings g.val.det ≠ 0 := by
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  exact Finset.prod_ne_zero_iff.2 fun w _ => (map_ne_zero _).2 hd

end UniformisedCompactification.EisensteinNonvanishing
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def KlingenDominantTerm (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g →
    ∀ (ζ : ℕ → PlacewiseMatrixTwo F) (z : InfinitePlace F → ℂ), IsKlingenStandardSeq ζ z →
    ∃ L, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g true ∧ ∃ q₀ : Γ ⧸ subspaceStabilizer Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame₂ (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖

theorem stab_of_map {W : Submodule F (RankFourIndex → F)} (γ : GL RankFourIndex F) (heq : W = W.map γ.val.mulVecLin)
    (v : RankFourIndex → F) : γ.val *ᵥ v ∈ W ↔ v ∈ W := by
  constructor
  · intro hv
    rw [heq] at hv
    obtain ⟨u, hu, huv⟩ := Submodule.mem_map.1 hv
    simp only [Matrix.mulVecLin_apply] at huv
    have : u = v := by
      have := congrArg (fun x => (γ⁻¹).val *ᵥ x) huv
      simpa [Matrix.mulVec_mulVec, Units.inv_mul] using this
    rw [← this]; exact hu
  · intro hv
    rw [heq]; exact Submodule.mem_map_of_mem hv

theorem siegel (hT : TermLim F) (h5 : TermsCosetInvariant F) {Γ : Subgroup (GL RankFourIndex F)} {Λ n} (hA : Arith Γ Λ n)
    {g : GL RankFourIndex F} (hg : IsUni g) {ζ : ℕ → PlacewiseMatrixTwo F} (hs : IsSiegelStandardSeq ζ) :
    ∃ L, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g false ∧ ∃ q₀ : Γ ⧸ subspaceStabilizer Γ (spanL L),
      ∀ t : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℂ,
        (∀ q, Tendsto (fun m => (termA Γ L (actF g.val (standardFrame₂ (ζ m))) q)⁻¹) atTop (𝓝 (t q))) →
        t q₀ ≠ 0 ∧ ∀ q, q ≠ q₀ → ‖t q‖ < ‖t q₀‖ := by
  have hL : IsSemi (g.val * standardIsotropicPlane₂ F) := semi_act standardIsotropicPlane_semidefinite₂ hg
  refine ⟨g.val * standardIsotropicPlane₂ F, hL, rad_cusp hg, (QuotientGroup.mk 1 : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * standardIsotropicPlane₂ F))),
    fun t ht => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabilizer Γ (spanL (g.val * standardIsotropicPlane₂ F))) (1 : Γ)
  have hnorm : ∀ m, ‖termA Γ (g.val * standardIsotropicPlane₂ F) (actF g.val (standardFrame₂ (ζ m)))
      (QuotientGroup.mk 1 : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * standardIsotropicPlane₂ F)))‖ = ‖prodEmbeddings g.val.det‖ := by
    intro m
    have e5 := (h5 Γ Λ n hA _ hL 14 ⟨by decide, by norm_num⟩).1 1 h h.2 (actF g.val (standardFrame₂ (ζ m)))
    have e7 : planeFramePairing₂ (g.val * standardIsotropicPlane₂ F) (actF g.val (standardFrame₂ (ζ m))) = prodEmbeddings g.val.det := by
      rw [pair_act, pair_bas, mul_one]
    have e6 : termA Γ (g.val * standardIsotropicPlane₂ F) (actF g.val (standardFrame₂ (ζ m)))
        (QuotientGroup.mk 1 : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * standardIsotropicPlane₂ F))) ^ 14 = prodEmbeddings g.val.det ^ 14 := by
      unfold termA; rw [hh, ← e7]; simpa using e5
    have := congrArg norm e6
    rw [norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
  have ht0 : ‖t (QuotientGroup.mk 1)‖ = ‖prodEmbeddings g.val.det‖⁻¹ := by
    have h1 := (ht (QuotientGroup.mk 1)).norm
    have h2 : (fun m => ‖(termA Γ (g.val * standardIsotropicPlane₂ F) (actF g.val (standardFrame₂ (ζ m)))
        (QuotientGroup.mk 1 : Γ ⧸ subspaceStabilizer Γ (spanL (g.val * standardIsotropicPlane₂ F))))⁻¹‖) =
        fun _ => ‖prodEmbeddings g.val.det‖⁻¹ := by
      funext m; rw [norm_inv, hnorm]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hN : 0 < ‖prodEmbeddings g.val.det‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (prodEmbeddings_ne g))
  refine ⟨fun h0 => by rw [h0, norm_zero] at ht0; linarith, fun q hq => ?_⟩
  rw [ht0]
  suffices t q = 0 by rw [this, norm_zero]; exact hN
  obtain ⟨ℓ, hℓ, hℓc⟩ := hT _ (semi_act hL (hA.uni _ q.out.2)) 1 one_pos g hg
  have htq : t q = ℓ none := tendsto_nhds_unique (ht q) (by simpa [termA] using hℓ ζ none hs)
  rw [htq]
  by_contra hne
  have hle : cuspSubspace₂ g false ≤ spanL (q.out.1.val * (g.val * standardIsotropicPlane₂ F)) := hℓc none hne
  rw [columnSpan_mul₂, ← columnSpan_mul_standardIsotropicPlane g] at hle
  have heq := Submodule.eq_of_le_of_finrank_le hle (Submodule.finrank_map_le _ _)
  have hmem : q.out ∈ subspaceStabilizer Γ (spanL (g.val * standardIsotropicPlane₂ F)) := by
    show ∀ v, q.out.1.val *ᵥ v ∈ spanL (g.val * standardIsotropicPlane₂ F) ↔ v ∈ spanL (g.val * standardIsotropicPlane₂ F)
    exact stab_of_map q.out.1 heq
  apply hq
  rw [← QuotientGroup.out_eq' q]
  exact QuotientGroup.eq.2 (by simpa using hmem)

theorem boundaryDominantTerm_of_klingen (hT : TermLim F) (h5 : TermsCosetInvariant F) (hK : KlingenDominantTerm F) : BoundaryDominantTerm F := by
  intro Γ Λ n hA g hg ζ δ hζ
  cases δ with
  | none => exact siegel hT h5 hA hg hζ
  | some z => exact hK Γ Λ n hA g hg ζ z hζ

end UniformisedCompactification.EisensteinNonvanishing

namespace UniformisedCompactification
theorem nonvanishing_of_klingenDominantTerm {F : Type} [Field F] [NumberField F] [IsCMField F] (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F)
    (h4 : TermsDominateBasePoint F) (h5 : TermsCosetInvariant F) (hT : EisensteinNonvanishing.TermLim F) (hK : EisensteinNonvanishing.KlingenDominantTerm F) : TNz F :=
  nonvanishing_of_boundaryDominantTerm h1 h2 h4 hT (EisensteinNonvanishing.boundaryDominantTerm_of_klingen hT h5 hK)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def dhL (L : Matrix RankFourIndex (Fin 2) F) : ℝ :=
  ∏ w : InfinitePlace F, ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).det.re

def nuL (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) : ℝ := ‖planeFramePairing₂ L Z‖ ^ 2 / (dhL L * petF Z)

theorem planeGramDet_unitary_mul (L : Matrix RankFourIndex (Fin 2) F) {γ : GL RankFourIndex F} (hγ : IsUni γ) : dhL (γ.val * L) = dhL L := by
  unfold dhL
  refine Finset.prod_congr rfl fun w _ => ?_
  have e1 : ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding =
      (L.map w.embedding)ᴴ * ((γ.val.map w.embedding)ᴴ * Sfm ℂ * γ.val.map w.embedding) *
        L.map w.embedding := by
    rw [Matrix.map_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e1, MajorantStandardSequence.uni_place hγ w]

theorem sq_term (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) (h : dhL L * petF Z ≠ 0) :
    ‖planeFramePairing₂ L Z‖ ^ 2 = dhL L * petF Z * nuL L Z := by
  unfold nuL; rw [mul_div_assoc']; exact (mul_div_cancel_left₀ _ h).symm

theorem stab_fac {L : Matrix RankFourIndex (Fin 2) F} {σ : GL RankFourIndex F}
    (hσ : ∀ v, σ.val *ᵥ v ∈ spanL L ↔ v ∈ spanL L) : ∃ h : Matrix (Fin 2) (Fin 2) F, σ.val * L = L * h := by
  have hm : ∀ j : Fin 2, ∃ x : Fin 2 → F, L *ᵥ x = σ.val *ᵥ (L *ᵥ Pi.single j 1) := by
    intro j
    have := (hσ (L *ᵥ Pi.single j 1)).2 ⟨Pi.single j 1, rfl⟩
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx⟩
  choose x hx using hm
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  ext i j
  have := congrFun (hx j) i
  rw [Matrix.mulVec_mulVec] at this
  simp only [mulVec_single_one] at this
  simpa [mul_apply, mulVec, dotProduct, col] using this.symm

theorem cols_rmul (A Z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols (A * h) Z = fromCols A Z * fromBlocks h 0 0 1 := by
  ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]

theorem pair_rmul (L : Matrix RankFourIndex (Fin 2) F) (h : Matrix (Fin 2) (Fin 2) F) (Z : Frame₃ F) :
    planeFramePairing₂ (L * h) Z = planeFramePairing₂ L Z * ∏ w : InfinitePlace F, (h.map w.embedding).det := by
  simp only [planeFramePairing₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, cols_rmul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem planeGramDet_mul_right (L : Matrix RankFourIndex (Fin 2) F) (h : Matrix (Fin 2) (Fin 2) F) :
    dhL (L * h) = dhL L * ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ ^ 2 := by
  simp only [dhL, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  set m := (L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding
  set d := (h.map w.embedding).det
  have e1 : ((L * h).map w.embedding)ᴴ * Sfm ℂ * (L * h).map w.embedding =
      (h.map w.embedding)ᴴ * m * h.map w.embedding := by
    rw [Matrix.map_mul, conjTranspose_mul]
    simp only [m, Matrix.mul_assoc]
  rw [e1, det_mul, det_mul, det_conjTranspose]
  have e2 : star d * m.det * d = m.det * (d * (starRingEnd ℂ) d) := by
    rw [show star d = (starRingEnd ℂ) d from rfl]; ring
  rw [e2, Complex.mul_conj, Complex.mul_re, Complex.sq_norm]
  simp

theorem nu_stab {L : Matrix RankFourIndex (Fin 2) F} {σ : GL RankFourIndex F} (hu : IsUni σ)
    (hσ : ∀ v, σ.val *ᵥ v ∈ spanL L ↔ v ∈ spanL L) (hd : dhL L ≠ 0) (Z : Frame₃ F) :
    ‖planeFramePairing₂ (σ.val * L) Z‖ = ‖planeFramePairing₂ L Z‖ := by
  obtain ⟨h, hh⟩ := stab_fac hσ
  have h1 := planeGramDet_unitary_mul L hu
  rw [hh, planeGramDet_mul_right] at h1
  have hc : ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ ^ 2 = 1 := by
    have := mul_left_cancel₀ hd (h1.trans (mul_one _).symm)
    exact this
  rw [hh, pair_rmul, norm_mul, norm_prod]
  have hx : (∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact hc
  have hn : 0 ≤ ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ :=
    Finset.prod_nonneg fun w _ => norm_nonneg _
  have : ∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ = 1 := by
    nlinarith [sq_nonneg (∏ w : InfinitePlace F, ‖(h.map w.embedding).det‖ - 1)]
  rw [this, mul_one]

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes
open UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def NuGe (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F), IsSemi L → 0 < dhL L → IsNeg Z → 1 ≤ nuL L Z
def RationalPlaneWeakApproximation₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ Z : Frame₃ F, IsNeg Z → ∀ ε : ℝ, 0 < ε → ∃ L, IsSemi L ∧ 0 < dhL L ∧ nuL L Z < 1 + ε
def PdI (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ Z : Frame₃ F, IsNeg Z → ∃ δ : ℝ, 0 < δ ∧
    ∀ L, IsSemi L → 0 < dhL L → ∀ γ ∈ Γ, nuL L Z < 1 + δ → nuL (γ.val * L) Z < 1 + δ → γ = 1
def PdS (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ Z Z' : Frame₃ F, IsNeg Z → IsNeg Z' →
    (¬ ∃ γ ∈ Γ, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ.val Z) h) → ∃ δ : ℝ, 0 < δ ∧
    ∀ L, IsSemi L → 0 < dhL L → nuL L Z' < 1 + δ → ∀ γ ∈ Γ, 1 + δ ≤ nuL (γ.val * L) Z

def cosetOne (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) : Γ ⧸ subspaceStabilizer Γ (spanL L) :=
  QuotientGroup.mk 1

theorem out_stab (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) :
    (cosetOne Γ L).out ∈ subspaceStabilizer Γ (spanL L) := by
  have h : (QuotientGroup.mk (cosetOne Γ L).out : Γ ⧸ subspaceStabilizer Γ (spanL L)) = QuotientGroup.mk 1 :=
    QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.1 h
  simpa using h2

theorem term_one {Γ : Subgroup (GL RankFourIndex F)} {Λ n} (hA : Arith Γ Λ n) {L : Matrix RankFourIndex (Fin 2) F}
    (hd : dhL L ≠ 0) (Z : Frame₃ F) : ‖termA Γ L Z (cosetOne Γ L)‖ = ‖planeFramePairing₂ L Z‖ :=
  nu_stab (hA.uni _ (cosetOne Γ L).out.2) (out_stab Γ L) hd Z

theorem term_sq {Γ : Subgroup (GL RankFourIndex F)} {Λ n} (hA : Arith Γ Λ n) {L : Matrix RankFourIndex (Fin 2) F}
    {Z : Frame₃ F} (h : dhL L * petF Z ≠ 0) (q : Γ ⧸ subspaceStabilizer Γ (spanL L)) :
    ‖termA Γ L Z q‖ ^ 2 = dhL L * petF Z * nuL (q.out.1.val * L) Z := by
  have hu := planeGramDet_unitary_mul L (hA.uni _ q.out.2)
  have := sq_term (q.out.1.val * L) Z (by rwa [hu])
  rw [hu] at this
  exact this

theorem out_ne {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} {q : Γ ⧸ subspaceStabilizer Γ (spanL L)}
    (hq : q ≠ cosetOne Γ L) : q.out.1 ≠ 1 := by
  intro h
  apply hq
  have h1 : q.out = 1 := Subtype.ext h
  have h2 : (QuotientGroup.mk q.out : Γ ⧸ subspaceStabilizer Γ (spanL L)) = q := QuotientGroup.out_eq' _
  rw [← h2, h1]; rfl

theorem uniq {Γ : Subgroup (GL RankFourIndex F)} {Λ n} (hA : Arith Γ Λ n) {L : Matrix RankFourIndex (Fin 2) F}
    {Z : Frame₃ F} (hZ : IsNeg Z) (hL : IsSemi L) (hd : 0 < dhL L) {δ : ℝ} (hlt : nuL L Z < 1 + δ)
    (hP : ∀ L, IsSemi L → 0 < dhL L → ∀ γ ∈ Γ, nuL L Z < 1 + δ → nuL (γ.val * L) Z < 1 + δ → γ = 1)
    (q : Γ ⧸ subspaceStabilizer Γ (spanL L)) (hq : q ≠ cosetOne Γ L) :
    ‖termA Γ L Z (cosetOne Γ L)‖ < ‖termA Γ L Z q‖ := by
  have hp := peterssonFactor_pos_of_neg_frame₂ hZ
  have hne : dhL L * petF Z ≠ 0 := (mul_pos hd hp).ne'
  have h1 : nuL L Z < nuL (q.out.1.val * L) Z := by
    by_contra h
    exact out_ne hq (hP L hL hd _ q.out.2 hlt (lt_of_le_of_lt (not_lt.1 h) hlt))
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [term_one hA hd.ne', term_sq hA hne, sq_term L Z hne]
  exact mul_lt_mul_of_pos_left h1 (mul_pos hd hp)

theorem interiorPlaneGeometry_of_weakApproximation (h1 : NuGe F) (h2 : RationalPlaneWeakApproximation₂ F) (h3 : PdI F) (h4 : PdS F) : InteriorPlaneGeometry F := by
  intro Γ Λ n hA Z hZ
  obtain ⟨δ, hδ, hP⟩ := h3 Γ Λ n hA Z hZ
  refine ⟨?_, fun Z' hZ' hne => ?_⟩
  · obtain ⟨L, hL, hd, hlt⟩ := h2 Z hZ δ hδ
    exact ⟨L, hL, cosetOne Γ L, uniq hA hZ hL hd hlt hP⟩
  obtain ⟨δ', hδ', hP'⟩ := h3 Γ Λ n hA Z' hZ'
  obtain ⟨d, hdp, hS⟩ := h4 Γ Λ n hA Z Z' hZ hZ' hne
  set ε : ℝ := min d 1 / 3 with hε
  have hε0 : 0 < ε := div_pos (lt_min hdp one_pos) (by norm_num)
  have hε1 : ε ≤ d / 3 := by have := min_le_left d 1; rw [hε]; linarith
  have hε2 : ε ≤ 1 / 3 := by have := min_le_right d 1; rw [hε]; linarith
  obtain ⟨L, hL, hd, hlt⟩ := h2 Z hZ (min δ ε) (lt_min hδ hε0)
  obtain ⟨L', hL', hd', hlt'⟩ := h2 Z' hZ' (min δ' ε) (lt_min hδ' hε0)
  have a1 : nuL L Z < 1 + δ := lt_of_lt_of_le hlt (by have := min_le_left δ ε; linarith)
  have a2 : nuL L Z < 1 + ε := lt_of_lt_of_le hlt (by have := min_le_right δ ε; linarith)
  have b1 : nuL L' Z' < 1 + δ' := lt_of_lt_of_le hlt' (by have := min_le_left δ' ε; linarith)
  have b2 : nuL L' Z' < 1 + ε := lt_of_lt_of_le hlt' (by have := min_le_right δ' ε; linarith)
  have hp := peterssonFactor_pos_of_neg_frame₂ hZ
  have hp' := peterssonFactor_pos_of_neg_frame₂ hZ'
  set s : ℝ := Real.sqrt (petF Z * (1 + ε) / petF Z') with hs
  have hpos : 0 < petF Z * (1 + ε) / petF Z' := div_pos (mul_pos hp (by linarith)) hp'
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 * petF Z' = petF Z * (1 + ε) := by
    rw [hs, Real.sq_sqrt hpos.le]; field_simp
  refine ⟨L, L', hL, hL', cosetOne Γ L, cosetOne Γ L', s, hs0, uniq hA hZ hL hd a1 hP,
    uniq hA hZ' hL' hd' b1 hP', fun q => ?_, fun p => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hs0.le (norm_nonneg _)) ?_
    have hne : dhL L * petF Z ≠ 0 := (mul_pos hd hp).ne'
    have hne' : dhL L * petF Z' ≠ 0 := (mul_pos hd hp').ne'
    have hu := planeGramDet_unitary_mul L (hA.uni _ q.out.2)
    have hge := h1 _ Z' (semi_act hL (hA.uni _ q.out.2)) (by rw [hu]; exact hd) hZ'
    rw [term_one hA hd.ne', mul_pow, term_sq hA hne', sq_term L Z hne]
    have e : s ^ 2 * (dhL L * petF Z' * nuL (q.out.1.val * L) Z') =
        dhL L * petF Z * ((1 + ε) * nuL (q.out.1.val * L) Z') := by
      calc _ = dhL L * (s ^ 2 * petF Z') * nuL (q.out.1.val * L) Z' := by ring
        _ = _ := by rw [hs2]; ring
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos hd hp)
    nlinarith
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have hne : dhL L' * petF Z ≠ 0 := (mul_pos hd' hp).ne'
    have hne' : dhL L' * petF Z' ≠ 0 := (mul_pos hd' hp').ne'
    have hge := hS L' hL' hd' (by linarith) _ p.out.2
    rw [mul_pow, term_one hA hd'.ne', term_sq hA hne, sq_term L' Z' hne']
    have e : s ^ 2 * (dhL L' * petF Z' * nuL L' Z') =
        dhL L' * petF Z * ((1 + ε) * nuL L' Z') := by
      calc _ = dhL L' * (s ^ 2 * petF Z') * nuL L' Z' := by ring
        _ = _ := by rw [hs2]; ring
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ (mul_pos hd' hp)
    have : (1 + ε) * nuL L' Z' < (1 + ε) * (1 + ε) :=
      mul_lt_mul_of_pos_left b2 (by linarith)
    nlinarith

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes

structure IsOrthonormalFramePair (p z : Matrix RankFourIndex (Fin 2) ℂ) : Prop where
  pp : pᴴ * Sfm ℂ * p = 1
  formSelfEqNegOne : zᴴ * Sfm ℂ * z = -1
  pz : pᴴ * Sfm ℂ * z = 0

theorem splitForm_selfAdjoint : (Sfm ℂ)ᴴ = Sfm ℂ := by
  ext (i | i) (j | j) <;> simp [Sfm, one_apply, eq_comm]

theorem splitForm_mul_fromRows₃ (c d : Matrix (Fin 2) (Fin 2) ℂ) : Sfm ℂ * fromRows c d = fromRows d c := by
  ext (i | i) j <;> simp [Sfm, mul_apply, Fintype.sum_sum_type, one_apply]

theorem form_rows (a b c d : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromRows a b)ᴴ * Sfm ℂ * fromRows c d = aᴴ * d + bᴴ * c := by
  rw [Matrix.mul_assoc, splitForm_mul_fromRows₃]
  ext i j
  simp [mul_apply, Fintype.sum_sum_type]

theorem form_mul (x y : Matrix RankFourIndex (Fin 2) ℂ) (b c : Matrix (Fin 2) (Fin 2) ℂ) :
    (x * b)ᴴ * Sfm ℂ * (y * c) = bᴴ * (xᴴ * Sfm ℂ * y) * c := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem pos_factor {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, Q = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  exact ⟨B, hB⟩

theorem low_det {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    (z.toRows₂).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hz2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hz.dotProduct_mulVec_pos hv
  have e : z = fromRows z.toRows₁ z.toRows₂ := (fromRows_toRows z).symm
  have h2 : (zᴴ * Sfm ℂ * z) *ᵥ v = (z.toRows₂)ᴴ *ᵥ (z.toRows₁ *ᵥ v) := by
    conv_lhs => rw [e, form_rows]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz2, mulVec_zero, zero_add]
  rw [Matrix.neg_mulVec, h2, dotProduct_neg, Matrix.dotProduct_mulVec, ← star_mulVec] at h1
  rw [hz2] at h1
  simp at h1

theorem adapt {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ (p : Matrix RankFourIndex (Fin 2) ℂ) (k : Matrix (Fin 2) (Fin 2) ℂ), k.det ≠ 0 ∧ IsOrthonormalFramePair p (z * k) := by
  set z₁ := z.toRows₁
  set z₂ := z.toRows₂
  have hd : z₂.det ≠ 0 := low_det hz
  have hu : IsUnit z₂.det := isUnit_iff_ne_zero.mpr hd
  set ζ := z₁ * z₂⁻¹ with hζ
  have e1 : z * z₂⁻¹ = fromRows ζ 1 := by
    conv_lhs => rw [← fromRows_toRows z]
    rw [fromRows_mul, Matrix.mul_nonsing_inv _ hu]
  have hinj : Function.Injective (z₂⁻¹).mulVec := by
    intro a b hab
    have := congrArg (fun x => z₂ *ᵥ x) hab
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at this
    exact this
  have hQ : (-(ζ + ζᴴ)).PosDef := by
    have := hz.conjTranspose_mul_mul_same hinj
    have e2 : (z₂⁻¹)ᴴ * (-(zᴴ * Sfm ℂ * z)) * z₂⁻¹ = -(ζ + ζᴴ) := by
      have : (z₂⁻¹)ᴴ * (zᴴ * Sfm ℂ * z) * z₂⁻¹ = ζᴴ * 1 + 1ᴴ * ζ := by
        rw [← form_rows, ← e1, form_mul]
      rw [Matrix.mul_neg, Matrix.neg_mul, this]
      simp [add_comm]
    rwa [e2] at this
  obtain ⟨B, hB⟩ := pos_factor hQ
  have hBd : B.det ≠ 0 := by
    intro h0
    have := hQ.det_pos
    rw [hB, det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBd
  have e3 : (B⁻¹)ᴴ * Bᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hBu, conjTranspose_one]
  have e4 : (B⁻¹)ᴴ * (Bᴴ * B) * B⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, e3, Matrix.one_mul, Matrix.mul_nonsing_inv _ hBu]
  refine ⟨fromRows (-ζᴴ) 1 * B⁻¹, z₂⁻¹ * B⁻¹, ?_, ?_⟩
  · rw [det_mul]
    exact mul_ne_zero (by simpa [Matrix.det_nonsing_inv] using hd) (by simpa [Matrix.det_nonsing_inv] using hBd)
  have e5 : z * (z₂⁻¹ * B⁻¹) = fromRows ζ 1 * B⁻¹ := by rw [← Matrix.mul_assoc, e1]
  rw [e5]
  refine ⟨?_, ?_, ?_⟩
  · rw [form_mul, form_rows]
    have : (-ζᴴ)ᴴ * 1 + 1ᴴ * (-ζᴴ) = Bᴴ * B := by
      rw [← hB]; simp [add_comm, neg_add_rev]
    rw [this, e4]
  · rw [form_mul, form_rows]
    have : ζᴴ * 1 + 1ᴴ * ζ = -(Bᴴ * B) := by
      rw [← hB]; simp [add_comm]
    rw [this, Matrix.mul_neg, Matrix.neg_mul, e4]
  · rw [form_mul, form_rows]
    have : (-ζᴴ)ᴴ * 1 + 1ᴴ * ζ = 0 := by simp
    rw [this]; simp

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes

def nuW (l z : Matrix RankFourIndex (Fin 2) ℂ) : ℝ :=
  ‖(fromCols l z).det‖ ^ 2 / ((lᴴ * Sfm ℂ * l).det.re * (-(zᴴ * Sfm ℂ * z)).det.re)

theorem IsOrthonormalFramePair.zp {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) : zᴴ * Sfm ℂ * p = 0 := by
  have := congrArg conjTranspose h.pz
  simpa [conjTranspose_mul, splitForm_selfAdjoint, Matrix.mul_assoc] using this

theorem IsOrthonormalFramePair.res {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) (l : Matrix RankFourIndex (Fin 2) ℂ) :
    l = p * (pᴴ * Sfm ℂ * l) + z * (-(zᴴ * Sfm ℂ * l)) := by
  have e1 : fromRows (pᴴ * Sfm ℂ) (zᴴ * Sfm ℂ) * fromCols p (-z) = 1 := by
    rw [fromRows_mul_fromCols, Matrix.mul_neg, Matrix.mul_neg, h.pp, h.pz, h.zp, h.formSelfEqNegOne]
    simp
  have e2 := mul_eq_one_comm.mp e1
  rw [fromCols_mul_fromRows] at e2
  have e3 : (p * (pᴴ * Sfm ℂ) + -z * (zᴴ * Sfm ℂ)) * l = l := by rw [e2, Matrix.one_mul]
  rw [Matrix.add_mul] at e3
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg] at e3 ⊢
  exact e3.symm

theorem norm_det_splitForm₂ : ‖(Sfm ℂ).det‖ = 1 := by
  have e : Sfm ℂ * Sfm ℂ = 1 := by
    ext (i | i) (j | j) <;> simp [Sfm, mul_apply, Fintype.sum_sum_type, one_apply]
  have h := congrArg det e
  rw [det_mul, det_one] at h
  have h2 : ‖(Sfm ℂ).det‖ * ‖(Sfm ℂ).det‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg (Sfm ℂ).det, sq_nonneg (‖(Sfm ℂ).det‖ - 1)]

theorem IsOrthonormalFramePair.det_norm {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) : ‖(fromCols p z).det‖ = 1 := by
  have e : (fromCols p z)ᴴ * Sfm ℂ * fromCols p z = fromBlocks 1 0 0 (-1) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
      h.pp, h.pz, h.zp, h.formSelfEqNegOne]
  have h1 := congrArg det e
  rw [det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁, det_one, det_neg, det_one] at h1
  have h2 := congrArg norm h1
  simp only [norm_mul, norm_star, norm_det_splitForm₂] at h2
  simp at h2
  nlinarith [norm_nonneg (fromCols p z).det, sq_nonneg (‖(fromCols p z).det‖ - 1)]

theorem cols_block (p z : Matrix RankFourIndex (Fin 2) ℂ) (a d : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols (p * a + z * d) z = fromCols p z * fromBlocks a 0 d 1 := by
  ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]

theorem IsOrthonormalFramePair.form {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) (a d : Matrix (Fin 2) (Fin 2) ℂ) :
    (p * a + z * d)ᴴ * Sfm ℂ * (p * a + z * d) = aᴴ * a - dᴴ * d := by
  have e : (p * a + z * d)ᴴ * Sfm ℂ * (p * a + z * d) =
      (p * a)ᴴ * Sfm ℂ * (p * a) + (p * a)ᴴ * Sfm ℂ * (z * d) + (z * d)ᴴ * Sfm ℂ * (p * a) +
        (z * d)ᴴ * Sfm ℂ * (z * d) := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [e, form_mul, form_mul, form_mul, form_mul, h.pp, h.pz, h.zp, h.formSelfEqNegOne]
  simp [sub_eq_add_neg]

theorem form_det_re (m a : Matrix (Fin 2) (Fin 2) ℂ) :
    (aᴴ * m * a).det.re = ‖a.det‖ ^ 2 * m.det.re := by
  rw [det_mul, det_mul, det_conjTranspose]
  have e2 : star a.det * m.det * a.det = m.det * (a.det * (starRingEnd ℂ) a.det) := by
    rw [show star a.det = (starRingEnd ℂ) a.det from rfl]; ring
  rw [e2, Complex.mul_conj, Complex.mul_re, Complex.sq_norm]
  simp [mul_comm]

theorem inj_of_det {a : Matrix (Fin 2) (Fin 2) ℂ} (h : a.det ≠ 0) : Function.Injective a.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr h))

theorem place_main {p z l : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) (hl : (lᴴ * Sfm ℂ * l).PosDef) :
    ∃ a c : Matrix (Fin 2) (Fin 2) ℂ, a.det ≠ 0 ∧ l = (p + z * c) * a ∧ (1 - cᴴ * c).PosDef ∧
      nuW l z = ((1 - cᴴ * c).det.re)⁻¹ := by
  obtain ⟨a, d, hres⟩ : ∃ a d, l = p * a + z * d := ⟨_, _, h.res l⟩
  have hH : lᴴ * Sfm ℂ * l = aᴴ * a - dᴴ * d := by
    conv_lhs => rw [hres]
    exact h.form a d
  have had : a.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hav⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hl.dotProduct_mulVec_pos hv
    rw [hH, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hav, mulVec_zero, zero_sub,
      dotProduct_neg, Matrix.dotProduct_mulVec, ← star_mulVec] at h1
    have h2 := dotProduct_star_self_nonneg (d *ᵥ v)
    have h3 := add_pos_of_pos_of_nonneg h1 h2
    rw [neg_add_cancel] at h3
    exact lt_irrefl _ h3
  have hau : IsUnit a.det := isUnit_iff_ne_zero.mpr had
  have e1 : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul _ hau
  have e2 : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv _ hau
  have e3 : (a⁻¹)ᴴ * aᴴ = 1 := by rw [← conjTranspose_mul, e2, conjTranspose_one]
  have hinj : Function.Injective (a⁻¹).mulVec :=
    inj_of_det (by simpa [Matrix.det_nonsing_inv] using had)
  set c := d * a⁻¹ with hc
  have e4 : (a⁻¹)ᴴ * (lᴴ * Sfm ℂ * l) * a⁻¹ = 1 - cᴴ * c := by
    rw [hH, Matrix.mul_sub, Matrix.sub_mul, hc, conjTranspose_mul]
    congr 1
    · rw [← Matrix.mul_assoc, e3, Matrix.one_mul, e2]
    · simp only [Matrix.mul_assoc]
  have hX : (1 - cᴴ * c).PosDef := by
    rw [← e4]; exact hl.conjTranspose_mul_mul_same hinj
  have e5 : lᴴ * Sfm ℂ * l = aᴴ * (1 - cᴴ * c) * a := by
    rw [← e4]
    simp only [← Matrix.mul_assoc]
    rw [show aᴴ * (a⁻¹)ᴴ = 1 by rw [← conjTranspose_mul, e1, conjTranspose_one], Matrix.one_mul]
    rw [Matrix.mul_assoc _ a⁻¹ a, e1, Matrix.mul_one]
  refine ⟨a, c, had, ?_, hX, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc z c a, hc, Matrix.mul_assoc, e1, Matrix.mul_one]
    exact hres
  have e6 : (fromCols l z).det = (fromCols p z).det * a.det := by
    conv_lhs => rw [hres]
    rw [cols_block, det_mul, det_fromBlocks_zero₁₂, det_one, mul_one]
  have e7 : (-(zᴴ * Sfm ℂ * z)).det.re = 1 := by rw [h.formSelfEqNegOne]; simp
  have hD : 0 < (1 - cᴴ * c).det.re := by
    have := hX.det_pos
    exact (Complex.lt_def.1 this).1
  unfold nuW
  rw [e6, norm_mul, h.det_norm, e5, form_det_re, e7, one_mul, mul_one]
  have : ‖a.det‖ ≠ 0 := norm_ne_zero_iff.mpr had
  field_simp

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def sqSum (c : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ‖c 0 0‖ ^ 2 + ‖c 1 0‖ ^ 2 + ‖c 0 1‖ ^ 2 + ‖c 1 1‖ ^ 2

theorem tr_bound {c : Matrix (Fin 2) (Fin 2) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    0 < (1 - cᴴ * c).det.re ∧ (1 - cᴴ * c).det.re ≤ 1 - sqSum c / 2 := by
  have hD : 0 < (1 - cᴴ * c).det.re := (Complex.lt_def.1 hX.det_pos).1
  refine ⟨hD, ?_⟩
  set A := 1 - cᴴ * c with hA
  set x : ℝ := ‖c 0 0‖ ^ 2 + ‖c 1 0‖ ^ 2 with hx
  set y : ℝ := ‖c 0 1‖ ^ 2 + ‖c 1 1‖ ^ 2 with hy
  have a0 : A 0 0 = ((1 - x : ℝ) : ℂ) := by
    simp [hA, hx, mul_apply, Fin.sum_univ_two, Complex.conj_mul']
  have a1 : A 1 1 = ((1 - y : ℝ) : ℂ) := by
    simp [hA, hy, mul_apply, Fin.sum_univ_two, Complex.conj_mul']
  have p0 : 0 < 1 - x := by
    have := hX.diag_pos (i := 0)
    rw [a0] at this
    exact_mod_cast this
  have p1 : 0 < 1 - y := by
    have := hX.diag_pos (i := 1)
    rw [a1] at this
    exact_mod_cast this
  have e : A 1 0 = (starRingEnd ℂ) (A 0 1) := (hX.isHermitian.apply 1 0).symm
  have hdet : A.det.re = (1 - x) * (1 - y) - ‖A 0 1‖ ^ 2 := by
    rw [det_fin_two, a0, a1, e, Complex.mul_conj']
    simp [← Complex.ofReal_pow]
  have x0 : 0 ≤ x := by positivity
  have y0 : 0 ≤ y := by positivity
  have e2 : sqSum c = x + y := by simp only [sqSum, hx, hy]; ring
  rw [hdet, e2]
  nlinarith [sq_nonneg ‖A 0 1‖, mul_nonneg x0 p1.le, mul_nonneg y0 p0.le]

theorem nu_one {c : Matrix (Fin 2) (Fin 2) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    1 ≤ ((1 - cᴴ * c).det.re)⁻¹ := by
  obtain ⟨h0, h1⟩ := tr_bound hX
  have : 0 ≤ sqSum c := by unfold sqSum; positivity
  exact (one_le_inv₀ h0).2 (by linarith)

theorem c_small {c : Matrix (Fin 2) (Fin 2) ℂ} (hX : (1 - cᴴ * c).PosDef) :
    sqSum c ≤ 2 * (((1 - cᴴ * c).det.re)⁻¹ - 1) := by
  obtain ⟨h0, h1⟩ := tr_bound hX
  set D := (1 - cᴴ * c).det.re
  have hu : D * D⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have h2 : 0 ≤ D * (D⁻¹ - 2 + D) := by nlinarith [sq_nonneg (1 - D)]
  have h3 : 0 ≤ D⁻¹ - 2 + D := nonneg_of_mul_nonneg_right h2 h0
  linarith

theorem form_add (x₁ x₂ y₁ y₂ : Matrix RankFourIndex (Fin 2) ℂ) :
    (x₁ + x₂)ᴴ * Sfm ℂ * (y₁ + y₂) =
      x₁ᴴ * Sfm ℂ * y₁ + x₁ᴴ * Sfm ℂ * y₂ + x₂ᴴ * Sfm ℂ * y₁ + x₂ᴴ * Sfm ℂ * y₂ := by
  rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

theorem perp_orth {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) (c a : Matrix (Fin 2) (Fin 2) ℂ) :
    ((p + z * c) * a)ᴴ * Sfm ℂ * (z + p * cᴴ) = 0 := by
  have a1 : pᴴ * Sfm ℂ * (p * cᴴ) = cᴴ := by rw [← Matrix.mul_assoc, h.pp, Matrix.one_mul]
  have a2 : (z * c)ᴴ * Sfm ℂ * z = -cᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc cᴴ, Matrix.mul_assoc cᴴ, h.formSelfEqNegOne]
    simp
  have a3 : (z * c)ᴴ * Sfm ℂ * (p * cᴴ) = 0 := by rw [form_mul, h.zp]; simp
  have e : (p + z * c)ᴴ * Sfm ℂ * (z + p * cᴴ) = 0 := by
    rw [form_add, h.pz, a1, a2, a3]; simp
  rw [conjTranspose_mul, Matrix.mul_assoc aᴴ, Matrix.mul_assoc aᴴ, e]
  simp

theorem perp_neg {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) {c : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : (1 - cᴴ * c).PosDef) : (-((z + p * cᴴ)ᴴ * Sfm ℂ * (z + p * cᴴ))).PosDef := by
  have a1 : zᴴ * Sfm ℂ * (p * cᴴ) = 0 := by rw [← Matrix.mul_assoc, h.zp]; simp
  have a2 : (p * cᴴ)ᴴ * Sfm ℂ * z = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc cᴴᴴ, Matrix.mul_assoc cᴴᴴ, h.pz]
    simp
  have a3 : (p * cᴴ)ᴴ * Sfm ℂ * (p * cᴴ) = c * cᴴ := by rw [form_mul, h.pp]; simp
  have e : -((z + p * cᴴ)ᴴ * Sfm ℂ * (z + p * cᴴ)) = 1 - c * cᴴ := by
    rw [form_add, h.formSelfEqNegOne, a1, a2, a3]; simp [sub_eq_add_neg, add_comm]
  rw [e]
  set W := (1 - cᴴ * c)⁻¹ with hW
  have hu : IsUnit (1 - cᴴ * c).det := isUnit_iff_ne_zero.mpr (fun h0 => by
    have := hX.det_pos
    rw [h0] at this
    exact lt_irrefl _ this)
  have e1 : W * (1 - cᴴ * c) = 1 := Matrix.nonsing_inv_mul _ hu
  have hP : (1 + c * W * cᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hX.inv.posSemidef.mul_mul_conjTranspose_same c)
  have e2 : (1 + c * W * cᴴ) * (1 - c * cᴴ) = 1 := by
    have : (1 + c * W * cᴴ) * (1 - c * cᴴ) = 1 - c * cᴴ + c * (W * (1 - cᴴ * c)) * cᴴ := by
      noncomm_ring
    rw [this, e1]; simp
  rw [← Matrix.inv_eq_right_inv e2]
  exact hP.inv

theorem cols_rmul' (l z : Matrix RankFourIndex (Fin 2) ℂ) (k : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols l (z * k) = fromCols l z * fromBlocks 1 0 0 k := by
  ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]

theorem nu_chg (l z : Matrix RankFourIndex (Fin 2) ℂ) {k : Matrix (Fin 2) (Fin 2) ℂ} (hk : k.det ≠ 0) :
    nuW l (z * k) = nuW l z := by
  unfold nuW
  have e1 : -((z * k)ᴴ * Sfm ℂ * (z * k)) = kᴴ * (-(zᴴ * Sfm ℂ * z)) * k := by
    rw [show z * k = z * k from rfl]
    simp only [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  rw [cols_rmul', det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, e1, form_det_re, norm_mul, mul_pow]
  have : ‖k.det‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  by_cases h0 : (lᴴ * Sfm ℂ * l).det.re * (-(zᴴ * Sfm ℂ * z)).det.re = 0
  · have : (lᴴ * Sfm ℂ * l).det.re * (‖k.det‖ ^ 2 * (-(zᴴ * Sfm ℂ * z)).det.re) = 0 := by
      rw [mul_left_comm, h0, mul_zero]
    rw [this, h0]; simp
  · have h1 : (lᴴ * Sfm ℂ * l).det.re ≠ 0 := left_ne_zero_of_mul h0
    have h2 : (-(zᴴ * Sfm ℂ * z)).det.re ≠ 0 := right_ne_zero_of_mul h0
    field_simp

theorem nu_prod (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) :
    nuL L Z = ∏ w : InfinitePlace F, nuW (L.map w.embedding) (Z w) := by
  unfold nuL nuW dhL petF planeFramePairing₂
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]

theorem place_pos {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) (hd : 0 < dhL L) (w : InfinitePlace F) :
    ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).PosDef := by
  have h1 : dhL L ≠ 0 := hd.ne'
  unfold dhL at h1
  have h2 := Finset.prod_ne_zero_iff.mp h1 w (Finset.mem_univ w)
  refine (hL.2 w).posDef_iff_det_ne_zero.mpr fun h0 => h2 ?_
  rw [h0]; simp

theorem one_le_nuW₂ {l z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
    (hl : (lᴴ * Sfm ℂ * l).PosDef) : 1 ≤ nuW l z := by
  obtain ⟨p, k, hk, hA⟩ := adapt hz
  obtain ⟨a, c, -, -, hX, e⟩ := place_main hA hl
  rw [← nu_chg l z hk, e]
  exact nu_one hX

theorem nuGe : NuGe F := by
  intro L Z hL hd hZ
  rw [nu_prod]
  have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : InfinitePlace F => (1 : ℝ))
    (g := fun w => nuW (L.map w.embedding) (Z w)) (fun _ _ => zero_le_one)
    (fun w _ => one_le_nuW₂ (hZ w) (place_pos hL hd w))
  simpa using this

theorem nuW_le_nuL₂ {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) (hd : 0 < dhL L) {Z : Frame₃ F} (hZ : IsNeg Z)
    (w : InfinitePlace F) : nuW (L.map w.embedding) (Z w) ≤ nuL L Z := by
  classical
  rw [nu_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  have h1 := one_le_nuW₂ (hZ w) (place_pos hL hd w)
  have h2 : (1 : ℝ) ≤ ∏ v ∈ Finset.univ.erase w, nuW (L.map v.embedding) (Z v) := by
    have := Finset.prod_le_prod₀ (s := Finset.univ.erase w) (f := fun _ : InfinitePlace F => (1 : ℝ))
      (g := fun v => nuW (L.map v.embedding) (Z v)) (fun _ _ => zero_le_one)
      (fun v _ => one_le_nuW₂ (hZ v) (place_pos hL hd v))
    simpa using this
  nlinarith

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes
open UniformisedCompactification.EisensteinNonvanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem IsOrthonormalFramePair.neg {p z : Matrix RankFourIndex (Fin 2) ℂ} (h : IsOrthonormalFramePair p z) : (-(zᴴ * Sfm ℂ * z)).PosDef := by
  rw [h.formSelfEqNegOne, neg_neg]; exact Matrix.PosDef.one

theorem norm_frame {Z : Frame₃ F} (hZ : IsNeg Z) :
    ∃ (P : Frame₃ F) (k : PlacewiseMatrixTwo F), detProd k ≠ 0 ∧ ∀ w, IsOrthonormalFramePair (P w) (changeFrame₃ Z k w) := by
  choose p k hk hA using fun w => adapt (hZ w)
  exact ⟨p, k, Finset.prod_ne_zero_iff.mpr fun w _ => hk w, hA⟩

theorem nu_frame (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) {k : PlacewiseMatrixTwo F} (hk : detProd k ≠ 0) :
    nuL L (changeFrame₃ Z k) = nuL L Z := by
  rw [nu_prod, nu_prod]
  exact Finset.prod_congr rfl fun w _ =>
    nu_chg _ _ (Finset.prod_ne_zero_iff.mp hk w (Finset.mem_univ w))

theorem perp_frame {P Z : Frame₃ F} (hA : ∀ w, IsOrthonormalFramePair (P w) (Z w)) {M : Matrix RankFourIndex (Fin 2) F}
    (hM : IsSemi M) (hd : 0 < dhL M) :
    ∃ E : PlacewiseMatrixTwo F, (∀ w i j, ‖E w i j‖ ^ 2 ≤ 2 * (nuL M Z - 1)) ∧
      (∀ w, (M.map w.embedding)ᴴ * Sfm ℂ * (Z w + P w * E w) = 0) ∧
      IsNeg (fun w => Z w + P w * E w) := by
  have hZ : IsNeg Z := fun w => (hA w).neg
  have key : ∀ w, ∃ e : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, ‖e i j‖ ^ 2 ≤ 2 * (nuL M Z - 1)) ∧
      (M.map w.embedding)ᴴ * Sfm ℂ * (Z w + P w * e) = 0 ∧
      (-((Z w + P w * e)ᴴ * Sfm ℂ * (Z w + P w * e))).PosDef := by
    intro w
    obtain ⟨a, c, -, e1, hX, e2⟩ := place_main (hA w) (place_pos hM hd w)
    refine ⟨cᴴ, fun i j => ?_, ?_, perp_neg (hA w) hX⟩
    · have h1 := c_small hX
      rw [← e2] at h1
      have h2 := nuW_le_nuL₂ hM hd hZ w
      have h3 : ‖cᴴ i j‖ ^ 2 ≤ sqSum c := by
        have : ‖cᴴ i j‖ = ‖c j i‖ := by simp [conjTranspose_apply]
        rw [this]
        unfold sqSum
        fin_cases i <;> fin_cases j <;> simp <;> nlinarith [sq_nonneg ‖c 0 0‖, sq_nonneg ‖c 0 1‖,
          sq_nonneg ‖c 1 0‖, sq_nonneg ‖c 1 1‖]
      linarith
    · rw [e1]; exact perp_orth (hA w) c a
  choose E h1 h2 h3 using key
  exact ⟨E, h1, h2, h3⟩

theorem near (P Z : Frame₃ F) {U : Set (Frame₃ F)} (hU : U ∈ 𝓝 Z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : PlacewiseMatrixTwo F, (∀ w i j, ‖E w i j‖ < ρ) → (fun w => Z w + P w * E w) ∈ U := by
  let Ψ : (InfinitePlace F → Fin 2 → Fin 2 → ℂ) → Frame₃ F := fun E w => Z w + P w * Matrix.of (E w)
  have hw : ∀ w, Continuous fun E : InfinitePlace F → Fin 2 → Fin 2 → ℂ =>
      (Matrix.of (E w) : Matrix (Fin 2) (Fin 2) ℂ) := fun w => continuous_apply w
  have hc : Continuous Ψ := by
    refine continuous_pi fun w => ?_
    show Continuous fun E : InfinitePlace F → Fin 2 → Fin 2 → ℂ => Z w + P w * Matrix.of (E w)
    exact continuous_const.add (Continuous.matrix_mul continuous_const (hw w))
  have h0 : Ψ 0 = Z := by
    funext w
    show Z w + P w * (0 : Matrix (Fin 2) (Fin 2) ℂ) = Z w
    simp
  have h1 : Ψ ⁻¹' U ∈ 𝓝 (0 : InfinitePlace F → Fin 2 → Fin 2 → ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by rwa [h0])
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ρ, hρ, fun E hE => ?_⟩
  let E' : InfinitePlace F → Fin 2 → Fin 2 → ℂ := fun w i j => E w i j
  have hmem : E' ∈ Metric.ball (0 : InfinitePlace F → Fin 2 → Fin 2 → ℂ) ρ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ]
    intro w
    rw [dist_pi_lt_iff hρ]
    intro i
    rw [dist_pi_lt_iff hρ]
    intro j
    simpa [dist_eq_norm, E'] using hE w i j
  exact hb hmem

theorem inv_gram {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det ≠ 0) : (B⁻¹)ᴴ * (Bᴴ * B) * B⁻¹ = 1 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have e3 : (B⁻¹)ᴴ * Bᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, conjTranspose_one]
  rw [← Matrix.mul_assoc, e3, Matrix.one_mul, Matrix.mul_nonsing_inv _ hu]

theorem factor_det {Q B : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosDef) (hB : Q = Bᴴ * B) : B.det ≠ 0 := by
  intro h0
  have := hQ.det_pos
  rw [hB, det_mul, h0, mul_zero] at this
  exact lt_irrefl _ this

theorem exists_isOrthonormalFramePair {l N : Matrix RankFourIndex (Fin 2) ℂ} (hl : (lᴴ * Sfm ℂ * l).PosDef)
    (hN : (-(Nᴴ * Sfm ℂ * N)).PosDef) (ho : lᴴ * Sfm ℂ * N = 0) :
    ∃ B C : Matrix (Fin 2) (Fin 2) ℂ, IsOrthonormalFramePair (l * B) (N * C) := by
  obtain ⟨B, hB⟩ := pos_factor hl
  obtain ⟨C, hC⟩ := pos_factor hN
  have hBd := factor_det hl hB
  have hCd := factor_det hN hC
  refine ⟨B⁻¹, C⁻¹, ?_, ?_, ?_⟩
  · rw [form_mul, hB, inv_gram hBd]
  · rw [form_mul, show Nᴴ * Sfm ℂ * N = -(Cᴴ * C) by rw [← hC, neg_neg], Matrix.mul_neg, Matrix.neg_mul,
      inv_gram hCd]
  · rw [form_mul, ho]; simp

theorem same_plane {g : Matrix RankFourIndex RankFourIndex ℂ} (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) {l N₁ N₂ : Matrix RankFourIndex (Fin 2) ℂ}
    (hl : ((g * l)ᴴ * Sfm ℂ * (g * l)).PosDef) (hN : (-(N₂ᴴ * Sfm ℂ * N₂)).PosDef)
    (h1 : lᴴ * Sfm ℂ * N₁ = 0) (h2 : (g * l)ᴴ * Sfm ℂ * N₂ = 0) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℂ, g * N₁ = N₂ * h := by
  obtain ⟨B, C, hA⟩ := exists_isOrthonormalFramePair hl hN h2
  have e1 : (g * l)ᴴ * Sfm ℂ * (g * N₁) = 0 := by
    have : (g * l)ᴴ * Sfm ℂ * (g * N₁) = lᴴ * (gᴴ * Sfm ℂ * g) * N₁ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hg, h1]
  have e2 : (g * l * B)ᴴ * Sfm ℂ * (g * N₁) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc Bᴴ, Matrix.mul_assoc Bᴴ, e1]; simp
  have e3 := hA.res (g * N₁)
  rw [e2, Matrix.mul_zero, zero_add, Matrix.mul_assoc] at e3
  exact ⟨_, e3⟩

theorem small_of {x ρ : ℝ} (hρ : 0 < ρ) (hx : x < 1 + ρ ^ 2 / 4) {E : PlacewiseMatrixTwo F}
    (h : ∀ w i j, ‖E w i j‖ ^ 2 ≤ 2 * (x - 1)) (w : InfinitePlace F) (i j : Fin 2) : ‖E w i j‖ < ρ := by
  refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
  have := h w i j
  nlinarith [sq_pos_of_pos hρ]

theorem act_planes {γ : GL RankFourIndex F} (hu : IsUni γ) {L : Matrix RankFourIndex (Fin 2) F} {N₁ N₂ : Frame₃ F}
    (hd : ∀ w : InfinitePlace F, ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding
      |>.PosDef) (hN : IsNeg N₂)
    (h1 : ∀ w : InfinitePlace F, (L.map w.embedding)ᴴ * Sfm ℂ * N₁ w = 0)
    (h2 : ∀ w : InfinitePlace F, ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * N₂ w = 0) :
    ∃ h : PlacewiseMatrixTwo F, actF γ.val N₁ = changeFrame₃ N₂ h := by
  have key : ∀ w : InfinitePlace F, ∃ h, γ.val.map w.embedding * N₁ w = N₂ w * h := by
    intro w
    have a := hd w
    have b := h2 w
    rw [Matrix.map_mul] at a b
    exact same_plane (MajorantStandardSequence.uni_place hu w) a (hN w) (h1 w) b
  choose h hh using key
  exact ⟨h, funext hh⟩

theorem pdI : PdI F := by
  intro Γ Λ n hA Z hZ
  obtain ⟨P, k, hk, hAd⟩ := norm_frame hZ
  have hZ₁ : IsNeg (changeFrame₃ Z k) := fun w => (hAd w).neg
  obtain ⟨U, hU, hm⟩ := MajorantFiniteness.free_main hA hZ₁
  obtain ⟨ρ, hρ, hn⟩ := near P (changeFrame₃ Z k) hU
  refine ⟨ρ ^ 2 / 4, by positivity, fun L hL hd γ hγ h1 h2 => ?_⟩
  rw [← nu_frame L Z hk] at h1
  rw [← nu_frame _ Z hk] at h2
  have hu := hA.uni γ hγ
  have hL' := semi_act hL hu
  have hd' : 0 < dhL (γ.val * L) := by rw [planeGramDet_unitary_mul L hu]; exact hd
  obtain ⟨E₁, b₁, o₁, n₁⟩ := perp_frame hAd hL hd
  obtain ⟨E₂, b₂, o₂, n₂⟩ := perp_frame hAd hL' hd'
  obtain ⟨h, hh⟩ := act_planes hu (fun w => place_pos hL' hd' w) n₂ o₁ o₂
  exact hm γ hγ _ (hn E₁ (small_of hρ h1 b₁)) n₁ _ (hn E₂ (small_of hρ h2 b₂)) h hh

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.UnitaryWeakApproximation₂
open UniformisedCompactification.HermitianPlaneTermSizes
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem dense_emb : DenseRange (fun (x : F) (w : InfinitePlace F) => w.embedding x) := by
  have h1 := InfiniteAdeleRing.denseRange_algebraMap F
  let e : InfiniteAdeleRing F → (InfinitePlace F → ℂ) :=
    fun a w => InfinitePlace.Completion.extensionEmbedding w (a w)
  have hc : Continuous e := continuous_pi fun w =>
    (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (continuous_apply w)
  have hs : Function.Surjective e := by
    intro b
    have hw := fun w : InfinitePlace F => InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex
      (IsTotallyComplex.isComplex w) (b w)
    choose a ha using hw
    exact ⟨a, funext ha⟩
  have h2 := hs.denseRange.comp h1 hc
  convert h2 using 1
  funext x w
  simp [e]

theorem pos_two {M : Matrix (Fin 2) (Fin 2) ℂ} (hh : M.IsHermitian) (ht : 0 < M.trace.re)
    (hd : 0 < M.det.re) : M.PosDef := by
  have e1 := hh.trace_eq_sum_eigenvalues
  have e2 := hh.det_eq_prod_eigenvalues
  rw [Fin.sum_univ_two] at e1
  rw [Fin.prod_univ_two] at e2
  rw [e1] at ht
  rw [e2] at hd
  have a1 : 0 < hh.eigenvalues 0 + hh.eigenvalues 1 := by simpa using ht
  have a2 : 0 < hh.eigenvalues 0 * hh.eigenvalues 1 := by simpa using hd
  rw [hh.posDef_iff_eigenvalues_pos]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta]
    by_contra hn
    nlinarith
  · simp only [Fin.mk_one]
    by_contra hn
    nlinarith

theorem form_herm (l : Matrix RankFourIndex (Fin 2) ℂ) : (lᴴ * Sfm ℂ * l).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [conjTranspose_mul, splitForm_selfAdjoint, Matrix.mul_assoc]

theorem adapted_size {z : Matrix RankFourIndex (Fin 2) ℂ} (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ p : Matrix RankFourIndex (Fin 2) ℂ, pᴴ * Sfm ℂ * p = 1 ∧
      ‖(fromCols p z).det‖ ^ 2 = (-(zᴴ * Sfm ℂ * z)).det.re := by
  obtain ⟨p, k, hk, h⟩ := adapt hz
  refine ⟨p, h.pp, ?_⟩
  have e1 : (fromCols p (z * k)).det = (fromCols p z).det * k.det := by
    have e0 : fromCols p (z * k) = fromCols p z * fromBlocks 1 0 0 k := by
      ext i (j | j) <;> simp [mul_apply, fromCols, fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]
    rw [e0, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul]
  have e2 : ‖(fromCols p z).det‖ * ‖k.det‖ = 1 := by
    rw [← norm_mul, ← e1]; exact h.det_norm
  have e3 : (kᴴ * (-(zᴴ * Sfm ℂ * z)) * k).det.re = 1 := by
    have : kᴴ * (-(zᴴ * Sfm ℂ * z)) * k = 1 := by
      have h2 := h.formSelfEqNegOne
      rw [show (z * k)ᴴ * Sfm ℂ * (z * k) = kᴴ * (zᴴ * Sfm ℂ * z) * k by
        simp only [conjTranspose_mul, Matrix.mul_assoc]] at h2
      rw [Matrix.mul_neg, Matrix.neg_mul, h2, neg_neg]
    rw [this]; simp
  rw [form_det_re] at e3
  have hk0 : ‖k.det‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have e4 : ‖(fromCols p z).det‖ = ‖k.det‖⁻¹ := eq_inv_of_mul_eq_one_left e2
  rw [e4]
  field_simp
  linarith

theorem inj_of_pos {L : Matrix RankFourIndex (Fin 2) F} {w : InfinitePlace F}
    (h : ((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding).PosDef) : Function.Injective L.mulVec := by
  intro a b hab
  have h0 : L *ᵥ (a - b) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hab
  by_contra hne
  have hv : (w.embedding ∘ (a - b)) ≠ 0 := fun hh => hne (sub_eq_zero.1 (funext fun i =>
    (map_eq_zero w.embedding).1 (congrFun hh i)))
  have h1 := h.dotProduct_mulVec_pos hv
  have h2 : L.map w.embedding *ᵥ (w.embedding ∘ (a - b)) = 0 := by
    funext i
    have := RingHom.map_mulVec w.embedding L (a - b) i
    rw [← this, h0]; simp
  rw [← mulVec_mulVec, h2] at h1
  simp at h1

theorem mat_seq (A : Frame₃ F) : ∃ L : ℕ → Matrix RankFourIndex (Fin 2) F,
    ∀ w, Tendsto (fun n => (L n).map w.embedding) atTop (𝓝 (A w)) := by
  have hd := dense_emb (F := F)
  have h1 : ∀ (i : RankFourIndex) (j : Fin 2), ∃ u : ℕ → F,
      Tendsto (fun n (w : InfinitePlace F) => w.embedding (u n)) atTop (𝓝 (fun w => A w i j)) := by
    intro i j
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 (hd (fun w => A w i j))
    choose v hv using hu
    refine ⟨v, ?_⟩
    have : (fun n (w : InfinitePlace F) => w.embedding (v n)) = u := funext hv
    rw [this]; exact ht
  choose u hu using h1
  refine ⟨fun n => of fun i j => u i j n, fun w => ?_⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simpa using tendsto_pi_nhds.1 (hu i j) w

theorem form_cont : Continuous (fun l : Matrix RankFourIndex (Fin 2) ℂ => lᴴ * Sfm ℂ * l) :=
  (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id

theorem cols_cont (z : Matrix RankFourIndex (Fin 2) ℂ) : Continuous (fun l : Matrix RankFourIndex (Fin 2) ℂ => (fromCols l z).det) := by
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  rcases j with j | j
  · simpa using (continuous_id.matrix_elem i j)
  · simpa using continuous_const

theorem weak_approximation : RationalPlaneWeakApproximation₂ F := by
  intro Z hZ ε hε
  have hp := fun w => adapted_size (hZ w)
  choose P hP1 hP2 using hp
  obtain ⟨L, hL⟩ := mat_seq (F := F) P
  have hf : ∀ w : InfinitePlace F, Tendsto (fun n => ((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding)
      atTop (𝓝 1) := by
    intro w
    have := (form_cont.tendsto (P w)).comp (hL w)
    rwa [hP1] at this
  have hdet : ∀ w : InfinitePlace F, Tendsto (fun n => (((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding).det.re)
      atTop (𝓝 1) := by
    intro w
    have c : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det.re) :=
      Complex.continuous_re.comp continuous_id.matrix_det
    have h := (c.tendsto 1).comp (hf w)
    have e : (det (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 1 := by simp
    rw [e] at h
    exact h
  have htr : ∀ w : InfinitePlace F, Tendsto (fun n => (((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding).trace.re)
      atTop (𝓝 2) := by
    intro w
    have c : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    have h := (c.tendsto 1).comp (hf w)
    have e : (trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 := by simp [Matrix.trace_one]
    rw [e] at h
    exact h
  have hD : Tendsto (fun n => dhL (L n)) atTop (𝓝 1) := by
    have := tendsto_finsetProd (Finset.univ : Finset (InfinitePlace F)) (fun w _ => hdet w)
    simpa [dhL] using this
  have hq : Tendsto (fun n => planeFramePairing₂ (L n) Z) atTop (𝓝 (∏ w, (fromCols (P w) (Z w)).det)) :=
    tendsto_finsetProd _ fun w _ => ((cols_cont (Z w)).tendsto (P w)).comp (hL w)
  have hN : Tendsto (fun n => ‖planeFramePairing₂ (L n) Z‖ ^ 2) atTop (𝓝 (petF Z)) := by
    have e : petF Z = ‖∏ w, (fromCols (P w) (Z w)).det‖ ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun w _ => (hP2 w).symm
    rw [e]
    exact hq.norm.pow 2
  have hpet := EisensteinNonvanishing.peterssonFactor_pos_of_neg_frame₂ hZ
  have hnu : Tendsto (fun n => nuL (L n) Z) atTop (𝓝 1) := by
    have := hN.div (hD.mul_const (petF Z)) (by simpa using hpet.ne')
    rw [one_mul, div_self hpet.ne'] at this
    exact this
  have E1 : ∀ᶠ n in atTop, ∀ w : InfinitePlace F,
      (((L n).map w.embedding)ᴴ * Sfm ℂ * (L n).map w.embedding).PosDef := by
    refine eventually_all.2 fun w => ?_
    filter_upwards [(hdet w).eventually (lt_mem_nhds one_pos),
      (htr w).eventually (lt_mem_nhds two_pos)] with n h1 h2
    exact pos_two (form_herm _) h2 h1
  have E2 := hD.eventually (lt_mem_nhds one_pos)
  have E3 := hnu.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε))
  obtain ⟨n, h1, h2, h3⟩ := (E1.and (E2.and E3)).exists
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact ⟨L n, ⟨inj_of_pos (h1 w), fun w => (h1 w).posSemidef⟩, h2, h3⟩

end UniformisedCompactification.UnitaryWeakApproximation₂
end
end
