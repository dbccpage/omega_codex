import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.DiscDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.EpsteinSummability
section
open Filter Topology Metric Set
noncomputable section
namespace UniformisedCompactification
namespace BoundedHolomorphicLimit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def restrictToLine₃ (h : E → ℂ) (z x : E) (t : ℂ) : ℂ := h (z + t • x)

theorem line_mem {z x : E} {R : ℝ} (hx : x ≠ 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) (R / ‖x‖)) :
    z + t • x ∈ ball z R := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [mem_ball_zero_iff, lt_div_iff₀ hn] at ht
  simpa [norm_smul, dist_eq_norm] using ht

theorem line_diff {h : E → ℂ} {z x : E} {R : ℝ} (hx : x ≠ 0) (hd : DifferentiableOn ℂ h (ball z R)) :
    DifferentiableOn ℂ (restrictToLine₃ h z x) (ball (0 : ℂ) (R / ‖x‖)) := by
  intro t ht
  have h1 : DifferentiableAt ℂ h (z + t • x) :=
    (hd _ (line_mem hx ht)).differentiableAt (isOpen_ball.mem_nhds (line_mem hx ht))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => z + s • x) t := by fun_prop
  exact (DifferentiableAt.comp t h1 h2).differentiableWithinAt

theorem line_deriv {h : E → ℂ} {z x : E} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ h (ball z R)) :
    deriv (restrictToLine₃ h z x) 0 = fderiv ℂ h z x := by
  have h1 : HasFDerivAt h (fderiv ℂ h z) (z + (0 : ℂ) • x) := by
    rw [zero_smul, add_zero]
    exact ((hd z (mem_ball_self hR)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℂ => z + s • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const x).const_add z
  exact (h1.comp_hasDerivAt (0 : ℂ) h2).deriv

theorem slope_bd {h : E → ℂ} {z x : E} {R M : ℝ} (hR : 0 < R) (hx : x ≠ 0)
    (hd : DifferentiableOn ℂ h (ball z R)) (hb : ∀ y ∈ ball z R, ‖h y‖ ≤ M) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) (R / ‖x‖)) :
    ‖dslope (restrictToLine₃ h z x) 0 t‖ ≤ 2 * M / (R / ‖x‖) := by
  refine Complex.norm_dslope_le_div_of_mapsTo_ball (line_diff hx hd) (fun s hs => ?_) ht
  have h1 := hb _ (line_mem hx hs)
  have h0 : ‖restrictToLine₃ h z x 0‖ ≤ M := by
    have := hb z (mem_ball_self hR)
    simpa [restrictToLine₃] using this
  rw [mem_closedBall, dist_eq_norm]
  calc ‖restrictToLine₃ h z x s - restrictToLine₃ h z x 0‖ ≤ ‖restrictToLine₃ h z x s‖ + ‖restrictToLine₃ h z x 0‖ := norm_sub_le _ _
    _ ≤ 2 * M := by
      have : ‖restrictToLine₃ h z x s‖ ≤ M := h1
      linarith

theorem fderiv_bd {h : E → ℂ} {z : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ h (ball z R)) (hb : ∀ y ∈ ball z R, ‖h y‖ ≤ M) :
    ‖fderiv ℂ h z‖ ≤ 2 * M / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / ‖x‖) := mem_ball_self (by positivity)
  have := slope_bd hR hx hd hb h0
  rw [dslope_same, line_deriv hR hd] at this
  calc _ ≤ _ := this
    _ = 2 * M / R * ‖x‖ := by field_simp

theorem taylor2 {h : E → ℂ} {z x : E} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ h (ball z R)) (hb : ∀ y ∈ ball z R, ‖h y‖ ≤ M) (hxR : ‖x‖ < R) :
    ‖h (z + x) - h z - fderiv ℂ h z x‖ ≤ 4 * M / R ^ 2 * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set ρ := R / ‖x‖ with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_one, hρ, lt_div_iff₀ hn]
    linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hψ : DifferentiableOn ℂ (dslope (restrictToLine₃ h z x) 0) (ball (0 : ℂ) ρ) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 (line_diff hx hd)
  have key := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 4 * M / ρ) hψ (fun s hs => ?_) h1
  · have e1 : dslope (dslope (restrictToLine₃ h z x) 0) 0 1 = h (z + x) - h z - fderiv ℂ h z x := by
      have s1 : dslope (dslope (restrictToLine₃ h z x) 0) 0 1 = dslope (restrictToLine₃ h z x) 0 1 - dslope (restrictToLine₃ h z x) 0 0 := by
        rw [dslope_of_ne _ one_ne_zero]
        simp [slope]
      rw [s1, dslope_of_ne _ one_ne_zero, dslope_same, line_deriv hR hd]
      simp [slope, restrictToLine₃]
    rw [e1] at key
    calc _ ≤ _ := key
      _ = 4 * M / R ^ 2 * ‖x‖ ^ 2 := by rw [hρ]; field_simp
  · rw [mem_closedBall, dist_eq_norm]
    have b1 := slope_bd hR hx hd hb hs
    have b0 := slope_bd hR hx hd hb h0
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * M / ρ + 2 * M / ρ := add_le_add b1 b0
      _ = 4 * M / ρ := by ring

theorem hol_lim [FiniteDimensional ℂ E] (f : ℕ → E → ℂ) (v : E → ℂ) (U : Set E)
    (hf : ∀ m, DifferentiableOn ℂ (f m) U)
    (hlim : ∀ z ∈ U, Tendsto (fun m => f m z) atTop (𝓝 (v z)))
    (hloc : ∀ z ∈ U, ∃ R > 0, ball z R ⊆ U ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ∀ y ∈ ball z R, ‖f m y‖ ≤ M) :
    DifferentiableOn ℂ v U := by
  intro z hz
  obtain ⟨R, hR, hU, M, hM, hb⟩ := hloc z hz
  have hd : ∀ m, DifferentiableOn ℂ (f m) (ball z R) := fun m => (hf m).mono hU
  have : ProperSpace (E →L[ℂ] ℂ) := FiniteDimensional.proper ℂ _
  obtain ⟨A, -, φ, hφ, hA⟩ := (isCompact_closedBall (0 : E →L[ℂ] ℂ) (2 * M / R)).tendsto_subseq
    (x := fun m => fderiv ℂ (f m) z) (fun m => by
      simpa using fderiv_bd hR hM (hd m) (hb m))
  have hK : ∀ x : E, ‖x‖ < R → ‖v (z + x) - v z - A x‖ ≤ 4 * M / R ^ 2 * ‖x‖ ^ 2 := by
    intro x hx
    have hzx : z + x ∈ U := hU (by simpa [dist_eq_norm] using hx)
    have l1 := (hlim _ hzx).comp hφ.tendsto_atTop
    have l2 := (hlim _ hz).comp hφ.tendsto_atTop
    have l3 : Tendsto (fun m => fderiv ℂ (f (φ m)) z x) atTop (𝓝 (A x)) :=
      ((ContinuousLinearMap.apply ℂ ℂ x).continuous.tendsto A).comp hA
    refine le_of_tendsto ((l1.sub l2).sub l3).norm (Eventually.of_forall fun m => ?_)
    exact taylor2 hR hM (hd _) (hb _) hx
  have hder : HasFDerivAt v A z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set K := 4 * M / R ^ 2 with hKd
    have hK0 : 0 ≤ K := by positivity
    have hpos : 0 < min R (c / (K + 1)) := lt_min hR (by positivity)
    filter_upwards [ball_mem_nhds (0 : E) hpos] with x hx
    have hx' : ‖x‖ < min R (c / (K + 1)) := by simpa using hx
    have hx1 := hx'.trans_le (min_le_left _ _)
    have hx2 := hx'.trans_le (min_le_right _ _)
    have e : ‖x‖ * (K + 1) ≤ c := by
      rw [lt_div_iff₀ (by positivity)] at hx2
      exact hx2.le
    calc ‖v (z + x) - v z - A x‖ ≤ K * ‖x‖ ^ 2 := hK x hx1
      _ ≤ ‖x‖ * (K + 1) * ‖x‖ := by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right e (norm_nonneg x)
  exact hder.differentiableAt.differentiableWithinAt

end BoundedHolomorphicLimit
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def seriesTerm₂ (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (q : Γ ⧸ subspaceStabilizer Γ (spanL L))
    (Z : Frame₃ F) : ℂ :=
  ((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹

def SeriesTermsDominated (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ → ∃ b : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ, Summable b ∧
      ∀ᶠ m in atTop, ∀ q, ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame₂ (ζ m)))‖ ≤ b q

def TermwiseBoundaryLimits₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ M : Matrix RankFourIndex (Fin 2) F, IsSemi M → ∀ k : ℕ, 0 < k → ∀ g : GL RankFourIndex F, IsUni g →
    ∃ ℓ : BoundaryDatum F → ℂ, (∀ ζ δ, IsStandardSeq ζ δ →
        Tendsto (fun m => ((planeFramePairing₂ M (actF g.val (standardFrame₂ (ζ m)))) ^ k)⁻¹) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → cuspSubspace₂ g δ.isSome ≤ spanL M

def BoundaryValueHolomorphic (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∀ g : GL RankFourIndex F, IsUni g → ∀ v : BoundaryDatum F → ℂ,
      (∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 (v δ))) →
      DifferentiableOn ℂ (fun z => v (some z)) {z | ∀ w, (z w).re < 0}

namespace BoundaryValueTerms

theorem vec_map (w : InfinitePlace F) {n m : Type} [Fintype m] (M : Matrix n m F) (v : m → F) :
    (fun i => w.embedding ((M *ᵥ v) i)) = M.map w.embedding *ᵥ fun i => w.embedding (v i) := by
  funext i
  exact RingHom.map_mulVec w.embedding M v i

theorem form_vec {m : Type} [Fintype m] (B : Matrix RankFourIndex m ℂ) (v : m → ℂ) :
    star v ⬝ᵥ ((Bᴴ * Sfm ℂ * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (Sfm ℂ *ᵥ (B *ᵥ v)) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

theorem iso_std (y : RankFourIndex → ℂ) (h0 : y (Sum.inr 0) = 0) (h1 : y (Sum.inr 1) = 0) :
    star y ⬝ᵥ (Sfm ℂ *ᵥ y) = 0 := by
  simp [Sfm, dotProduct, mulVec, fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two, h0, h1]

theorem std_low {one : Bool} {y : RankFourIndex → F} (hy : y ∈ standardIsotropicSubspace₂ F one) :
    y (Sum.inr 0) = 0 ∧ y (Sum.inr 1) = 0 := by
  cases one
  · exact (MajorantStandardSequence.mem_two y).1 hy
  · exact ((MajorantStandardSequence.mem_one y).1 hy).2

theorem form_map (w : InfinitePlace F) (L : Matrix RankFourIndex (Fin 2) F) :
    ((L.map (cmConj F))ᵀ * Sfm F * L).map w.embedding =
      (L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding := by
  rw [Matrix.map_mul, Matrix.map_mul, MajorantStandardSequence.splitForm_map_place_embedding₂]
  congr 2
  ext i j
  simp [conjTranspose_apply, MajorantStandardSequence.conj_place]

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

end BoundaryValueTerms
end UniformisedCompactification

namespace UniformisedCompactification
namespace BoundaryValueTerms
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem rad_of_cusp {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) {g γ : GL RankFourIndex F} (hg : IsUni g)
    (hγ : IsUni γ) (one : Bool) (h : cuspSubspace₂ g one ≤ spanL (γ.val * L)) :
    (cuspSubspace₂ g one).map (γ⁻¹).val.mulVecLin ≤ planeRadical₂ L := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨a, ha⟩ := h hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  simp only [Matrix.mulVecLin_apply] at ha ⊢
  have hinv : γ⁻¹.val *ᵥ ((γ.val * L) *ᵥ a) = L *ᵥ a := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, MajorantStandardSequence.val_inv_mul, Matrix.one_mul]
  have hLa : L *ᵥ a = (γ⁻¹ * g).val *ᵥ y := by
    rw [← hinv, ha, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hP := MajorantStandardSequence.uni_prod (MajorantStandardSequence.uni_inverse hγ) hg
  obtain ⟨y0, y1⟩ := std_low hy
  have hker : ((L.map (cmConj F))ᵀ * Sfm F * L) *ᵥ a = 0 := by
    funext i
    refine (map_eq_zero_iff _ (InfinitePlace.embedding (Classical.arbitrary (InfinitePlace F))).injective).1 ?_
    set w := Classical.arbitrary (InfinitePlace F)
    have e2 := congrFun (vec_map w ((L.map (cmConj F))ᵀ * Sfm F * L) a) i
    rw [e2, form_map]
    have hz : star (fun j => w.embedding (a j)) ⬝ᵥ (((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding) *ᵥ
        fun j => w.embedding (a j)) = 0 := by
      rw [form_vec, ← vec_map, hLa, vec_map, ← form_vec, MajorantStandardSequence.uni_place hP w]
      exact iso_std _ (by simp [y0]) (by simp [y1])
    rw [(hL.2 w).dotProduct_mulVec_zero_iff] at hz
    rw [hz]; rfl
  exact ⟨a, hker, hLa.trans (by rw [Units.val_mul, ← Matrix.mulVec_mulVec])⟩

end BoundaryValueTerms

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundaryValueTerms in
theorem boundaryValues_of_dominated_termwise_holomorphic (hD : SeriesTermsDominated F) (hT : TermwiseBoundaryLimits₂ F) (hH : BoundaryValueHolomorphic F) : SeriesBoundaryValues₂ F := by
  intro Γ Λ n hA L hL k hk
  have hk0 : 0 < k := by obtain ⟨_, h⟩ := hk; omega
  have key : ∀ g : GL RankFourIndex F, IsUni g → ∃ ℓ : (Γ ⧸ subspaceStabilizer Γ (spanL L)) → BoundaryDatum F → ℂ,
      (∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop
        (𝓝 (∑' q, ℓ q δ))) ∧ ∀ q δ, ℓ q δ ≠ 0 → cuspSubspace₂ g δ.isSome ≤ spanL (q.out.1.val * L) := by
    intro g hg
    choose ℓ hℓ hℓ' using fun q : Γ ⧸ subspaceStabilizer Γ (spanL L) =>
      hT _ (semi_act hL (hA.uni _ q.out.2)) k hk0 g hg
    refine ⟨ℓ, fun ζ δ hs => ?_, hℓ'⟩
    obtain ⟨b, hb, hbd⟩ := hD Γ Λ n hA L hL k hk g hg ζ δ hs
    exact tendsto_tsum_of_dominated_convergence hb (fun q => hℓ q ζ δ hs) hbd
  refine ⟨fun g hg => ?_, fun g hg ζ δ hs hn => ?_⟩
  · obtain ⟨ℓ, h1, _⟩ := key g hg
    exact ⟨_, hH Γ Λ n hA L hL k hk g hg _ h1, h1⟩
  · obtain ⟨ℓ, h1, h2⟩ := key g hg
    have hne : ∑' q, ℓ q δ ≠ 0 := fun h0 => hn (h0 ▸ h1 ζ δ hs)
    obtain ⟨q, hq⟩ : ∃ q, ℓ q δ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (by simp [hc])
    exact ⟨(q.out.1)⁻¹, Γ.inv_mem q.out.2, rad_of_cusp hL hg (hA.uni _ q.out.2) _ (h2 q δ hq)⟩

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open MajorantStandardSequence

theorem norm_sq_add_norm_sq_pos {x : Fin 2 → ℂ} (hx : x ≠ 0) : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  by_contra h
  apply hx
  have h0 : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, norm_nonneg (x 0)]
  have h1 : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, norm_nonneg (x 1)]
  funext i
  fin_cases i
  · exact norm_eq_zero.1 h0
  · exact norm_eq_zero.1 h1

theorem eventually_posDef_neg_realPart_sub_smul {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) (w : InfinitePlace F) (c : ℝ) (hc : c ≤ -(z w).re / 2) :
    ∀ᶠ m in atTop, (-(ζ m w + (ζ m w)ᴴ) - (c : ℂ) • 1).PosDef := by
  have hμ : 0 < -(z w).re := by have := hs.neg w; linarith
  set μ := -(z w).re with hμd
  obtain ⟨C, hC⟩ := hs.bdd
  have h1 : ∀ᶠ m in atTop, 3 * μ / 2 < ((-(ζ m w + (ζ m w)ᴴ)) 1 1).re :=
    (q1_lim hs w).eventually_const_lt (by rw [hμd]; linarith)
  have hβ : 0 < μ / 2 := by positivity
  set β := μ / 2 with hβd
  set K := (2 * C) ^ 2 / β with hKd
  have hKβ : K * β = (2 * C) ^ 2 := by rw [hKd]; field_simp
  have h3 : ∀ᶠ m in atTop, K + β + c ≤ ((-(ζ m w + (ζ m w)ᴴ)) 0 0).re :=
    (tendsto_atTop.1 (q0_top hs w)) _
  filter_upwards [h1, h3] with m m1 m3
  have hP : (-(ζ m w + (ζ m w)ᴴ)).PosDef := hs.dom m w
  refine posdef_of_quad (herm_sub_smul hP.1 c) fun x hx => ?_
  rw [quad_sub_smul, quad_herm hP.1]
  set Q := -(ζ m w + (ζ m w)ᴴ) with hQd
  have hr : ‖Q 0 1‖ ≤ 2 * C := r_bound hC m w
  have hT : |(star (x 0) * Q 0 1 * x 1).re| ≤ ‖x 0‖ * (2 * C) * ‖x 1‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    gcongr
  have hT' := (abs_le.1 hT).1
  set T := (star (x 0) * Q 0 1 * x 1).re
  have hpos := norm_sq_add_norm_sq_pos hx
  unfold euclideanNormSqTwo
  set a := ‖x 0‖ with ha
  set b := ‖x 1‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have h4 : 2 * (a * (2 * C) * b) ≤ K * a ^ 2 + β * b ^ 2 := by
    have e : β * (K * a ^ 2 + β * b ^ 2 - 2 * (a * (2 * C) * b)) = ((2 * C) * a - β * b) ^ 2 := by
      linear_combination a ^ 2 * hKβ
    have : 0 ≤ β * (K * a ^ 2 + β * b ^ 2 - 2 * (a * (2 * C) * b)) := by rw [e]; positivity
    have := nonneg_of_mul_nonneg_right this hβ
    linarith
  have e1 : (K + β + c) * a ^ 2 ≤ (Q 0 0).re * a ^ 2 := by gcongr
  have e2 : (3 * μ / 2) * b ^ 2 ≤ (Q 1 1).re * b ^ 2 := by gcongr
  have e3 : μ = 2 * β := by rw [hβd]; ring
  nlinarith

theorem sub_star_norm (a : ℂ) : ‖a - star a‖ ≤ 2 * ‖a‖ := by
  calc ‖a - star a‖ ≤ ‖a‖ + ‖star a‖ := norm_sub_le _ _
    _ = 2 * ‖a‖ := by rw [norm_star]; ring

theorem eventually_skewPart_bounded {ζ : ℕ → PlacewiseMatrixTwo F} {z} (hs : IsKlingenStandardSeq ζ z) : ∃ C : ℝ, ∀ᶠ m in atTop, ∀ w i j,
    ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.bdd
  obtain ⟨B, hB⟩ := finite_bound fun w => ‖z w‖
  refine ⟨2 * C + 2 * (B + 1), ?_⟩
  have hev : ∀ᶠ m in atTop, ∀ w, ‖ζ m w 1 1‖ ≤ B + 1 := by
    refine Filter.eventually_all.2 fun w => ?_
    filter_upwards [(Metric.tendsto_nhds.1 (hs.lim w)) 1 one_pos] with m hm
    rw [dist_eq_norm] at hm
    have := norm_le_insert' (ζ m w 1 1) (z w)
    have := hB w
    linarith
  filter_upwards [hev] with m hm w i j
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC m w).1
  have hB0 : 0 ≤ B + 1 := by have := hB w; have := norm_nonneg (z w); linarith
  have h00 : ‖ζ m w 0 0 - star (ζ m w 0 0)‖ ≤ 2 * C := by
    have e : ζ m w 0 0 - star (ζ m w 0 0) = ((2 * (ζ m w 0 0).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := (hC m w).2.2
    norm_num
    linarith
  have h01 : ‖ζ m w 0 1 - star (ζ m w 1 0)‖ ≤ 2 * C := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star]; linarith [(hC m w).1, (hC m w).2.1]
  have h10 : ‖ζ m w 1 0 - star (ζ m w 0 1)‖ ≤ 2 * C := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star]; linarith [(hC m w).1, (hC m w).2.1]
  have h11 := (sub_star_norm (ζ m w 1 1)).trans (by linarith [hm w] : 2 * ‖ζ m w 1 1‖ ≤ 2 * (B + 1))
  simp only [Complex.star_def] at h00 h01 h10 h11
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end BoundaryValueTerms
end UniformisedCompactification

namespace UniformisedCompactification
namespace BoundaryValueTerms
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open MajorantStandardSequence

theorem std_reg {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ w,
    (-(ζ m w + (ζ m w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ m w - (ζ m w)ᴴ) i j‖ ≤ C := by
  cases δ with
  | none =>
    have hs : IsSiegelStandardSeq ζ := h
    obtain ⟨C, hC⟩ := hs.bdd
    refine ⟨1, C, one_pos, ?_⟩
    filter_upwards [Filter.eventually_all.2 fun w => hs.top w 1] with m hm w
    exact ⟨by simpa using (hm w).posSemidef, hC m w⟩
  | some z =>
    have hs : IsKlingenStandardSeq ζ z := h
    obtain ⟨B, hB⟩ := finite_bound fun w => 1 / (-(z w).re)
    have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hcw : ∀ w, 1 / (2 * max B 1) ≤ -(z w).re / 2 := by
      intro w
      have hμ : 0 < -(z w).re := by have := hs.neg w; linarith
      have h1 : 1 / (-(z w).re) ≤ max B 1 := (hB w).trans (le_max_left _ _)
      rw [div_le_iff₀ hμ] at h1
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    obtain ⟨C, hC⟩ := eventually_skewPart_bounded hs
    refine ⟨1 / (2 * max B 1), C, by positivity, ?_⟩
    filter_upwards [Filter.eventually_all.2 fun w => eventually_posDef_neg_realPart_sub_smul hs w _ (hcw w), hC] with m hm hm' w
    exact ⟨(hm w).posSemidef, hm' w⟩

theorem peterssonFactor_pos₄ {Z : Frame₃ F} (hZ : IsNeg Z) : 0 < petF Z :=
  Finset.prod_pos fun w _ => (Complex.pos_iff.1 (hZ w).det_pos).1

theorem sum_at (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) {Γ : Subgroup (GL RankFourIndex F)} {Λ n} (hA : Arith Γ Λ n) {L}
    (hL : IsSemi L) {k} (hk : IsWt k) {Z₀ : Frame₃ F} (hZ : IsNeg Z₀) :
    (∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), 0 < ‖planeFramePairing₂ (q.out.1.val * L) Z₀‖) ∧
      Summable fun q => ‖seriesTerm₂ Γ L k q Z₀‖ := by
  obtain ⟨c, hc, hc1⟩ := h1
  obtain ⟨hpos, hsum⟩ := h2 Γ Λ n hA L hL k hk Z₀ hZ
  have hp := peterssonFactor_pos₄ hZ
  have key : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L),
      c * petF Z₀ * gdet Z₀ (q.out.1.val * L) ≤ ‖planeFramePairing₂ (q.out.1.val * L) Z₀‖ ^ 2 := fun q => by
    have := hc1 Z₀ hZ _ (semi_act hL (hA.uni _ q.out.2))
    linarith
  have hq : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), 0 < ‖planeFramePairing₂ (q.out.1.val * L) Z₀‖ := by
    intro q
    have h0 : 0 < c * petF Z₀ * gdet Z₀ (q.out.1.val * L) := by have := hpos q; positivity
    have h3 := h0.trans_le (key q)
    by_contra hh
    have : ‖planeFramePairing₂ (q.out.1.val * L) Z₀‖ = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg _)
    rw [this] at h3
    norm_num at h3
  refine ⟨hq, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_)
    (hsum.mul_left (((c * petF Z₀) ^ (k / 2))⁻¹))
  set j := k / 2 with hj
  have hk2 : k = 2 * j := by obtain ⟨i, hi⟩ := hk.1; omega
  unfold seriesTerm₂
  rw [norm_inv, norm_pow, hk2, pow_mul, ← mul_inv, ← mul_pow]
  have h0 : 0 < c * petF Z₀ * gdet Z₀ (q.out.1.val * L) := by have := hpos q; positivity
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (key q) j)

end BoundaryValueTerms

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundaryValueTerms MajorantStandardSequence in
theorem bvDom (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) : SeriesTermsDominated F := by
  intro Γ Λ n hA L hL k hk g hg ζ δ hs
  obtain ⟨c, C, hc, hev⟩ := std_reg hs
  obtain ⟨κ, hκ, hκb⟩ := h4 c C hc
  have hdom1 : InDom (fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℂ) : PlacewiseMatrixTwo F) := by
    intro w
    show (-((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ)).PosDef
    have e : -((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ) = 1 + 1 := by
      rw [conjTranspose_neg, conjTranspose_one, neg_add, neg_neg]
    rw [e]
    exact Matrix.PosDef.one.add Matrix.PosDef.one
  have hZ₀ : IsNeg (actF g.val (standardFrame₂ fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
    act_neg hg (std_neg hdom1)
  obtain ⟨hq, hsum⟩ := sum_at h1 h2 hA hL hk hZ₀
  refine ⟨fun q => (κ ^ k)⁻¹ * ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame₂ fun _ => -1))‖, hsum.mul_left _, ?_⟩
  filter_upwards [hev] with m hm q
  have hγ := hA.uni _ q.out.2
  have hM : IsSemi (g⁻¹.val * (q.out.1.val * L)) := semi_act (semi_act hL hγ) (uni_inverse hg)
  have e : ∀ Z, planeFramePairing₂ (q.out.1.val * L) (actF g.val Z) =
      EisensteinHermitianForm.placeEmbeddingProduct g.val.det * planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) Z := by
    intro Z
    rw [← EisensteinHermitianForm.planePairing_act, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  have hb := hκb (ζ m) (std_dom hs m) hm _ hM
  have hq0 := hq q
  unfold seriesTerm₂
  rw [e] at hq0
  rw [e, e, norm_inv, norm_inv, norm_pow, norm_pow, norm_mul, norm_mul]
  rw [norm_mul] at hq0
  set d := ‖EisensteinHermitianForm.placeEmbeddingProduct g.val.det‖
  set p₀ := ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ fun _ => -1)‖
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, zero_mul] at hq0
    exact lt_irrefl 0 hq0
  have hp0 : 0 < p₀ := by
    by_contra h
    have h0 : p₀ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, mul_zero] at hq0
    exact lt_irrefl 0 hq0
  calc ((d * ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ (ζ m))‖) ^ k)⁻¹ ≤ ((d * (κ * p₀)) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hd.le) k)
    _ = (κ ^ k)⁻¹ * ((d * p₀) ^ k)⁻¹ := by rw [mul_left_comm, mul_pow, mul_inv]

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Polynomial
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms

theorem fromCols_std (N : Matrix RankFourIndex (Fin 2) ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols N (fromRows ζ 1) = fromBlocks N.toRows₁ ζ N.toRows₂ 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem det_std (N : Matrix RankFourIndex (Fin 2) ℂ) (ζ : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromCols N (fromRows ζ 1)).det = (N.toRows₁ - ζ * N.toRows₂).det := by
  rw [fromCols_std, det_fromBlocks_one₂₂]

theorem multiset_norm (r : ℝ) (hr : 0 ≤ r) (s : Multiset ℂ) (h : ∀ μ ∈ s, r ≤ ‖μ‖) :
    r ^ Multiset.card s ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ, mul_comm (‖a‖)]
    exact mul_le_mul (ih fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ)) (h a (Multiset.mem_cons_self a s))
      hr (norm_nonneg _)

theorem eig_re {M : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ} (h : (M + Mᴴ - ((2 * r : ℝ) : ℂ) • 1).PosSemidef)
    {μ : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0) (hM : M *ᵥ v = μ • v) : r ≤ μ.re := by
  have hq := h.dotProduct_mulVec_nonneg v
  have hs := Matrix.dotProduct_star_self_pos_iff.2 hv
  set s := star v ⬝ᵥ v
  have e1 : star v ⬝ᵥ (Mᴴ *ᵥ v) = star μ * s := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hM, star_smul, smul_dotProduct, smul_eq_mul]
  have e : star v ⬝ᵥ ((M + Mᴴ - ((2 * r : ℝ) : ℂ) • 1) *ᵥ v) = (μ + star μ - (2 * r : ℝ)) * s := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, e1, hM,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [e] at hq
  obtain ⟨hs1, hs2⟩ := Complex.pos_iff.1 hs
  have hq' := (Complex.nonneg_iff.1 hq).1
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re,
    Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.conj_im, Complex.ofReal_im] at hq'
  rw [← hs2] at hq'
  nlinarith

theorem det_acc {M : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : (M + Mᴴ - ((2 * r : ℝ) : ℂ) • 1).PosSemidef) : r ^ 2 ≤ ‖M.det‖ := by
  have eig : ∀ μ ∈ M.charpoly.roots, r ≤ ‖μ‖ := by
    intro μ hμ
    have h0 : M.charpoly.IsRoot μ := (Polynomial.mem_roots (charpoly_monic M).ne_zero).1 hμ
    have hdet : (Matrix.scalar (Fin 2) μ - M).det = 0 := by rw [← Matrix.eval_charpoly]; exact h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hs : Matrix.scalar (Fin 2) μ *ᵥ v = μ • v := by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [Matrix.sub_mulVec, hs, sub_eq_zero] at hv0
    exact (eig_re h hv hv0.symm).trans (Complex.re_le_norm μ)
  have hc : Multiset.card M.charpoly.roots = 2 := by
    rw [(splits_iff_card_roots).1 (IsAlgClosed.splits _), charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [det_eq_prod_roots_charpoly]
  calc r ^ 2 = r ^ Multiset.card M.charpoly.roots := by rw [hc]
    _ ≤ _ := multiset_norm r hr _ eig

end BoundaryValueTerms
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms

theorem re_quad {ζ : Matrix (Fin 2) (Fin 2) ℂ} {R : ℝ} (h : (-(ζ + ζᴴ) - ((R : ℝ) : ℂ) • 1).PosSemidef)
    (b : Fin 2 → ℂ) : R * (star b ⬝ᵥ b).re ≤ -2 * (star b ⬝ᵥ (ζ *ᵥ b)).re := by
  have hq := h.dotProduct_mulVec_nonneg b
  have e1 : star b ⬝ᵥ (ζᴴ *ᵥ b) = star (star b ⬝ᵥ (ζ *ᵥ b)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← star_dotProduct_star, star_star,
      dotProduct_comm]
  have e : star b ⬝ᵥ ((-(ζ + ζᴴ) - ((R : ℝ) : ℂ) • 1) *ᵥ b) =
      -(star b ⬝ᵥ (ζ *ᵥ b)) - star (star b ⬝ᵥ (ζ *ᵥ b)) - (R : ℂ) * (star b ⬝ᵥ b) := by
    rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_neg,
      dotProduct_add, e1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [e] at hq
  have hq' := (Complex.nonneg_iff.1 hq).1
  simp only [Complex.sub_re, Complex.neg_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq'
  linarith

theorem det_cols (P : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    P.det * (u 0 * v 1 - u 1 * v 0) = (P *ᵥ u) 0 * (P *ᵥ v) 1 - (P *ᵥ u) 1 * (P *ᵥ v) 0 := by
  simp [det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem sieg_two {A B : Matrix (Fin 2) (Fin 2) ℂ} (hS : (Aᴴ * B + Bᴴ * A).PosSemidef) (hd : B.det ≠ 0)
    {ζ : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (htop : ∀ R : ℝ, ∀ᶠ m in atTop, (-(ζ m + (ζ m)ᴴ) - ((R : ℝ) : ℂ) • 1).PosDef) :
    Tendsto (fun m => ‖(A - ζ m * B).det‖) atTop atTop := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hd
  have h1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hu
  have h1' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hu
  have h2 : (B⁻¹)ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have hβ : (A * B⁻¹ + (A * B⁻¹)ᴴ).PosSemidef := by
    have := hS.conjTranspose_mul_mul_same B⁻¹
    have e : (B⁻¹)ᴴ * (Aᴴ * B + Bᴴ * A) * B⁻¹ = A * B⁻¹ + (A * B⁻¹)ᴴ := by
      calc (B⁻¹)ᴴ * (Aᴴ * B + Bᴴ * A) * B⁻¹ = (B⁻¹)ᴴ * Aᴴ * (B * B⁻¹) + ((B⁻¹)ᴴ * Bᴴ) * (A * B⁻¹) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.mul_one, Matrix.one_mul, conjTranspose_mul, add_comm]
    rwa [e] at this
  have hdn : 0 < ‖B.det‖ := norm_pos_iff.2 hd
  refine tendsto_atTop.2 fun T => ?_
  set r := max 1 (T / ‖B.det‖) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  filter_upwards [htop (2 * r)] with m hm
  have hM : ((A * B⁻¹ - ζ m) + (A * B⁻¹ - ζ m)ᴴ - ((2 * r : ℝ) : ℂ) • 1).PosSemidef := by
    have e : (A * B⁻¹ - ζ m) + (A * B⁻¹ - ζ m)ᴴ - ((2 * r : ℝ) : ℂ) • 1 =
        (A * B⁻¹ + (A * B⁻¹)ᴴ) + (-(ζ m + (ζ m)ᴴ) - ((2 * r : ℝ) : ℂ) • 1) := by
      rw [conjTranspose_sub]; abel
    rw [e]
    exact hβ.add hm.posSemidef
  have hdet := det_acc (by linarith) hM
  have e2 : A - ζ m * B = (A * B⁻¹ - ζ m) * B := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h1', Matrix.mul_one]
  rw [e2, det_mul, norm_mul]
  have h3 : T / ‖B.det‖ ≤ r ^ 2 := (le_max_right _ _).trans (by nlinarith)
  calc T = T / ‖B.det‖ * ‖B.det‖ := by field_simp
    _ ≤ r ^ 2 * ‖B.det‖ := by gcongr
    _ ≤ _ := by gcongr

end BoundaryValueTerms
end UniformisedCompactification

namespace UniformisedCompactification
namespace BoundaryValueTerms

theorem orth_id {a b x : Fin 2 → ℂ} (hc : star (b 0) * a 0 + star (b 1) * a 1 = 0) :
    (star (a 0) * a 0 + star (a 1) * a 1) * (star (b 0) * x 0 + star (b 1) * x 1) =
      -((star (b 1) * star (a 0) - star (b 0) * star (a 1)) * (x 0 * a 1 - x 1 * a 0)) := by
  linear_combination (x 0 * star (a 0) + x 1 * star (a 1)) * hc

theorem sieg_one {A B : Matrix (Fin 2) (Fin 2) ℂ} (hinj : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0 → x = 0)
    (hS : (Aᴴ * B + Bᴴ * A).PosSemidef) (hB : B ≠ 0) (hd : B.det = 0) {ζ : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (htop : ∀ R : ℝ, ∀ᶠ m in atTop, (-(ζ m + (ζ m)ᴴ) - ((R : ℝ) : ℂ) • 1).PosDef) :
    Tendsto (fun m => ‖(A - ζ m * B).det‖) atTop atTop := by
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have ha : A *ᵥ v ≠ 0 := fun h => hv (hinj v h hBv)
  set a := A *ᵥ v with hadef
  have hH : (Aᴴ * B + Bᴴ * A) *ᵥ v = 0 := by
    apply (hS.dotProduct_mulVec_zero_iff (x := v)).1
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero,
      zero_add, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hBv, star_zero, zero_dotProduct]
  have hBa : Bᴴ *ᵥ a = 0 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero, zero_add,
      ← Matrix.mulVec_mulVec] at hH
    exact hH
  set u : Fin 2 → ℂ := ![-star (v 1), star (v 0)] with hudef
  have hdU : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    have e : u 0 * v 1 - u 1 * v 0 = -(star v ⬝ᵥ v) := by
      simp [u, dotProduct, Fin.sum_univ_two]; ring
    rw [e, neg_ne_zero]
    exact (Matrix.dotProduct_star_self_pos_iff.2 hv).ne'
  set b := B *ᵥ u with hbdef
  have hb : b ≠ 0 := by
    intro hb0
    apply hB
    set U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![u 0, v 0], ![u 1, v 1]] with hU
    have hUd : U.det ≠ 0 := by
      have e : U.det = u 0 * v 1 - u 1 * v 0 := by simp [U, det_fin_two]; ring
      rw [e]; exact hdU
    have hBU : B * U = 0 := by
      ext i j
      have e1 : (B *ᵥ u) i = 0 := by rw [← hbdef, hb0]; rfl
      have e2 := congrFun hBv i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2
      fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination e1 | linear_combination e2
    have := congrArg (· * U⁻¹) hBU
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.2 hUd)] using this
  have horth : star (b 0) * a 0 + star (b 1) * a 1 = 0 := by
    have : star b ⬝ᵥ a = 0 := by
      rw [hbdef, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hBa, dotProduct_zero]
    simpa [dotProduct, Fin.sum_univ_two] using this
  have hsa : 0 < ‖star (a 0) * a 0 + star (a 1) * a 1‖ := by
    have := Matrix.dotProduct_star_self_pos_iff.2 ha
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at this
    exact norm_pos_iff.2 this.ne'
  set μ := star (b 1) * star (a 0) - star (b 0) * star (a 1)
  have hsb : 0 < (star b ⬝ᵥ b).re := (Complex.pos_iff.1 (Matrix.dotProduct_star_self_pos_iff.2 hb)).1
  set C0 := ‖star b ⬝ᵥ (A *ᵥ u)‖
  have hx : ∀ m, star b ⬝ᵥ ((A - ζ m * B) *ᵥ u) = star b ⬝ᵥ (A *ᵥ u) - star b ⬝ᵥ (ζ m *ᵥ b) := by
    intro m; rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub]
  have hgrow : Tendsto (fun m => ‖star b ⬝ᵥ ((A - ζ m * B) *ᵥ u)‖) atTop atTop := by
    refine tendsto_atTop.2 fun T => ?_
    filter_upwards [htop (2 * (T + C0) / (star b ⬝ᵥ b).re)] with m hm
    have h1 := re_quad hm.posSemidef b
    rw [div_mul_cancel₀ _ hsb.ne'] at h1
    have h2 := Complex.re_le_norm (star b ⬝ᵥ ((A - ζ m * B) *ᵥ u))
    have h3 := (neg_le_abs _).trans (Complex.abs_re_le_norm (star b ⬝ᵥ (A *ᵥ u)))
    rw [hx, Complex.sub_re] at h2
    rw [hx]
    linarith
  have hkey : ∀ m, ‖star b ⬝ᵥ ((A - ζ m * B) *ᵥ u)‖ * ‖star (a 0) * a 0 + star (a 1) * a 1‖ ≤
      (‖μ‖ + 1) * ‖u 0 * v 1 - u 1 * v 0‖ * ‖(A - ζ m * B).det‖ := by
    intro m
    set x := (A - ζ m * B) *ᵥ u
    have hPv : (A - ζ m * B) *ᵥ v = a := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero, sub_zero]
    have e1 := det_cols (A - ζ m * B) u v
    rw [hPv] at e1
    have e2 := orth_id (x := x) horth
    have e3 : star b ⬝ᵥ x = star (b 0) * x 0 + star (b 1) * x 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [e3, mul_comm]
    have e4 := congrArg norm e2
    rw [norm_mul, norm_neg, norm_mul, ← e1, norm_mul] at e4
    rw [e4]
    have := norm_nonneg (A - ζ m * B).det
    have := norm_nonneg (u 0 * v 1 - u 1 * v 0)
    nlinarith [norm_nonneg μ]
  have hc : 0 < ‖star (a 0) * a 0 + star (a 1) * a 1‖ / ((‖μ‖ + 1) * ‖u 0 * v 1 - u 1 * v 0‖) := by
    have := norm_pos_iff.2 hdU
    positivity
  refine tendsto_atTop_mono (fun m => ?_) (hgrow.const_mul_atTop hc)
  have h0 : 0 < (‖μ‖ + 1) * ‖u 0 * v 1 - u 1 * v 0‖ := by
    have := norm_pos_iff.2 hdU
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm]
  linarith [hkey m]

end BoundaryValueTerms
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms

def minor2 {K : Type} [Field K] {m : Type} (M : Matrix m (Fin 2) K) (i j : m) : K :=
  M i 0 * M j 1 - M i 1 * M j 0

theorem ker_of_minors {K : Type} [Field K] {m : Type} [Fintype m] (M : Matrix m (Fin 2) K)
    (h : ∀ i j, minor2 M i j = 0) : ∃ x : Fin 2 → K, x ≠ 0 ∧ M *ᵥ x = 0 := by
  by_cases hall : ∀ i, M i 0 = 0 ∧ M i 1 = 0
  · refine ⟨![1, 0], fun h0 => by simpa using congrFun h0 0, ?_⟩
    funext i
    simp [mulVec, dotProduct, Fin.sum_univ_two, (hall i).1]
  · push Not at hall
    obtain ⟨i₀, hi⟩ := hall
    refine ⟨![M i₀ 1, -M i₀ 0], fun h0 => ?_, ?_⟩
    · have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact hi (by simpa using e1) e0
    · funext j
      have := h i₀ j
      simp only [minor2] at this
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -this

theorem minors_of_ker {K : Type} [Field K] {m : Type} [Fintype m] (M : Matrix m (Fin 2) K)
    {x : Fin 2 → K} (hx : x ≠ 0) (h : M *ᵥ x = 0) (i j : m) : minor2 M i j = 0 := by
  have ei := congrFun h i
  have ej := congrFun h j
  simp [mulVec, dotProduct, Fin.sum_univ_two] at ei ej
  have h0 : minor2 M i j * x 0 = 0 := by simp only [minor2]; linear_combination M j 1 * ei - M i 1 * ej
  have h1 : minor2 M i j * x 1 = 0 := by simp only [minor2]; linear_combination M i 0 * ej - M j 0 * ei
  by_contra hne
  apply hx
  funext k
  fin_cases k
  · exact (mul_eq_zero.1 h0).resolve_left hne
  · exact (mul_eq_zero.1 h1).resolve_left hne

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem ker_descend {m : Type} [Fintype m] (M : Matrix m (Fin 2) F) (w : InfinitePlace F)
    {x : Fin 2 → ℂ} (hx : x ≠ 0) (h : M.map w.embedding *ᵥ x = 0) :
    ∃ y : Fin 2 → F, y ≠ 0 ∧ M *ᵥ y = 0 := by
  refine ker_of_minors M fun i j => ?_
  have := minors_of_ker _ hx h i j
  simp only [minor2, Matrix.map_apply] at this
  refine (map_eq_zero_iff w.embedding w.embedding.injective).1 ?_
  simp only [minor2, map_sub, map_mul]
  exact this

theorem inj_place {m : Type} [Fintype m] {M : Matrix m (Fin 2) F} (hM : Function.Injective M.mulVec)
    (w : InfinitePlace F) (x : Fin 2 → ℂ) (hx : M.map w.embedding *ᵥ x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨y, hy, hMy⟩ := ker_descend M w hne hx
  exact hy (hM (by rw [hMy, Matrix.mulVec_zero]))

theorem mulVec_one_eq_zero_of_re_neg {A B : Matrix (Fin 2) (Fin 2) ℂ} (hS : (Aᴴ * B + Bᴴ * A).PosSemidef) {y : Fin 2 → ℂ}
    {s : ℂ} (hs : s.re < 0) (h0 : (B *ᵥ y) 0 = 0) (h1 : (A *ᵥ y) 1 = s * (B *ᵥ y) 1) :
    (B *ᵥ y) 1 = 0 := by
  have hq := hS.dotProduct_mulVec_nonneg y
  have e : star y ⬝ᵥ ((Aᴴ * B + Bᴴ * A) *ᵥ y) =
      star (A *ᵥ y) ⬝ᵥ (B *ᵥ y) + star (B *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
    have hlp : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ), star y ⬝ᵥ (Mᴴ *ᵥ u) = star (M *ᵥ y) ⬝ᵥ u :=
      fun M u => by rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, hlp, hlp]
  rw [e] at hq
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, h0, h1, star_zero, zero_mul, mul_zero,
    zero_add, star_mul'] at hq
  set v := (B *ᵥ y) 1
  have hq' := (Complex.nonneg_iff.1 hq).1
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.mul_im] at hq'
  have hv : v.re ^ 2 + v.im ^ 2 = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg v.re, sq_nonneg v.im]

theorem klingen_dichotomy {A B : Matrix (Fin 2) (Fin 2) ℂ} (hS : (Aᴴ * B + Bᴴ * A).PosSemidef) {z : ℂ}
    (hz : z.re < 0) (hκ : (B 0 1 * A 1 0 - B 0 0 * A 1 1) + z * B.det = 0) :
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ (A *ᵥ x) 1 = 0 ∧ B *ᵥ x = 0 := by
  set R : Matrix (Fin 2) (Fin 2) ℂ := !![B 0 0, B 0 1; A 1 0 - z * B 1 0, A 1 1 - z * B 1 1]
  have hR : R.det = 0 := by
    simp only [R, det_fin_two_of]
    rw [det_fin_two] at hκ
    linear_combination -hκ
  obtain ⟨x, hx, hRx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hR
  have e0 := congrFun hRx 0
  have e1 := congrFun hRx 1
  simp [R, mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hb0 : (B *ᵥ x) 0 = 0 := by simp [mulVec, dotProduct, Fin.sum_univ_two]; exact e0
  have ha1 : (A *ᵥ x) 1 = z * (B *ᵥ x) 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination e1
  have hb1 := mulVec_one_eq_zero_of_re_neg hS hz hb0 ha1
  refine ⟨x, hx, by rw [ha1, hb1, mul_zero], ?_⟩
  funext i; fin_cases i
  · exact hb0
  · exact hb1

end BoundaryValueTerms
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms
open MajorantStandardSequence

theorem kl_id (A B ζ : Matrix (Fin 2) (Fin 2) ℂ) : (A - ζ * B).det =
    ζ 0 0 * ((B 0 1 * A 1 0 - B 0 0 * A 1 1) + ζ 1 1 * B.det) + (A - !![0, ζ 0 1; ζ 1 0, ζ 1 1] * B).det := by
  simp [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

theorem boundedSeq_sub {u v : ℕ → ℂ} (hu : IsBoundedSequence₂ u) (hv : IsBoundedSequence₂ v) : IsBoundedSequence₂ (fun m => u m - v m) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem boundedSeq_det {P : ℕ → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ i j, IsBoundedSequence₂ fun m => P m i j) :
    IsBoundedSequence₂ fun m => (P m).det := by
  simp only [det_fin_two]
  exact boundedSeq_sub ((h 0 0).mul (h 1 1)) ((h 0 1).mul (h 1 0))

theorem boundedSeq_entry_sub_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) {Q : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i j, IsBoundedSequence₂ fun m => Q m i j) (i j : Fin 2) : IsBoundedSequence₂ fun m => (A - Q m * B) i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact boundedSeq_sub (IsBoundedSequence₂.const _) (((h i 0).mul (IsBoundedSequence₂.const _)).add ((h i 1).mul (IsBoundedSequence₂.const _)))

theorem kl_grow {A B : Matrix (Fin 2) (Fin 2) ℂ} {ζ : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hκ : (B 0 1 * A 1 0 - B 0 0 * A 1 1) + z * B.det ≠ 0) (hlim : Tendsto (fun m => ζ m 1 1) atTop (𝓝 z))
    (hb01 : IsBoundedSequence₂ fun m => ζ m 0 1) (hb10 : IsBoundedSequence₂ fun m => ζ m 1 0)
    (htop : Tendsto (fun m => -(ζ m 0 0).re) atTop atTop) :
    Tendsto (fun m => ‖(A - ζ m * B).det‖) atTop atTop := by
  set κ : ℂ → ℂ := fun s => (B 0 1 * A 1 0 - B 0 0 * A 1 1) + s * B.det with hκd
  have hκl : Tendsto (fun m => κ (ζ m 1 1)) atTop (𝓝 (κ z)) :=
    tendsto_const_nhds.add (hlim.mul tendsto_const_nhds)
  have hpos : 0 < ‖κ z‖ := norm_pos_iff.2 hκ
  have hev : ∀ᶠ m in atTop, ‖κ z‖ / 2 < ‖κ (ζ m 1 1)‖ :=
    hκl.norm.eventually (lt_mem_nhds (by linarith))
  have hQ : ∀ i j, IsBoundedSequence₂ fun m => (!![0, ζ m 0 1; ζ m 1 0, ζ m 1 1] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using IsBoundedSequence₂.const (0 : ℂ)
    · simpa using hb01
    · simpa using hb10
    · simpa using IsBoundedSequence₂.of_tendsto hlim
  obtain ⟨Cr, hCr⟩ := boundedSeq_det fun i j => boundedSeq_entry_sub_mul A B hQ i j
  refine tendsto_atTop.2 fun T => ?_
  filter_upwards [hev, tendsto_atTop.1 htop (2 * (T + Cr) / ‖κ z‖)] with m hm hm2
  rw [kl_id]
  have h1 : -(ζ m 0 0).re ≤ ‖ζ m 0 0‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have h2 := hCr m
  have h3 : ‖ζ m 0 0 * κ (ζ m 1 1)‖ - ‖(A - !![0, ζ m 0 1; ζ m 1 0, ζ m 1 1] * B).det‖ ≤
      ‖ζ m 0 0 * κ (ζ m 1 1) + (A - !![0, ζ m 0 1; ζ m 1 0, ζ m 1 1] * B).det‖ := by
    have := norm_sub_le (ζ m 0 0 * κ (ζ m 1 1) + (A - !![0, ζ m 0 1; ζ m 1 0, ζ m 1 1] * B).det)
      ((A - !![0, ζ m 0 1; ζ m 1 0, ζ m 1 1] * B).det)
    simp only [add_sub_cancel_right] at this
    linarith
  rw [norm_mul] at h3
  have h4 : 2 * (T + Cr) ≤ ‖ζ m 0 0‖ * ‖κ z‖ := by
    rw [div_le_iff₀ hpos] at hm2; nlinarith
  have h5 : ‖ζ m 0 0‖ * (‖κ z‖ / 2) ≤ ‖ζ m 0 0‖ * ‖κ (ζ m 1 1)‖ :=
    mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
  show T ≤ ‖ζ m 0 0 * κ (ζ m 1 1) + _‖
  nlinarith

end BoundaryValueTerms
end UniformisedCompactification

namespace UniformisedCompactification
namespace BoundaryValueTerms

theorem kl_contr {A B : Matrix (Fin 2) (Fin 2) ℂ} (hinj : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0 → x = 0)
    (hS : (Aᴴ * B + Bᴴ * A).PosSemidef) {x : Fin 2 → ℂ} (hAx : A *ᵥ x = ![1, 0]) (hBx : B *ᵥ x = 0) :
    ∃ D : ℂ → ℂ, Continuous D ∧ (∀ ζ : Matrix (Fin 2) (Fin 2) ℂ, (A - ζ * B).det = D (ζ 1 1)) ∧
      ∀ s : ℂ, s.re < 0 → D s ≠ 0 := by
  have hx : x ≠ 0 := by
    rintro rfl
    have := congrFun hAx 0
    simp at this
  set y : Fin 2 → ℂ := ![-star (x 1), star (x 0)] with hydef
  have hd : x 0 * y 1 - x 1 * y 0 ≠ 0 := by
    have e : x 0 * y 1 - x 1 * y 0 = star x ⬝ᵥ x := by
      simp [y, dotProduct, Fin.sum_univ_two]; ring
    rw [e]
    exact (Matrix.dotProduct_star_self_pos_iff.2 hx).ne'
  have hH : (Aᴴ * B + Bᴴ * A) *ᵥ x = 0 := by
    apply (hS.dotProduct_mulVec_zero_iff (x := x)).1
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero,
      zero_add, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hBx, star_zero, zero_dotProduct]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero, zero_add,
    ← Matrix.mulVec_mulVec, hAx] at hH
  have hB00 : B 0 0 = 0 := by
    have := congrFun hH 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two, conjTranspose_apply] using this
  have hB01 : B 0 1 = 0 := by
    have := congrFun hH 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, conjTranspose_apply] using this
  set w := B *ᵥ y with hw
  have hw0 : w 0 = 0 := by simp [w, mulVec, dotProduct, Fin.sum_univ_two, hB00, hB01]
  refine ⟨fun s => ((A *ᵥ y) 1 - s * w 1) / (x 0 * y 1 - x 1 * y 0), by fun_prop, fun ζ => ?_,
    fun s hs h0 => ?_⟩
  · rw [eq_div_iff hd]
    have e := det_cols (A - ζ * B) x y
    have hPx : (A - ζ * B) *ᵥ x = ![1, 0] := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero, sub_zero, hAx]
    rw [hPx] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, zero_mul,
      sub_zero] at e
    rw [e, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← hw]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw0]
  · rw [div_eq_zero_iff, or_iff_left hd, sub_eq_zero] at h0
    have hb1 : w 1 = 0 := mulVec_one_eq_zero_of_re_neg hS hs hw0 h0
    have ha1 : (A *ᵥ y) 1 = 0 := by rw [h0, hb1, mul_zero]
    set c := (A *ᵥ y) 0
    have hv : y - c • x = 0 := by
      refine hinj _ ?_ ?_
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx]
        funext i; fin_cases i
        · simp [c]
        · simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
          rw [ha1]; simp
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBx, smul_zero, sub_zero, ← hw]
        funext i; fin_cases i
        · exact hw0
        · exact hb1
    have hy : y = c • x := sub_eq_zero.1 hv
    apply hd
    rw [hy]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end BoundaryValueTerms
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms
open MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem prod_top {ι : Type} (s : Finset ι) (hs : s.Nonempty) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop atTop) : Tendsto (fun m => ∏ i ∈ s, f i m) atTop atTop := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha hs ih =>
    simp only [Finset.prod_cons]
    exact (h a (by simp)).atTop_mul_atTop₀ (ih fun i hi => h i (by simp [hi]))

theorem term_zero {k : ℕ} (hk : 0 < k) {p : ℕ → ℂ} (h : Tendsto (fun m => ‖p m‖) atTop atTop) :
    Tendsto (fun m => ((p m) ^ k)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv, norm_pow]
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk.ne').comp h)

theorem pair_std (N : Matrix RankFourIndex (Fin 2) F) (ζ : PlacewiseMatrixTwo F) : planeFramePairing₂ N (standardFrame₂ ζ) =
    ∏ w, ((N.map w.embedding).toRows₁ - ζ w * (N.map w.embedding).toRows₂).det := by
  simp only [planeFramePairing₂, standardFrame₂, det_std]

theorem form_place {N : Matrix RankFourIndex (Fin 2) F} (hN : IsSemi N) (w : InfinitePlace F) :
    ((N.map w.embedding).toRows₁ᴴ * (N.map w.embedding).toRows₂ +
      (N.map w.embedding).toRows₂ᴴ * (N.map w.embedding).toRows₁).PosSemidef := by
  have h := hN.2 w
  rw [← fromRows_toRows (N.map w.embedding), frame_form] at h
  exact h

theorem inj_blocks {N : Matrix RankFourIndex (Fin 2) F} (hN : IsSemi N) (w : InfinitePlace F) (x : Fin 2 → ℂ)
    (h1 : (N.map w.embedding).toRows₁ *ᵥ x = 0) (h2 : (N.map w.embedding).toRows₂ *ᵥ x = 0) : x = 0 := by
  refine inj_place hN.1 w x ?_
  rw [← fromRows_toRows (N.map w.embedding), fromRows_mulVec, h1, h2]
  funext i; rcases i with i | i <;> rfl

theorem rows_ne {N : Matrix RankFourIndex (Fin 2) F} (hB : N.toRows₂ ≠ 0) (w : InfinitePlace F) :
    (N.map w.embedding).toRows₂ ≠ 0 := by
  intro h
  apply hB
  ext i j
  have := congrFun (congrFun h i) j
  simp only [toRows₂_apply, Matrix.map_apply, Matrix.zero_apply] at this
  exact (map_eq_zero_iff _ w.embedding.injective).1 this

theorem mulVec_rows {R : Type} [CommRing R] (N : Matrix RankFourIndex (Fin 2) R) (y : Fin 2 → R) :
    N *ᵥ y = Sum.elim (N.toRows₁ *ᵥ y) (N.toRows₂ *ᵥ y) := by
  funext i; rcases i with i | i <;> rfl

theorem sieg_term {N : Matrix RankFourIndex (Fin 2) F} (hN : IsSemi N) {k : ℕ} (hk : 0 < k) :
    ∃ ℓ : ℂ, (∀ ζ, IsSiegelStandardSeq ζ → Tendsto (fun m => ((planeFramePairing₂ N (standardFrame₂ (ζ m))) ^ k)⁻¹) atTop (𝓝 ℓ)) ∧
      (ℓ ≠ 0 → standardIsotropicSubspace₂ F false ≤ spanL N) := by
  by_cases hB : N.toRows₂ = 0
  · have hBw : ∀ w : InfinitePlace F, (N.map w.embedding).toRows₂ = 0 := by
      intro w; ext i j
      simp only [toRows₂_apply, Matrix.map_apply, Matrix.zero_apply]
      rw [show N (Sum.inr i) j = N.toRows₂ i j from rfl, hB]; simp
    have hc : ∀ ζ : PlacewiseMatrixTwo F, planeFramePairing₂ N (standardFrame₂ ζ) = planeFramePairing₂ N (standardFrame₂ fun _ => 0) := by
      intro ζ; simp only [pair_std, hBw, Matrix.mul_zero, sub_zero]
    refine ⟨((planeFramePairing₂ N (standardFrame₂ fun _ => 0)) ^ k)⁻¹, fun ζ _ => ?_, fun _ => ?_⟩
    · simp only [hc]; exact tendsto_const_nhds
    · have hA : N.toRows₁.det ≠ 0 := by
        intro h0
        obtain ⟨x, hx, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
        apply hx
        refine hN.1 ?_
        rw [Matrix.mulVec_zero, mulVec_rows, hAx, hB, Matrix.zero_mulVec]
        funext i; rcases i with i | i <;> rfl
      intro v hv
      obtain ⟨h0, h1⟩ := (mem_two v).1 hv
      refine ⟨N.toRows₁⁻¹ *ᵥ fun i => v (Sum.inl i), ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [mulVec_rows, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec, hB, Matrix.zero_mulVec]
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i
        · exact h0.symm
        · exact h1.symm
  · refine ⟨0, fun ζ hs => term_zero hk ?_, fun h => absurd rfl h⟩
    simp only [pair_std, norm_prod]
    refine prod_top _ Finset.univ_nonempty fun w _ => ?_
    have hBw := rows_ne hB w
    by_cases hd : ((N.map w.embedding).toRows₂).det = 0
    · exact sieg_one (inj_blocks hN w) (form_place hN w) hBw hd (fun R => hs.top w R)
    · exact sieg_two (form_place hN w) hd (fun R => hs.top w R)

end BoundaryValueTerms
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundaryValueTerms
open MajorantStandardSequence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem e0_place {N : Matrix RankFourIndex (Fin 2) F} {x : Fin 2 → F} (hx : N *ᵥ x = Pi.single (Sum.inl 0) 1)
    (w : InfinitePlace F) : (N.map w.embedding).toRows₁ *ᵥ (fun i => w.embedding (x i)) = ![1, 0] ∧
      (N.map w.embedding).toRows₂ *ᵥ (fun i => w.embedding (x i)) = 0 := by
  have h := vec_map w N x
  rw [hx, mulVec_rows] at h
  constructor
  · funext i
    have := congrFun h (Sum.inl i)
    simp only [Sum.elim_inl] at this
    rw [← this]
    fin_cases i <;> simp [Pi.single_apply]
  · funext i
    have := congrFun h (Sum.inr i)
    simp only [Sum.elim_inr] at this
    rw [← this]
    simp [Pi.single_apply]

theorem e0_descend {N : Matrix RankFourIndex (Fin 2) F} (hN : IsSemi N) (w : InfinitePlace F) {x : Fin 2 → ℂ}
    (hx : x ≠ 0) (hx1 : ((N.map w.embedding).toRows₁ *ᵥ x) 1 = 0)
    (hx2 : (N.map w.embedding).toRows₂ *ᵥ x = 0) : ∃ y : Fin 2 → F, N *ᵥ y = Pi.single (Sum.inl 0) 1 := by
  set M3 : Matrix (Fin 3) (Fin 2) F := Matrix.of fun r j => N (![Sum.inl 1, Sum.inr 0, Sum.inr 1] r) j
  have hM3 : M3.map w.embedding *ᵥ x = 0 := by
    funext r
    fin_cases r
    · simpa [M3, mulVec, dotProduct] using hx1
    · have := congrFun hx2 0; simpa [M3, mulVec, dotProduct] using this
    · have := congrFun hx2 1; simpa [M3, mulVec, dotProduct] using this
  obtain ⟨y, hy, hMy⟩ := ker_descend M3 w hx hM3
  have hNy : N *ᵥ y = (N *ᵥ y) (Sum.inl 0) • Pi.single (Sum.inl 0) 1 := by
    funext i
    rcases i with i | i <;> fin_cases i
    · simp
    · have := congrFun hMy 0; simpa [M3, mulVec, dotProduct] using this
    · have := congrFun hMy 1; simpa [M3, mulVec, dotProduct] using this
    · have := congrFun hMy 2; simpa [M3, mulVec, dotProduct] using this
  have hc : (N *ᵥ y) (Sum.inl 0) ≠ 0 := by
    intro h0
    apply hy
    apply hN.1
    rw [hNy, h0, zero_smul, Matrix.mulVec_zero]
  refine ⟨((N *ᵥ y) (Sum.inl 0))⁻¹ • y, ?_⟩
  generalize (N *ᵥ y) (Sum.inl 0) = c at hNy hc ⊢
  rw [Matrix.mulVec_smul, hNy, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem kl_term {N : Matrix RankFourIndex (Fin 2) F} (hN : IsSemi N) {k : ℕ} (hk : 0 < k) :
    ∃ ℓ : (InfinitePlace F → ℂ) → ℂ, (∀ ζ z, IsKlingenStandardSeq ζ z →
      Tendsto (fun m => ((planeFramePairing₂ N (standardFrame₂ (ζ m))) ^ k)⁻¹) atTop (𝓝 (ℓ z))) ∧
      ∀ z, ℓ z ≠ 0 → standardIsotropicSubspace₂ F true ≤ spanL N := by
  by_cases hP : ∃ x : Fin 2 → F, N *ᵥ x = Pi.single (Sum.inl 0) 1
  · obtain ⟨x, hx⟩ := hP
    choose D hDc hDid hDnz using fun w =>
      kl_contr (inj_blocks hN w) (form_place hN w) (e0_place hx w).1 (e0_place hx w).2
    refine ⟨fun z => ((∏ w, D w (z w)) ^ k)⁻¹, fun ζ z hs => ?_, fun z _ => ?_⟩
    · have e1 : ∀ m, planeFramePairing₂ N (standardFrame₂ (ζ m)) = ∏ w, D w (ζ m w 1 1) := fun m => by
        rw [pair_std]; exact Finset.prod_congr rfl fun w _ => hDid w _
      simp only [e1]
      have hlim : Tendsto (fun m => ∏ w, D w (ζ m w 1 1)) atTop (𝓝 (∏ w, D w (z w))) :=
        tendsto_finsetProd _ fun w _ => ((hDc w).tendsto _).comp (hs.lim w)
      have hne : ∏ w, D w (z w) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hDnz w _ (hs.neg w)
      exact (hlim.pow k).inv₀ (pow_ne_zero _ hne)
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := (mem_one v).1 hv
      refine ⟨v (Sum.inl 0) • x, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_smul, hx]
      funext i
      rcases i with i | i <;> fin_cases i <;> simp [Pi.single_apply, h1, h2, h3]
  · refine ⟨fun _ => 0, fun ζ z hs => term_zero hk ?_, fun z h => absurd rfl h⟩
    simp only [pair_std, norm_prod]
    refine prod_top _ Finset.univ_nonempty fun w _ => ?_
    have hκ : ((N.map w.embedding).toRows₂ 0 1 * (N.map w.embedding).toRows₁ 1 0 -
        (N.map w.embedding).toRows₂ 0 0 * (N.map w.embedding).toRows₁ 1 1) +
        z w * ((N.map w.embedding).toRows₂).det ≠ 0 := by
      intro h0
      obtain ⟨x, hx, hx1, hx2⟩ := klingen_dichotomy (form_place hN w) (hs.neg w) h0
      exact hP (e0_descend hN w hx hx1 hx2)
    have hdiag : Tendsto (fun m => -(ζ m w 0 0).re) atTop atTop := by
      have := q0_top hs w
      simp only [diag_re] at this
      have e : (fun m => -(ζ m w 0 0).re) = fun m => (1 / 2 : ℝ) * (-2 * (ζ m w 0 0).re) := by
        funext m; ring
      rw [e]
      exact this.const_mul_atTop (by norm_num)
    obtain ⟨C, hC⟩ := hs.bdd
    exact kl_grow (ζ := fun m => ζ m w) hκ (hs.lim w) ⟨C, fun m => (hC m w).1⟩
      ⟨C, fun m => (hC m w).2.1⟩ hdiag

end BoundaryValueTerms

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundaryValueTerms MajorantStandardSequence in
theorem bvTerm : TermwiseBoundaryLimits₂ F := by
  intro M hM k hk g hg
  have hN : IsSemi (g⁻¹.val * M) := semi_act hM (uni_inverse hg)
  have e : ∀ Z, planeFramePairing₂ M (actF g.val Z) = EisensteinHermitianForm.placeEmbeddingProduct g.val.det * planeFramePairing₂ (g⁻¹.val * M) Z := fun Z => by
    rw [← EisensteinHermitianForm.planePairing_act, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  obtain ⟨ℓ2, h2, h2'⟩ := sieg_term hN hk
  obtain ⟨ℓ1, h1, h1'⟩ := kl_term hN hk
  have hle : ∀ one, standardIsotropicSubspace₂ F one ≤ spanL (g⁻¹.val * M) → cuspSubspace₂ g one ≤ spanL M := by
    intro one h v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    obtain ⟨a, ha⟩ := h hu
    refine ⟨a, ?_⟩
    simp only [Matrix.mulVecLin_apply] at ha ⊢
    rw [← ha, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  refine ⟨fun δ => ((EisensteinHermitianForm.placeEmbeddingProduct g.val.det) ^ k)⁻¹ * Option.elim δ ℓ2 ℓ1, fun ζ δ hs => ?_,
    fun δ hδ => ?_⟩
  · simp only [e, mul_pow, mul_inv]
    refine Tendsto.const_mul _ ?_
    cases δ with
    | none => exact h2 ζ hs
    | some z => exact h1 ζ z hs
  · have hδ' := right_ne_zero_of_mul hδ
    cases δ with
    | none => exact hle false (h2' hδ')
    | some z => exact hle true (h1' z hδ')

theorem seriesBoundaryValues_of_holomorphic₂ (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) (hH : BoundaryValueHolomorphic F) : SeriesBoundaryValues₂ F :=
  boundaryValues_of_dominated_termwise_holomorphic (bvDom h1 h2 h4) bvTerm hH

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundedHolomorphicLimit
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundaryValueTerms MajorantStandardSequence

def InSiegelRegion (c C : ℝ) (ζ : PlacewiseMatrixTwo F) : Prop :=
  ∀ w, (-(ζ w + (ζ w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ w - (ζ w)ᴴ) i j‖ ≤ C

theorem region_dom (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) {Γ : Subgroup (GL RankFourIndex F)} {Λ n}
    (hA : Arith Γ Λ n) {L} (hL : IsSemi L) {k} (hk : IsWt k) {g : GL RankFourIndex F} (hg : IsUni g)
    {c : ℝ} (C : ℝ) (hc : 0 < c) : ∃ b : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ, Summable b ∧
      ∀ ζ : PlacewiseMatrixTwo F, InDom ζ → InSiegelRegion c C ζ → ∀ q,
        planeFramePairing₂ (q.out.1.val * L) (actF g.val (standardFrame₂ ζ)) ≠ 0 ∧
          ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame₂ ζ))‖ ≤ b q := by
  obtain ⟨κ, hκ, hκb⟩ := h4 c C hc
  have hdom1 : InDom (fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℂ) : PlacewiseMatrixTwo F) := by
    intro w
    show (-((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ)).PosDef
    have e : -((-1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1)ᴴ) = 1 + 1 := by
      rw [conjTranspose_neg, conjTranspose_one, neg_add, neg_neg]
    rw [e]
    exact Matrix.PosDef.one.add Matrix.PosDef.one
  have hZ₀ : IsNeg (actF g.val (standardFrame₂ fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
    act_neg hg (std_neg hdom1)
  obtain ⟨hq, hsum⟩ := sum_at h1 h2 hA hL hk hZ₀
  refine ⟨fun q => (κ ^ k)⁻¹ * ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame₂ fun _ => -1))‖, hsum.mul_left _, ?_⟩
  intro ζ hζ hR q
  have hγ := hA.uni _ q.out.2
  have hM : IsSemi (g⁻¹.val * (q.out.1.val * L)) := semi_act (semi_act hL hγ) (uni_inverse hg)
  have e : ∀ Z, planeFramePairing₂ (q.out.1.val * L) (actF g.val Z) =
      EisensteinHermitianForm.placeEmbeddingProduct g.val.det * planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) Z := by
    intro Z
    rw [← EisensteinHermitianForm.planePairing_act, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  have hb := hκb ζ hζ hR _ hM
  have hq0 := hq q
  rw [e, norm_mul] at hq0
  set d := ‖EisensteinHermitianForm.placeEmbeddingProduct g.val.det‖ with hdd
  set p₀ := ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ fun _ => -1)‖ with hp₀
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, zero_mul] at hq0
    exact lt_irrefl 0 hq0
  have hp0 : 0 < p₀ := by
    by_contra h
    have h0 : p₀ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, mul_zero] at hq0
    exact lt_irrefl 0 hq0
  have hpos : 0 < ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ ζ)‖ := (mul_pos hκ hp0).trans_le hb
  refine ⟨?_, ?_⟩
  · rw [e]
    refine mul_ne_zero (norm_pos_iff.1 hd) (norm_pos_iff.1 hpos)
  · unfold seriesTerm₂
    beta_reduce
    rw [e, e, norm_inv, norm_inv, norm_pow, norm_pow, norm_mul, norm_mul, ← hdd, ← hp₀]
    calc ((d * ‖planeFramePairing₂ (g⁻¹.val * (q.out.1.val * L)) (standardFrame₂ ζ)‖) ^ k)⁻¹ ≤ ((d * (κ * p₀)) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hd.le) k)
      _ = (κ ^ k)⁻¹ * ((d * p₀) ^ k)⁻¹ := by rw [mul_left_comm, mul_pow, mul_inv]

theorem diag_form (d : Fin 2 → ℂ) (c : ℝ) :
    -(diagonal d + (diagonal d)ᴴ) - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal fun i => ((-2 * (d i).re - c : ℝ) : ℂ) := by
  rw [diagonal_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, Pi.star_apply]
    apply Complex.ext <;> simp
    ring
  · simp [h]

theorem diag_semi {d : Fin 2 → ℂ} {c : ℝ} (h : ∀ i, c ≤ -2 * (d i).re) :
    (-(diagonal d + (diagonal d)ᴴ) - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  rw [diag_form, posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.2 (by linarith [h i])

theorem diag_def {d : Fin 2 → ℂ} (h : ∀ i, (d i).re < 0) :
    (-(diagonal d + (diagonal d)ᴴ)).PosDef := by
  have e := diag_form d 0
  simp only [Complex.ofReal_zero, zero_smul, sub_zero] at e
  rw [e, posDef_diagonal_iff]
  intro i
  exact Complex.zero_lt_real.2 (by linarith [h i])

theorem diag_skew {d : Fin 2 → ℂ} {C : ℝ} (h : ∀ i, 2 * |(d i).im| ≤ C) (i j : Fin 2) :
    ‖(diagonal d - (diagonal d)ᴴ) i j‖ ≤ C := by
  rw [diagonal_conjTranspose]
  by_cases hij : i = j
  · subst hij
    have e : d i - star (d i) = ((2 * (d i).im : ℝ) : ℂ) * Complex.I := Complex.sub_conj _
    simp only [Matrix.sub_apply, diagonal_apply_eq, Pi.star_apply]
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    simpa using h i
  · have hC : 0 ≤ C := le_trans (by positivity) (h i)
    simpa [hij] using hC

def sliceDiagonal (m : ℕ) (x : ℂ) : Fin 2 → ℂ := ![-((m : ℂ) + 1), x]

def sliceMatrix (m : ℕ) (z : InfinitePlace F → ℂ) : PlacewiseMatrixTwo F := fun w => diagonal (sliceDiagonal m (z w))

theorem sliceDiagonal_re0 (m : ℕ) (x : ℂ) : (sliceDiagonal m x 0).re = -((m : ℝ) + 1) := by simp [sliceDiagonal]
theorem sliceDiagonal_im0 (m : ℕ) (x : ℂ) : (sliceDiagonal m x 0).im = 0 := by simp [sliceDiagonal]
theorem sliceDiagonal_one (m : ℕ) (x : ℂ) : sliceDiagonal m x 1 = x := by simp [sliceDiagonal]

theorem zeta_dom {z : InfinitePlace F → ℂ} (hz : ∀ w, (z w).re < 0) (m : ℕ) : InDom (sliceMatrix m z) := by
  intro w
  refine diag_def fun i => ?_
  fin_cases i
  · show (sliceDiagonal m (z w) 0).re < 0
    rw [sliceDiagonal_re0]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · show (sliceDiagonal m (z w) 1).re < 0
    rw [sliceDiagonal_one]
    exact hz w

theorem zeta_reg {z : InfinitePlace F → ℂ} {a B : ℝ} (ha : 0 < a) (hz : ∀ w, (z w).re ≤ -a)
    (hB : ∀ w, |(z w).im| ≤ B) (m : ℕ) : InSiegelRegion (min 1 a) (2 * B) (sliceMatrix m z) := by
  intro w
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB w)
  refine ⟨diag_semi fun i => ?_, diag_skew fun i => ?_⟩
  · fin_cases i
    · show min 1 a ≤ -2 * (sliceDiagonal m (z w) 0).re
      rw [sliceDiagonal_re0]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := min_le_left 1 a
      linarith
    · show min 1 a ≤ -2 * (sliceDiagonal m (z w) 1).re
      rw [sliceDiagonal_one]
      have := min_le_right 1 a
      linarith [hz w]
  · fin_cases i
    · show 2 * |(sliceDiagonal m (z w) 0).im| ≤ 2 * B
      rw [sliceDiagonal_im0]
      simpa using hB0
    · show 2 * |(sliceDiagonal m (z w) 1).im| ≤ 2 * B
      rw [sliceDiagonal_one]
      linarith [hB w]

theorem zeta_std {z : InfinitePlace F → ℂ} (hz : ∀ w, (z w).re < 0) :
    IsKlingenStandardSeq (fun m => sliceMatrix m z) z where
  dom := zeta_dom hz
  neg := hz
  lim := fun w => by
    have : ∀ m, sliceMatrix m z w 1 1 = z w := fun m => by simp [sliceMatrix, sliceDiagonal]
    simp only [this]
    exact tendsto_const_nhds
  bdd := ⟨0, fun m w => by simp [sliceMatrix, sliceDiagonal]⟩
  top := fun w => by
    have : ∀ m, (sliceMatrix m z w 0 0).re = -((m : ℝ) + 1) := fun m => by simp [sliceMatrix, sliceDiagonal]
    simp only [this]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

end BoundedHolomorphicLimit
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace BoundedHolomorphicLimit
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundaryValueTerms MajorantStandardSequence

def leftHalfPlanes (F : Type) [Field F] [NumberField F] : Set (InfinitePlace F → ℂ) := {z | ∀ w, (z w).re < 0}

theorem loc_bd (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) {Γ : Subgroup (GL RankFourIndex F)} {Λ n}
    (hA : Arith Γ Λ n) {L} (hL : IsSemi L) {k} (hk : IsWt k) {g : GL RankFourIndex F} (hg : IsUni g)
    {z : InfinitePlace F → ℂ} (hz : z ∈ leftHalfPlanes F) : ∃ r > 0, ball z r ⊆ leftHalfPlanes F ∧
      ∃ u : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ, Summable u ∧ ∀ m q, ∀ x ∈ ball z r,
        planeFramePairing₂ (q.out.1.val * L) (actF g.val (standardFrame₂ (sliceMatrix m x))) ≠ 0 ∧
          ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame₂ (sliceMatrix m x)))‖ ≤ u q := by
  obtain ⟨w₀, hw₀⟩ := Finite.exists_min fun w => -(z w).re
  set a := -(z w₀).re with had
  have ha : 0 < a := by have := hz w₀; linarith
  have hc : 0 < min 1 (a / 2) := lt_min one_pos (by positivity)
  obtain ⟨u, hu, hub⟩ := region_dom h1 h2 h4 hA hL hk hg (2 * (‖z‖ + a)) hc
  have hx : ∀ x ∈ ball z (a / 2), ∀ w, (x w).re ≤ -(a / 2) ∧ |(x w).im| ≤ ‖z‖ + a := by
    intro x hx w
    have h3 : ‖x w - z w‖ < a / 2 :=
      (norm_le_pi_norm (x - z) w).trans_lt (mem_ball_iff_norm.1 hx)
    have h4 : |(x w - z w).re| ≤ ‖x w - z w‖ := Complex.abs_re_le_norm _
    have h5 : |(x w).im| ≤ ‖x w‖ := Complex.abs_im_le_norm _
    have h6 : ‖x w‖ ≤ ‖z w‖ + ‖x w - z w‖ := by
      simpa using norm_add_le (z w) (x w - z w)
    have h7 : ‖z w‖ ≤ ‖z‖ := norm_le_pi_norm z w
    have h8 : a ≤ -(z w).re := hw₀ w
    simp only [Complex.sub_re] at h4
    have h9 := (abs_le.1 (h4.trans h3.le)).2
    exact ⟨by linarith, by linarith⟩
  have hsub : ball z (a / 2) ⊆ leftHalfPlanes F := fun x h w => by
    have := (hx x h w).1
    linarith
  refine ⟨a / 2, by positivity, hsub, u, hu, fun m q x h => ?_⟩
  exact hub _ (zeta_dom (hsub h) m) (zeta_reg (by positivity) (fun w => (hx x h w).1)
    (fun w => (hx x h w).2) m) q

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem diag_diff (m : ℕ) (w : InfinitePlace F) (l j : Fin 2) :
    Differentiable ℂ fun x : InfinitePlace F → ℂ => diagonal (sliceDiagonal m (x w)) l j := by
  by_cases h : l = j
  · subst h
    simp only [diagonal_apply_eq]
    fin_cases l
    · exact differentiable_const _
    · exact differentiable_apply w
  · simp only [diagonal_apply_ne _ h]
    exact differentiable_const _

theorem path_diff (m : ℕ) (g : GL RankFourIndex F) :
    Differentiable ℂ fun x : InfinitePlace F → ℂ => actF g.val (standardFrame₂ (sliceMatrix m x)) := by
  refine differentiable_pi.2 fun w => ?_
  have key : Differentiable ℂ fun x : InfinitePlace F → ℂ =>
      (actF g.val (standardFrame₂ (sliceMatrix m x)) w : RankFourIndex → Fin 2 → ℂ) := by
    refine differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
    simp only [actF, standardFrame₂, sliceMatrix, Matrix.mul_apply]
    refine Differentiable.fun_sum fun l _ => (differentiable_const _).mul ?_
    rcases l with l | l
    · simp only [fromRows_apply_inl]
      exact diag_diff m w l j
    · simp only [fromRows_apply_inr]
      exact differentiable_const _
  exact key

theorem term_diff (M : Matrix RankFourIndex (Fin 2) F) (k m : ℕ) (g : GL RankFourIndex F) {x : InfinitePlace F → ℂ}
    (h : planeFramePairing₂ M (actF g.val (standardFrame₂ (sliceMatrix m x))) ≠ 0) :
    DifferentiableAt ℂ (fun y => ((planeFramePairing₂ M (actF g.val (standardFrame₂ (sliceMatrix m y)))) ^ k)⁻¹) x :=
  (((EisensteinHermitianForm.differentiable_planePairing M).comp (path_diff m g)).differentiableAt.pow k).inv (pow_ne_zero _ h)

end

end BoundedHolomorphicLimit

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open BoundedHolomorphicLimit in
theorem boundaryValueHolomorphic_of (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h4 : TermsDominateBasePoint F) : BoundaryValueHolomorphic F := by
  intro Γ Λ n hA L hL k hk g hg v hv
  refine hol_lim (fun m z => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (sliceMatrix m z)))) (fun z => v (some z))
    (leftHalfPlanes F) (fun m => ?_) (fun z hz => hv _ (some z) (zeta_std hz)) (fun z hz => ?_)
  · refine EisensteinHermitianForm.hol_tsum' (fun (q : Γ ⧸ subspaceStabilizer Γ (spanL L)) x =>
      ((planeFramePairing₂ (q.out.1.val * L) (actF g.val (standardFrame₂ (sliceMatrix m x)))) ^ k)⁻¹) (leftHalfPlanes F) fun z hz => ?_
    obtain ⟨r, hr, -, u, hu, hb⟩ := loc_bd h1 h2 h4 hA hL hk hg hz
    exact ⟨r, hr, u, hu, fun q x hx => ⟨term_diff _ k m g (hb m q x hx).1, (hb m q x hx).2⟩⟩
  · obtain ⟨r, hr, hsub, u, hu, hb⟩ := loc_bd h1 h2 h4 hA hL hk hg hz
    refine ⟨r, hr, hsub, |∑' q, u q|, abs_nonneg _, fun m y hy => ?_⟩
    exact (tsum_of_norm_bounded hu.hasSum fun q => (hb m q y hy).2).trans (le_abs_self _)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem posDef_ev {X : Type} [TopologicalSpace X] (P : X → Matrix (Fin 2) (Fin 2) ℂ) (hP : Continuous P)
    (hH : ∀ x, (P x).IsHermitian) (x₀ : X) (h0 : (P x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (P x).PosDef := by
  have hc : Continuous fun p : X × (Fin 2 → ℂ) => (star p.2 ⬝ᵥ (P p.1) *ᵥ p.2).re := by
    refine Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd) ?_)
    exact Continuous.matrix_mulVec (hP.comp continuous_fst) continuous_snd
  have hK : IsCompact (Metric.sphere (0 : Fin 2 → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x v => 0 < (star v ⬝ᵥ (P x) *ᵥ v).re) fun v hv => by
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h0' : 0 < (star v ⬝ᵥ (P x₀) *ᵥ v).re := (Complex.pos_iff.1 (h0.dotProduct_mulVec_pos hv0)).1
    exact (hc.tendsto (x₀, v)).eventually (lt_mem_nhds h0')
  filter_upwards [h1] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hH x) fun v hv => ?_
  have hre : 0 < (star v ⬝ᵥ (P x) *ᵥ v).re := by
    have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h2 := hx (((‖v‖ : ℂ)⁻¹) • v) (by simp [norm_smul, hr])
    have e : star (((‖v‖ : ℂ)⁻¹) • v) ⬝ᵥ (P x) *ᵥ (((‖v‖ : ℂ)⁻¹) • v) =
        (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (P x) *ᵥ v) := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp [smul_eq_mul, ← mul_assoc]
      left
      field_simp
    rw [e, Complex.re_ofReal_mul] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)
  have him := (hH x).im_star_dotProduct_mulVec_self v
  rw [Complex.pos_iff]
  exact ⟨hre, by simpa using him.symm⟩

theorem splitForm_isHermitian₂ : (Sfm ℂ).IsHermitian := by
  simp [Sfm, IsHermitian, fromBlocks_conjTranspose]

theorem neg_ev {Z₀ : Frame₃ F} (h : IsNeg Z₀) : ∀ᶠ Z in 𝓝 Z₀, IsNeg Z := by
  refine Filter.eventually_all.2 fun w => posDef_ev (fun Z : Frame₃ F => -((Z w)ᴴ * Sfm ℂ * Z w)) ?_ ?_ Z₀ (h w)
  · have hw : Continuous fun Z : Frame₃ F => Z w := continuous_apply w
    exact ((hw.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hw).neg
  · intro Z
    exact (isHermitian_conjTranspose_mul_mul (Z w) splitForm_isHermitian₂).neg

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem conv_of (h1 : TermGeGramDeterminant F) (h2 : EpsteinOrbitSummability₂ F) (h3 : GramDeterminantMonotone F) : TermsLocallySummableBound F := by
  intro Γ Λ n hA L hL k hk Z₀ hZ₀
  obtain ⟨c₁, hc₁, hE1⟩ := h1
  obtain ⟨hgpos, hsum⟩ := h2 Γ Λ n hA L hL k hk Z₀ hZ₀
  obtain ⟨c, C, hc, hC, hev⟩ := MajorantFiniteness.frame_bound hZ₀
  have hp0 := BoundaryValueTerms.peterssonFactor_pos₄ hZ₀
  set ρ : ℝ := max 1 (∑ w, C w / c w) with hρ
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := by linarith
  set K : ℝ := c₁ * (ρ ^ (2 * Fintype.card (InfinitePlace F)))⁻¹ * (petF Z₀ / 2) with hK
  have hK0 : 0 < K := by positivity
  have hpet : ∀ᶠ Z in 𝓝 Z₀, petF Z₀ / 2 < petF Z :=
    (AutomorphyFactorAction.continuous_peterssonFactor₂.tendsto Z₀).eventually (lt_mem_nhds (by linarith))
  have hcmp : ∀ᶠ Z in 𝓝 Z₀, ∀ w v, majorantNormSq₂ (Z₀ w) v ≤ ρ * majorantNormSq₂ (Z w) v := by
    filter_upwards [hev] with Z hZ w v
    have a1 := ((hev.self_of_nhds) w v).2
    have a2 := (hZ w v).1
    have hle : C w / c w ≤ ρ :=
      (Finset.single_le_sum (fun w _ => (div_pos (hC w) (hc w)).le) (Finset.mem_univ w)).trans
        (le_max_right _ _)
    have hcw := hc w
    have hcc : 0 ≤ C w / c w := (div_pos (hC w) hcw).le
    have hm0 : 0 ≤ majorantNormSq₂ (Z w) v := le_trans (by positivity) a2
    calc majorantNormSq₂ (Z₀ w) v ≤ C w * ‖v‖ ^ 2 := a1
      _ = C w / c w * (c w * ‖v‖ ^ 2) := by field_simp
      _ ≤ C w / c w * majorantNormSq₂ (Z w) v := by gcongr
      _ ≤ ρ * majorantNormSq₂ (Z w) v := by gcongr
  refine ⟨_, (neg_ev hZ₀).and (hpet.and hcmp),
    fun q => (K ^ (k / 2))⁻¹ * (gdet Z₀ (q.out.1.val * L) ^ (k / 2))⁻¹, hsum.mul_left _, ?_⟩
  rintro q Z ⟨hZ, hpZ, hcZ⟩
  have hsemi : IsSemi (q.out.1.val * L) := BoundaryValueTerms.semi_act hL (hA.uni q.out.1 q.out.2)
  have hg := hgpos q
  have e1 := hE1 Z hZ _ hsemi
  have e3 := h3 Z₀ Z ρ hZ₀ hZ hρ1 hcZ _ hsemi
  have hA' : (ρ ^ (2 * Fintype.card (InfinitePlace F)))⁻¹ * gdet Z₀ (q.out.1.val * L) ≤
      gdet Z (q.out.1.val * L) := by
    rw [inv_mul_le_iff₀ (by positivity)]; exact e3
  have hgZ : 0 ≤ gdet Z (q.out.1.val * L) := le_trans (by positivity) hA'
  have key : K * gdet Z₀ (q.out.1.val * L) ≤ ‖planeFramePairing₂ (q.out.1.val * L) Z‖ ^ 2 := by
    calc K * gdet Z₀ (q.out.1.val * L)
        = c₁ * ((ρ ^ (2 * Fintype.card (InfinitePlace F)))⁻¹ * gdet Z₀ (q.out.1.val * L)) *
            (petF Z₀ / 2) := by rw [hK]; ring
      _ ≤ c₁ * gdet Z (q.out.1.val * L) * petF Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA' hc₁.le) hpZ.le (by positivity)
            (mul_nonneg hc₁.le hgZ)
      _ ≤ ‖planeFramePairing₂ (q.out.1.val * L) Z‖ ^ 2 := e1
  have hpos : 0 < K * gdet Z₀ (q.out.1.val * L) := mul_pos hK0 hg
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero] at key
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  · have hk2 : 2 * (k / 2) = k := Nat.two_mul_div_two_of_even hk.1
    beta_reduce
    rw [norm_inv, norm_pow, ← mul_inv, ← mul_pow]
    conv_lhs => rw [← hk2, pow_mul]
    exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le key _)

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem klingen_boundaryValue_holomorphic : BoundaryValueHolomorphic F := boundaryValueHolomorphic_of termGeGramDeterminant_holds epsteinOrbitSummability_holds term_domination

end UniformisedCompactification
end
end
