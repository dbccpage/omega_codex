import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.EpsteinSummability
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MonodromySign
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.DiscDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.ArcFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.EisensteinExtension
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.SchwarzPick
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.UnipotentArcDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.EisensteinConvergence
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.InteriorSummability
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.BoundedHolomorphicLimits
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.UnitaryU11
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace BoundChainContradiction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem chain_zero {a b C K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 < C)
    (h : ∀ t : ℝ, 1 ≤ t → C⁻¹ * t⁻¹ * a ≤ (K / t) ^ 2 * ((K / t) ^ 2 * (C * t * b))) : False := by
  set L : ℝ := C ^ 2 * K ^ 4 * b with hL
  have hL0 : 0 ≤ L := by positivity
  set t : ℝ := 1 + L / a with ht
  have hLa : 0 ≤ L / a := div_nonneg hL0 ha.le
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have h1 := h t ht1
  have e1 : (K / t) ^ 2 * ((K / t) ^ 2 * (C * t * b)) = C⁻¹ * t⁻¹ * (L / t ^ 2) := by
    rw [hL]; field_simp
  rw [e1] at h1
  have hp : 0 < C⁻¹ * t⁻¹ := by positivity
  have h2 : a ≤ L / t ^ 2 := le_of_mul_le_mul_left h1 hp
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : a * t = a + L := by rw [ht]; field_simp
  have h4 : a * t ≤ a * t ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith
  linarith

end BoundChainContradiction

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

open BoundChainContradiction MajorantFiniteness MonodromyMajorant in
theorem monodromy_squareZero_of_discEstimate (hD : TDiscS F) : MonodromyLogSquareZero F := by
  intro Zf c T _ hA C₁ hb
  set u₀ : ℂ := ⟨0, c + 1⟩ with hu₀
  obtain ⟨C, hC, hd⟩ := hD Zf c hA.hol hA.neg u₀ (by simp [hu₀])
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  set E : Matrix RankFourIndex RankFourIndex ℂ := (T - 1).map w.embedding with hE
  have hz : (-((Zf u₀ w)ᴴ * Sfm ℂ * Zf u₀ w)).PosDef := hA.neg u₀ (by simp [hu₀]) w
  have key : ∀ v : RankFourIndex → ℂ, E *ᵥ (E *ᵥ v) = 0 := by
    intro v
    by_contra hx
    refine chain_zero (majorantNormSq_pos₂ _ hz hx) (majorantNormSq_nonneg₃ _ hz v) hC (K := C₁) fun t ht => ?_
    set u : ℂ := ⟨0, c + t⟩ with hu
    have hui : u.im = c + t := rfl
    have hy : u.im - c = t := by rw [hui]; ring
    have hu1 : c + 1 ≤ u.im := by rw [hui]; linarith
    have hle : u₀.im ≤ u.im := by simpa [hu₀] using hu1
    have hre : |u.re - u₀.re| ≤ 1 := by simp [hu, hu₀]
    have h1 := (hd u hle hre w (E *ᵥ (E *ᵥ v))).1
    have h4 := (hd u hle hre w v).2
    have h2 := hb u hu1 w (E *ᵥ v)
    have h3 := hb u hu1 w v
    rw [hy] at h1 h2 h3 h4
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ (C₁ / t) ^ 2 * ((C₁ / t) ^ 2 * majorantNormSq₂ (Zf u w) v) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (sq_nonneg _)
  have hEE : E * E = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, key v, Matrix.zero_mulVec]
  have hmap : ((T - 1) * (T - 1)).map w.embedding = 0 := by
    rw [Matrix.map_mul]; exact hEE
  ext i j
  have := congrFun (congrFun hmap i) j
  exact w.embedding.injective (by simpa using this)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy
open MonodromyMajorant

section ent
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ent_diff {F : Type} [Field F] [NumberField F] [IsCMField F] (Zf : ℂ → Frame₃ F) (s : Set ℂ)
    (h : DifferentiableOn ℂ Zf s) (w : InfinitePlace F) : EDf s (fun u => Zf u w) := fun i j => by
  have h1 : DifferentiableOn ℂ (fun u => Zf u w) s := differentiableOn_pi.1 h w
  have h2 : DifferentiableOn ℂ (fun u => Zf u w i) s := differentiableOn_pi.1 h1 i
  exact differentiableOn_pi.1 h2 j

end ent

theorem norm_refl (c : ℝ) (u₀ u : ℂ) :
    ‖u - refl c u₀‖ ^ 2 = (u.re - u₀.re) ^ 2 + (u.im + u₀.im - 2 * c) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [refl]
  ring

theorem norm_diff (u₀ u : ℂ) : ‖u - u₀‖ ^ 2 = (u.re - u₀.re) ^ 2 + (u.im - u₀.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

section
variable (z : ℂ → Matrix RankFourIndex (Fin 2) ℂ) (c : ℝ) (u₀ : ℂ) (hc : c < u₀.im)
  (hd : EDf {u | c < u.im} z) (hn : ∀ u, c < u.im → (-((z u)ᴴ * Sfm ℂ * z u)).PosDef)

include hc hd hn in
theorem cmp_pair (u : ℂ) (hu : c < u.im) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ (z u) v ≤ (1 + 2 * ((‖u - refl c u₀‖ ^ 2 + ‖u - u₀‖ ^ 2) / (‖u - refl c u₀‖ ^ 2 - ‖u - u₀‖ ^ 2))) *
      majorantNormSq₂ (z u₀) v := by
  have hlt := refl_lt c u₀ u hc hu
  have hpos : 0 < ‖u - refl c u₀‖ ^ 2 - ‖u - u₀‖ ^ 2 := by
    have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    linarith
  refine cmp_up (z u₀) (z u) (hn u₀ hc) (hn u hu) _ (by positivity) (fun x => ?_) v
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact schwarz_majorant_bound z c u₀ hc hd hn u hu x

end

end MajorantNormHolomorphy

open MajorantNormHolomorphy in
theorem majorant_disc_sharp_bound (F : Type) [Field F] [NumberField F] [IsCMField F] : TDiscS F := by
  intro Zf c hd hneg u₀ hc
  set a := u₀.im - c with ha
  have ha0 : 0 < a := sub_pos.mpr hc
  set C := 3 / a + 1 / a ^ 3 with hC
  have hC0 : 0 < C := by positivity
  have hCa : C * a = 3 + (1 / a) ^ 2 := by rw [hC]; field_simp
  refine ⟨C, hC0, fun u hu hre w v => ?_⟩
  have hcu : c < u.im := by linarith
  set Y := u.im - c with hY
  have hYa : a ≤ Y := by rw [ha, hY]; linarith
  have hY0 : 0 < Y := by linarith
  have hdz := ent_diff Zf _ hd w
  have hnz : ∀ u, c < u.im → (-((Zf u w)ᴴ * Sfm ℂ * Zf u w)).PosDef := fun u hu => hneg u hu w
  have hcmp := fun v => cmp_pair (fun u => Zf u w) c u₀ hc hdz hnz u hcu v
  have hA := norm_refl c u₀ u
  have hB := norm_diff u₀ u
  set A := ‖u - refl c u₀‖ ^ 2
  set B := ‖u - u₀‖ ^ 2
  set d := u.re - u₀.re
  have hd2 : d ^ 2 ≤ 1 := by
    have := abs_le.mp hre
    nlinarith
  have hAB : A - B = 4 * a * Y := by rw [hA, hB, ha, hY]; ring
  have hAB' : A + B = 2 * d ^ 2 + 2 * Y ^ 2 + 2 * a ^ 2 := by rw [hA, hB, ha, hY]; ring
  have hr : 1 ≤ (Y * (1 / a)) ^ 2 := by
    have : 1 ≤ Y * (1 / a) := by rw [mul_one_div, le_div_iff₀ ha0]; linarith
    nlinarith
  have hK : 1 + 2 * ((A + B) / (A - B)) ≤ C * Y := by
    have hpos : 0 < A - B := by rw [hAB]; positivity
    have h1 : (A + B) / (A - B) ≤ (C * Y - 1) / 2 := by
      rw [div_le_iff₀ hpos, hAB, hAB']
      have e : (C * Y - 1) / 2 * (4 * a * Y) = 2 * (C * a) * Y ^ 2 - 2 * a * Y := by ring
      rw [e, hCa]
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hYa), mul_nonneg hY0.le (sub_nonneg.mpr hYa)]
    linarith
  have hup : ∀ v, majorantNormSq₂ (Zf u w) v ≤ C * Y * majorantNormSq₂ (Zf u₀ w) v := fun v =>
    (hcmp v).trans (mul_le_mul_of_nonneg_right hK
      (MonodromyMajorant.majorantNormSq_nonneg₂ _ (MonodromyMajorant.majorantPosDef_holds₂ _ (hnz u₀ hc)) v))
  refine ⟨?_, hup v⟩
  have hlow := cmp_low (Zf u₀ w) (Zf u w) (hnz u₀ hc) (hnz u hcu) (C * Y) (by positivity) hup v
  have e : C⁻¹ * Y⁻¹ * majorantNormSq₂ (Zf u₀ w) v = majorantNormSq₂ (Zf u₀ w) v / (C * Y) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy
open MonodromyMajorant

theorem re_frobeniusForm_le_four_mul (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (Y : Matrix RankFourIndex RankFourIndex ℂ) (l : ℝ)
    (h : ∀ v, majorantNormSq₂ z (Y *ᵥ v) ≤ l * majorantNormSq₂ z v) : (frb z Y).re ≤ 4 * l := by
  obtain ⟨L, Li, h1, h2, hPL⟩ := exists_majorantMatrix_factor₂ z (majorantPosDef_holds₂ z hz)
  rw [frobeniusForm_eq_trace₂ z L Li h1 h2 hPL, re_tr]
  have col : ∀ j, ∑ i, ‖(L * Y * Li) i j‖ ^ 2 ≤ l := fun j => by
    have hj := h (Li *ᵥ Pi.single j 1)
    rw [majorantNormSq_eq_of_factor₂ z L hPL, majorantNormSq_eq_of_factor₂ z L hPL, re_dot, re_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hj
    have e1 : ∑ i, ‖(Pi.single j 1 : RankFourIndex → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [e1, mul_one] at hj
    simpa [← Matrix.mul_assoc] using hj
  calc ∑ j, ∑ i, ‖(L * Y * Li) i j‖ ^ 2 ≤ ∑ _j : RankFourIndex, l := Finset.sum_le_sum fun j _ => col j
    _ = 4 * l := by simp

theorem majorantReflection_mulVec (z : Matrix RankFourIndex (Fin 2) ℂ) (v : RankFourIndex → ℂ) : negativePlaneReflection₂ z *ᵥ v = v - (2 : ℂ) • prj z v := by
  have e : negativePlaneReflection₂ z = 1 - (2 : ℂ) • (z * ((gN z)⁻¹ * (zᴴ * Sfm ℂ))) := by
    rw [negativePlaneReflection₂, majorantMatrix₂, Matrix.mul_sub, splitForm_mul_self₃, Matrix.mul_smul]
    simp only [gN, ← Matrix.mul_assoc, splitForm_mul_self₃, Matrix.one_mul]
  rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, prj, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

theorem prj_sub (z : Matrix RankFourIndex (Fin 2) ℂ) (x y : RankFourIndex → ℂ) : prj z (x - y) = prj z x - prj z y := by
  simp only [prj, Matrix.mulVec_sub]

theorem prj_smul (z : Matrix RankFourIndex (Fin 2) ℂ) (l : ℂ) (x : RankFourIndex → ℂ) : prj z (l • x) = l • prj z x := by
  simp only [prj, Matrix.mulVec_smul]

theorem off_apply (z : Matrix RankFourIndex (Fin 2) ℂ) (X : Matrix RankFourIndex RankFourIndex ℂ) (v : RankFourIndex → ℂ) :
    twiceOffDiagonalPart₂ z X *ᵥ v = (2 : ℂ) • ((X *ᵥ prj z v - prj z (X *ᵥ prj z v)) + prj z (X *ᵥ (v - prj z v))) := by
  have e : (negativePlaneReflection₂ z * X * negativePlaneReflection₂ z) *ᵥ v = negativePlaneReflection₂ z *ᵥ (X *ᵥ (negativePlaneReflection₂ z *ᵥ v)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [twiceOffDiagonalPart₂, Matrix.sub_mulVec, e, majorantReflection_mulVec z v, majorantReflection_mulVec z]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, prj_sub, prj_smul]
  module

end MajorantNormHolomorphy
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MajorantNormHolomorphy
open MonodromyMajorant

theorem hS_uni (X : Matrix RankFourIndex RankFourIndex ℂ) (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) (a b : RankFourIndex → ℂ) :
    hS (X *ᵥ a) (X *ᵥ b) = hS a b := by
  rw [hS, hS, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX]

theorem off_bound (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (X : Matrix RankFourIndex RankFourIndex ℂ)
    (Y : ℝ) (hY : 0 < Y)
    (hC : ∀ x, 4 * Y ^ 2 * (hS (X *ᵥ (z *ᵥ x) - prj z (X *ᵥ (z *ᵥ x)))
      (X *ᵥ (z *ᵥ x) - prj z (X *ᵥ (z *ᵥ x)))).re ≤ -(hS (z *ᵥ x) (z *ᵥ x)).re)
    (hB : ∀ p, (zᴴ * Sfm ℂ) *ᵥ p = 0 →
      4 * Y ^ 2 * -(hS (prj z (X *ᵥ p)) (prj z (X *ᵥ p))).re ≤ (hS p p).re) (v : RankFourIndex → ℂ) :
    majorantNormSq₂ z (twiceOffDiagonalPart₂ z X *ᵥ v) ≤ 1 / Y ^ 2 * majorantNormSq₂ z v := by
  set a := prj z v
  set p := v - a
  have hp : (zᴴ * Sfm ℂ) *ᵥ p = 0 := frameCovector_mulVec_sub_proj z hz v
  set b := X *ᵥ a - prj z (X *ᵥ a)
  set n := prj z (X *ᵥ p)
  have hb : (zᴴ * Sfm ℂ) *ᵥ b = 0 := frameCovector_mulVec_sub_proj z hz _
  have hpn : prj z n = n := by
    have : (zᴴ * Sfm ℂ) *ᵥ n = (zᴴ * Sfm ℂ) *ᵥ (X *ᵥ p) := frameCovector_mulVec_proj z hz _
    show z *ᵥ ((gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ n)) = n
    rw [this]
    rfl
  have hpb : prj z b = 0 := by simp only [prj, hb]; simp
  have hs : majorantNormSq₂ z (b + n) = (hS b b).re - (hS n n).re := by
    have h1 := (majorantNormSq_orthogonal_split z hz (b + n)).1
    have h2 : prj z (b + n) = n := by
      have : b + n = b - ((-1 : ℂ) • n) := by simp
      rw [this, prj_sub, prj_smul, hpb, hpn]; simp
    rw [h2] at h1
    simpa using h1
  have h2 : majorantNormSq₂ z ((2 : ℂ) • (b + n)) = 4 * majorantNormSq₂ z (b + n) := by
    simp only [majorantNormSq₂, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp [Complex.mul_re]
    ring
  have hv := (majorantNormSq_orthogonal_split z hz v).1
  have hC' := hC ((gN z)⁻¹ *ᵥ ((zᴴ * Sfm ℂ) *ᵥ v))
  have hB' := hB p hp
  change 4 * Y ^ 2 * (hS b b).re ≤ -(hS a a).re at hC'
  change 4 * Y ^ 2 * -(hS n n).re ≤ (hS p p).re at hB'
  rw [off_apply, h2, hs, hv]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

section
variable (z : ℂ → Matrix RankFourIndex (Fin 2) ℂ) (c : ℝ) (u : ℂ) (hc : c < u.im)
  (hd : EDf {u | c < u.im} z) (hn : ∀ u, c < u.im → (-((z u)ᴴ * Sfm ℂ * z u)).PosDef)

include hc hd hn in
theorem schwarz_plane_add_one (x : Fin 2 → ℂ) :
    (1 + 4 * (u.im - c) ^ 2) * (hS (z (u + 1) *ᵥ x - prj (z u) (z (u + 1) *ᵥ x))
      (z (u + 1) *ᵥ x - prj (z u) (z (u + 1) *ᵥ x))).re ≤
      -(hS (prj (z u) (z (u + 1) *ᵥ x)) (prj (z u) (z (u + 1) *ᵥ x))).re := by
  have hu1 : c < (u + 1).im := by simpa using hc
  have h := schwarz_ball_coordinate z c u hc hd hn (u + 1) hu1 x
  have hA : ‖u + 1 - refl c u‖ ^ 2 = 1 + 4 * (u.im - c) ^ 2 := by
    rw [norm_refl]; simp; ring
  have hB : ‖u + 1 - u‖ ^ 2 = 1 := by simp
  rw [hA, hB, mul_one, mul_comm] at h
  exact h

variable (X : Matrix RankFourIndex RankFourIndex ℂ) (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
  (hH : H.det ≠ 0) (hm : z (u + 1) = X * z u * H)

include hc hd hn hX hH hm in
theorem blk_C (x : Fin 2 → ℂ) :
    4 * (u.im - c) ^ 2 * (hS (X *ᵥ (z u *ᵥ x) - prj (z u) (X *ᵥ (z u *ᵥ x)))
      (X *ᵥ (z u *ᵥ x) - prj (z u) (X *ᵥ (z u *ᵥ x)))).re ≤ -(hS (z u *ᵥ x) (z u *ᵥ x)).re := by
  have e : z (u + 1) *ᵥ (H⁻¹ *ᵥ x) = X *ᵥ (z u *ᵥ x) := by
    rw [hm, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH), Matrix.mul_one, Matrix.mulVec_mulVec]
  have h := schwarz_plane_add_one z c u hc hd hn (H⁻¹ *ᵥ x)
  rw [e] at h
  have h2 := (majorantNormSq_orthogonal_split (z u) (hn u hc) (X *ᵥ (z u *ᵥ x))).2
  rw [hS_uni X hX] at h2
  linarith

include hc hd hn hX hH hm in
theorem blk_B (p : RankFourIndex → ℂ) (hp : ((z u)ᴴ * Sfm ℂ) *ᵥ p = 0) :
    4 * (u.im - c) ^ 2 * -(hS (prj (z u) (X *ᵥ p)) (prj (z u) (X *ᵥ p))).re ≤ (hS p p).re := by
  have hz := hn u hc
  have hu1 : c < (u + 1).im := by simpa using hc
  set m := X *ᵥ p
  set c₁ := ((z u)ᴴ * Sfm ℂ) *ᵥ m
  set x₁ := (((z u)ᴴ * Sfm ℂ) * z (u + 1))⁻¹ *ᵥ c₁
  set n₂ := z (u + 1) *ᵥ x₁
  have hn₂ : ((z u)ᴴ * Sfm ℂ) *ᵥ n₂ = c₁ := frameCovector_normalisedPoint z c u hc hn c₁ (u + 1) hu1
  have hP : prj (z u) n₂ = prj (z u) m := by simp only [prj, hn₂, c₁]
  have h := schwarz_plane_add_one z c u hc hd hn x₁
  change (1 + 4 * (u.im - c) ^ 2) * (hS (n₂ - prj (z u) n₂) (n₂ - prj (z u) n₂)).re ≤
    -(hS (prj (z u) n₂) (prj (z u) n₂)).re at h
  rw [hP] at h
  set a := prj (z u) m
  set b := n₂ - a
  set q := m - a
  have hq : ((z u)ᴴ * Sfm ℂ) *ᵥ q = 0 := frameCovector_mulVec_sub_proj (z u) hz m
  have hb : ((z u)ᴴ * Sfm ℂ) *ᵥ b = 0 := by
    have := frameCovector_mulVec_sub_proj (z u) hz n₂
    rwa [hP] at this
  have h0 : hS n₂ m = 0 := by
    have e : n₂ = X *ᵥ (z u *ᵥ (H *ᵥ x₁)) := by
      simp only [n₂, hm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, hS_uni X hX]
    exact (cross0 (z u) _ p hp).2
  have hex : hS n₂ m = hS a a + hS b q := by
    have e1 : a + b = n₂ := by simp [b]
    have e2 : a + q = m := by simp [q]
    have c1 : hS a q = 0 := (cross0 (z u) _ q hq).2
    have c2 : hS b a = 0 := (cross0 (z u) _ b hb).1
    rw [← e1, ← e2, hS_add_left, hS_add_right, hS_add_right, c1, c2]
    ring
  have hbq : (hS b q).re = -(hS a a).re := by
    have : hS b q = -hS a a := by rw [h0] at hex; linear_combination -hex
    rw [this, Complex.neg_re]
  have hcs := hS_cs (z u) hz b q
  rw [majorantNormSq_of_orthogonal (z u) hz b hb, majorantNormSq_of_orthogonal (z u) hz q hq] at hcs
  have hre := re_sq_le (hS b q)
  rw [hbq] at hre
  have hsp := (majorantNormSq_orthogonal_split (z u) hz m).2
  rw [show hS m m = hS p p from hS_uni X hX p p] at hsp
  have hα : 0 ≤ -(hS a a).re := by
    have := re_form_frame_mulVec_nonpos (z u) hz ((gN (z u))⁻¹ *ᵥ (((z u)ᴴ * Sfm ℂ) *ᵥ m))
    change (hS a a).re ≤ 0 at this
    linarith
  have hβ : 0 ≤ (hS b b).re := by
    rw [← majorantNormSq_of_orthogonal (z u) hz b hb]; exact majorantNormSq_nonneg₂ _ (majorantPosDef_holds₂ _ hz) b
  have hγ : 0 ≤ (hS q q).re := by
    rw [← majorantNormSq_of_orthogonal (z u) hz q hq]; exact majorantNormSq_nonneg₂ _ (majorantPosDef_holds₂ _ hz) q
  have hπ : 0 ≤ (hS p p).re := by
    rw [← majorantNormSq_of_orthogonal (z u) hz p hp]; exact majorantNormSq_nonneg₂ _ (majorantPosDef_holds₂ _ hz) p
  change (hS p p).re = (hS q q).re + (hS a a).re at hsp
  set α := -(hS a a).re
  set β := (hS b b).re
  set γ := (hS q q).re
  set K := 4 * (u.im - c) ^ 2
  have hK : 0 ≤ K := by positivity
  have h1 : α ^ 2 ≤ β * γ := hre.trans hcs
  have h2 : (1 + K) * α ^ 2 ≤ α * γ := by
    calc (1 + K) * α ^ 2 ≤ (1 + K) * (β * γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 + K) * β) * γ := by ring
      _ ≤ α * γ := mul_le_mul_of_nonneg_right h hγ
  rcases hα.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero]; exact hπ
  have h4 : (1 + K) * α ≤ γ := by
    have : α * ((1 + K) * α) ≤ α * γ := by nlinarith
    exact le_of_mul_le_mul_left this h3
  have h5 : (hS a a).re = -α := by simp [α]
  rw [h5] at hsp
  linarith

end

end MajorantNormHolomorphy

open MajorantNormHolomorphy MonodromyMajorant in
theorem schwarzOffDiagonal_holds₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : MonodromyMajorant.SchwarzOffDiagonal F := by
  refine ⟨2, by norm_num, fun Zf c T hU harc u hu w => ?_⟩
  have hc : c < u.im := by linarith
  have hY : 0 < u.im - c := by linarith
  obtain ⟨h, hdet, hmon⟩ := harc.mon u hc
  have hH : (h w).det ≠ 0 := Finset.prod_ne_zero_iff.mp hdet w (Finset.mem_univ w)
  have hm : Zf (u + 1) w = T.map w.embedding * Zf u w * h w := congrFun hmon w
  have hd := ent_diff Zf _ harc.hol w
  have hn : ∀ u, c < u.im → (-((Zf u w)ᴴ * Sfm ℂ * Zf u w)).PosDef := fun u hu => harc.neg u hu w
  have hX := uni_map hU w
  have hb := re_frobeniusForm_le_four_mul (Zf u w) (hn u hc) (twiceOffDiagonalPart₂ (Zf u w) (T.map w.embedding)) (1 / (u.im - c) ^ 2)
    (off_bound (Zf u w) (hn u hc) _ (u.im - c) hY
      (blk_C (fun u => Zf u w) c u hc hd hn _ hX (h w) hH hm)
      (blk_B (fun u => Zf u w) c u hc hd hn _ hX (h w) hH hm))
  refine hb.trans (le_of_eq ?_)
  field_simp
  norm_num

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Complex
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace NormalisedCoordinateLimit
variable {F : Type} [Field F] [NumberField F]

lemma norm_cayley_lt_one₃ {f : ℂ} (hf : f.re < 0) : ‖(1 + f) / (1 - f)‖ < 1 := by
  have hne : 1 - f ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; nlinarith

lemma cayleyInv_cayley {f : ℂ} (hf : f.re < 0) : ((1 + f) / (1 - f) - 1) / ((1 + f) / (1 - f) + 1) = f := by
  have hne : 1 - f ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  field_simp; ring

lemma re_cayleyInv_neg {G : ℂ} (hG : ‖G‖ < 1) : ((G - 1) / (G + 1)).re < 0 := by
  have h2 : G.re * G.re + G.im * G.im < 1 := by
    have := (sq_lt_one_iff₀ (norm_nonneg G)).2 hG
    rwa [Complex.sq_norm, Complex.normSq_apply] at this
  have hn : 0 < Complex.normSq (G + 1) := by
    rw [Complex.normSq_pos]; intro h
    have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h); simp at this; linarith
  rw [Complex.div_re, ← add_div]
  apply div_neg_of_neg_of_pos _ hn
  simp; nlinarith

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
lemma ent_diff {Zf : ℂ → Frame₃ F} {s : Set ℂ} (hd : DifferentiableOn ℂ Zf s) (w : InfinitePlace F)
    (i : RankFourIndex) (j : Fin 2) : DifferentiableOn ℂ (fun u => Zf u w i j) s := by
  let L : Frame₃ F →L[ℂ] ℂ :=
    { toFun := fun Z => Z w i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      cont := (continuous_apply w).matrix_elem i j }
  exact L.differentiable.comp_differentiableOn hd

lemma inv_diff {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun u => M u i j) s) (hd : ∀ u ∈ s, (M u).det ≠ 0) (i j : Fin 2) :
    DifferentiableOn ℂ (fun u => (M u)⁻¹ i j) s := by
  have e : ∀ u, (M u)⁻¹ i j = ((M u).det)⁻¹ * (adjugate (M u)) i j := fun u => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [e]
  have hdet : DifferentiableOn ℂ (fun u => ((M u).det)⁻¹) s := by
    refine DifferentiableOn.inv ?_ hd
    simp only [Matrix.det_fin_two]
    exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  refine hdet.mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp
  · exact hM 1 1
  · exact hM 0 1
  · exact hM 1 0
  · exact hM 0 0

end NormalisedCoordinateLimit
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Complex
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace NormalisedCoordinateLimit
variable {F : Type} [Field F] [NumberField F]

def hermitianValueExtendedByZero (Zf : ℂ → Frame₃ F) (c : ℝ) (w : InfinitePlace F) (x : Fin 2 → ℂ) (u : ℂ) : ℂ :=
  if c < u.im then star x ⬝ᵥ (normalisedCoordinate (Zf u w) *ᵥ x) else 0

lemma normalisedCoordinate_arc_add_one {Zf : ℂ → Frame₃ F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) {u : ℂ}
    (hu : c < u.im) : normalisedCoordinate (Zf (u + 1) w) = normalisedCoordinate (Zf u w) := by
  obtain ⟨h, hh, he⟩ := harc.mon u hu
  have hw : (h w).det ≠ 0 := fun h0 => hh (Finset.prod_eq_zero (Finset.mem_univ w) h0)
  have e : Zf (u + 1) w = Zf u w * h w := by
    rw [he]; simp [changeFrame₃, actF, Matrix.map_one]
  rw [e]; unfold normalisedCoordinate
  have e1 : frameUpperBlock₄ (Zf u w * h w) = frameUpperBlock₄ (Zf u w) * h w := by ext i j; rfl
  have e2 : frameLowerBlock₄ (Zf u w * h w) = frameLowerBlock₄ (Zf u w) * h w := by ext i j; rfl
  rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (h w),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hw), Matrix.one_mul]

lemma differentiableOn_normalisedCoordinate_arc {Zf : ℂ → Frame₃ F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (i j : Fin 2) :
    DifferentiableOn ℂ (fun u => normalisedCoordinate (Zf u w) i j) {u | c < u.im} := by
  have ht : ∀ i j, DifferentiableOn ℂ (fun u => frameUpperBlock₄ (Zf u w) i j) {u | c < u.im} :=
    fun i j => ent_diff harc.hol w (Sum.inl i) j
  have hb : ∀ i j, DifferentiableOn ℂ (fun u => frameLowerBlock₄ (Zf u w) i j) {u | c < u.im} :=
    fun i j => ent_diff harc.hol w (Sum.inr i) j
  have hi := inv_diff hb (fun u hu => bot_det (harc.neg u hu w))
  simp only [normalisedCoordinate, Matrix.mul_apply, Fin.sum_univ_two]
  exact ((ht i 0).mul (hi 0 j)).add ((ht i 1).mul (hi 1 j))

lemma hermitianValueExtendedByZero_add_one {Zf : ℂ → Frame₃ F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (x : Fin 2 → ℂ)
    (u : ℂ) : hermitianValueExtendedByZero Zf c w x (u + 1) = hermitianValueExtendedByZero Zf c w x u := by
  unfold hermitianValueExtendedByZero
  have him : (u + 1).im = u.im := by simp
  rw [him]
  split_ifs with hu
  · rw [normalisedCoordinate_arc_add_one harc w hu]
  · rfl

lemma differentiableOn_hermitianValueExtendedByZero {Zf : ℂ → Frame₃ F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (x : Fin 2 → ℂ) :
    DifferentiableOn ℂ (hermitianValueExtendedByZero Zf c w x) {u | c < u.im} := by
  have h00 := differentiableOn_normalisedCoordinate_arc harc w 0 0
  have h01 := differentiableOn_normalisedCoordinate_arc harc w 0 1
  have h10 := differentiableOn_normalisedCoordinate_arc harc w 1 0
  have h11 := differentiableOn_normalisedCoordinate_arc harc w 1 1
  have hraw : DifferentiableOn ℂ (fun u => star x ⬝ᵥ (normalisedCoordinate (Zf u w) *ᵥ x)) {u | c < u.im} := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    fun_prop
  exact hraw.congr fun u hu => if_pos hu

theorem exists_tendsto_hermitianValueExtendedByZero {Zf : ℂ → Frame₃ F} {c : ℝ} (harc : IsArc Zf c 1) (w : InfinitePlace F) (x : Fin 2 → ℂ) :
    ∃ L : ℂ, Tendsto (hermitianValueExtendedByZero Zf c w x) (comap im atTop) (𝓝 L) ∧ (x ≠ 0 → L.re < 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, ?_, fun h => absurd rfl h⟩
    have : hermitianValueExtendedByZero Zf c w 0 = fun _ => 0 := funext fun u => by unfold hermitianValueExtendedByZero; split_ifs <;> simp
    rw [this]; exact tendsto_const_nhds
  have hre : ∀ u, c < u.im → (hermitianValueExtendedByZero Zf c w x u).re < 0 := fun u hu => by
    unfold hermitianValueExtendedByZero; rw [if_pos hu]; exact re_normalisedCoordinate_neg (harc.neg u hu w) hx
  set g : ℂ → ℂ := fun u => (1 + hermitianValueExtendedByZero Zf c w x u) / (1 - hermitianValueExtendedByZero Zf c w x u) with hg
  have hper : ∀ u, g (u + 1) = g u := fun u => by simp only [hg, hermitianValueExtendedByZero_add_one harc w x u]
  have hne : ∀ u, c < u.im → 1 - hermitianValueExtendedByZero Zf c w x u ≠ 0 := fun u hu h => by
    have := congrArg Complex.re h; simp at this; linarith [hre u hu]
  have hd : DifferentiableOn ℂ g {u | c < u.im} :=
    ((differentiableOn_const 1).add (differentiableOn_hermitianValueExtendedByZero harc w x)).div
      ((differentiableOn_const 1).sub (differentiableOn_hermitianValueExtendedByZero harc w x)) hne
  obtain ⟨ht, hG⟩ := cusp_lt hper hd (fun u hu => norm_cayley_lt_one₃ (hre u hu))
  set G0 := DiscMaximumDecay.CuspFunctionPeriodOne g 0
  have hG1 : G0 + 1 ≠ 0 := by
    intro h; have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h); simp at this; linarith
  refine ⟨(G0 - 1) / (G0 + 1), ?_, fun _ => re_cayleyInv_neg hG⟩
  have hev : ∀ᶠ u in comap im atTop, c < u.im := tendsto_comap.eventually (eventually_gt_atTop c)
  refine ((ht.sub_const 1).div (ht.add_const 1) hG1).congr' (hev.mono fun u hu => ?_)
  exact cayleyInv_cayley (hre u hu)

end NormalisedCoordinateLimit
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Complex
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace NormalisedCoordinateLimit
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

omit [IsCMField F] in
lemma polar (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = (star (x + y) ⬝ᵥ (M *ᵥ (x + y)) - star (x - y) ⬝ᵥ (M *ᵥ (x - y))
      - I * (star (x + I • y) ⬝ᵥ (M *ᵥ (x + I • y)) - star (x - I • y) ⬝ᵥ (M *ᵥ (x - I • y)))) / 4 := by
  simp only [star_add, star_sub, star_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.star_def, Complex.conj_I]
  linear_combination ((star x ⬝ᵥ (M *ᵥ y)) - (star y ⬝ᵥ (M *ᵥ x))) / 2 * Complex.I_sq

omit [IsCMField F] in
lemma ent_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    star (Pi.single i 1 : Fin 2 → ℂ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
  simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]

theorem trivialMonodromyLimitFrame_aux : MonodromyMajorant.TrivialMonodromyLimitFrame F := by
  intro Zf c harc
  choose L hL hLog_rpow_neg_natCast using fun (w : InfinitePlace F) (x : Fin 2 → ℂ) => exists_tendsto_hermitianValueExtendedByZero harc w x
  let e : Fin 2 → Fin 2 → ℂ := fun i => Pi.single i 1
  let ζ₀ : PlacewiseMatrixTwo F := fun w i j => (L w (e i + e j) - L w (e i - e j) -
    I * (L w (e i + I • e j) - L w (e i - I • e j))) / 4
  have hev : ∀ᶠ u in comap im atTop, c < u.im := tendsto_comap.eventually (eventually_gt_atTop c)
  have hent : ∀ w i j, Tendsto (fun u => normalisedCoordinate (Zf u w) i j) (comap im atTop) (𝓝 (ζ₀ w i j)) := by
    intro w i j
    have key : ∀ u, c < u.im → (hermitianValueExtendedByZero Zf c w (e i + e j) u - hermitianValueExtendedByZero Zf c w (e i - e j) u -
        I * (hermitianValueExtendedByZero Zf c w (e i + I • e j) u - hermitianValueExtendedByZero Zf c w (e i - I • e j) u)) / 4 = normalisedCoordinate (Zf u w) i j := by
      intro u hu
      simp only [hermitianValueExtendedByZero, if_pos hu]
      rw [← polar, ent_eq]
    refine Tendsto.congr' (hev.mono key) ?_
    exact (((hL w _).sub (hL w _)).sub (((hL w _).sub (hL w _)).const_mul I)).div_const 4
  have hmat : ∀ w, Tendsto (fun u => normalisedCoordinate (Zf u w)) (comap im atTop) (𝓝 (ζ₀ w)) := fun w =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hent w i j
  have hNB : (comap im atTop : Filter ℂ).NeBot := atTop_neBot.comap_of_surj (fun y => ⟨⟨0, y⟩, rfl⟩)
  have hneg : ∀ w (x : Fin 2 → ℂ), x ≠ 0 → (star x ⬝ᵥ (ζ₀ w *ᵥ x)).re < 0 := by
    intro w x hx
    have hc : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => star x ⬝ᵥ (M *ᵥ x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have h1 := (hc.tendsto (ζ₀ w)).comp (hmat w)
    have h2 : Tendsto (fun u => star x ⬝ᵥ (normalisedCoordinate (Zf u w) *ᵥ x)) (comap im atTop) (𝓝 (L w x)) :=
      (hL w x).congr' (hev.mono fun u hu => if_pos hu)
    rw [tendsto_nhds_unique h1 h2]; exact hLog_rpow_neg_natCast w x hx
  refine ⟨fun w => standardFrameMatrix₂ (ζ₀ w), fun u w => if c < u.im then (frameLowerBlock₄ (Zf u w))⁻¹ else 1,
    fun w => neg_std (ζ₀ w) (hneg w), ?_, ?_⟩
  · intro u; unfold detProd; rw [Finset.prod_ne_zero_iff]; intro w _
    dsimp only
    split_ifs with hu
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (bot_det (harc.neg u hu w))
    · simp
  · rw [tendsto_pi_nhds]; intro w
    have hstd : Tendsto (fun u => standardFrameMatrix₂ (normalisedCoordinate (Zf u w))) (comap im atTop) (𝓝 (standardFrameMatrix₂ (ζ₀ w))) := by
      refine tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun j => ?_
      rcases r with i | i
      · exact hent w i j
      · show Tendsto (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) _ (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
        exact tendsto_const_nhds
    refine hstd.congr' (hev.mono fun u hu => ?_)
    show standardFrameMatrix₂ (normalisedCoordinate (Zf u w)) = Zf u w * (if c < u.im then (frameLowerBlock₄ (Zf u w))⁻¹ else 1)
    rw [if_pos hu, mul_bot (bot_det (harc.neg u hu w))]

end NormalisedCoordinateLimit

theorem trivialMonodromyLimitFrame_holds (F : Type) [Field F] [NumberField F] [IsCMField F] : MonodromyMajorant.TrivialMonodromyLimitFrame F := NormalisedCoordinateLimit.trivialMonodromyLimitFrame_aux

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
namespace PeterssonUnipotentMonotonicity

lemma form_unip (Z : Matrix RankFourIndex (Fin 2) ℂ) (E : Matrix RankFourIndex RankFourIndex ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (s : ℂ) :
    -(((1 + s • E) * Z)ᴴ * Sfm ℂ * ((1 + s • E) * Z)) =
      -(Zᴴ * Sfm ℂ * Z) + ((s.im : ℝ) : ℂ) • (((-2 * Complex.I) : ℂ) • (Zᴴ * (Sfm ℂ * E) * Z)) := by
  set S := Sfm ℂ with hS
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hs : s - star s = ((s.im : ℝ) : ℂ) * (2 * Complex.I) := by
    apply Complex.ext <;> simp
    ring
  rw [hc, inner, hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, neg_add, smul_smul]
  congr 1
  rw [← neg_smul]
  congr 1
  ring

lemma posSemidef_of_forall_posDef_add_smul (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosDef)
    (hAB : ∀ y : ℝ, 0 ≤ y → (A + (y : ℂ) • B).PosDef) : B.PosSemidef := by
  have hAh : Aᴴ = A := hA.1
  have hSh : (A + ((1 : ℝ) : ℂ) • B)ᴴ = A + ((1 : ℝ) : ℂ) • B := (hAB 1 zero_le_one).1
  have hBh : Bᴴ = B := by
    have : B = (A + ((1 : ℝ) : ℂ) • B) - A := by simp
    rw [this, Matrix.conjTranspose_sub, hSh, hAh]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBh, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hI : (star x ⬝ᵥ (B *ᵥ x)).im = 0 := by
    have e := DiscMaximumDecay.herm_swap B hBh x x
    rw [Complex.ext_iff] at e
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith [e.2]
  have ha := (posDef_iff_dotProduct_mulVec.1 hA).2 hx
  have ha' := (Complex.pos_iff.1 ha).1
  rw [Complex.nonneg_iff]
  refine ⟨?_, hI.symm⟩
  by_contra hb
  push Not at hb
  set a := (star x ⬝ᵥ (A *ᵥ x)).re
  set b := (star x ⬝ᵥ (B *ᵥ x)).re
  have hy : 0 ≤ a / (-b) := div_nonneg ha'.le (by simpa using hb.le)
  have h := (posDef_iff_dotProduct_mulVec.1 (hAB _ hy)).2 hx
  have h' := (Complex.pos_iff.1 h).1
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul] at h'
  have hb0 : b ≠ 0 := hb.ne
  have e : a / (-b) * b = -a := by
    field_simp
  have h'' : 0 < a + a / (-b) * b := h'
  linarith

theorem peterssonFactor_le_act_unipotent {γ : GL RankFourIndex F} (hγ : IsUni γ) (hM : IsMon (γ.val - 1)) {P : Frame₃ F} (hP : IsNeg P)
    {s : ℂ} (hs : 0 ≤ s.im) : petF P ≤ petF (complexFrameAction₂ (unipotentAtPlaces (γ.val - 1) s) P) := by
  unfold petF
  refine Finset.prod_le_prod₀ (fun pl _ => ?_) fun pl _ => ?_
  · exact (Complex.pos_iff.1 (hP pl).det_pos).1.le
  set E := γ.val - 1 with hE
  have hU : (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
    have h := UniformisedCompactification.Ctx.uni_at (A := γ.val) hγ pl
    have hT' : (γ.val).map pl.embedding = 1 + E.map pl.embedding := by
      ext i j; by_cases h : i = j <;> simp [hE, h]
    rwa [hT'] at h
  have hsq : E.map pl.embedding * E.map pl.embedding = 0 := by
    rw [← Matrix.map_mul, hM.2.1, Matrix.map_zero _ (map_zero _)]
  set B : Matrix (Fin 2) (Fin 2) ℂ := ((-2 * Complex.I) : ℂ) • ((P pl)ᴴ * (Sfm ℂ * E.map pl.embedding) * P pl) with hB
  have hform := fun t : ℂ => form_unip (P pl) (E.map pl.embedding) hU hsq t
  have hpd : ∀ y : ℝ, 0 ≤ y → (-((P pl)ᴴ * Sfm ℂ * P pl) + (y : ℂ) • B).PosDef := by
    intro y hy
    have h1 := hM.2.2 ((y : ℂ) * Complex.I) (by simpa using hy) P hP pl
    have h2 := hform ((y : ℂ) * Complex.I)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one,
      mul_zero, add_zero] at h2
    simp only [complexFrameAction₂, unipotentAtPlaces] at h1
    rw [h2] at h1
    exact h1
  have hBp := posSemidef_of_forall_posDef_add_smul _ B (hP pl) hpd
  have hd := DiscMaximumDecay.det_mono _ B (hP pl) hBp s.im hs
  have h2 := hform s
  simp only [complexFrameAction₂, unipotentAtPlaces]
  rw [h2]
  exact hd

lemma per_floor {ψ : ℂ → ℂ} (hper : ∀ w : ℂ, 0 ≤ w.im → ψ (w + 1) = ψ w) (w : ℂ) (hw : 0 ≤ w.im) :
    ψ (w - (⌊w.re⌋ : ℂ)) = ψ w := by
  let ψ' : ℂ → ℂ := fun w => if 0 ≤ w.im then ψ w else 0
  have hp : Function.Periodic ψ' 1 := fun v => by
    by_cases h : 0 ≤ v.im
    · have h' : 0 ≤ (v + 1).im := by simpa using h
      simp only [ψ', if_pos h, if_pos h']; exact hper v h
    · have h' : ¬ 0 ≤ (v + 1).im := by simpa using h
      simp only [ψ', if_neg h, if_neg h']
  have h := hp.sub_int_mul_eq (x := w) ⌊w.re⌋
  have him : 0 ≤ (w - (⌊w.re⌋ : ℂ)).im := by simpa using hw
  simpa [ψ', if_pos hw, if_pos him] using h

end PeterssonUnipotentMonotonicity

theorem growth_of_monodromy (hMon : DiscMonodromyDichotomy₂ F) : PGrowS F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  intro Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  have hIM := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1
  obtain ⟨d, hd⟩ := PolynomialGrowthBound.disc_bound hA.fg (majorant_polynomial_along_disc F) hG
  refine ⟨c + 1, fun u hu hre => ?_⟩
  have hP : IsNeg (actF (leviMatrix₂ g one T) (Zf u)) :=
    UniformisedCompactification.Ctx.neg_act (UniformisedCompactification.Ctx.uni_lev g hg one T (by omega)) (harc.neg u (by linarith))
  set Φ := DiscMaximumDecay.arcFr (γ.1.val - 1) (leviMatrix₂ g one T) Zf u with hΦ
  set P := actF (leviMatrix₂ g one T) (Zf u) with hPd
  set Q : Frame₃ F := fun pl => (γ.1.val - 1).map pl.embedding * actF (leviMatrix₂ g one T) (Zf u) pl with hQ
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => DiscMaximumDecay.arcFr_eq _ _ _ _ _
  have hneg : ∀ w : ℂ, 0 ≤ w.im → IsNeg (Φ w) := fun w hw => hIM.2.2 w hw _ hP
  have hdiff : DifferentiableOn ℂ Φ {v | 0 < v.im} := by
    let _ : NormedAddCommGroup (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedAddCommGroup
    let _ : NormedSpace ℂ (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedSpace
    have hL : Differentiable ℂ fun w : ℂ => P + w • Q := (differentiable_id.smul_const Q).const_add P
    exact hL.differentiableOn.congr fun w _ => hΦe w
  obtain ⟨C, hC0, hC⟩ := hd Φ hdiff fun v hv => hneg v (le_of_lt hv)
  have hp0 : 0 < petF P := DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hP
  have hE : (1 : Matrix RankFourIndex RankFourIndex F) + (γ.1.val - 1) = (γ : GL RankFourIndex F).val := by abel
  have hper : ∀ w : ℂ, 0 ≤ w.im → f (Φ (w + 1)) = f (Φ w) := fun w h => by
    rw [hΦ, DiscMaximumDecay.arcFr_succ _ _ hIM.2.1, hE]
    exact hf.inv _ γ.2 _ (hneg w h)
  have hpk : 0 < petF P ^ k := pow_pos hp0 k
  set K := C / petF P ^ k with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, d, fun w hw => ?_⟩
  have hy0 : 0 ≤ w.im := by linarith
  set w' := w - (⌊w.re⌋ : ℂ) with hw'
  have hf' : f (Φ w') = f (Φ w) := PeterssonUnipotentMonotonicity.per_floor (ψ := fun v => f (Φ v)) hper w hy0
  have him : w'.im = w.im := by simp [hw']
  have hre' : w'.re = Int.fract w.re := by rw [hw', Complex.sub_re, Complex.intCast_re]; rfl
  have hr : |w'.re| ≤ 1 := by
    rw [hre', abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have h1 := hC w' (by rw [him]; exact hw) hr
  have hpm : petF P ≤ petF (Φ w') := PeterssonUnipotentMonotonicity.peterssonFactor_le_act_unipotent (hA.uni γ γ.2) hIM hP (by rw [him]; exact hy0)
  have hpk' : petF P ^ k ≤ petF (Φ w') ^ k := pow_le_pow_left₀ hp0.le hpm k
  rw [hf', him] at h1
  have h2 : ‖f (Φ w)‖ ^ 2 * petF P ^ k ≤ C * w.im ^ d :=
    le_trans (mul_le_mul_of_nonneg_left hpk' (by positivity)) h1
  have h3 : ‖f (Φ w)‖ ^ 2 ≤ K * w.im ^ d := by
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hpk]; exact h2
  have hy1 : w.im ^ d ≤ (w.im ^ d) ^ 2 := by
    have : 1 ≤ w.im ^ d := one_le_pow₀ hw
    nlinarith
  have h4 : ‖f (Φ w)‖ ^ 2 ≤ (Real.sqrt K * w.im ^ d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0]
    exact le_trans h3 (mul_le_mul_of_nonneg_left hy1 hK0)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonGrowthMinkowski
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def seriesAbsSum₂ (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) : ℝ :=
  ∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖

theorem sum_nonneg (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) :
    0 ≤ seriesAbsSum₂ Γ L k Z := tsum_nonneg fun _ => norm_nonneg _

theorem sum_chg (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) :
    seriesAbsSum₂ Γ L k (changeFrame₃ Z h) = ‖detProd h‖⁻¹ ^ k * seriesAbsSum₂ Γ L k Z := by
  unfold seriesAbsSum₂
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [EisensteinHermitianForm.planePairing_changeFrame, mul_pow, mul_inv, norm_mul, norm_inv, norm_pow, inv_pow]

theorem sum_act {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} {k : ℕ}
    (hP : ∀ γ ∈ Γ, ∀ (M : Matrix RankFourIndex (Fin 2) F) Z, planeFramePairing₂ (γ.val * M) (actF γ.val Z) = planeFramePairing₂ M Z)
    (hT : ∀ γ : Γ, ∀ s ∈ subspaceStabilizer Γ (spanL L), ∀ Z, planeFramePairing₂ ((γ * s).1.val * L) Z ^ k = planeFramePairing₂ (γ.1.val * L) Z ^ k)
    (g : Γ) (Z : Frame₃ F) : seriesAbsSum₂ Γ L k (actF g.1.val Z) = seriesAbsSum₂ Γ L k Z := by
  have h1 : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L),
      planeFramePairing₂ (q.out.1.val * L) (actF g.1.val Z) ^ k =
        planeFramePairing₂ ((Quotient.out (g⁻¹ • q : Γ ⧸ subspaceStabilizer Γ (spanL L))).1.val * L) Z ^ k := by
    intro q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabilizer Γ (spanL L)) (g⁻¹ * q.out)
    have e1 : g⁻¹ • q = (QuotientGroup.mk (g⁻¹ * q.out) : Γ ⧸ subspaceStabilizer Γ (spanL L)) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [e1, hs, hT _ _ s.2]
    have e2 : g.1.val * ((g⁻¹ * q.out).1.val * L) = q.out.1.val * L := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
        mul_inv_cancel, one_mul]
    rw [← e2, hP g.1 g.2]
  have key := Equiv.tsum_eq (MulAction.toPerm (α := Γ) (β := Γ ⧸ subspaceStabilizer Γ (spanL L)) g⁻¹)
    (fun q => ‖((planeFramePairing₂ ((Quotient.out q).1.val * L) Z) ^ k)⁻¹‖)
  simp only [MulAction.toPerm_apply] at key
  unfold seriesAbsSum₂
  rw [← key]
  exact tsum_congr fun q => by rw [h1 q]

theorem size_chg (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) {h : PlacewiseMatrixTwo F}
    (hh : detProd h ≠ 0) : seriesAbsSum₂ Γ L k (changeFrame₃ Z h) ^ 2 * petF (changeFrame₃ Z h) ^ k = seriesAbsSum₂ Γ L k Z ^ 2 * petF Z ^ k := by
  rw [sum_chg, AutomorphyFactorAction.peterssonFactor_changeFrame₂]
  have hx : ‖detProd h‖ ≠ 0 := norm_ne_zero_iff.2 hh
  generalize ‖detProd h‖ = x at hx
  generalize seriesAbsSum₂ Γ L k Z = S
  generalize petF Z = P
  have e : (x⁻¹ ^ k * S) ^ 2 * (P * x ^ 2) ^ k = (x⁻¹ ^ k * x ^ k) ^ 2 * (S ^ 2 * P ^ k) := by
    rw [mul_pow P, ← pow_mul x 2 k, mul_comm 2 k, pow_mul x k 2]
    ring
  rw [e, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_pow, one_mul]

theorem cond_tr {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {γ g : GL RankFourIndex F} (hγ : γ ∈ Γ) (hg : IsUni g) {Z : Frame₃ F} {ζ : PlacewiseMatrixTwo F} {h : PlacewiseMatrixTwo F} (hh : detProd h ≠ 0)
    (e : actF γ.val Z = changeFrame₃ (actF g.val (standardFrame₂ ζ)) h) {H : ℝ}
    (hv : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF Z v) :
    ∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF (actF g.val (standardFrame₂ ζ)) v := by
  intro v hvL hv0
  have hgi : ∀ (a : GL RankFourIndex F) (y : RankFourIndex → F), a.val *ᵥ (a⁻¹.val *ᵥ y) = y := by
    intro a y
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp
  have e1 : nrmF (actF g.val (standardFrame₂ ζ)) v = nrmF (changeFrame₃ (actF g.val (standardFrame₂ ζ)) h) v := by
    have a1 := MajorantFiniteness.nrm_inv hg (standardFrame₂ ζ) hh (g⁻¹.val *ᵥ v)
    have a2 := MajorantStandardSequence.nrm_act hg (standardFrame₂ ζ) (g⁻¹.val *ᵥ v)
    rw [hgi] at a1 a2
    rw [a1, a2]
  have e2 : nrmF (actF γ.val Z) v = nrmF Z (γ⁻¹.val *ᵥ v) := by
    have a2 := MajorantStandardSequence.nrm_act (hA.uni γ hγ) Z (γ⁻¹.val *ᵥ v)
    rwa [hgi] at a2
  rw [e1, ← e, e2]
  refine hv _ ?_ (mulVec_ne hv0)
  obtain ⟨v', hv', hd⟩ := hA.lev γ⁻¹ (Γ.inv_mem hγ) v hvL
  have : γ⁻¹.val *ᵥ v = v + n • v' := by rw [← hd]; abel
  rw [this]
  exact Λ.add_mem hvL (nsmul_mem hv' n)

theorem act_std_cont (g : GL RankFourIndex F) : Continuous fun ζ : PlacewiseMatrixTwo F => actF g.val (standardFrame₂ ζ) := by
  refine continuous_pi fun w => ?_
  simp only [actF, standardFrame₂]
  refine Continuous.matrix_mul continuous_const ?_
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · simp only [fromRows_apply_inl]
    exact (continuous_apply w).matrix_elem i j
  · simp only [fromRows_apply_inr]
    exact continuous_const

theorem sum_bd (h2 : EpsteinOrbitSummability₂ F) {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) {k : ℕ} (hk : IsWt k)
    {G₀ : Finset (GL RankFourIndex F)} {𝔖 : Set (PlacewiseMatrixTwo F)} (hS : IsSieg Γ G₀ 𝔖) {g : GL RankFourIndex F} (hg : IsUni g) :
    ∃ B : ℝ, ∀ ζ ∈ 𝔖, seriesAbsSum₂ Γ L k (actF g.val (standardFrame₂ ζ)) ≤ B := by
  by_contra hno
  push Not at hno
  choose ζ hζ hlt using fun m : ℕ => hno (m : ℝ)
  obtain ⟨φ, hφ, hc⟩ := hS.sub ζ hζ
  have key : ∃ B : ℝ, ∀ᶠ m in atTop, seriesAbsSum₂ Γ L k (actF g.val (standardFrame₂ (ζ (φ m)))) ≤ B := by
    rcases hc with ⟨ζ₀, hζ₀, ht⟩ | ⟨δ, hδ⟩
    · have hZ₀ : IsNeg (actF g.val (standardFrame₂ ζ₀)) := MajorantStandardSequence.act_neg hg (MajorantStandardSequence.std_neg hζ₀)
      obtain ⟨U, hU, u, hu, hb⟩ := localSummableBound_of_epstein h2 Γ Λ n hA L hL k hk _ hZ₀
      have tend := ((act_std_cont g).tendsto ζ₀).comp ht
      refine ⟨∑' q, u q, (tend.eventually hU).mono fun m hm => ?_⟩
      exact Summable.tsum_le_tsum (fun q => (hb q _ hm).2)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => (hb q _ hm).2) hu) hu
    · obtain ⟨Bf, hBf, hev⟩ := EisensteinNonvanishing.dom_b termGeGramDeterminant_holds h2 term_domination EisensteinNonvanishing.regB hA hL hg hδ hk
      refine ⟨∑' q, Bf q, hev.mono fun m hm => ?_⟩
      exact Summable.tsum_le_tsum (fun q => hm q)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hm q) hBf) hBf
  obtain ⟨B, hB⟩ := key
  obtain ⟨m, hm1, hm2⟩ := (hB.and (eventually_ge_atTop ⌈B⌉₊)).exists
  have h3 := hlt (φ m)
  have h4 : (m : ℝ) ≤ φ m := by exact_mod_cast hφ.id_le m
  have h5 : B ≤ m := (Nat.le_ceil B).trans (by exact_mod_cast hm2)
  linarith

theorem growth_of_epstein_summable (h2 : EpsteinOrbitSummability₂ F) : EisensteinHermitianForm.PGrowth F := by
  intro hSg Γ Λ n hA L hL k hk
  obtain ⟨G₀, 𝔖, hS⟩ := hSg Γ Λ n hA
  obtain ⟨hT, hP⟩ := termsCosetInvariant_holds Γ Λ n hA L hL k hk
  choose! B hB using fun g (hg : g ∈ G₀) => sum_bd h2 hA hL hk hS (hS.uni g hg)
  choose! C hC0 hC using fun g (hg : g ∈ G₀) => peterssonFactor_le_of_no_short_vector₂ hA.span (hS.uni g hg)
  refine ⟨∑ g ∈ G₀, B g ^ 2 * C g ^ k, ((2 * k : ℕ) : ℝ), fun Z hZ H hH hv => ?_⟩
  obtain ⟨γ, hγ, g, hg, ζ, hζ, h, hh, e⟩ := hS.cov Z hZ
  have hdom := hS.dom ζ hζ
  have hneg : IsNeg (actF g.val (standardFrame₂ ζ)) := MajorantStandardSequence.act_neg (hS.uni g hg) (MajorantStandardSequence.std_neg hdom)
  have hs1 : seriesAbsSum₂ Γ L k Z ^ 2 * petF Z ^ k =
      seriesAbsSum₂ Γ L k (actF g.val (standardFrame₂ ζ)) ^ 2 * petF (actF g.val (standardFrame₂ ζ)) ^ k := by
    rw [← size_chg Γ L k (actF g.val (standardFrame₂ ζ)) hh, ← e, SemidefiniteMonodromy.peterssonFactor_act_unitary₃ (hA.uni γ hγ)]
    rw [sum_act hP hT ⟨γ, hγ⟩ Z]
  have hc := cond_tr hA hγ (hS.uni g hg) hh e hv
  have hH0 : 0 ≤ H := by linarith
  have hp := hC g hg ζ hdom H hH0 hc
  have hp0 := (BoundaryValueTerms.peterssonFactor_pos₄ hneg).le
  have hS0 := sum_nonneg Γ L k (actF g.val (standardFrame₂ ζ))
  have hb := hB g hg ζ hζ
  have hC' := hC0 g hg
  change seriesAbsSum₂ Γ L k Z ^ 2 * petF Z ^ k ≤ _
  rw [hs1, Real.rpow_natCast]
  have hsum : B g ^ 2 * C g ^ k ≤ ∑ g ∈ G₀, B g ^ 2 * C g ^ k :=
    Finset.single_le_sum (f := fun g => B g ^ 2 * C g ^ k)
      (fun g' hg' => mul_nonneg (sq_nonneg _) (pow_nonneg (hC0 g' hg').le _)) hg
  calc seriesAbsSum₂ Γ L k (actF g.val (standardFrame₂ ζ)) ^ 2 * petF (actF g.val (standardFrame₂ ζ)) ^ k
      ≤ B g ^ 2 * (C g * H ^ 2) ^ k := by gcongr
    _ = B g ^ 2 * C g ^ k * H ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (∑ g ∈ G₀, B g ^ 2 * C g ^ k) * H ^ (2 * k) := by gcongr

end PeterssonGrowthMinkowski

theorem eisensteinHermitianForm_growth_holds {F : Type} [Field F] [NumberField F] [IsCMField F] : EisensteinHermitianForm.PGrowth F :=
  PeterssonGrowthMinkowski.growth_of_epstein_summable (EpsteinCosetSum.epsteinOrbitSummability_of_epstein_bound epsA)

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonNormComparison
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

lemma mod_bound {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {k : ℕ} {f : Frame₃ F → ℂ} (hm : HasModerateGrowth₂ Λ k f) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ X, IsNeg X → ∀ H : ℝ, 1 ≤ H →
      (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF X v) → ‖f X‖ ^ 2 * petF X ^ k ≤ C * H ^ n := by
  obtain ⟨C2, c2, hb⟩ := hm
  refine ⟨max C2 0, ⌈c2⌉₊, le_max_right _ _, fun X hX H hH hv => ?_⟩
  have hr : H ^ c2 ≤ H ^ ((⌈c2⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (Nat.le_ceil c2)
  rw [Real.rpow_natCast] at hr
  calc _ ≤ C2 * H ^ c2 := hb X hX H hH hv
    _ ≤ max C2 0 * H ^ c2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (le_max_right _ _)

theorem arc_low {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) {a : Matrix RankFourIndex RankFourIndex F} (ha : Ctx.UniMat a)
    {Zf : ℂ → Frame₃ F} {c : ℝ} (hd : DifferentiableOn ℂ Zf {u | c < u.im}) (hn : ∀ u, c < u.im → IsNeg (Zf u)) :
    ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧ ∀ u : ℂ, c + 1 ≤ u.im → 1 ≤ u.im → |u.re| ≤ 1 → ∀ v ∈ Λ, v ≠ 0 →
      1 ≤ K * u.im ^ N * nrmF (actF a (Zf u)) v := by
  obtain ⟨N, hN⟩ := majorant_polynomial_along_disc F
  set u₀ : ℂ := ((c + 1 : ℝ) : ℂ) * Complex.I with hu₀
  have hu₀i : u₀.im = c + 1 := by simp [hu₀]
  have hu₀r : u₀.re = 0 := by simp [hu₀]
  have hn' : ∀ u : ℂ, c < u.im → IsNeg (actF a (Zf u)) := fun u hu => Ctx.neg_act ha (hn u hu)
  obtain ⟨C, hC, hb⟩ := hN (fun u => actF a (Zf u)) c (SemidefiniteMonodromy.act_diff a hd) hn' u₀ (by rw [hu₀i])
  obtain ⟨μ, hμ, hev⟩ := MajorantFiniteness.nrm_low hfg (hn' u₀ (by rw [hu₀i]; linarith))
  have hlow := hev.self_of_nhds
  refine ⟨C * (1 + |c|) ^ N / μ + 1, N, ?_, fun u hc h1 hre v hv hv0 => ?_⟩
  · have : 0 ≤ C * (1 + |c|) ^ N / μ := by positivity
    linarith
  set y := u.im with hy
  have ht : 0 < y - c := by linarith
  have hb1 := (hb u (by rw [hu₀i]; exact hc) (by rw [hu₀r, sub_zero]; exact hre) v).1
  have hnn : 0 ≤ nrmF (actF a (Zf u)) v := SemidefiniteMonodromy.nrm_nonneg (hn' u (by linarith)) v
  have hz : (y - c) ^ (-(N : ℤ)) * (y - c) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have h2 : C⁻¹ * (y - c) ^ (-(N : ℤ)) * μ ≤ nrmF (actF a (Zf u)) v :=
    le_trans (mul_le_mul_of_nonneg_left (hlow v hv hv0) (by positivity)) hb1
  have h3 : C * (y - c) ^ N / μ * (C⁻¹ * (y - c) ^ (-(N : ℤ)) * μ) = 1 := by
    field_simp
    rw [mul_comm ((y - c) ^ N), hz]
  have h4 : (y - c) ^ N ≤ (1 + |c|) ^ N * y ^ N := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ ht.le ?_ N
    have := neg_abs_le c
    nlinarith [abs_nonneg c]
  have h5 : C * (y - c) ^ N / μ ≤ (C * (1 + |c|) ^ N / μ + 1) * y ^ N := by
    have e : C * ((1 + |c|) ^ N * y ^ N) / μ = C * (1 + |c|) ^ N / μ * y ^ N := by ring
    have h6 : C * (y - c) ^ N / μ ≤ C * (1 + |c|) ^ N / μ * y ^ N := by
      rw [← e]; gcongr
    have : 0 ≤ y ^ N := by positivity
    linarith
  calc (1 : ℝ) = C * (y - c) ^ N / μ * (C⁻¹ * (y - c) ^ (-(N : ℤ)) * μ) := h3.symm
    _ ≤ C * (y - c) ^ N / μ * nrmF (actF a (Zf u)) v := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hnn

lemma SmallAt.neg_unip {Z : Frame₃ F} {E : Matrix RankFourIndex RankFourIndex F} {ε : ℝ} {s : ℂ} (h : SmallAt Z E ε s) :
    IsNeg (complexFrameAction₂ (unipotentAtPlaces E s) Z) := fun pl =>
  DiscMaximumDecay.neg_pert (Z pl) _ (h.neg pl) (h.uni pl) (h.sq_at pl) ε (h.bd pl) s
    (by nlinarith [im_sq_le s, sq_nonneg ε, h.sm])

theorem small_bound {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hfg : Λ.FG) {k : ℕ} {f : Frame₃ F → ℂ} (hm : HasModerateGrowth₂ Λ k f)
    {a : Matrix RankFourIndex RankFourIndex F} (ha : Ctx.UniMat a)
    {Zf : ℂ → Frame₃ F} {c : ℝ} (hd : DifferentiableOn ℂ Zf {u | c < u.im}) (hn : ∀ u, c < u.im → IsNeg (Zf u)) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ u : ℂ, c + 1 ≤ u.im → 1 ≤ u.im → |u.re| ≤ 1 → ∀ (E : Matrix RankFourIndex RankFourIndex F) (ε : ℝ) (s : ℂ),
      SmallAt (Zf u) E ε s → ‖f (actF a (complexFrameAction₂ (unipotentAtPlaces E s) (Zf u)))‖ ^ 2 * petF (Zf u) ^ k ≤ C * u.im ^ n := by
  obtain ⟨Cm, n, hCm, hb⟩ := mod_bound hm
  obtain ⟨K, N, hK, hl⟩ := arc_low hfg ha hd hn
  set D : ℝ := 4 ^ Fintype.card (InfinitePlace F) with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  refine ⟨D ^ k * Cm * (D * K) ^ n, N * n, by positivity, fun u hc h1 hre E ε s hS => ?_⟩
  set y := u.im with hy
  have hy0 : 0 < y := by linarith
  set X := actF a (complexFrameAction₂ (unipotentAtPlaces E s) (Zf u)) with hX
  have hXn : IsNeg X := Ctx.neg_act ha hS.neg_unip
  have hyN : 1 ≤ y ^ N := one_le_pow₀ h1
  have hH : 1 ≤ D * K * y ^ N := by
    have : 1 ≤ D * K := by nlinarith
    nlinarith
  have hv : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ D * K * y ^ N * nrmF X v := by
    intro v hv hv0
    have h2 := hl u hc h1 hre v hv hv0
    have h3 := nrm_cmp hS a ha v
    calc (1 : ℝ) ≤ K * y ^ N * nrmF (actF a (Zf u)) v := h2
      _ ≤ K * y ^ N * (D * nrmF X v) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h4 := hb X hXn _ hH hv
  have hp : petF (Zf u) ≤ D * petF X := by
    have := peterssonFactor_le_four_pow_mul hS
    rwa [← peterssonFactor_act_unitaryMatrix ha (complexFrameAction₂ (unipotentAtPlaces E s) (Zf u))] at this
  have hp0 : 0 ≤ petF (Zf u) := (DiscMaximumDecay.peterssonFactor_pos_of_isNeg₂ hS.neg).le
  calc ‖f X‖ ^ 2 * petF (Zf u) ^ k ≤ ‖f X‖ ^ 2 * (D * petF X) ^ k := by gcongr
    _ = D ^ k * (‖f X‖ ^ 2 * petF X ^ k) := by rw [mul_pow]; ring
    _ ≤ D ^ k * (Cm * (D * K * y ^ N) ^ n) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end PeterssonNormComparison
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace PeterssonNormComparison
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

lemma norm_sq_mul_div_sq_le_inv_1024 (C₀ c y : ℝ) (hC₀ : 0 < C₀) (hy : 64 * C₀ + 2 * c ≤ y) (hyc : c + 1 ≤ y) (s : ℂ) (hr : |s.re| ≤ 1)
    (hi : |s.im| ≤ y / (64 * C₀)) : ‖s‖ ^ 2 * (C₀ / (y - c)) ^ 2 ≤ 1 / 1024 := by
  have ht : 0 < y - c := by linarith
  have hn : ‖s‖ ≤ 1 + y / (64 * C₀) := (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hr hi)
  have h1 : ‖s‖ * (C₀ / (y - c)) ≤ 1 / 32 := by
    rw [mul_div_assoc', div_le_iff₀ ht]
    have h2 : ‖s‖ * C₀ ≤ (1 + y / (64 * C₀)) * C₀ := mul_le_mul_of_nonneg_right hn hC₀.le
    have e : (1 + y / (64 * C₀)) * C₀ = C₀ + y / 64 := by field_simp
    linarith
  have h0 : 0 ≤ ‖s‖ * (C₀ / (y - c)) := by positivity
  calc _ = (‖s‖ * (C₀ / (y - c))) ^ 2 := by ring
    _ ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / 1024 := by norm_num

lemma sq_cast (T : ℕ) : ((T : ℂ)) ^ 2 = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring

lemma div_im (w : ℂ) (T : ℕ) : (w / (T : ℂ) ^ 2).im = w.im / (T : ℝ) ^ 2 := by
  rw [sq_cast, Complex.div_ofReal_im]

lemma div_re (w : ℂ) (T : ℕ) : (w / (T : ℂ) ^ 2).re = w.re / (T : ℝ) ^ 2 := by
  rw [sq_cast, Complex.div_ofReal_re]

end PeterssonNormComparison

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

open PeterssonNormComparison in
theorem exists_stripBound_of_monodromy (hMon : DiscMonodromyDichotomy₂ F) : ∃ κ > 0, StripBound F κ := by
  obtain ⟨C₀, hC₀, hMo⟩ := hMon
  refine ⟨1 / (64 * C₀), by positivity, ?_⟩
  intro Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  obtain ⟨hIM, hbd⟩ := (hMo Γ Λ n hA Zf c γ harc).2 hγ
  have hsk := DiscMaximumDecay.skew_of_uni γ.1.val (hA.uni γ γ.2) hIM.2.1
  have ha : Ctx.UniMat (leviMatrix₂ g one T) := Ctx.uni_lev g hg one T (by omega)
  obtain ⟨C, m, hC, hsm⟩ := small_bound hA.fg hG ha harc.hol harc.neg
  have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT)
  have hT0 : (0 : ℝ) < (T : ℝ) ^ 2 := by linarith
  refine ⟨0, C, m, max (c + 1) (max 1 (64 * C₀ + 2 * c)), fun u hu hre w hw hw0 => ?_⟩
  have hy1 : c + 1 ≤ u.im := le_trans (le_max_left _ _) hu
  have hy2 : 1 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hy3 : 64 * C₀ + 2 * c ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  rw [Real.rpow_natCast]
  rw [sub_zero] at hw
  set E := γ.1.val - 1 with hE
  set Y := 1 / (64 * C₀) * (T : ℝ) ^ 2 * u.im with hY
  have hU : ∀ pl : InfinitePlace F, (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
    intro pl
    have h := UniformisedCompactification.Ctx.uni_at (hA.uni γ γ.2) pl
    have hT' : (γ.1.val).map pl.embedding = 1 + E.map pl.embedding := by
      ext i j; by_cases h : i = j <;> simp [hE, h]
    rwa [hT'] at h
  have hsq : ∀ pl : InfinitePlace F, E.map pl.embedding * E.map pl.embedding = 0 := fun pl => by
    rw [← Matrix.map_mul, hIM.2.1, Matrix.map_zero _ (map_zero _)]
  have hZ := harc.neg u (by linarith)
  have hstrip : ∀ x : ℂ, -Y ≤ x.im → x.im ≤ 0 → |(x / (T : ℂ) ^ 2).im| ≤ u.im / (64 * C₀) := by
    intro x h1 h2
    rw [div_im, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h2 hT0.le), ← neg_div, div_le_iff₀ hT0]
    have e : u.im / (64 * C₀) * (T : ℝ) ^ 2 = Y := by rw [hY]; ring
    rw [e]; linarith
  have hneg : ∀ x : ℂ, -Y ≤ x.im → x.im ≤ 0 → IsNeg (DiscMaximumDecay.arcFr E (leviMatrix₂ g one T) Zf u x) := by
    intro x h1 h2
    rw [DiscMaximumDecay.arcFr_lev g hg one T hT _ hsk hW]
    refine Ctx.neg_act ha fun pl => DiscMaximumDecay.neg_pert (Zf u pl) _ (hZ pl) (hU pl) (hsq pl) (C₀ / (u.im - c))
      (fun v => hbd u hy1 pl v) _ ?_
    set s : ℂ := ⟨0, (x / (T : ℂ) ^ 2).im⟩ with hs
    have h3 := norm_sq_mul_div_sq_le_inv_1024 C₀ c u.im hC₀ hy3 hy1 s (by simp [hs]) (hstrip x h1 h2)
    have h4 := im_sq_le s
    have h5 : s.im = (x / (T : ℂ) ^ 2).im := rfl
    rw [h5] at h4
    nlinarith [sq_nonneg (C₀ / (u.im - c))]
  have hper : ∀ x : ℂ, -Y ≤ x.im → x.im ≤ 0 → f (DiscMaximumDecay.arcFr E (leviMatrix₂ g one T) Zf u (x + 1)) =
      f (DiscMaximumDecay.arcFr E (leviMatrix₂ g one T) Zf u x) := by
    intro x h1 h2
    rw [DiscMaximumDecay.arcFr_succ _ _ hIM.2.1]
    have e1 : (1 : Matrix RankFourIndex RankFourIndex F) + E = (γ : GL RankFourIndex F).val := by rw [hE]; abel
    rw [e1]
    exact hf.inv _ γ.2 _ (hneg x h1 h2)
  set w' : ℂ := w - (⌊w.re⌋ : ℂ) with hwd
  have him' : w'.im = w.im := by simp [hwd]
  have hperZ : ∀ j : ℤ, f (DiscMaximumDecay.arcFr E (leviMatrix₂ g one T) Zf u (w' + j)) =
      f (DiscMaximumDecay.arcFr E (leviMatrix₂ g one T) Zf u w') := by
    intro j
    have him : ∀ i : ℤ, (w' + (i : ℂ)).im = w.im := fun i => by simp [him']
    refine Int.induction_on j (by simp) (fun i ih => ?_) (fun i ih => ?_)
    · have := hper (w' + ((i : ℤ) : ℂ)) (by rw [him]; exact hw) (by rw [him]; exact hw0)
      rw [← ih, ← this]; congr 2; push_cast; ring
    · have := hper (w' + ((-(i : ℤ) - 1 : ℤ) : ℂ)) (by rw [him]; exact hw) (by rw [him]; exact hw0)
      rw [← ih, ← this]; congr 2; push_cast; ring
  have hww : w = w' + ((⌊w.re⌋ : ℤ) : ℂ) := by rw [hwd]; ring
  rw [hww, hperZ, DiscMaximumDecay.arcFr_lev g hg one T hT _ hsk hW]
  have hre' : |(w' / (T : ℂ) ^ 2).re| ≤ 1 := by
    have e : w'.re = Int.fract w.re := by
      show _ = w.re - ⌊w.re⌋
      simp [hwd]
    rw [div_re, e, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) hT0.le), div_le_one hT0]
    linarith [(Int.fract_lt_one w.re).le]
  exact hsm u hy1 hy2 hre E (C₀ / (u.im - c)) _ ⟨hZ, hU, hIM.2.1, fun pl v => hbd u hy1 pl v,
    norm_sq_mul_div_sq_le_inv_1024 C₀ c u.im hC₀ hy3 hy1 _ hre' (hstrip w' (by rw [him']; exact hw) (by rw [him']; exact hw0))⟩

end UniformisedCompactification
end
end
section
open NumberField
namespace UniformisedCompactification
namespace MonodromySquareZero
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem eisenstein_moderateGrowth_of_growth (hPG : EisensteinHermitianForm.PGrowth F) : EisensteinModerateGrowth₂ F := eisenstein_moderateGrowth_of_epstein epsteinOrbitSummability_holds hPG
theorem bvF (hBH : BoundaryValueHolomorphic F) : SeriesBoundaryValues₂ F := seriesBoundaryValues_of_holomorphic₂ termGeGramDeterminant_holds epsteinOrbitSummability_holds term_domination hBH
theorem nzF (hGK : EisensteinNonvanishing.KlingenDominantTerm F) : TNz F := nonvanishing_of_klingenDominantTerm termGeGramDeterminant_holds epsteinOrbitSummability_holds term_domination termsCosetInvariant_holds bvTerm hGK
theorem interiorNonvanishing_of_geometry (hGI : EisensteinNonvanishing.InteriorPlaneGeometry F) : InteriorNonvanishingSeparation₂ F := interiorNonvanishing_of_estimates_of_geometry termGeGramDeterminant_holds epsteinOrbitSummability_holds hGI
theorem discMonodromy_of_schwarz_disc_sign (hO : MonodromyMajorant.SchwarzOffDiagonal F) (hD : TDiscS F) (hS : MonodromyMajorant.MonodromySignSemidefinite F) : DiscMonodromyDichotomy₂ F :=
  discMonodromy_of_schwarzOffDiagonal F hO (monodromy_squareZero_of_discEstimate hD) hS (trivialMonodromyLimitFrame_holds F)
end MonodromySquareZero
open MonodromySquareZero
structure Leaves (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop where
  gi : EisensteinNonvanishing.InteriorPlaneGeometry F
theorem series_analysis_of_hypotheses (h : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], Leaves F) :
    EisensteinSeriesBoundaryValues ∧ ExistsAdaptedSeries ∧ CuspFormArcDecay ∧ SeriesFamilyNoCommonZero := by
  refine ⟨eisensteinSeriesBoundaryValues_of_forall (fun F _ _ _ => eisenstein_moderateGrowth_of_growth eisensteinHermitianForm_growth_holds) (fun F _ _ _ => bvF klingen_boundaryValue_holomorphic),
    existsAdaptedSeries_of_forall (fun F _ _ _ => nzF (EisensteinNonvanishing.klingenDominantTerm_holds F)), cuspFormArcDecay_of_forall (fun F _ _ _ hS => ?_), seriesFamilyNoCommonZero_of_forall (fun F _ _ _ => ?_)⟩
  · have hM := discMonodromy_of_schwarz_disc_sign (schwarzOffDiagonal_holds₂ F) (majorant_disc_sharp_bound F) (monodromySignSemidefinite_holds F)
    exact arc_estimate_of_decay_monodromy_eisenstein F (uniformArcDecay_of_bound_growth (majorant_polynomial_along_disc F) hM witt_isotropic_subspace_eq_cusp (htInfA F) hS (exists_stripBound_of_monodromy hM) (growth_of_monodromy hM)) hM (stdShortA F)
      (bvF klingen_boundaryValue_holomorphic) (eisenstein_moderateGrowth_of_growth eisensteinHermitianForm_growth_holds) hS
  · exact exists_family_of_series_products F (eisenstein_moderateGrowth_of_growth eisensteinHermitianForm_growth_holds) (bvF klingen_boundaryValue_holomorphic) (nzF (EisensteinNonvanishing.klingenDominantTerm_holds F)) (interiorNonvanishing_of_geometry (h F).gi) (standardSequencePropertiesOver_of_witt F (htInfA F) witt_isotropic_subspace_eq_cusp) witt_isotropic_subspace_eq_cusp
      (freeProperlyDiscontinuous_holds F)
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem eisensteinSeriesBoundaryValues_holds : EisensteinSeriesBoundaryValues := eisensteinSeriesBoundaryValues_of_forall (fun _ _ _ _ => MonodromySquareZero.eisenstein_moderateGrowth_of_growth eisensteinHermitianForm_growth_holds) (fun _ _ _ _ => MonodromySquareZero.bvF klingen_boundaryValue_holomorphic)
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem monAll (F : Type) [Field F] [NumberField F] [NumberField.IsCMField F] : DiscMonodromyDichotomy₂ F :=
  MonodromySquareZero.discMonodromy_of_schwarz_disc_sign (schwarzOffDiagonal_holds₂ F) (majorant_disc_sharp_bound F) (monodromySignSemidefinite_holds F)
theorem cuspFormArcDecay_holds : CuspFormArcDecay := cuspFormArcDecay_of_forall fun F _ _ _ hS =>
  arc_estimate_of_decay_monodromy_eisenstein F (uniformArcDecay_of_bound_growth (majorant_polynomial_along_disc F) (monAll F) witt_isotropic_subspace_eq_cusp (htInfA F) hS (exists_stripBound_of_monodromy (monAll F)) (growth_of_monodromy (monAll F))) (monAll F)
    (stdShortA F) (MonodromySquareZero.bvF klingen_boundaryValue_holomorphic) (MonodromySquareZero.eisenstein_moderateGrowth_of_growth eisensteinHermitianForm_growth_holds) hS
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem existsAdaptedSeries_holds : ExistsAdaptedSeries := existsAdaptedSeries_of_forall fun F _ _ _ => MonodromySquareZero.nzF (EisensteinNonvanishing.klingenDominantTerm_holds F)
end UniformisedCompactification
end
