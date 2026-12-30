import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def adeleInfinitePartAddHom : RamanujanSelberg.Ad k →+ InfiniteAdeleRing k := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
def adeleFinitePartAddHom : RamanujanSelberg.Ad k →+ IsDedekindDomain.FiniteAdeleRing (𝓞 k) k := ⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩

theorem mul_fst (A B : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i j : Fin r) :
    ((A * B) i j).1 = ∑ l, (A i l).1 * (B l j).1 := by
  rw [Matrix.mul_apply]; exact map_sum (adeleInfinitePartAddHom (k := k)) _ _
theorem mul_snd (A B : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (i j : Fin r) :
    ((A * B) i j).2 = ∑ l, (A i l).2 * (B l j).2 := by
  rw [Matrix.mul_apply]; exact map_sum (adeleFinitePartAddHom (k := k)) _ _

theorem comm_emb (f : ℂ →ₙ+* RamanujanSelberg.Ad k) (hf : ∀ y, (f y).2 = 0) (u : RamanujanSelberg.G k r)
    (h1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (x : GL (Fin r) ℂ) :
    u * RamanujanSelberg.emb f x = RamanujanSelberg.emb f x * u := by
  ext i j
  simp only [Units.val_mul]
  have hv : (RamanujanSelberg.emb f x).val = 1 + (x.val - 1).map f := rfl
  rw [hv]
  set B := (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (x.val - 1).map f
  have hb : ∀ l j, (B l j).2 = if l = j then 1 else 0 := by
    intro l j
    show ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) l j).2 + (f ((x.val - 1) l j)).2 = _
    rw [hf, add_zero, Matrix.one_apply]
    split_ifs <;> rfl
  refine Prod.ext ?_ ?_
  · rw [mul_fst, mul_fst]
    simp only [h1, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [mul_snd, mul_snd]
    simp only [hb, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable [IsTotallyComplex k]

theorem mul_complexPlaceEmbedding_comm (p : InfinitePlace k) (u : RamanujanSelberg.G k r) (h1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0)
    (x : GL (Fin r) ℂ) : u * complexPlaceInclusion₂ p x = complexPlaceInclusion₂ p x * u := by
  unfold complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding
  exact comm_emb _ (fun _ => rfl) u h1 x

theorem der_lev (L : ℕ) (w : RamanujanSelberg.G k r → ℂ) (h : Lev L w) : ∀ l : List (LieAlgebraBasisIndex k r), Lev L (der l w)
  | [] => h
  | a :: l => by
      intro u h1 h2 g
      have ih := der_lev L w h l
      show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l w) (g * u) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l w) g
      unfold RamanujanSelberg.lie
      congr 1
      funext t
      rw [mul_assoc, mul_complexPlaceEmbedding_comm a.1 u h1, ← mul_assoc, ih u h1 h2]

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem pb2_of (h : InvariantFunctionL1Bound) : CubeIntegralCompactBound := by
  intro k _ _ _ r Z hr
  obtain ⟨δ, hδ, H⟩ := h k r Z hr
  refine ⟨δ, hδ, fun KU hKU => ?_⟩
  obtain ⟨C, Ω, hΩ, H2⟩ := H KU hKU
  have := Z.h
  have hm : Z.μ Ω < ⊤ := hΩ.measure_lt_top
  set Cp := max C 0 with hCp
  set M := (Z.μ Ω ^ (1 / 2 : ℝ)).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  refine ⟨max (Cp * M) Cp, Ω, hΩ, fun w L l hL hc hLev g hg => ?_⟩
  set F := der l w
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hFL : Lev L F := der_lev L w hLev l
  have hJ := H2 F L hL hc hFL g hg
  have hint : Integrable F (Z.μ.restrict Ω) := (hc.continuousOn.integrableOn_compact hΩ)
  have hI0 : 0 ≤ ∫ x in Ω, ‖F x‖ ∂Z.μ := integral_nonneg fun _ => norm_nonneg _
  have hpow : (L : ℝ) ^ C ≤ (L : ℝ) ^ Cp := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hpow0 : 0 ≤ (L : ℝ) ^ Cp := Real.rpow_nonneg (by linarith) _
  have step1 : ArtinGalois.AutomorphicHeckeAnalysis.J δ lets (fun x => ‖F x‖) g ≤ Cp * (L : ℝ) ^ Cp * ∫ x in Ω, ‖F x‖ ∂Z.μ := by
    refine hJ.trans (mul_le_mul_of_nonneg_right ?_ hI0)
    calc C * (L : ℝ) ^ C ≤ Cp * (L : ℝ) ^ C :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ Cp * (L : ℝ) ^ Cp := mul_le_mul_of_nonneg_left hpow hCp0
  have step2 : ENNReal.ofReal (∫ x in Ω, ‖F x‖ ∂Z.μ) ≤ eLpNorm F 2 (Z.μ.restrict Ω) * Z.μ Ω ^ (1 / 2 : ℝ) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hint, ← eLpNorm_one_eq_lintegral_enorm]
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := Z.μ.restrict Ω) (f := F)
      (by norm_num) hint.aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at this
    convert this using 3
    norm_num
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  have hmM : Z.μ Ω ^ (1 / 2 : ℝ) = ENNReal.ofReal M := by
    rw [hM, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm.ne)]
  rw [hmM] at step2
  calc ENNReal.ofReal (ArtinGalois.AutomorphicHeckeAnalysis.J δ lets (fun x => ‖der l w x‖) g)
      ≤ ENNReal.ofReal (Cp * (L : ℝ) ^ Cp) * ENNReal.ofReal (∫ x in Ω, ‖F x‖ ∂Z.μ) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hCp0 hpow0)]
        exact ENNReal.ofReal_le_ofReal step1
    _ ≤ ENNReal.ofReal (Cp * (L : ℝ) ^ Cp) * (eLpNorm F 2 (Z.μ.restrict Ω) * ENNReal.ofReal M) := by
        gcongr
    _ = ENNReal.ofReal (Cp * (L : ℝ) ^ Cp * M) * eLpNorm F 2 (Z.μ.restrict Ω) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCp0 hpow0)]; ring
    _ ≤ ENNReal.ofReal (max (Cp * M) Cp * (L : ℝ) ^ max (Cp * M) Cp) * eLpNorm F 2 (Z.μ.restrict Ω) := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        calc Cp * (L : ℝ) ^ Cp * M = (Cp * M) * (L : ℝ) ^ Cp := by ring
          _ ≤ max (Cp * M) Cp * (L : ℝ) ^ max (Cp * M) Cp :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)) hpow0
              ((mul_nonneg hCp0 hM0).trans (le_max_left _ _))

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem J_nonneg [IsTotallyComplex k] (δ : ℝ) : ∀ (ls : List (LieAlgebraBasisIndex k r)) (φ : RamanujanSelberg.G k r → ℝ), (∀ x, 0 ≤ φ x) →
    ∀ g, 0 ≤ ArtinGalois.AutomorphicHeckeAnalysis.J δ ls φ g
  | [], φ, h, g => h g
  | a :: ls, φ, h, g => intervalIntegral.integral_nonneg zero_le_one fun s _ => J_nonneg δ ls φ h _

theorem invariantL1Bound_of_pieces (h1 : CubeJacobianBound) (h2 : LevelVolumeBound) : InvariantFunctionL1Bound := by
  intro k _ _ _ r Z hr
  obtain ⟨δ, hδ, hpos, hfin, H⟩ := h1 k r Z hr
  obtain ⟨C, HV⟩ := h2 k r Z hr δ hδ
  set c := (Z.μ (S (k := k) (r := r) δ 1)).toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  refine ⟨δ, hδ, fun KU hKU => ?_⟩
  obtain ⟨C0, Ω, hΩ, H2⟩ := H KU hKU
  refine ⟨max (|C0| / c) |C|, Ω, hΩ, fun F L hL hFc hLev g hg => ?_⟩
  have hinv : ∀ u ∈ LevelCongruenceSet (k := k) (r := r) L, ∀ x, ‖F (x * u)‖ = ‖F x‖ :=
    fun u hu x => by rw [hLev u hu.1 hu.2 x]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLp : 0 < (L : ℝ) ^ (-C) := Real.rpow_pos_of_pos hL0 _
  have hLC : 0 < (L : ℝ) ^ C := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hmL, hV⟩ := HV L hL
  set m := (Z.μ (S (k := k) (r := r) δ L)).toReal
  have hm : c * (L : ℝ) ^ (-C) ≤ m := by
    have t1 : c ≤ (L : ℝ) ^ C * m := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmL.ne) hV
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLC.le] at this
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_iff₀ hLC]
    linarith
  have hJ := H2 L hL (fun x => ‖F x‖) hFc.norm (fun _ => norm_nonneg _) hinv g hg
  set J0 := ArtinGalois.AutomorphicHeckeAnalysis.J δ lets (fun x => ‖F x‖) g
  set I := ∫ x in Ω, ‖F x‖ ∂Z.μ
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos hc hLp) hm
  have e1 : J0 * m ≤ |C0| * I := hJ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hI)
  have e2 : J0 ≤ |C0| * I / m := (le_div_iff₀ hm0).2 e1
  have e3 : |C0| * I / m ≤ |C0| * I / (c * (L : ℝ) ^ (-C)) :=
    div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hI) (mul_pos hc hLp) hm
  have e4 : |C0| * I / (c * (L : ℝ) ^ (-C)) = (|C0| / c) * (L : ℝ) ^ C * I := by
    rw [Real.rpow_neg hL0.le]
    have : (L : ℝ) ^ C ≠ 0 := hLC.ne'
    field_simp
  have hq : 0 ≤ |C0| / c := div_nonneg (abs_nonneg _) hc.le
  have hp1 : (L : ℝ) ^ C ≤ (L : ℝ) ^ max (|C0| / c) |C| :=
    Real.rpow_le_rpow_of_exponent_le hL1 ((le_abs_self C).trans (le_max_right _ _))
  calc J0 ≤ (|C0| / c) * (L : ℝ) ^ C * I := e2.trans (e3.trans (le_of_eq e4))
    _ ≤ max (|C0| / c) |C| * (L : ℝ) ^ max (|C0| / c) |C| * I := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hp1
          (Real.rpow_nonneg hL0.le _) (hq.trans (le_max_left _ _))) hI

end ArtinGaloisProofs.WhittakerSobolevBound
