import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.LargePrimeLattice
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Limit
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Level
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeReductionTheory
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents

set_option backward.isDefEq.respectTransparency false

namespace Grand.Refine
open Maass Filter Topology 𝔸 Matrix Far
open GaussianFoundations.Ideles (Adele)
open RamanujanBound.Cusp (GA global)

variable {n : ℕ}

theorem eventually_torus (i : Fin n) (b : ℝ) : ∀ᶠ g in recedingFilter n, ∀ a, torus a = g → a i ≤ b := by
  filter_upwards [hasBasis_recedingFilter_dual.mem_of_mem ((isCompact_Icc (a := 0) (b := (-b).exp)).image
    ((continuous_single (A := fun _ => 𝔸) i).comp (continuous_id.prodMk (continuous_const (y := 1)))))]
  rintro _ h a rfl
  refine le_of_not_ge fun l => one_ne_zero (Pi.single_eq_zero_iff.1 (h (Pi.single i 1) ⟨(-a i).exp, ⟨Real.exp_nonneg _, by simpa⟩, ?_⟩))
  rw [torus_inv, val_torus]; funext j; rw [vecMul_diagonal]; by_cases e : j = i <;> simp [e, Prod.ext_iff]

variable [HasField n]

theorem adeleInclusion_exp (t : ℝ) : adeleInclusion n (t.exp, 1) = (RamanujanBound.Cusp.dilate (Fld n) t).1 := GaussianFoundations.Ideles.Adele.ext (by rw [arch_adeleInclusion, RamanujanBound.Cusp.arch_dilate]) fun w => by
  obtain ⟨p, m⟩ := exists_prime_mem w
  rw [(ev_adeleInclusion_eq (r := (t.exp, 1)) (s := 1) m).2 rfl]; simp

theorem restrictScalarsGL_torus (t) : resGL n (RamanujanBound.Cusp.torus _ t) = torus fun i => t ((restrictionIndexEquiv n).symm i).1 := Units.ext <| (Restriction.adele n).ext_vec fun x => funext fun i => by
  rw [← adelicCoordinates_eq, restrictScalarsGL_adelicCoordinates, val_torus, RamanujanBound.Cusp.coe_torus, adelicCoordinates_apply, mulVec_diagonal, mulVec_diagonal, adelicCoordinates_apply, ← adeleInclusion_exp, adeleCoordEquiv_adeleInclusion_mul]; rfl

theorem tendsto_res {I : Type} {l : Filter I} {g : I → GA _ (Fld n)} {A : GA _ (Fld n)} (t : Tendsto (fun i => (g i).1) l (𝓝 A.1)) :
    Tendsto (fun i => resGL n (g i)) l (comap Units.val (𝓝 (resGL n A).1)) := by
  simpa only [tendsto_comap_iff, Function.comp_def, val_restrictScalarsGL] using ((continuous_resMat n).tendsto _).comp t

open GaussianFoundations in
theorem refinable_leastCount {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (t : FarTest L n) :
    Refine.Refinable (comap (resGL n) (recedingFilter n)) fun g => leastCount W t (resGL n g) := by
  have lin (g) := linearAt_of_mem (restrictScalarsGL_mem n g)
  have same (g γ) : leastCount W t (resGL n (g * global γ)) = leastCount W t (resGL n g) := by
    rw [map_mul, restrictScalarsGL_global, (isStable_of_mem (restrictScalarsGL_mem n g)).leastCount_mul_rat]
  refine ⟨?_, fun e c => ?_, fun j b => ?_, fun e => ?_, ⟨_, fun g => ⟨le_ciInf fun _ => t.value_nonneg ..,
    (FarPoint.leastCount_le W ⟨resGL n g, 0⟩ t (zero_mem _)).trans (t.value_le_rk ..)⟩⟩, same, fun p => ?_, fun p => ?_⟩
  · simp only [tendsto_comap_iff, Function.comp_def, restrictScalarsGL_torus]
    exact tendsto_torus.comp (tendsto_atBot.2 fun b => eventually_all.2 fun i => eventually_le_atBot (b i))
  · exact (((eventually_comap.1 e).recedingFilter_rat.recedingFilter_compact (c.image (continuous_restrictScalarsGL n))).comap _).mono fun g h c m γ =>
      h _ ⟨c, m, rfl⟩ (restrictScalarsRat₂ n γ) _ (by rw [map_mul, map_mul, restrictScalarsGL_global])
  · exact ((eventually_torus (restrictionIndexEquiv n (j, 0)) b).comap _).mono fun g h t e => 
      (congrArg (t ·.1) ((restrictionIndexEquiv n).symm_apply_apply (j, 0))).ge.trans (h _ (e ▸ (restrictScalarsGL_torus t).symm))
  · exact ((eventually_comap.1 e).recedingFilter_rat.recedingFilter_near.comap _).mono fun A h I l g ⟨_, M, _, _, _, near, _⟩ =>
      ((tendsto_res near).eventually h).mono fun i h => h (restrictScalarsRat₂ n (M i)⁻¹) _ (by rw [← restrictScalarsGL_global, ← map_mul, map_inv, mul_inv_cancel_right])
  · exact ((((continuous_restrictScalarsGL n).tendsto' 1 1 (map_one _)).prodMap tendsto_comap).eventually (eventually_count_near W t p)).mono fun q h =>
      leastCount_le_of W fun α m => ⟨α, by rwa [lin] at m ⊢, by rw [map_mul]; exact sub_le_iff_le_add'.1 (lt_of_abs_lt (h α)).le⟩
  filter_upwards [(eventually_leastCount_step W t p).comap _]
  rintro A h I l g ⟨⟨X, bounded⟩, M, 𝔭, ρ, large, near, det, pole⟩
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds X
  replace h (a b) := h (linDir n (Pi.single a 1)) ((lin A).ge (mem_linearAt_one.2 ((isLinDir_linDir ..).map (Algebra.ofId _ _)))) _
    (k.image (f := fun Y => finite (adelicCoordinates n (Y *ᵥ Pi.single b 1))) (continuous_finite.comp ((continuous_adelicCoordinates₃ n).comp (continuous_id.matrix_mulVec continuous_const))))
  filter_upwards [((tendsto_res near).prodMk large).eventually (eventually_all.2 fun a => eventually_all.2 (h a)), pole, bounded.eventually_mem m,
    (det.const_mul (3 / 2)).eventually_const_lt (lt_mul_left (GaussianFoundations.Ideles.inorm_pos A.det) (by norm_num))] with i h ⟨a, b, pole⟩ m index
  rw [← same _ (M i)]
  refine h a b (by rw [lin, lin]) (restrictionCoordinates n ((M i)⁻¹.1 · b)) ⟨_, m, congrArg finite ?_⟩ ?_
  · rw [address_apply, ← adelicCoordinates_rat, restrictScalarsGL_adelicCoordinates, mulVec_single_one]
    exact congrArg (fun x : GA _ (Fld n) => adelicCoordinates n (x.1 · b)) (mul_inv_cancel_right (g i) (global (M i))).symm
  · have := sum_linDir n ((M i)⁻¹.1 · b) (Pi.single a (1 : Fld n))
    simp only [Rat.smul_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Algebra.algebraMap_self_apply] at this
    simp only [this, map_mul (resGL n), restrictScalarsGL_global, density, map_mul absDet, absDet_rationalGL, absDet_restrictScalarsGL, mul_one]
    rw [lt_mul_inv_iff₀ (GaussianFoundations.Ideles.inorm_pos _), inv_mul_lt_iff₀ (GaussianFoundations.Ideles.inorm_pos _)]
    linarith [mul_le_mul_of_nonneg_left pole (GaussianFoundations.Ideles.inorm_pos (g i).det).le]

open GaussianFoundations in
theorem _root_.Grand.Far.exists_tendsto_leastCount {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (t : FarTest L n) : ∃ c, Tendsto (leastCount W t) (stableRecedingFilter n) (𝓝 c) :=
  ⟨_, fun _ m => eventually_stableRecedingFilter.2 <| (eventually_comap.1 ((refinable_leastCount W t).tendsto.eventually_mem m)).recedingFilter_rat.mono fun g h s => by
    obtain ⟨γ, m⟩ := s.exists_linear
    obtain ⟨A, e⟩ := exists_restrictScalarsGL_eq m
    simpa only [e, s.leastCount_mul_rat] using h γ A e⟩

end Grand.Refine
