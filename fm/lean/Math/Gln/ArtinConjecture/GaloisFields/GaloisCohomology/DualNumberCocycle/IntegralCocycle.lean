import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualNumberCocycle.CocycleIdentity
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualNumberCocycle.IntegralScaling
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.FrobeniusElements
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.DualNumberCocycleExtraction
variable {p : ℕ} [hp : Fact p.Prime] {E : Cf p}

def scaledIntegralCocycle (F : Fld) (r₀ : Rep p (OE E)) (ρ : Rep p (DualNumber E)) (k : ℕ) (g : G) : Matrix (Fin p) (Fin p) (OE E) :=
  if g ∈ Gal F then ((((p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd).map (integralLift₂ E)) * (r₀ g)⁻¹.val else 0

lemma bound (F : Fld) [FiniteDimensional ℚ F] (ρ : Rep p (DualNumber E))
    (hc : ContinuousOn (fun g => (ρ g).val.map fun x => ((x.snd : E) : Ql p)) (Gal F)) :
    ∃ k : ℕ, ∀ g ∈ Gal F, ∀ i j,
      ‖(((((p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd) i j : E) : Ql p)‖ ≤ 1 := by
  have hK : IsCompact (Gal F : Set G) := (IntermediateField.fixingSubgroup_isClosed F).isCompact
  let f : G → Fin p → Fin p → Ql p := fun g i j => ((((ρ g).val i j).snd : E) : Ql p)
  have hf : ContinuousOn f (Gal F) := hc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hC1) (norm_p_lt (p := p))
  refine ⟨k, fun g hg i j => ?_⟩
  have h1 : ‖f g i j‖ ≤ C := ((norm_le_pi_norm (f g i) j).trans (norm_le_pi_norm (f g) i)).trans (hC g hg)
  have e : (((((p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd) i j : E) : Ql p) = (p : Ql p) ^ k * f g i j := by
    simp [f]
  rw [e, norm_mul, norm_pow]
  rw [lt_div_iff₀ hC1] at hk
  calc ‖(p : Ql p)‖ ^ k * ‖f g i j‖ ≤ ‖(p : Ql p)‖ ^ k * max C 1 :=
        mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (by positivity)
    _ ≤ 1 := hk.le

lemma small (F : Fld) [FiniteDimensional ℚ F] (ρ : Rep p (DualNumber E)) (hρ1 : ρ 1 = 1)
    (hc : ContinuousOn (fun g => (ρ g).val.map fun x => ((x.snd : E) : Ql p)) (Gal F)) (k m : ℕ) :
    ∃ K : OpenNormalSubgroup G, (K : Set G) ⊆ Gal F ∧ ∀ u ∈ (K : Set G), ∀ i j,
      ‖(((((p : E) ^ k) • (ρ u).val.map TrivSqZeroExt.snd) i j : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ m := by
  let f : G → Fin p → Fin p → Ql p := fun g i j => ((((ρ g).val i j).snd : E) : Ql p)
  have hf : ContinuousOn f (Gal F) := hc
  have hf1 : f 1 = 0 := by
    funext i j
    simp [f, hρ1, Matrix.one_apply]
    split_ifs <;> simp
  have hb : Metric.ball (f 1) (‖(p : Ql p)‖ ^ m) ∈ nhds (f 1) := Metric.ball_mem_nhds _ (pow_pos (norm_p_pos (p := p)) m)
  obtain ⟨U, hU, h1U, hUs⟩ := mem_nhdsWithin.1 (hf 1 (Gal F).one_mem hb)
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.TamePoitouTateDuality.exists_K (hU.inter (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal F)) ⟨h1U, (Gal F).one_mem⟩
  refine ⟨K, fun u hu => (hK hu).2, fun u hu i j => ?_⟩
  have hu' : f u ∈ Metric.ball (f 1) (‖(p : Ql p)‖ ^ m) := hUs (hK hu)
  rw [hf1, Metric.mem_ball, dist_zero_right] at hu'
  have h1 : ‖f u i j‖ ≤ ‖f u‖ := (norm_le_pi_norm (f u i) j).trans (norm_le_pi_norm (f u) i)
  have e : (((((p : E) ^ k) • (ρ u).val.map TrivSqZeroExt.snd) i j : E) : Ql p) = (p : Ql p) ^ k * f u i j := by
    simp [f]
  rw [e, norm_mul, norm_pow]
  calc ‖(p : Ql p)‖ ^ k * ‖f u i j‖ ≤ 1 * ‖f u‖ :=
        mul_le_mul (pow_le_one₀ (norm_p_pos (p := p)).le (norm_p_lt (p := p)).le) h1 (norm_nonneg _) zero_le_one
    _ ≤ ‖(p : Ql p)‖ ^ m := by rw [one_mul]; exact hu'.le

lemma RiR (r₀ : Rep p (OE E)) (g : G) : (r₀ g)⁻¹.val.map (toE E) * (r₀ g).val.map (toE E) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

lemma RRi (r₀ : Rep p (OE E)) (g : G) : (r₀ g).val.map (toE E) * (r₀ g)⁻¹.val.map (toE E) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

lemma integralCocycle_map_toE {F : Fld} {r₀ : Rep p (OE E)} {ρ : Rep p (DualNumber E)} {k : ℕ}
    (hk : ∀ g ∈ Gal F, ∀ i j, ‖(((((p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd) i j : E) : Ql p)‖ ≤ 1)
    {g : G} (hg : g ∈ Gal F) :
    (scaledIntegralCocycle F r₀ ρ k g).map (toE E) = (((p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd) * (r₀ g)⁻¹.val.map (toE E) := by
  rw [scaledIntegralCocycle, if_pos hg, Matrix.map_mul]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.map_apply, toE_integralLift E _ (hk g hg i j)]

lemma map_inj {M N : Matrix (Fin p) (Fin p) (OE E)} (h : M.map (toE E) = N.map (toE E)) : M = N :=
  Matrix.ext fun i j => toE_injective₃ E (congrFun (congrFun h i) j)

end ArtinGaloisProofs.DualNumberCocycleExtraction
