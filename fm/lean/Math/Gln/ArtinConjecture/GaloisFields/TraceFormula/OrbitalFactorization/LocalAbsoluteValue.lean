import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LocalEmbedding
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalAbsoluteValues
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem localAbsDet_mul₂ (a b : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : localAbsDet (a * b) w = localAbsDet a w * localAbsDet b w := by
  unfold localAbsDet
  rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]

theorem localAbsDet_pos₂ (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : 0 < localAbsDet a w := by
  unfold localAbsDet
  exact norm_pos_iff.2 (Matrix.isUnits_det_units (cpt w a)).ne_zero

theorem localAbsDet_eq_norm_det₂ (x : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : localAbsDet x w = ‖((x.val).det).2 w‖ := by
  unfold localAbsDet
  congr 1
  exact (RingHom.map_det _ _).symm

theorem unit_mul (u : (RamanujanSelberg.Ad k)ˣ) (w : RamanujanSelberg.Pl k) : u.val.2 w * (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w = 1 := by
  have h : (u.val * (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val).2 w = (1 : RamanujanSelberg.Ad k).2 w := by rw [u.mul_inv]
  exact h

theorem unit_fin {y : RamanujanSelberg.Ad k} (hy : IsUnit y) : {w : RamanujanSelberg.Pl k | ‖y.2 w‖ ≠ 1}.Finite := by
  obtain ⟨u, rfl⟩ := hy
  have h1 := u.val.2.2
  have h2 := (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2.2
  rw [Filter.eventually_cofinite] at h1 h2
  refine (h1.union h2).subset fun w hw => ?_
  by_contra hc
  have hc1 : u.val.2 w ∈ w.adicCompletionIntegers k := by by_contra h; exact hc (Or.inl h)
  have hc2 : (u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w ∈ w.adicCompletionIntegers k := by by_contra h; exact hc (Or.inr h)
  have e := unit_mul u w
  have a1 : ‖u.val.2 w‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).2 hc1
  have a2 : ‖(u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).2 hc2
  have a3 : ‖u.val.2 w‖ * ‖(u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w‖ = 1 := by
    rw [← norm_mul, e, norm_one]
  apply hw
  nlinarith [norm_nonneg (u.val.2 w), norm_nonneg ((u⁻¹ : (RamanujanSelberg.Ad k)ˣ).val.2 w)]

theorem hasFiniteMulSupport_localAbsDet₂ (a : RamanujanSelberg.G k r) : Function.HasFiniteMulSupport (localAbsDet a) := by
  show (Function.mulSupport (localAbsDet a)).Finite
  refine (unit_fin (Matrix.isUnits_det_units a)).subset fun w hw => ?_
  rw [Function.mem_mulSupport, localAbsDet_eq_norm_det₂] at hw
  exact hw

theorem localAbsDet_finiteEmbedding_self (u : RamanujanSelberg.Pl k) (y : GL (Fin r) (u.adicCompletion k)) :
    localAbsDet (RamanujanSelberg.finitePlaceEmbedding u y : RamanujanSelberg.G k r) u = ‖y.val.det‖ := by
  unfold localAbsDet
  rw [ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_same]

theorem localAbsDet_finiteEmbedding_of_ne {u w : RamanujanSelberg.Pl k} (hw : w ≠ u) (y : GL (Fin r) (u.adicCompletion k)) :
    localAbsDet (RamanujanSelberg.finitePlaceEmbedding u y : RamanujanSelberg.G k r) w = 1 := by
  unfold localAbsDet
  rw [ArtinGaloisProofs.SpectralMeasureRelations.cpt_jFin_ne hw]
  simp

theorem fp_jFin (a : RamanujanSelberg.G k r) (u : RamanujanSelberg.Pl k) (y : GL (Fin r) (u.adicCompletion k)) :
    ∏ᶠ w, localAbsDet (a * RamanujanSelberg.finitePlaceEmbedding u y) w = (∏ᶠ w, localAbsDet a w) * ‖y.val.det‖ := by
  have e : (fun w => localAbsDet (a * RamanujanSelberg.finitePlaceEmbedding u y) w) = fun w => localAbsDet a w * localAbsDet (RamanujanSelberg.finitePlaceEmbedding u y) w :=
    funext fun w => localAbsDet_mul₂ a _ w
  rw [e, finprod_mul_distrib (hasFiniteMulSupport_localAbsDet₂ a) (hasFiniteMulSupport_localAbsDet₂ _)]
  congr 1
  rw [finprod_eq_single _ u (fun w hw => localAbsDet_finiteEmbedding_of_ne hw y)]
  exact localAbsDet_finiteEmbedding_self u y

theorem fst_jFin (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (i j : Fin r) :
    ((RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r).val i j).1 = ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 := by
  have : ((RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r).val i j).1 = ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 + 0 := rfl
  rw [this, add_zero]

theorem infiniteComponent_finiteEmbedding (w : InfinitePlace k) (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) :
    cI w (RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r) = 1 := by
  ext i j
  simp only [cI, Matrix.map_apply]
  rw [fst_jFin, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · show InfinitePlace.Completion.extensionEmbedding w 1 = 1
    exact map_one _
  · show InfinitePlace.Completion.ringEquivComplexOfIsComplex _ 0 = 0
    exact map_zero _

theorem infiniteComponent_mul (w : InfinitePlace k) (a b : RamanujanSelberg.G k r) : cI w (a * b) = cI w a * cI w b := by
  let F : RamanujanSelberg.Ad k →+* ℂ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex w)).toRingHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
  show (a.val * b.val).map F = a.val.map F * b.val.map F
  exact Matrix.map_mul

theorem ab_jFin (a : RamanujanSelberg.G k r) (u : RamanujanSelberg.Pl k) (y : GL (Fin r) (u.adicCompletion k)) :
    ab (a * RamanujanSelberg.finitePlaceEmbedding u y) = ab a * ‖y.val.det‖ := by
  unfold ab
  rw [fp_jFin]
  have e : ∀ w : InfinitePlace k, ‖(cI w (a * RamanujanSelberg.finitePlaceEmbedding u y)).det‖ = ‖(cI w a).det‖ := fun w => by
    rw [infiniteComponent_mul, infiniteComponent_finiteEmbedding, mul_one]
  simp only [e]
  ring

theorem ab_nonneg (a : RamanujanSelberg.G k r) : 0 ≤ ab a := by
  unfold ab
  exact mul_nonneg (finprod_nonneg fun w => (localAbsDet_pos₂ a w).le) (Finset.prod_nonneg fun w _ => by positivity)

def loc (g : GlobalChoices k) (v : (places k).V) (a : RamanujanSelberg.G k r) : ℝ := ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, localAbsDet a w

theorem loc_pos (g : GlobalChoices k) (v : (places k).V) (a : RamanujanSelberg.G k r) : 0 < loc g v a :=
  Finset.prod_pos fun w _ => localAbsDet_pos₂ a w

theorem loc_jFin (g : GlobalChoices k) (v : (places k).V) (a : RamanujanSelberg.G k r) {u : RamanujanSelberg.Pl k} (hu : u ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)
    (y : GL (Fin r) (u.adicCompletion k)) : loc g v (a * RamanujanSelberg.finitePlaceEmbedding u y) = loc g v a * ‖y.val.det‖ := by
  unfold loc
  simp only [localAbsDet_mul₂]
  rw [Finset.prod_mul_distrib, Finset.prod_eq_single_of_mem u hu (fun w _ hw => localAbsDet_finiteEmbedding_of_ne hw y), localAbsDet_finiteEmbedding_self]

theorem inv_jFin (g : GlobalChoices k) (v : (places k).V) {u : RamanujanSelberg.Pl k} (hu : u ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)
    (y : GL (Fin r) (u.adicCompletion k)) (a : RamanujanSelberg.G k r) :
    ab (a * RamanujanSelberg.finitePlaceEmbedding u y) / loc g v (a * RamanujanSelberg.finitePlaceEmbedding u y) = ab a / loc g v a := by
  rw [ab_jFin, loc_jFin g v a hu, mul_div_mul_right _ _ (norm_ne_zero_iff.2 (Matrix.isUnits_det_units y).ne_zero)]

theorem key (g : GlobalChoices k) (v : (places k).V) (a : RamanujanSelberg.G k r) (z : ℂ) :
    ((ab a : ℝ) : ℂ) ^ z = ((ab a / loc g v a : ℝ) : ℂ) ^ z * ((loc g v a : ℝ) : ℂ) ^ z := by
  rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg (ab_nonneg a) (loc_pos g v a).le) (loc_pos g v a).le,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ (loc_pos g v a).ne']

theorem loc_split (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (a : RamanujanSelberg.G k r) :
    loc g v a = localAbsDet a (g.Qs v h).w * localAbsDet a (conjOf (g.Qs v h).w) := by
  have hne : (g.Qs v h).w ≠ conjOf (g.Qs v h).w := by rw [(g.hs v h).1]; exact Ne.symm h
  unfold loc ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄
  rw [dif_pos h, Finset.prod_pair hne]

theorem loc_inert (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (a : RamanujanSelberg.G k r) :
    loc g v a = localAbsDet a (g.Qi v h).w := by
  unfold loc ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄
  rw [dif_neg h, Finset.prod_singleton]

end ArtinGaloisProofs.LocalAbsoluteValues
