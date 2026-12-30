import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.AdelicAbsoluteValues
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.LocalSeriesSum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section h0
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

def sliceConditionOffPlace (v : (places k).V) (u : ValuationSlice k) (a : RamanujanSelberg.G k r) : Prop := ∀ v' ≠ v, avF a v' = RamanujanSelberg.q v'.1 ^ (-u v')

def h0f (v : (places k).V) (u : ValuationSlice k) (H₀ : RamanujanSelberg.G k r → ℂ) (M : ℝ) (a : RamanujanSelberg.G k r) : ℂ :=
  if sliceConditionOffPlace v u a then H₀ a * (((ab a / avF a v : ℝ)) : ℂ) ^ (M : ℂ) else 0

theorem localAbsDet_pos (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : 0 < localAbsDet a w := by
  unfold localAbsDet
  exact norm_pos_iff.mpr ((cpt w a).isUnit.map Matrix.detMonoidHom).ne_zero

theorem placeAbsDet_pos (a : RamanujanSelberg.G k r) (v : (places k).V) : 0 < avF a v := by
  unfold avF
  split_ifs
  · exact mul_pos (localAbsDet_pos a _) (localAbsDet_pos a _)
  · exact localAbsDet_pos a _

theorem ab_nonneg (a : RamanujanSelberg.G k r) : 0 ≤ ab a := by
  unfold ab
  exact mul_nonneg (finprod_nonneg fun w => norm_nonneg _) (Finset.prod_nonneg fun w _ => by positivity)

theorem det_ne {w : RamanujanSelberg.Pl k} (y : GL (Fin r) (w.adicCompletion k)) : ‖y.val.det‖ ≠ 0 :=
  norm_ne_zero_iff.mpr ((y.isUnit.map Matrix.detMonoidHom).ne_zero)

theorem h0f_mul_jFin (g : GlobalChoices k) (v : (places k).V) (u : ValuationSlice k) (H₀ : RamanujanSelberg.G k r → ℂ) (M : ℝ)
    (hH : ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y a, H₀ (a * RamanujanSelberg.finitePlaceEmbedding w y) = H₀ a) :
    ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, ∀ y g', h0f v u H₀ M (g' * RamanujanSelberg.finitePlaceEmbedding w y) = h0f v u H₀ M g' := by
  intro w hw y a
  unfold h0f
  have hc : sliceConditionOffPlace v u (a * RamanujanSelberg.finitePlaceEmbedding w y) ↔ sliceConditionOffPlace v u a := by
    unfold sliceConditionOffPlace
    refine forall_congr' fun v' => imp_congr_right fun hv => ?_
    rw [ArtinGaloisProofs.SliceDerivativeRegularity.absDetAtPlace_mul, placeAbsDet_jFin_of_ne g v v' hv w hw, mul_one]
  have hq : ab (a * RamanujanSelberg.finitePlaceEmbedding w y) / avF (a * RamanujanSelberg.finitePlaceEmbedding w y) v = ab a / avF a v := by
    rw [ab_mul', ab_jFin, ArtinGaloisProofs.SliceDerivativeRegularity.absDetAtPlace_mul, placeAbsDet_jFin_of_mem_placesAbove g v w hw]
    exact mul_div_mul_right _ _ (det_ne y)
  simp only [hc, hq, hH w hw y a]

theorem cpow_split (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (s : ℂ) :
    ((x : ℝ) : ℂ) ^ s = (((x / y : ℝ)) : ℂ) ^ s * ((y : ℝ) : ℂ) ^ s := by
  rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg hx hy.le) hy.le, ← Complex.ofReal_mul, div_mul_cancel₀ _ hy.ne']

theorem slice_cond (v : (places k).V) (u : ValuationSlice k) (hu0 : u v = 0) (j : ℤ) (a : RamanujanSelberg.G k r) :
    (∀ v', avF a v' = RamanujanSelberg.q v'.1 ^ (-(u + Finsupp.single v j) v')) ↔
      sliceConditionOffPlace v u a ∧ avF a v = RamanujanSelberg.q v.1 ^ (-j) := by
  constructor
  · intro h
    refine ⟨fun v' hv => ?_, ?_⟩
    · have := h v'; rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hv), add_zero] at this
    · have := h v; rwa [Finsupp.add_apply, Finsupp.single_eq_same, hu0, zero_add] at this
  · rintro ⟨h1, h2⟩ v'
    by_cases hv : v' = v
    · subst hv; rw [Finsupp.add_apply, Finsupp.single_eq_same, hu0, zero_add]; exact h2
    · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hv), add_zero]; exact h1 v' hv
end h0

section prod
variable {k : Fld} [NumberField k] [IsCMField k]

theorem placeAbsDet_of_split (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ} (a : RamanujanSelberg.G k r) :
    avF a v = ‖(cpt (g.Qs v h).w a).val.det‖ * ‖(cpt (conjOf (g.Qs v h).w) a).val.det‖ := by
  unfold avF
  rw [if_pos h, (g.hs v h).1]
  rfl

theorem placeAbsDet_of_inert (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r : ℕ} (a : RamanujanSelberg.G k r) :
    avF a v = ‖(cpt (g.Qi v h).w a).val.det‖ := by
  unfold avF
  rw [if_neg h, (g.hi v h).1]
  rfl

theorem slice_prod_s (g : GlobalChoices k) (n r' : ℕ) (Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (M : ℝ) (v : (places k).V)
    (h : (places k).split v) (u : ValuationSlice k) (hu0 : u v = 0) (H₀ : RamanujanSelberg.G k (r' + 1) → ℂ)
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K)
    (Φl : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (hH : ∀ a : RamanujanSelberg.G k (r' + 1), g.H (2 * n + 1) (r' + 1) Φ ab a = H₀ a * (g.Qs v h).SplitSliceIntegral (2 * n + 1) (r' + 1) Φl
      (cpt (g.Qs v h).w a) (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a))) (j : ℤ) :
    slice g (2 * n + 1) (r' + 1) Φ M (u + Finsupp.single v j) =
      fun a => h0f v u H₀ M a * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j (prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a) := by
  funext a
  have hA := placeAbsDet_of_split g v h a
  have hB : ‖((prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩).val.det‖ *
      ‖((prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩).val.det‖ = avF a v := hA.symm
  unfold slice ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor h0f
  rw [hB]
  by_cases hc0 : sliceConditionOffPlace v u a
  · by_cases hcv : avF a v = RamanujanSelberg.q v.1 ^ (-j)
    · rw [if_pos ((slice_cond v u hu0 j a).mpr ⟨hc0, hcv⟩), if_pos hc0, if_pos hcv, hH a,
        cpow_split (ab a) (avF a v) (ab_nonneg a) (placeAbsDet_pos a v)]
      show _ = H₀ a * _ * ((g.Qs v h).SplitSliceIntegral (2 * n + 1) (r' + 1) Φl (cpt (g.Qs v h).w a)
        (Matrix.GeneralLinearGroup.map e.toRingHom (cpt (conjOf (g.Qs v h).w) a)) * _)
      ring
    · rw [if_neg (fun hh => hcv ((slice_cond v u hu0 j a).mp hh).2), if_neg hcv, mul_zero]
  · rw [if_neg (fun hh => hc0 ((slice_cond v u hu0 j a).mp hh).1), if_neg hc0, zero_mul]

theorem slice_prod_i (g : GlobalChoices k) (n r' : ℕ) (Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (M : ℝ) (v : (places k).V)
    (h : ¬ (places k).split v) (u : ValuationSlice k) (hu0 : u v = 0) (H₀ : RamanujanSelberg.G k (r' + 1) → ℂ)
    (Φl : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (hH : ∀ a : RamanujanSelberg.G k (r' + 1), g.H (2 * n + 1) (r' + 1) Φ ab a =
      H₀ a * (g.Qi v h).InertSliceIntegral (2 * n + 1) (r' + 1) Φl (cpt (g.Qi v h).w a)) (j : ℤ) :
    slice g (2 * n + 1) (r' + 1) Φ M (u + Finsupp.single v j) =
      fun a => h0f v u H₀ M a * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert g v h Φl M j (prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a) := by
  funext a
  have hA := placeAbsDet_of_inert g v h a
  have hB : ‖((prT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) a) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩).val.det‖ = avF a v := hA.symm
  unfold slice ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.localOrbitalSliceInert h0f
  rw [hB]
  by_cases hc0 : sliceConditionOffPlace v u a
  · by_cases hcv : avF a v = RamanujanSelberg.q v.1 ^ (-j)
    · rw [if_pos ((slice_cond v u hu0 j a).mpr ⟨hc0, hcv⟩), if_pos hc0, if_pos hcv, hH a,
        cpow_split (ab a) (avF a v) (ab_nonneg a) (placeAbsDet_pos a v)]
      show _ = H₀ a * _ * ((g.Qi v h).InertSliceIntegral (2 * n + 1) (r' + 1) Φl (cpt (g.Qi v h).w a) * _)
      ring
    · rw [if_neg (fun hh => hcv ((slice_cond v u hu0 j a).mp hh).2), if_neg hcv, mul_zero]
  · rw [if_neg (fun hh => hc0 ((slice_cond v u hu0 j a).mp hh).1), if_neg hc0, zero_mul]
end prod

section locp
variable {k : Fld} [NumberField k] [IsCMField k]

theorem residueCard_splitPlace_eq (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : (((g.Qs v h).x.q : ℕ) : ℝ) = RamanujanSelberg.q v.1 := by
  show ((Ideal.absNorm (g.Qs v h).w.asIdeal : ℕ) : ℝ) = RamanujanSelberg.q v.1
  rw [(g.hs v h).1]; rfl

theorem residueCard_inertPlace_eq (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) : (((g.Qi v h).x.q : ℕ) : ℝ) = RamanujanSelberg.q v.1 := by
  show ((Ideal.absNorm (g.Qi v h).w.asIdeal : ℕ) : ℝ) = RamanujanSelberg.q v.1
  rw [(g.hi v h).1]; rfl

theorem norm_det_map {K₁ K₂ : Type} [Field K₁] [Field K₂] [Norm K₁] [Norm K₂] {n : ℕ} (e : K₁ ≃+* K₂)
    (hiso : ∀ y, ‖e y‖ = ‖y‖) (y : GL (Fin n) K₁) :
    ‖(Matrix.GeneralLinearGroup.map e.toRingHom y).val.det‖ = ‖y.val.det‖ := by
  show ‖(y.val.map e.toRingHom).det‖ = _
  exact (congrArg _ (RingHom.map_det e.toRingHom y.val).symm).trans (hiso _)

theorem placeAbove_eq_or_eq_of_split (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (t : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) :
    t = ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ ∨ t = ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩ := by
  obtain ⟨t, ht⟩ := t
  have : t ∈ ({(g.Qs v h).w, conjOf (g.Qs v h).w} : Finset (RamanujanSelberg.Pl k)) := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ at ht; rwa [dif_pos h] at ht
  rcases Finset.mem_insert.mp this with e | e
  · left; exact Subtype.ext e
  · right; exact Subtype.ext (Finset.mem_singleton.mp e)

theorem placeAbove_eq_of_inert (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (t : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) :
    t = ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.inert_place_mem_placesAbove g v h⟩ := by
  obtain ⟨t, ht⟩ := t
  have : t ∈ ({(g.Qi v h).w} : Finset (RamanujanSelberg.Pl k)) := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ at ht; rwa [dif_neg h] at ht
  exact Subtype.ext (Finset.mem_singleton.mp this)

def gtHomeo (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (r : ℕ)
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm) :
    GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r ≃ₜ (g.Qs v h).x.G r × (g.Qs v h).x.G r where
  toFun y := (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩, Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩))
  invFun a := ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e a.1 a.2
  left_inv y := by
    funext t
    rcases placeAbove_eq_or_eq_of_split g v h t with rfl | rfl
    · exact embS_apply_chosenPlace g v h e _ _
    · show (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e _ _) _ = _
      unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (w_ne_c g v h).symm, Pi.mulSingle_eq_same, one_mul]
      ext i j
      simp
  right_inv a := by
    ext1
    · exact embS_apply_chosenPlace g v h e _ _
    · exact map_embS_apply_conjPlace g v h e _ _
  continuous_toFun := by
    have hmap : Continuous (Matrix.GeneralLinearGroup.map (n := Fin r) e.toRingHom) :=
      Continuous.units_map _ (Continuous.matrix_map continuous_id he)
    exact (continuous_apply (⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)).prodMk
      (hmap.comp (continuous_apply (⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v)))
  continuous_invFun := by
    have hmap : Continuous (Matrix.GeneralLinearGroup.map (n := Fin r) e.symm.toRingHom) :=
      Continuous.units_map _ (Continuous.matrix_map continuous_id hes)
    unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint
    have c1 := (continuous_mulSingle (A := fun t : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v => GL (Fin r) (t.1.adicCompletion k))
      (⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v))
    have c2 := (continuous_mulSingle (A := fun t : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v => GL (Fin r) (t.1.adicCompletion k))
      (⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v))
    exact (c1.comp continuous_fst).mul (c2.comp (hmap.comp continuous_snd))
end locp

section hlocp
variable {k : Fld} [NumberField k] [IsCMField k]

def sliceF {F k₀ : Type} [Field F] [NumberField F] [Field k₀] [NumberField k₀] [Algebra F k₀] {G : Glob F k₀} (Q : QS G)
    (N r : ℕ) (Φ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (t : ℤ) (a : Q.x.G r × Q.x.G r) : ℂ :=
  if ‖a.1.val.det‖ * ‖a.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral N r Φ a.1 a.2 else 0

theorem splitLocalFactor_eq_slice_mul (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r N : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)
    (hiso : ∀ y, ‖e y‖ = ‖y‖) (Φl : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ) (j : ℤ) :
    (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) =
      fun y => sliceF (g.Qs v h) N r Φl (-j) (gtHomeo g v h r e he hes y) *
        (((RamanujanSelberg.q v.1 ^ (-j) : ℝ)) : ℂ) ^ (M : ℂ) := by
  funext y
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor sliceF
  show _ = (if ‖(y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩).val.det‖ *
      ‖(Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩)).val.det‖ =
      (((g.Qs v h).x.q : ℕ) : ℝ) ^ (-j) then _ else _) * _
  rw [norm_det_map e hiso, residueCard_splitPlace_eq g v h]
  split_ifs with hc
  · rw [hc]; rfl
  · rw [zero_mul]

theorem splitLocalFactor_hasCompactSupport (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r N : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)
    (hiso : ∀ y, ‖e y‖ = ‖y‖) (Φl : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ)
    (hF : ∀ t : ℤ, IsLocallyConstant (sliceF (g.Qs v h) N r Φl t) ∧ HasCompactSupport (sliceF (g.Qs v h) N r Φl t))
    (j : ℤ) :
    IsLocallyConstant (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) ∧
      HasCompactSupport (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) := by
  rw [splitLocalFactor_eq_slice_mul g v h e he hes hiso Φl M j]
  obtain ⟨h1, h2⟩ := hF (-j)
  refine ⟨(h1.comp_continuous (gtHomeo g v h r e he hes).continuous).mul (IsLocallyConstant.const _), ?_⟩
  exact (h2.comp_homeomorph (gtHomeo g v h r e he hes)).mul_right

theorem splitLocalFactor_eq_zero_of_lt (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r N : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (hiso : ∀ y, ‖e y‖ = ‖y‖)
    (Φl : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ) (t₀ : ℤ)
    (hz : ∀ t : ℤ, t₀ < t → ∀ a₁ a₂ : (g.Qs v h).x.G r, ‖a₁.val.det‖ * ‖a₂.val.det‖ = ((g.Qs v h).x.q : ℝ) ^ t →
      (g.Qs v h).SplitSliceIntegral N r Φl a₁ a₂ = 0) (j : ℤ) (hj : j < -t₀) :
    (ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) = 0 := by
  funext y
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor
  split_ifs with hc
  · rw [hz (-j) (by omega) _ _ (by rw [norm_det_map e hiso, residueCard_splitPlace_eq g v h]; exact hc), zero_mul]; rfl
  · rfl

theorem splitLocalFactor_mirabolic_invariant (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r' N : ℕ}
    (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (hiso : ∀ y, ‖e y‖ = ‖y‖)
    (Φl : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K))
    (hHH : ∀ a₁ a₂ p₁ p₂ : (g.Qs v h).x.G (r' + 1), p₁.val ∈ V → p₂.val ∈ V →
      (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      (g.Qs v h).SplitSliceIntegral N (r' + 1) Φl (a₁ * p₁) (a₂ * p₂) = (g.Qs v h).SplitSliceIntegral N (r' + 1) Φl a₁ a₂)
    (j : ℤ) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)) (κ₁ κ₂ : (g.Qs v h).x.G (r' + 1)) (h1 : κ₁.val ∈ V)
    (h2 : κ₂.val ∈ V) (m1 : ∀ i, κ₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0)
    (m2 : ∀ i, κ₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) (d1 : ‖κ₁.val.det‖ = 1)
    (d2 : ‖κ₂.val.det‖ = 1) :
    ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) = ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor g v h e Φl M j y := by
  have hw : (y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ =
      y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩ * κ₁ := by rw [Pi.mul_apply, embS_apply_chosenPlace]
  have hc : Matrix.GeneralLinearGroup.map e.toRingHom ((y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩) =
      Matrix.GeneralLinearGroup.map e.toRingHom (y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩) * κ₂ := by
    rw [Pi.mul_apply, map_mul, map_embS_apply_conjPlace]
  have hiso' : ∀ z, ‖e.symm z‖ = ‖z‖ := fun z => by rw [← hiso (e.symm z), RingEquiv.apply_symm_apply]
  have nd1 : ‖((y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩).val.det‖ =
      ‖(y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.split_place_mem_placesAbove g v h⟩).val.det‖ := by
    rw [hw, Units.val_mul, Matrix.det_mul, norm_mul, d1, mul_one]
  have nd2 : ‖((y * ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitPlacePoint g v h e κ₁ κ₂) ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩).val.det‖ =
      ‖(y ⟨_, ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.conjOf_split_place_mem_placesAbove g v h⟩).val.det‖ := by
    rw [← norm_det_map e hiso, hc, Units.val_mul, Matrix.det_mul, norm_mul, d2, mul_one, norm_det_map e hiso]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound.splitLocalSliceFactor
  rw [nd1, nd2, hw, hc, hHH _ _ _ _ h1 h2 m1 m2]
end hlocp

end ArtinGaloisProofs.SliceClassKernel
