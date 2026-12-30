import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.PolarCoordinates
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConstantTermVanishing
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.RightTranslationTrace
section
open scoped Classical Topology
open MeasureTheory Filter Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.SpectralTestFunctions
def nn {A : Type} [CommRing A] (x : A) : GL (Fin 2) A :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem nn_add {A : Type} [CommRing A] (x y : A) : nn (x + y) = nn x * nn y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nn, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
theorem nn_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) :
    Matrix.GeneralLinearGroup.map f (nn x) = nn (f x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nn]
theorem nn_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (nn (A := A)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [nn] <;> fun_prop
theorem nn_det {A : Type} [CommRing A] (x : A) : (nn x).val.det = 1 := by
  simp [nn, Matrix.det_fin_two]
variable {F : Type} [Field F] [NumberField F]
theorem rad_eq {A : Type} [CommRing A] (M : GL (Fin 2) A)
    (r : SymplecticTransfer.Rad (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) M.val) : M = nn (M.val 0 1) := by
  have a := r 0 0 le_rfl
  have b := r 1 1 le_rfl
  have c := r 1 0 (by decide)
  ext i j; fin_cases i <;> fin_cases j <;> simp_all [nn]
def nA (x : (RP F → ℝ) × FiniteAdeles₄ F) : AdelicGL2₂ F := ((fun w => nn (x.1 w), fun _ => 1), nn x.2)
theorem continuous_adelicUnipotent₃ : Continuous (nA (F := F)) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => nn_cont.comp
    ((continuous_apply w).comp continuous_fst)) continuous_const) (nn_cont.comp continuous_snd)
theorem complexPlace_fun_eq_of_isTotallyReal [IsTotallyReal F] {X : Type} (f g : CP F → X) : f = g :=
  funext fun w => absurd w.2 (InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal _))
theorem realPlaceInclusion_apply (w : RP F) (m : GL (Fin 2) ℝ) : (jR w m : AdelicGL2₂ F) = ((Pi.mulSingle w m, 1), 1) := rfl
theorem adelicUnipotent_eq_rational_mul_real [IsTotallyReal F] (a : F) (y : ℝ) (w : RP F) :
    nA ((fun w' => AutomorphicRepresentationsGL.reE w' a + if w' = w then y else 0), algebraMap F (FiniteAdeles₄ F) a) =
      rationalToAdelicGL₄ F _ (nn a) * jR w (nn y) := by
  rw [realPlaceInclusion_apply]
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (complexPlace_fun_eq_of_isTotallyReal _ _)) ?_
  · show nn _ = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.reE w') (nn a) * (Pi.mulSingle w (nn y) : RP F → GL (Fin 2) ℝ) w'
    rw [nn_map]
    by_cases h : w' = w
    · subst h; simp [nn_add]
    · simp [h]
  · show nn _ = Matrix.GeneralLinearGroup.map (algebraMap F (FiniteAdeles₄ F)) (nn a) * 1
    rw [nn_map, mul_one]
theorem conj_realPlaceInclusion (g : AdelicGL2₂ F) (w : RP F) (m : GL (Fin 2) ℝ) :
    g⁻¹ * jR w m * g = jR w ((g.1.1 w)⁻¹ * m * g.1.1 w) := by
  rw [realPlaceInclusion_apply, realPlaceInclusion_apply]
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun _ => ?_)) ?_
  · by_cases h : w' = w
    · subst h; simp
    · simp [h]
  · simp
  · simp
theorem invariant_adelicUnipotent_mul [IsTotallyReal F] (hA : AdditiveStrongApproximation) (φ : AdelicGL2₂ F → ℂ) (w : RP F) (hc : Continuous φ)
    (hγ : ∀ γ g, φ (rationalToAdelicGL₄ F _ γ * g) = φ g) (hw : ∀ g (h : RealGL2), h.val.det = 1 → φ (g * jR w h) = φ g)
    (x : (RP F → ℝ) × FiniteAdeles₄ F) (g : AdelicGL2₂ F) : φ (nA x * g) = φ g := by
  let T : Set ((RP F → ℝ) × FiniteAdeles₄ F) := ⋂ g, {x | φ (nA x * g) = φ g}
  have hT : IsClosed T := isClosed_iInter fun g =>
    isClosed_eq (hc.comp ((continuous_adelicUnipotent₃).mul continuous_const)) continuous_const
  have hmem : ∀ (a : F) (y : ℝ), ((fun w' => AutomorphicRepresentationsGL.reE w' a + if w' = w then y else 0), algebraMap F (FiniteAdeles₄ F) a) ∈ T := by
    intro a y
    refine Set.mem_iInter.2 fun g => ?_
    show φ (nA _ * g) = φ g
    rw [adelicUnipotent_eq_rational_mul_real, mul_assoc, hγ]
    have e : jR w (nn y) * g = g * (g⁻¹ * jR w (nn y) * g) := by group
    rw [e, conj_realPlaceInclusion, hw]
    simp [Matrix.det_mul, nn_det, mul_comm]
    exact mul_inv_cancel₀ (by simpa using (Matrix.GeneralLinearGroup.det (g.1.1 w)).ne_zero)
  by_contra hx
  obtain ⟨a, y, h⟩ := ((hA F x Tᶜ (hT.isOpen_compl.mem_nhds fun h => hx (Set.mem_iInter.1 h g))).1 w)
  exact h (hmem a y)
end QuaternionJacquetLanglands.SpectralTestFunctions
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.SpectralTestFunctions
theorem inj (hA : AdditiveStrongApproximation) (hS : SimpleTraceFormula.AdelicGroupProperties) : SL2InvariantCuspFormVanishing := by
  intro F _ _ _ φ w hc hγ hcusp hw
  have s := hS F 2
  have := s.lgF
  have : Countable (ΓA F) := s.cnt _
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := F) (ι := Fin 2)
  have : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := F) (ι := Fin 2)) 0) :=
    SymplecticTransfer.locallyCompactSpace_closed_subgroup ((SymplecticTransfer.isClosed_unipotentRadicalGL _).preimage LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous)
  obtain ⟨ν, E, q⟩ := SimpleTraceFormula.CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := ΓA F) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc two_pos _ (Real.log_pos one_lt_two))
    (SimpleTraceFormula.CuspFormSmoothing.exists_mem_lattice_eq_rational χ _) (0 : Fin 2)
  have hU := SimpleTraceFormula.CuspFormSmoothing.nh_jG_of_exists_lt (K := F) (n := 2) 0 ⟨1, by decide⟩
  funext g
  have h0 := hcusp _ hU ν E q g
  obtain ⟨c, ⟨b, hcb⟩, hUe⟩ := hU
  have c0 : c = 0 := Fin.ext (by have := b.2; have : (c : ℕ) < b := hcb; omega)
  subst c0
  have key : ∀ u : LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := F) (ι := Fin 2)) 0, φ (u.1 * g) = φ g := by
    intro u
    have hu : (u.1 : AdelicGL2₂ F) ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical F (Fin 2) (fun a => if a ≤ 0 then 1 else 0) := by rw [← hUe]; exact u.2
    obtain ⟨h1, -, h3⟩ := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 hu
    have e : u.1 = nA (fun w => (u.1.1.1 w).val 0 1, u.1.2.val 0 1) := by
      refine Prod.ext (Prod.ext (funext fun w => ?_) (complexPlace_fun_eq_of_isTotallyReal _ _)) ?_
      · exact rad_eq _ (h1 w)
      · exact rad_eq _ h3
    rw [e]; exact invariant_adelicUnipotent_mul hA φ w hc hγ hw _ g
  simp_rw [key] at h0
  rw [setIntegral_const, Measure.real, q.2.2.1] at h0
  simpa using h0
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula NumberField
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.S3 (nv_val_eq_upperUnipotent localUnipotent_add localUnipotent_zero localUnipotent_neg continuous_nv)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont rad_eq complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
section gen
variable {A B C U : Type} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [MeasurableSpace A]
  [BorelSpace A] [SecondCountableTopology A] [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [Group C] [TopologicalSpace C]
  [IsTopologicalGroup C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C] [Group U]
  [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U] [MeasurableSpace U] [BorelSpace U]
theorem haar_map (e : A × B × C ≃ₜ U)
    (he : ∀ x y : A × B × C, e (x.1 + y.1, x.2.1 + y.2.1, x.2.2 * y.2.2) = e x * e y)
    (μA : Measure A) [μA.IsAddHaarMeasure] [SFinite μA] (μB : Measure B) [μB.IsAddHaarMeasure] [SFinite μB]
    (μC : Measure C) [μC.IsHaarMeasure] [SFinite μC] : ((μA.prod (μB.prod μC)).map e).IsHaarMeasure := by
  set P := μA.prod (μB.prod μC) with hP
  have hem : Measurable e := e.continuous.measurable
  have inv : Measure.IsMulLeftInvariant (P.map e) := ⟨fun g => by
    obtain ⟨z, rfl⟩ := e.surjective g
    have hT : Measurable fun y : A × B × C => (z.1 + y.1, z.2.1 + y.2.1, z.2.2 * y.2.2) :=
      (measurable_const_add _ |>.comp measurable_fst).prodMk
        (((measurable_const_add _).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_const_mul _).comp (measurable_snd.comp measurable_snd)))
    have e1 : (fun y : A × B × C => (z.1 + y.1, z.2.1 + y.2.1, z.2.2 * y.2.2)) =
        Prod.map (z.1 + ·) (Prod.map (z.2.1 + ·) (z.2.2 * ·)) := rfl
    have e2 : P.map (fun y : A × B × C => (z.1 + y.1, z.2.1 + y.2.1, z.2.2 * y.2.2)) = P := by
      rw [e1, hP, ← Measure.map_prod_map _ _ (measurable_const_add _) ((measurable_const_add _).prodMap (measurable_const_mul _)),
        ← Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_mul _),
        map_add_left_eq_self, map_add_left_eq_self, map_mul_left_eq_self]
    rw [Measure.map_map (measurable_const_mul _) hem]
    have e3 : (fun x => e z * x) ∘ e = e ∘ fun y : A × B × C => (z.1 + y.1, z.2.1 + y.2.1, z.2.2 * y.2.2) :=
      funext fun y => (he z y).symm
    rw [e3, ← Measure.map_map hem hT, e2]⟩
  have fin : IsFiniteMeasureOnCompacts (P.map e) := ⟨fun K hK => by
    rw [Measure.map_apply hem hK.measurableSet]
    have : e ⁻¹' K = e.symm '' K := (e.toEquiv.image_symm_eq_preimage K).symm
    rw [this]
    exact (hK.image e.symm.continuous).measure_lt_top⟩
  have pos : (P.map e).IsOpenPosMeasure := ⟨fun V hV hne => by
    rw [Measure.map_apply hem hV.measurableSet]
    exact (hV.preimage e.continuous).measure_ne_zero P (hne.preimage e.surjective)⟩
  exact { }
end gen
section U
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
theorem unipotent_eq_realUnipotent (x : ℝ) : nn x = nx x := Units.ext rfl
theorem unipotent_eq_localUnipotent (z : Fv F v) : nn z = nv v z := Units.ext rfl
theorem rad_nn {A : Type} [CommRing A] (x : A) : SymplecticTransfer.Rad wt0 (nn x).val := fun a b h => by
  fin_cases a <;> fin_cases b <;> simp_all [nn, wt0]
theorem rad_eq' {A : Type} [CommRing A] {M : GL (Fin 2) A} (r : SymplecticTransfer.Rad wt0 M.val) : M = nn (M.val 0 1) := rad_eq M r
theorem nn_comm {A : Type} [CommRing A] (x y : A) : nn x * nn y = nn y * nn x := by
  rw [← QuaternionJacquetLanglands.SpectralTestFunctions.nn_add, ← QuaternionJacquetLanglands.SpectralTestFunctions.nn_add, add_comm]
theorem U_comm (u u' : U0 F) : u * u' = u' * u := by
  have h := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 u.2
  have h' := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 u'.2
  refine Subtype.ext (Prod.ext (Prod.ext (funext fun w => ?_) (complexPlace_fun_eq_of_isTotallyReal _ _)) ?_)
  · show u.1.1.1 w * u'.1.1.1 w = u'.1.1.1 w * u.1.1.1 w
    rw [rad_eq' (h.1 w), rad_eq' (h'.1 w), nn_comm]
  · show u.1.2 * u'.1.2 = u'.1.2 * u.1.2
    rw [rad_eq' h.2.2, rad_eq' h'.2.2, nn_comm]
def iR (x : RP F → ℝ) : U0 F := ⟨((fun w => nn (x w), fun _ => 1), 1),
  AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2 ⟨fun w => rad_nn _, fun w => SymplecticTransfer.Rad.one _, SymplecticTransfer.Rad.one _⟩⟩
def iV (z : Fv F v) : U0 F := ⟨finitePlaceEmbeddingGL v (nn z), SimpleTraceFormula.Soft.jF_mem_radA v _ (rad_nn _)⟩
def PartAwayFromRealAndPlace : Subgroup (U0 F) where
  carrier := {u | u.1.1.1 = 1 ∧ cp v u.1.2 = 1}
  mul_mem' {a b} ha hb := ⟨by
    show a.1.1.1 * b.1.1.1 = 1
    rw [ha.1, hb.1, one_mul], by
    show cp v (a.1.2 * b.1.2) = 1
    rw [map_mul, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨rfl, map_one _⟩
  inv_mem' {a} ha := ⟨by
    show (a.1.1.1)⁻¹ = 1
    rw [ha.1, inv_one], by
    show cp v (a.1.2)⁻¹ = 1
    rw [map_inv, ha.2, inv_one]⟩
theorem iR_map_add (x y : RP F → ℝ) : iR (F := F) (x + y) = iR x * iR y :=
  Subtype.ext (Prod.ext (Prod.ext (funext fun w => QuaternionJacquetLanglands.SpectralTestFunctions.nn_add _ _) (complexPlace_fun_eq_of_isTotallyReal _ _)) (mul_one _).symm)
theorem iV_map_add (z z' : Fv F v) : iV v (z + z') = iV v z * iV v z' :=
  Subtype.ext (by
    show finitePlaceEmbeddingGL v (nn (z + z')) = finitePlaceEmbeddingGL v (nn z) * finitePlaceEmbeddingGL v (nn z')
    rw [QuaternionJacquetLanglands.SpectralTestFunctions.nn_add, map_mul])
theorem continuous_iR : Continuous (iR (F := F)) := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) continuous_const)
    continuous_const) _
  exact nn_cont.comp (continuous_apply w)
theorem continuous_iV : Continuous (iV (F := F) v) :=
  ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp nn_cont).subtype_mk _
def xU (u : U0 F) : RP F → ℝ := fun w => (u.1.1.1 w).val 0 1
def unipotentLocalCoordinate (u : U0 F) : Fv F v := (cp v u.1.2).val 0 1
theorem continuous_xU : Continuous (xU (F := F)) := continuous_pi fun w =>
  (Units.continuous_val.comp ((continuous_apply w).comp
    (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).matrix_elem 0 1
theorem continuous_zU : Continuous (unipotentLocalCoordinate (F := F) v) :=
  (Units.continuous_val.comp ((SimpleTraceFormula.Soft.cpC v).comp (continuous_snd.comp continuous_subtype_val))).matrix_elem 0 1
theorem u_real (u : U0 F) (w : RP F) : u.1.1.1 w = nn (xU u w) := rad_eq' ((AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 u.2).1 w)
theorem u_v (u : U0 F) : cp v u.1.2 = nn (unipotentLocalCoordinate v u) := rad_eq' (SymplecticTransfer.mem_unipotentRadicalGL.1 (SimpleTraceFormula.Soft.cp_mem_radGL v u.2))
theorem iV_real_component_eq_one (z : Fv F v) (w : RP F) : (iV v z).1.1.1 w = 1 := by
  show (finitePlaceEmbeddingGL v (nn z)).1.1 w = 1
  rw [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]; rfl
theorem rest_mem (u : U0 F) : (iR (xU u) * iV v (unipotentLocalCoordinate v u))⁻¹ * u ∈ PartAwayFromRealAndPlace (F := F) v := by
  refine ⟨funext fun w => ?_, ?_⟩
  · show ((iR (F := F) (xU u)).1.1.1 w * (iV v (unipotentLocalCoordinate v u)).1.1.1 w)⁻¹ * u.1.1.1 w = 1
    rw [iV_real_component_eq_one, mul_one, u_real u w]
    exact inv_mul_cancel (nn (xU u w))
  · show cp v (((iR (F := F) (xU u)).1.2 * (iV v (unipotentLocalCoordinate v u)).1.2)⁻¹ * u.1.2) = 1
    rw [map_mul, map_inv, map_mul, u_v v u]
    have e1 : (iR (F := F) (xU u)).1.2 = 1 := rfl
    have e2 : cp v (iV v (unipotentLocalCoordinate v u)).1.2 = nn (unipotentLocalCoordinate v u) := SimpleTraceFormula.Soft.component_localEmbedding₂ v _
    rw [e1, e2, map_one, one_mul]
    exact inv_mul_cancel (nn (unipotentLocalCoordinate v u))
def eU : (RP F → ℝ) × Fv F v × PartAwayFromRealAndPlace (F := F) v ≃ₜ U0 F where
  toFun z := iR z.1 * iV v z.2.1 * z.2.2.1
  invFun u := (xU u, unipotentLocalCoordinate v u, ⟨_, rest_mem v u⟩)
  left_inv z := by
    obtain ⟨x, y, b⟩ := z
    have h1 : xU (iR x * iV v y * b.1) = x := funext fun w => by
      show ((iR (F := F) x).1.1.1 w * (iV v y).1.1.1 w * b.1.1.1.1 w).val 0 1 = x w
      rw [iV_real_component_eq_one, show b.1.1.1.1 w = 1 from congrFun b.2.1 w, mul_one, mul_one]
      show (nn (x w)).val 0 1 = x w
      simp [nn]
    have h2 : unipotentLocalCoordinate v (iR x * iV v y * b.1) = y := by
      show (cp v ((iR (F := F) x).1.2 * (iV v y).1.2 * b.1.1.2)).val 0 1 = y
      have e1 : (iR (F := F) x).1.2 = 1 := rfl
      have e2 : cp v (iV v y).1.2 = nn y := SimpleTraceFormula.Soft.component_localEmbedding₂ v _
      rw [map_mul, map_mul, e1, e2, b.2.2, map_one, one_mul, mul_one]
      simp [nn]
    refine Prod.ext h1 (Prod.ext h2 (Subtype.ext ?_))
    show (iR (xU (iR x * iV v y * b.1)) * iV v (unipotentLocalCoordinate v (iR x * iV v y * b.1)))⁻¹ * (iR x * iV v y * b.1) = b.1
    rw [h1, h2, inv_mul_cancel_left]
  right_inv u := by
    show iR (xU u) * iV v (unipotentLocalCoordinate v u) * ((iR (xU u) * iV v (unipotentLocalCoordinate v u))⁻¹ * u) = u
    rw [mul_inv_cancel_left]
  continuous_toFun := ((continuous_iR.comp continuous_fst).mul ((continuous_iV v).comp (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_xU.prodMk ((continuous_zU v).prodMk
    ((((continuous_iR.comp continuous_xU).mul ((continuous_iV v).comp (continuous_zU v))).inv.mul continuous_id).subtype_mk _))
theorem eU_apply_eq (z : (RP F → ℝ) × Fv F v × PartAwayFromRealAndPlace (F := F) v) : eU v z = iR z.1 * iV v z.2.1 * z.2.2.1 := rfl
theorem unipotentParametrization_add (x y : (RP F → ℝ) × Fv F v × PartAwayFromRealAndPlace (F := F) v) :
    eU v (x.1 + y.1, x.2.1 + y.2.1, x.2.2 * y.2.2) = eU v x * eU v y := by
  simp only [eU_apply_eq, iR_map_add, iV_map_add, Subgroup.coe_mul]
  have c1 := U_comm (iR y.1) (iV v x.2.1)
  have c2 := U_comm (iR y.1 * iV v y.2.1) x.2.2.1
  calc _ = iR x.1 * (iR y.1 * iV v x.2.1) * iV v y.2.1 * x.2.2.1 * y.2.2.1 := by simp only [mul_assoc]
    _ = iR x.1 * iV v x.2.1 * (iR y.1 * iV v y.2.1 * x.2.2.1) * y.2.2.1 := by rw [c1]; simp only [mul_assoc]
    _ = _ := by rw [c2]; simp only [mul_assoc]
end U
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
section off
theorem component_awayFrom_self (g : FiniteAdelicGL2 F) : cp v (off v g) = 1 := by
  have : cp v (localToFiniteAdelicGL2 v (cp v g)) = cp v g := SimpleTraceFormula.Soft.component_localEmbedding₂ v (cp v g)
  rw [off, map_mul, map_inv, this, mul_inv_cancel]
theorem component_awayFrom_ne {w : Pl F} (h : w ≠ v) (g : FiniteAdelicGL2 F) : cp w (off v g) = cp w g := by
  have : cp w (localToFiniteAdelicGL2 v (cp v g)) = 1 := SimpleTraceFormula.Soft.component_localInclusion_of_ne h (cp v g)
  rw [off, map_mul, map_inv, this, inv_one, mul_one]
theorem off_congr {g g' : FiniteAdelicGL2 F} (h : ∀ w, w ≠ v → cp w g = cp w g') : off v g = off v g' :=
  SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun w => by
    by_cases e : w = v
    · subst e; rw [component_awayFrom_self, component_awayFrom_self]
    · rw [component_awayFrom_ne v e, component_awayFrom_ne v e, h w e]
end off
section inst
instance instAdelicGroupStructure : SimpleTraceFormula.LG (AdelicGL2₂ F) := SimpleTraceFormula.Soft.locallyCompactGroup_adelicGL
theorem U0_mem : U0 F ∈ SimpleTraceFormula.AdelicUnipotentRadicals F 2 := ⟨0, ⟨1, by decide⟩, rfl⟩
theorem U0_closed : IsClosed (U0 F : Set (AdelicGL2₂ F)) := SimpleTraceFormula.Soft.closedX _ U0_mem
instance : LocallyCompactSpace (U0 F) := U0_closed.locallyCompactSpace
theorem isClosed_Uo : IsClosed (PartAwayFromRealAndPlace (F := F) v : Set (U0 F)) := by
  have c1 : Continuous fun u : U0 F => u.1.1.1 := continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun u : U0 F => cp v u.1.2 := (SimpleTraceFormula.Soft.cpC v).comp (continuous_snd.comp continuous_subtype_val)
  exact (isClosed_eq c1 continuous_const).inter (isClosed_eq c2 continuous_const)
instance : LocallyCompactSpace (PartAwayFromRealAndPlace (F := F) v) := (isClosed_Uo v).locallyCompactSpace
def vo : Measure (PartAwayFromRealAndPlace (F := F) v) := Measure.haar
instance : (vo (F := F) v).IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (PartAwayFromRealAndPlace (F := F) v)).IsHaarMeasure
instance : SFinite (vo (F := F) v) := inferInstanceAs (SFinite (Measure.haar : Measure (PartAwayFromRealAndPlace (F := F) v)))
end inst
theorem pureTensor_apply_unipotent (t : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (Y : GLv (Fin 2) v → ℂ) (G H : AdelicGL2₂ F)
    (z : (RP F → ℝ) × Fv F v × PartAwayFromRealAndPlace (F := F) v) :
    tn t (tensorAtPlace v f Y) (G * (eU v z).1 * H) = (∏ w, t w (G.1.1 w * nx (z.1 w) * H.1.1 w)) *
      (Y (cp v G.2 * nv v z.2.1 * cp v H.2) * f (off v (G.2 * z.2.2.1.1.2 * H.2))) := by
  obtain ⟨x, y, b⟩ := z
  have e1 : ∀ w, (G * (eU v (x, y, b)).1 * H).1.1 w = G.1.1 w * nx (x w) * H.1.1 w := fun w => by
    show G.1.1 w * ((iR (F := F) x).1.1.1 w * (iV v y).1.1.1 w * b.1.1.1.1 w) * H.1.1 w = _
    rw [iV_real_component_eq_one, show b.1.1.1.1 w = 1 from congrFun b.2.1 w, mul_one, mul_one]
    show G.1.1 w * nn (x w) * H.1.1 w = _
    rw [unipotent_eq_realUnipotent]
  have e2 : (G * (eU v (x, y, b)).1 * H).2 = G.2 * (1 * (finitePlaceEmbeddingGL v (nn y)).2 * b.1.1.2) * H.2 := rfl
  have e3 : cp v (G * (eU v (x, y, b)).1 * H).2 = cp v G.2 * nv v y * cp v H.2 := by
    rw [e2]
    simp only [map_mul, map_one, one_mul, SimpleTraceFormula.Soft.component_localEmbedding₂, b.2.2, mul_one, unipotent_eq_localUnipotent]
  have e4 : off v (G * (eU v (x, y, b)).1 * H).2 = off v (G.2 * b.1.1.2 * H.2) := off_congr v fun w hw => by
    rw [e2]
    simp only [map_mul, map_one, one_mul, SimpleTraceFormula.Soft.component_localInclusion_of_ne hw]
  show (∏ w, t w ((G * (eU v (x, y, b)).1 * H).1.1 w)) * (f (off v (G * (eU v (x, y, b)).1 * H).2) *
    Y (cp v (G * (eU v (x, y, b)).1 * H).2)) = _
  simp only [e1, e3, e4]
  ring
theorem integral_unipotent_pureTensor_eq_prod (ν : Measure (U0 F)) [ν.IsHaarMeasure] : ∃ c : ℂ, ∀ (t : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ)
    (Y : GLv (Fin 2) v → ℂ) (G H : AdelicGL2₂ F), ∫ u : U0 F, tn t (tensorAtPlace v f Y) (G * u.1 * H) ∂ν =
      c * ((∏ w, ∫ x : ℝ, t w (G.1.1 w * nx x * H.1.1 w)) * ((∫ z, Y (cp v G.2 * nv v z * cp v H.2) ∂hv v) *
        ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (G.2 * b.1.1.2 * H.2)) ∂vo v)) := by
  let P : Measure ((RP F → ℝ) × Fv F v × PartAwayFromRealAndPlace (F := F) v) := (volume : Measure (RP F → ℝ)).prod ((hv v).prod (vo v))
  let lam := P.map (eU v)
  haveI : lam.IsHaarMeasure := haar_map (eU v) (unipotentParametrization_add v) _ _ _
  have hν := Measure.isMulLeftInvariant_eq_smul ν lam
  refine ⟨((Measure.haarScalarFactor ν lam : ℝ≥0) : ℝ), fun t f Y G H => ?_⟩
  have me : MeasurableEmbedding (eU (F := F) v) := (eU v).measurableEmbedding
  calc ∫ u : U0 F, tn t (tensorAtPlace v f Y) (G * u.1 * H) ∂ν
      = (Measure.haarScalarFactor ν lam) • ∫ u : U0 F, tn t (tensorAtPlace v f Y) (G * u.1 * H) ∂lam := by
        conv_lhs => rw [hν]
        rw [integral_smul_nnreal_measure]
    _ = _ := by
      rw [me.integral_map]
      simp only [pureTensor_apply_unipotent]
      have e1 := integral_prod_mul (μ := (volume : Measure (RP F → ℝ))) (ν := (hv v).prod (vo v))
        (fun x => ∏ w, t w (G.1.1 w * nx (x w) * H.1.1 w))
        (fun p => Y (cp v G.2 * nv v p.1 * cp v H.2) * f (off v (G.2 * p.2.1.1.2 * H.2)))
      have e2 := integral_prod_mul (μ := hv v) (ν := vo v) (fun z => Y (cp v G.2 * nv v z * cp v H.2))
        (fun b : PartAwayFromRealAndPlace (F := F) v => f (off v (G.2 * b.1.1.2 * H.2)))
      have e3 := integral_fintype_prod_eq_prod (μ := fun _ : RP F => (volume : Measure ℝ))
        (fun w (x : ℝ) => t w (G.1.1 w * nx x * H.1.1 w))
      rw [← volume_pi] at e3
      rw [show P = (volume : Measure (RP F → ℝ)).prod ((hv v).prod (vo v)) from rfl, e1, e2, e3, NNReal.smul_def,
        Complex.real_smul]
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 IsDiagonalGL2 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
section ring
variable {R : Type} [CommRing R]
theorem inv_entries_of_diagonal {g : GL (Fin 2) R} (h : IsDiagonalGL2 g) : (g⁻¹).val 0 1 = 0 ∧ (g⁻¹).val 1 0 = 0 ∧
    (g⁻¹).val 0 0 * g.val 0 0 = 1 ∧ (g⁻¹).val 1 1 * g.val 1 1 = 1 := by
  have h1 : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have h2 : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have a00 := congrFun (congrFun h1 0) 0
  have a11 := congrFun (congrFun h1 1) 1
  have b01 := congrFun (congrFun h2 0) 1
  have b10 := congrFun (congrFun h2 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, mul_zero, zero_mul, add_zero, zero_add, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at a00 a11 b01 b10
  refine ⟨?_, ?_, a00, a11⟩
  · calc (g⁻¹).val 0 1 = ((g⁻¹).val 0 0 * g.val 0 0) * (g⁻¹).val 0 1 := by rw [a00, one_mul]
      _ = (g⁻¹).val 0 0 * (g.val 0 0 * (g⁻¹).val 0 1) := by ring
      _ = 0 := by rw [b01, mul_zero]
  · calc (g⁻¹).val 1 0 = ((g⁻¹).val 1 1 * g.val 1 1) * (g⁻¹).val 1 0 := by rw [a11, one_mul]
      _ = (g⁻¹).val 1 1 * (g.val 1 1 * (g⁻¹).val 1 0) := by ring
      _ = 0 := by rw [b10, mul_zero]
theorem isDiagonal_inv {g : GL (Fin 2) R} (h : IsDiagonalGL2 g) : IsDiagonalGL2 g⁻¹ := ⟨(inv_entries_of_diagonal h).1, (inv_entries_of_diagonal h).2.1⟩
theorem diagonal_gl2_mul_comm {g h : GL (Fin 2) R} (hg : IsDiagonalGL2 g) (hh : IsDiagonalGL2 h) : g * h = h * g := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2, mul_comm])
theorem rad_conj {g M : GL (Fin 2) R} (hg : IsDiagonalGL2 g) (hM : SymplecticTransfer.Rad wt0 M.val) : SymplecticTransfer.Rad wt0 (g⁻¹ * M * g).val := by
  obtain ⟨m0, m1, m2⟩ := entries_of_mem_unipotentRadical hM
  obtain ⟨e1, e2, e3, e4⟩ := inv_entries_of_diagonal hg
  rw [Matrix.coe_units_inv] at e1 e2 e3 e4
  intro a b hab
  fin_cases a <;> fin_cases b
  · simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, e1, e2, m0, m1, m2, e3]
  · simp [wt0] at hab
  · simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, e1, e2, m0, m1, m2]
  · simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, e1, e2, m0, m1, m2, e4]
end ring
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
section iw
theorem uni_rad {A : Type} [CommRing A] {u : GL (Fin 2) A} (h : SymplecticTransfer.UniT u) : SymplecticTransfer.Rad wt0 u.val := fun a b hab => by
  fin_cases a <;> fin_cases b
  · exact h 0 0 le_rfl
  · simp [wt0] at hab
  · exact h 1 0 (by decide)
  · exact h 1 1 le_rfl
theorem mem_integralLevelAwayFrom_empty_iff {g : FiniteAdelicGL2 F} : g ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F)) ↔ ∀ w, cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  simp [IntegralLevelAwayFrom, productLevelSubgroup, Subgroup.mem_iInf]
theorem finiteAdelic_iwasawa_decomposition (g : FiniteAdelicGL2 F) : ∃ n t k : FiniteAdelicGL2 F, SymplecticTransfer.Rad wt0 n.val ∧ IsDiagonalGL2 t ∧ k ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F)) ∧ g = n * t * k := by
  have loc : ∀ u : Pl F, ∃ n t k : GLv (Fin 2) u, SymplecticTransfer.Rad wt0 n.val ∧ IsDiagonalGL2 t ∧ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) ∧ cp u g = n * t * k ∧
      (cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) → n = 1 ∧ t = 1) := fun u => by
    by_cases h : cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2)
    · exact ⟨1, 1, cp u g, SymplecticTransfer.Rad.one _, ⟨by simp, by simp⟩, h, by simp, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨n, μ, k, hk, hn, e⟩ := SymplecticTransfer.iwasawa_GL (cp u g)
      refine ⟨n, SymplecticTransfer.tμ 2 u μ, k, uni_rad hn, ?_, hk, e, fun h' => absurd h' h⟩
      constructor <;> simp [SymplecticTransfer.tμ, SymplecticTransfer.dg]
  choose n t k h1 h2 h3 h4 h5 using loc
  have ae := SimpleTraceFormula.Soft.ae_K (K := F) (n := 2) g
  obtain ⟨N, hN⟩ := SimpleTraceFormula.Soft.exists_finiteAdelicGL_component_eq n (ae.mono fun u hu => by rw [(h5 u hu).1]; exact one_mem _)
  obtain ⟨T, hT⟩ := SimpleTraceFormula.Soft.exists_finiteAdelicGL_component_eq t (ae.mono fun u hu => by rw [(h5 u hu).2]; exact one_mem _)
  obtain ⟨K, hK⟩ := SimpleTraceFormula.Soft.exists_finiteAdelicGL_component_eq k (Eventually.of_forall h3)
  refine ⟨N, T, K, SimpleTraceFormula.Soft.unipotentRadical_of_components _ fun w => by rw [hN]; exact h1 w, ⟨?_, ?_⟩, mem_integralLevelAwayFrom_empty_iff.2 fun w => by rw [hK]; exact h3 w,
    SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun w => by rw [map_mul, map_mul, hN, hT, hK, h4]⟩
  · refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    have := (h2 w).1
    rw [← hT] at this
    exact this
  · refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    have := (h2 w).2
    rw [← hT] at this
    exact this
end iw
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 IsDiagonalGL2 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
theorem conj_mem {T : FiniteAdelicGL2 F} (hT : IsDiagonalGL2 T) {u : AdelicGL2₂ F} (hu : u ∈ U0 F) : (iF F T)⁻¹ * u * iF F T ∈ U0 F := by
  have h := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 hu
  refine AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2 ⟨fun w => ?_, fun w => ?_, ?_⟩
  · have : ((iF F T)⁻¹ * u * iF F T).1.1 w = u.1.1 w := by
      show (1 : GL (Fin 2) ℝ)⁻¹ * u.1.1 w * 1 = _
      simp
    rw [this]; exact h.1 w
  · have : ((iF F T)⁻¹ * u * iF F T).1.2 w = u.1.2 w := by
      show (1 : GL (Fin 2) ℂ)⁻¹ * u.1.2 w * 1 = _
      simp
    rw [this]; exact h.2.1 w
  · exact rad_conj hT h.2.2
theorem conj_mem' {T : FiniteAdelicGL2 F} (hT : IsDiagonalGL2 T) {u : AdelicGL2₂ F} (hu : u ∈ U0 F) : iF F T * u * (iF F T)⁻¹ ∈ U0 F := by
  have := conj_mem (isDiagonal_inv hT) hu
  rwa [map_inv, inv_inv] at this
def cjU (T : FiniteAdelicGL2 F) (hT : IsDiagonalGL2 T) : U0 F ≃ₜ* U0 F where
  toFun u := ⟨(iF F T)⁻¹ * u.1 * iF F T, conj_mem hT u.2⟩
  invFun u := ⟨iF F T * u.1 * (iF F T)⁻¹, conj_mem' hT u.2⟩
  left_inv u := Subtype.ext (by
    show iF F T * ((iF F T)⁻¹ * u.1 * iF F T) * (iF F T)⁻¹ = u.1
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one])
  right_inv u := Subtype.ext (by
    show (iF F T)⁻¹ * (iF F T * u.1 * (iF F T)⁻¹) * iF F T = u.1
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one])
  map_mul' a b := Subtype.ext (by
    show (iF F T)⁻¹ * (a.1 * b.1) * iF F T = (iF F T)⁻¹ * a.1 * iF F T * ((iF F T)⁻¹ * b.1 * iF F T)
    simp only [mul_assoc, mul_inv_cancel_left])
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
theorem conjUnipotent_val (T : FiniteAdelicGL2 F) (hT : IsDiagonalGL2 T) (u : U0 F) : (cjU T hT u).1 = (iF F T)⁻¹ * u.1 * iF F T := rfl
theorem red (ν : Measure (U0 F)) [ν.IsHaarMeasure] (Y : AdelicGL2₂ F) : ∃ (ν' : Measure (U0 F)) (T K : FiniteAdelicGL2 F), ν'.IsHaarMeasure ∧
    IsDiagonalGL2 T ∧ K ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F)) ∧ ∀ (Φ : AdelicGL2₂ F → ℂ) (X E : AdelicGL2₂ F), IsDiagonalGL2 E.2 →
      ∫ u : U0 F, Φ (X * E * u.1 * Y) ∂ν = ∫ u : U0 F, Φ (X * iF F T * E * u.1 * (Y.1, K)) ∂ν' := by
  obtain ⟨n, T, K, hn, hT, hK, e⟩ := finiteAdelic_iwasawa_decomposition Y.2
  have hnU : iF F n ∈ U0 F := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2 ⟨fun w => SymplecticTransfer.Rad.one _, fun w => SymplecticTransfer.Rad.one _, hn⟩
  let c := cjU T hT
  refine ⟨ν.map c, T, K, c.isHaarMeasure_map ν, hT, hK, fun Φ X E hE => ?_⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : AdelicGL2₂ F, Y' = (Y.1, K) := ⟨_, rfl⟩
  have hY : Y = iF F n * (iF F T * Y') := by
    rw [hY']
    refine Prod.ext (by simp [iF]) ?_
    show Y.2 = n * (T * K)
    rw [e, mul_assoc]
  have hcomm : E * iF F T = iF F T * E := by
    refine Prod.ext (by simp [iF]) ?_
    exact diagonal_gl2_mul_comm hE hT
  have me : MeasurableEmbedding c := c.toHomeomorph.measurableEmbedding
  rw [← hY', me.integral_map]
  let g : U0 F → ℂ := fun u => Φ (X * E * u.1 * (iF F T * Y'))
  have e1 : ∀ u : U0 F, Φ (X * iF F T * E * (c u).1 * Y') = g u := fun u => by
    show Φ (X * iF F T * E * ((iF F T)⁻¹ * u.1 * iF F T) * Y') = Φ (X * E * u.1 * (iF F T * Y'))
    congr 1
    rw [mul_assoc X, ← hcomm]
    simp only [mul_assoc, mul_inv_cancel_left]
  have e2 : ∀ u : U0 F, Φ (X * E * u.1 * Y) = g (⟨_, hnU⟩ * u) := fun u => by
    have hc : iF F n * u.1 = u.1 * iF F n := congrArg Subtype.val (U_comm (⟨_, hnU⟩ : U0 F) u)
    show Φ (X * E * u.1 * Y) = Φ (X * E * (iF F n * u.1) * (iF F T * Y'))
    rw [hc, hY]
    simp only [mul_assoc]
  simp only [e1, e2]
  exact integral_mul_left_eq_self g _
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 IsDiagonalGL2 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
theorem conj_mem_partAwayFromRealAndPlace {D : FiniteAdelicGL2 F} (hD : IsDiagonalGL2 D) (h1 : cp v D = 1) {b : U0 F} (hb : b ∈ PartAwayFromRealAndPlace (F := F) v) :
    cjU D hD b ∈ PartAwayFromRealAndPlace (F := F) v := by
  refine ⟨?_, ?_⟩
  · show (1 : RP F → RealGL2)⁻¹ * b.1.1.1 * 1 = 1
    rw [hb.1]; simp
  · show cp v (D⁻¹ * b.1.2 * D) = 1
    rw [map_mul, map_mul, map_inv, h1, hb.2]; simp
theorem conj_inv_mem_partAwayFromRealAndPlace {D : FiniteAdelicGL2 F} (hD : IsDiagonalGL2 D) (h1 : cp v D = 1) {b : U0 F} (hb : b ∈ PartAwayFromRealAndPlace (F := F) v) :
    (cjU D hD).symm b ∈ PartAwayFromRealAndPlace (F := F) v := by
  refine ⟨?_, ?_⟩
  · show (1 : RP F → RealGL2) * b.1.1.1 * 1⁻¹ = 1
    rw [hb.1]; simp
  · show cp v (D * b.1.2 * D⁻¹) = 1
    rw [map_mul, map_mul, map_inv, h1, hb.2]; simp
def cjO (D : FiniteAdelicGL2 F) (hD : IsDiagonalGL2 D) (h1 : cp v D = 1) : PartAwayFromRealAndPlace (F := F) v ≃ₜ* PartAwayFromRealAndPlace (F := F) v where
  toFun b := ⟨cjU D hD b.1, conj_mem_partAwayFromRealAndPlace v hD h1 b.2⟩
  invFun b := ⟨(cjU D hD).symm b.1, conj_inv_mem_partAwayFromRealAndPlace v hD h1 b.2⟩
  left_inv b := Subtype.ext ((cjU D hD).symm_apply_apply b.1)
  right_inv b := Subtype.ext ((cjU D hD).apply_symm_apply b.1)
  map_mul' a b := Subtype.ext ((cjU D hD).map_mul a.1 b.1)
  continuous_toFun := ((cjU D hD).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((cjU D hD).symm.continuous.comp continuous_subtype_val).subtype_mk _
theorem conjPartAway_val (D : FiniteAdelicGL2 F) (hD : IsDiagonalGL2 D) (h1 : cp v D = 1) (b : PartAwayFromRealAndPlace (F := F) v) :
    (cjO v D hD h1 b).1.1.2 = D⁻¹ * b.1.1.2 * D := rfl
def IntegralLevelCompactOpen : Set (PartAwayFromRealAndPlace (F := F) v) := {b | b.1.1.2 ∈ productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)}
theorem isOpen_CK : IsOpen (IntegralLevelCompactOpen (F := F) v) :=
  QuaternionJacquetLanglands.UnitaryQuadraticExtension.isOpen_prod_integralGL2.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
theorem one_mem_integralLevelCompactOpen : (1 : PartAwayFromRealAndPlace (F := F) v) ∈ IntegralLevelCompactOpen (F := F) v := one_mem (productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))
theorem isCompact_CK : IsCompact (IntegralLevelCompactOpen (F := F) v) := by
  have hι : IsClosedEmbedding fun b : PartAwayFromRealAndPlace (F := F) v => b.1.1 :=
    U0_closed.isClosedEmbedding_subtypeVal.comp (isClosed_Uo v).isClosedEmbedding_subtypeVal
  have hi : Continuous (iF F) := continuous_const.prodMk continuous_id
  have hK := (QuaternionJacquetLanglands.UnitaryQuadraticExtension.isCompact_prod_integralGL2 (E := F)).image hi
  have e : IntegralLevelCompactOpen (F := F) v = (fun b : PartAwayFromRealAndPlace (F := F) v => b.1.1) ⁻¹' (iF F '' (productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) := by
    ext b
    constructor
    · intro hb
      exact ⟨b.1.1.2, hb, Prod.ext (Prod.ext b.2.1.symm (complexPlace_fun_eq_of_isTotallyReal _ _)) rfl⟩
    · rintro ⟨g, hg, e⟩
      have : g = b.1.1.2 := congrArg Prod.snd e
      show b.1.1.2 ∈ productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)
      rw [← this]
      exact hg
  rw [e]
  exact hι.isCompact_preimage hK
theorem vo_conj_of_diagonal_integral (D : FiniteAdelicGL2 F) (hD : IsDiagonalGL2 D) (h1 : cp v D = 1) (hK : ∀ w, cp w D ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (g : PartAwayFromRealAndPlace (F := F) v → ℂ) :
    ∫ b, g (cjO v D hD h1 b) ∂vo v = ∫ b, g b ∂vo v := by
  let c := cjO v D hD h1
  have hc : Continuous c := c.continuous
  have hm : (vo v).map c = vo v := by
    have := c.isHaarMeasure_map (vo v)
    have hC : MeasurableSet (IntegralLevelCompactOpen (F := F) v) := (isOpen_CK v).measurableSet
    have hDK : D ∈ productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_prod_integralGL2_iff.2 hK
    refine SymplecticTransfer.haar_unique _ _ (B := IntegralLevelCompactOpen (F := F) v) ?_ ?_ ?_
    · rw [Measure.map_apply hc.measurable hC]
      congr 1
      ext b
      show D⁻¹ * b.1.1.2 * D ∈ (productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ b.1.1.2 ∈ (productLevelSubgroup fun w : Pl F => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))
      constructor
      · intro hb
        have := mul_mem (mul_mem hDK hb) (inv_mem hDK)
        simpa [mul_assoc] using this
      · intro hb
        exact mul_mem (mul_mem (inv_mem hDK) hb) hDK
    · exact ((isOpen_CK v).measure_pos _ ⟨1, one_mem_integralLevelCompactOpen v⟩).ne'
    · exact (isCompact_CK v).measure_lt_top.ne
  have me : MeasurableEmbedding c := c.toHomeomorph.measurableEmbedding
  have := me.integral_map (μ := vo v) g
  rw [hm] at this
  exact this.symm
section lev
variable {α : Fˣ} {h : ℕ} {f : FiniteAdelicGL2 F → ℂ}
def diagonalHom₂ : Fˣ × Fˣ →* GL (Fin 2) F where
  toFun p := diagonalUnit₄ p.1 p.2
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalUnit₄])
  map_mul' p q := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalUnit₄, Matrix.mul_apply, Fin.sum_univ_two])
theorem diagonalUnit_zpow (α : Fˣ) (i j : ℤ) : diagonalUnit₄ (α ^ i) (α ^ j) = diagonalUnit₄ α 1 ^ i * diagonalUnit₄ 1 α ^ j := by
  have e : ((α ^ i, α ^ j) : Fˣ × Fˣ) = (α, 1) ^ i * (1, α) ^ j := Prod.ext (by simp) (by simp)
  have := congrArg diagonalHom₂ e
  rwa [map_mul, map_zpow, map_zpow] at this
def DiagonalPowerFinitePart (α : Fˣ) (m : ℤ × ℤ) : FiniteAdelicGL2 F := (rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))).2
def awayFromPlaceHom₂ : FiniteAdelicGL2 F →* FiniteAdelicGL2 F where
  toFun := off v
  map_one' := SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun w => by
    by_cases e : w = v
    · subst e; rw [component_awayFrom_self]; simp
    · rw [component_awayFrom_ne v e]
  map_mul' a b := SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun w => by
    by_cases e : w = v
    · subst e; rw [map_mul, component_awayFrom_self, component_awayFrom_self, component_awayFrom_self, one_mul]
    · rw [map_mul, component_awayFrom_ne v e, component_awayFrom_ne v e, component_awayFrom_ne v e, map_mul]
theorem awayFromPlaceHom_apply (g : FiniteAdelicGL2 F) : awayFromPlaceHom₂ v g = off v g := rfl
theorem awayFrom_eq_self_of_component_eq_one {g : FiniteAdelicGL2 F} (hg : cp v g = 1) : off v g = g := SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun w => by
  by_cases e : w = v
  · subst e; rw [component_awayFrom_self, hg]
  · rw [component_awayFrom_ne v e]
def ConjugateInvarianceSubgroup (f : FiniteAdelicGL2 F → ℂ) : Subgroup (FiniteAdelicGL2 F) where
  carrier := {d | ∀ κ ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F)), ∀ g, f (g * (κ * d * κ⁻¹)) = f g}
  one_mem' κ _ g := by simp
  mul_mem' {a b} ha hb κ hκ g := by
    have : g * (κ * (a * b) * κ⁻¹) = g * (κ * a * κ⁻¹) * (κ * b * κ⁻¹) := by group
    rw [this, hb κ hκ, ha κ hκ]
  inv_mem' {a} ha κ hκ g := by
    have := ha κ hκ (g * (κ * a⁻¹ * κ⁻¹))
    rw [← this]
    congr 1
    group
theorem off_Dm_mem_Iv (hA : PositiveLevelUnit v α h f) (m : ℤ × ℤ) : off v (DiagonalPowerFinitePart α m) ∈ ConjugateInvarianceSubgroup f := by
  let ρ : GL (Fin 2) F →* FiniteAdelicGL2 F := (MonoidHom.snd _ _).comp (rationalToAdelicGL₄ F (Fin 2))
  have e : off v (DiagonalPowerFinitePart α m) = awayFromPlaceHom₂ v (ρ (diagonalUnit₄ α 1)) ^ m.1 * awayFromPlaceHom₂ v (ρ (diagonalUnit₄ 1 α)) ^ m.2 := by
    rw [← map_zpow, ← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul, ← diagonalUnit_zpow]
    rfl
  rw [e]
  have h1 : awayFromPlaceHom₂ v (ρ (diagonalUnit₄ α 1)) ∈ ConjugateInvarianceSubgroup f := fun κ hκ g => (hA.lev κ hκ g).1
  have h2 : awayFromPlaceHom₂ v (ρ (diagonalUnit₄ 1 α)) ∈ ConjugateInvarianceSubgroup f := fun κ hκ g => (hA.lev κ hκ g).2
  exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
def aw (w : Pl F) (α : Fˣ) : (Fv F w)ˣ := Units.map (algebraMap F (Fv F w)).toMonoidHom α
theorem aw_zpow_val_eq_algebraMap (w : Pl F) (α : Fˣ) (k : ℤ) : (aw w α ^ k).val = algebraMap F (Fv F w) ((α ^ k : Fˣ) : F) := by
  have : aw w α ^ k = aw w (α ^ k) := (map_zpow (Units.map (algebraMap F (Fv F w)).toMonoidHom) α k).symm
  rw [this]; rfl
theorem ev_alg (w : Pl F) (a : F) : AutomorphicRepresentationsGL.ev w (algebraMap F (FiniteAdeles₄ F) a) = algebraMap F (Fv F w) a := rfl
theorem component_diagonalUnit_val (w : Pl F) (x y : Fˣ) : (cp w (rationalToAdelicGL₄ F _ (diagonalUnit₄ x y)).2).val =
    !![algebraMap F (Fv F w) (x : F), 0; 0, algebraMap F (Fv F w) (y : F)] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact ev_alg w _
  · show AutomorphicRepresentationsGL.ev w (algebraMap F (FiniteAdeles₄ F) 0) = 0
    simp
  · show AutomorphicRepresentationsGL.ev w (algebraMap F (FiniteAdeles₄ F) 0) = 0
    simp
  · exact ev_alg w _
theorem cp_Dm_eq_dv (w : Pl F) (α : Fˣ) (m : ℤ × ℤ) : cp w (DiagonalPowerFinitePart α m) = dv fun i => aw w α ^ dm m i := Units.ext (by
  rw [localDiagonal_val₂, DiagonalPowerFinitePart, component_diagonalUnit_val, aw_zpow_val_eq_algebraMap, aw_zpow_val_eq_algebraMap]
  rfl)
theorem off_Dm_diagonal_and_integral (hA : PositiveLevelUnit v α h f) (m : ℤ × ℤ) : IsDiagonalGL2 (off v (DiagonalPowerFinitePart α m)) ∧ cp v (off v (DiagonalPowerFinitePart α m)) = 1 ∧
    ∀ w, cp w (off v (DiagonalPowerFinitePart α m)) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  have hne : ∀ w, w ≠ v → ∀ i, ‖(aw w α ^ dm m i).val‖ = 1 := fun w hw i => by
    have e : ‖(aw w α).val‖ = 1 := hA.unit w hw
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, e, _root_.one_zpow]
  have ent : ∀ w i j, i ≠ j → (cp w (off v (DiagonalPowerFinitePart α m))).val i j = 0 := fun w i j hij => by
    by_cases e : w = v
    · subst e
      rw [component_awayFrom_self]
      exact Matrix.one_apply_ne hij
    · rw [component_awayFrom_ne v e, cp_Dm_eq_dv, localDiagonal_val₂]
      fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨⟨AutomorphicRepresentationsGL.ext_ev fun w => ?_, AutomorphicRepresentationsGL.ext_ev fun w => ?_⟩, component_awayFrom_self v _, fun w => ?_⟩
  · rw [map_zero]; exact ent w 0 1 (by decide)
  · rw [map_zero]; exact ent w 1 0 (by decide)
  · by_cases e : w = v
    · subst e
      rw [component_awayFrom_self]
      exact one_mem _
    · rw [component_awayFrom_ne v e, cp_Dm_eq_dv]
      exact localDiagonal_mem_integralGL2 _ (hne w e)
theorem off_indep (hA : PositiveLevelUnit v α h f) (A K : FiniteAdelicGL2 F) (hK : K ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F))) (m : ℤ × ℤ) :
    ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (A * DiagonalPowerFinitePart α m * b.1.1.2 * K)) ∂vo v = ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (A * b.1.1.2 * K)) ∂vo v := by
  obtain ⟨hD, h1, hKw⟩ := off_Dm_diagonal_and_integral v hA m
  set D := off v (DiagonalPowerFinitePart α m) with hDdef
  have hmem : D ∈ ConjugateInvarianceSubgroup f := off_Dm_mem_Iv v hA m
  have h1' : cp v D⁻¹ = 1 := by rw [map_inv, h1, inv_one]
  let c := cjO v D⁻¹ (isDiagonal_inv hD) h1'
  have hκ : off v K ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F)) := mem_integralLevelAwayFrom_empty_iff.2 fun w => by
    by_cases e : w = v
    · subst e
      rw [component_awayFrom_self]
      exact one_mem _
    · rw [component_awayFrom_ne v e]
      exact mem_integralLevelAwayFrom_empty_iff.1 hK w
  have pt : ∀ b : PartAwayFromRealAndPlace (F := F) v, f (off v (A * DiagonalPowerFinitePart α m * b.1.1.2 * K)) = f (off v (A * (c b).1.1.2 * K)) := fun b => by
    have hb : off v b.1.1.2 = b.1.1.2 := awayFrom_eq_self_of_component_eq_one v b.2.2
    have hcb : off v (c b).1.1.2 = (c b).1.1.2 := awayFrom_eq_self_of_component_eq_one v (c b).2.2
    have e1 : off v (A * DiagonalPowerFinitePart α m * b.1.1.2 * K) = off v A * D * b.1.1.2 * off v K := by
      simp only [← awayFromPlaceHom_apply, map_mul]
      rw [awayFromPlaceHom_apply v b.1.1.2, hb]
      rfl
    have e2 : off v (A * (c b).1.1.2 * K) = off v A * (D⁻¹⁻¹ * b.1.1.2 * D⁻¹) * off v K := by
      simp only [← awayFromPlaceHom_apply, map_mul]
      rw [awayFromPlaceHom_apply v (c b).1.1.2, hcb]
      rfl
    have e3 : off v A * D * b.1.1.2 * off v K = off v A * (D⁻¹⁻¹ * b.1.1.2 * D⁻¹) * off v K *
        ((off v K)⁻¹ * D * (off v K)⁻¹⁻¹) := by group
    rw [e1, e2, e3, hmem _ (inv_mem hκ)]
  simp only [pt]
  exact vo_conj_of_diagonal_integral v D⁻¹ (isDiagonal_inv hD) h1' (fun w => by rw [map_inv]; exact inv_mem (hKw w))
    fun b => f (off v (A * b.1.1.2 * K))
end lev
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp IsLocallyConstantCompactSupport₂)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 IsDiagonalGL2 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
theorem continuous_jf : Continuous (localToFiniteAdelicGL2 (F := F) v) := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)
theorem off_cont : Continuous (off (F := F) v) :=
  continuous_id.mul ((continuous_jf v).comp (SimpleTraceFormula.Soft.cpC v)).inv
theorem continuous_pureTensor_tensorAtPlace {t : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} {Y : GLv (Fin 2) v → ℂ} (ht : ∀ w, Continuous (t w))
    (hf : Continuous f) (hY : Continuous Y) : Continuous (tn t (tensorAtPlace v f Y)) := by
  refine (continuous_finsetProd _ fun w _ => (ht w).comp ?_).mul ?_
  · exact (continuous_apply w).comp (continuous_fst.comp continuous_fst)
  · exact (hf.comp ((off_cont v).comp continuous_snd)).mul (hY.comp ((SimpleTraceFormula.Soft.cpC v).comp continuous_snd))
theorem hasCompactSupport_tn_ten {t : RP F → RealGL2 → ℂ} {f : FiniteAdelicGL2 F → ℂ} {Y : GLv (Fin 2) v → ℂ} (ht : ∀ w, HasCompactSupport (t w))
    (hf : HasCompactSupport f) (hY : HasCompactSupport Y) : HasCompactSupport (tn t (tensorAtPlace v f Y)) := by
  let Ψ : (RP F → RealGL2) × FiniteAdelicGL2 F × GLv (Fin 2) v → AdelicGL2₂ F := fun p => ((p.1, 1), p.2.1 * localToFiniteAdelicGL2 v p.2.2)
  have hΨ : Continuous Ψ := (continuous_fst.prodMk continuous_const).prodMk
    ((continuous_fst.comp continuous_snd).mul ((continuous_jf v).comp (continuous_snd.comp continuous_snd)))
  have hQ : IsCompact (Set.univ.pi (fun w => tsupport (t w)) ×ˢ (tsupport f ×ˢ tsupport Y)) :=
    (isCompact_univ_pi fun w => ht w).prod (IsCompact.prod hf hY)
  have hT2 : T2Space (AdelicGL2₂ F) := (instAdelicGroupStructure (F := F)).toT2Space
  have hI := hQ.image hΨ
  refine IsCompact.of_isClosed_subset hI (isClosed_tsupport _) (closure_minimal (fun g hne => ?_) hI.isClosed)
  have h1 : (∏ w, t w (g.1.1 w)) * (f (off v g.2) * Y (cp v g.2)) ≠ 0 := hne
  have h2 := left_ne_zero_of_mul h1
  have h3 := right_ne_zero_of_mul h1
  refine ⟨(g.1.1, off v g.2, cp v g.2), ⟨fun w _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 h2 w (Finset.mem_univ _)),
    subset_tsupport _ (left_ne_zero_of_mul h3), subset_tsupport _ (right_ne_zero_of_mul h3)⟩, ?_⟩
  exact Prod.ext (Prod.ext rfl (complexPlace_fun_eq_of_isTotallyReal _ _)) (inv_mul_cancel_right _ _)
theorem int_U {Φ : AdelicGL2₂ F → ℂ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) (ν : Measure (U0 F)) [ν.IsHaarMeasure]
    (G H : AdelicGL2₂ F) : Integrable (fun u : U0 F => Φ (G * u.1 * H)) ν := by
  have ce : IsClosedEmbedding fun u : U0 F => G * u.1 * H :=
    ((Homeomorph.mulRight H).isClosedEmbedding.comp (Homeomorph.mulLeft G).isClosedEmbedding).comp
      U0_closed.isClosedEmbedding_subtypeVal
  exact (hc.comp ce.continuous).integrable_of_hasCompactSupport (hs.comp_isClosedEmbedding ce)
theorem E_eq (α a b : Fˣ) (k : ℤ) (m : ℤ × ℤ) :
    el (diagonalUnit₄ (α ^ m.1 * a) (α ^ m.2 * b)) k = el (diagonalUnit₄ a b) k * rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2)) := by
  have e1 : diagonalUnit₄ (α ^ m.1 * a) (α ^ m.2 * b) = diagonalUnit₄ a b * diagonalUnit₄ (α ^ m.1) (α ^ m.2) := by
    have e : ((α ^ m.1 * a, α ^ m.2 * b) : Fˣ × Fˣ) = (a, b) * (α ^ m.1, α ^ m.2) :=
      Prod.ext (mul_comm _ _) (mul_comm _ _)
    have := congrArg diagonalHom₂ e
    rw [map_mul] at this
    exact this
  have e2 := QuaternionJacquetLanglands.DiagonalParts.latticeElement_mul (diagonalUnit₄ a b) (diagonalUnit₄ (α ^ m.1) (α ^ m.2)) k 0
  rw [add_zero] at e2
  rw [e1, ← e2]
  simp [el]
theorem ratG_dia_zpow_real_component {α : Fˣ} (hpos : ∀ w : RP F, 0 < AutomorphicRepresentationsGL.reE w (α : F)) (w : RP F) (m : ℤ × ℤ) :
    (rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))).1.1 w = dg ((m.1 + m.2) * lg α w) ((m.1 - m.2) * lg α w / 2) := by
  have ex : ∀ i : ℤ, AutomorphicRepresentationsGL.reE w ((α ^ i : Fˣ) : F) = Real.exp (i * lg α w) := fun i => by
    rw [mul_comm, Real.exp_mul, lg, Real.exp_log (hpos w), Real.rpow_intCast, Units.val_zpow_eq_zpow_val, map_zpow₀]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [QuaternionJacquetLanglands.ConstantTermVanishing₂.expDiagonal_val₂]
  fin_cases i <;> fin_cases j
  · show AutomorphicRepresentationsGL.reE w ((α ^ m.1 : Fˣ) : F) = _
    rw [ex]
    simp only [Fin.zero_eta, Fin.isValue, cons_val', cons_val_zero, cons_val_fin_one, of_apply]
    congr 1
    ring
  · show AutomorphicRepresentationsGL.reE w 0 = _
    simp
  · show AutomorphicRepresentationsGL.reE w 0 = _
    simp
  · show AutomorphicRepresentationsGL.reE w ((α ^ m.2 : Fˣ) : F) = _
    rw [ex]
    simp only [Fin.mk_one, Fin.isValue, cons_val', cons_val_one, cons_val_zero, cons_val_fin_one, of_apply]
    congr 1
    ring
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp IsLocallyConstantCompactSupport₂ BiInv)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.SpectralTestFunctions (nn nn_add nn_cont complexPlace_fun_eq_of_isTotallyReal)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 IsDiagonalGL2 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
theorem piece {α : Fˣ} {h : ℕ} {f : FiniteAdelicGL2 F → ℂ} (hA : PositiveLevelUnit v α h f) {ν' : Measure (U0 F)} {c : ℂ}
    (hc : ∀ (t : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (Y : GLv (Fin 2) v → ℂ) (G H : AdelicGL2₂ F),
      ∫ u : U0 F, tn t (tensorAtPlace v f Y) (G * u.1 * H) ∂ν' =
      c * ((∏ w, ∫ x : ℝ, t w (G.1.1 w * nx x * H.1.1 w)) * ((∫ z, Y (cp v G.2 * nv v z * cp v H.2) ∂hv v) *
        ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (G.2 * b.1.1.2 * H.2)) ∂vo v)))
    (X₁ E₀ Y₁ : AdelicGL2₂ F) {K : FiniteAdelicGL2 F} (hK : K ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F))) (t : RP F → RealGL2 → ℂ) (Y : GLv (Fin 2) v → ℂ)
    (hY : BiInv (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) Y) (m : ℤ × ℤ) :
    ∫ u : U0 F, tn t (tensorAtPlace v f Y) (X₁ * (E₀ * rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))) * u.1 * (Y₁.1, K)) ∂ν' =
      c * ((∏ w, ∫ x : ℝ, t w (X₁.1.1 w * E₀.1.1 w * (rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))).1.1 w * nx x * Y₁.1.1 w)) *
        ((∫ z, Y (cp v (X₁.2 * E₀.2) * dv (fun i => aw v α ^ dm m i) * nv v z) ∂hv v) *
          ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (X₁.2 * E₀.2 * b.1.1.2 * K)) ∂vo v)) := by
  obtain ⟨R, hR⟩ : ∃ R : AdelicGL2₂ F, R = rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2)) := ⟨_, rfl⟩
  have hR2 : R.2 = DiagonalPowerFinitePart α m := by rw [hR]; rfl
  rw [← hR]
  have e1 : ∀ w, ∫ x : ℝ, t w ((X₁ * (E₀ * R)).1.1 w * nx x * (Y₁.1, K).1.1 w) =
      ∫ x : ℝ, t w (X₁.1.1 w * E₀.1.1 w * R.1.1 w * nx x * Y₁.1.1 w) := fun w => by
    have e : (X₁ * (E₀ * R)).1.1 w = X₁.1.1 w * E₀.1.1 w * R.1.1 w := by
      show X₁.1.1 w * (E₀.1.1 w * R.1.1 w) = _
      rw [mul_assoc]
    rw [e]
  have e2 : ∫ z, Y (cp v (X₁ * (E₀ * R)).2 * nv v z * cp v (Y₁.1, K).2) ∂hv v =
      ∫ z, Y (cp v (X₁.2 * E₀.2) * dv (fun i => aw v α ^ dm m i) * nv v z) ∂hv v := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e : cp v (X₁ * (E₀ * R)).2 = cp v (X₁.2 * E₀.2) * dv fun i => aw v α ^ dm m i := by
      rw [← cp_Dm_eq_dv, ← map_mul, ← hR2, mul_assoc]
      rfl
    show Y (cp v (X₁ * (E₀ * R)).2 * nv v z * cp v K) = _
    rw [e, (hY _ (mem_integralLevelAwayFrom_empty_iff.1 hK v) _).2]
  have e3 : ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v ((X₁ * (E₀ * R)).2 * b.1.1.2 * (Y₁.1, K).2)) ∂vo v =
      ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (X₁.2 * E₀.2 * b.1.1.2 * K)) ∂vo v := by
    rw [← off_indep v hA (X₁.2 * E₀.2) K hK m]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show f (off v (X₁.2 * (E₀.2 * R.2) * b.1.1.2 * K)) = f (off v (X₁.2 * E₀.2 * DiagonalPowerFinitePart α m * b.1.1.2 * K))
    rw [hR2, ← mul_assoc X₁.2 E₀.2 (DiagonalPowerFinitePart α m)]
  rw [hc, Finset.prod_congr rfl fun w _ => e1 w, e2, e3]
theorem sc_cancel {α : Fˣ} {h : ℕ} (hs : ∑ w, lg α w = h * Real.log (SymplecticTransfer.qv v)) (μ₀ : Fin 2 → ℤ) (m : ℤ × ℤ) :
    ((Real.exp (-∑ w : RP F, (m.1 - m.2) * lg α w / 2) : ℝ) : ℂ) *
      (SymplecticTransfer.qv v : ℂ) ^ ((((μ₀ + (h : ℤ) • dm m) 0 : ℤ) - ((μ₀ + (h : ℤ) • dm m) 1 : ℤ) : ℂ) / 2) =
      (SymplecticTransfer.qv v : ℂ) ^ (((μ₀ 0 : ℂ) - μ₀ 1) / 2) := by
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  have hl : Complex.log (SymplecticTransfer.qv v : ℂ) = (Real.log (SymplecticTransfer.qv v) : ℝ) :=
    (Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le).symm
  rw [Complex.cpow_def_of_ne_zero q0, Complex.cpow_def_of_ne_zero q0, Complex.ofReal_exp, ← Complex.exp_add, hl]
  congr 1
  have e : ∑ w : RP F, ((m.1 : ℝ) - m.2) * lg α w / 2 = ((m.1 : ℝ) - m.2) / 2 * (h * Real.log (SymplecticTransfer.qv v)) := by
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e]
  simp [dm]
  ring
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
section
open scoped Classical SimpleTraceFormula NumberField NNReal
open MeasureTheory Filter Matrix Topology
open SimpleTraceFormula (cp IsLocallyConstantCompactSupport₂ BiInv)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open QuaternionJacquetLanglands.DiagonalParts (U0 wt0 IsDiagonalGL2 entries_of_mem_unipotentRadical)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.ConstantTermVanishing₂
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (v : Pl F)
theorem integral_unipotent_eq_mul_satakeTransform (Y : GLv (Fin 2) v → ℂ) (M : Fin 2 → ℤ) :
    ∫ z, Y (SymplecticTransfer.tμ 2 v M * nv v z) ∂hv v = (SymplecticTransfer.qv v : ℂ) ^ (((M 0 : ℂ) - M 1) / 2) * LocalSatakeTransform v Y M := by
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ v
  have e : (SymplecticTransfer.qv v : ℂ) ^ (((M 0 : ℂ) - M 1) / 2) * (SymplecticTransfer.qv v : ℂ) ^ (-((M 0 : ℂ) - M 1) / 2) = 1 := by
    rw [← Complex.cpow_add _ _ q0]
    have : ((M 0 : ℂ) - M 1) / 2 + -((M 0 : ℂ) - M 1) / 2 = 0 := by ring
    rw [this, Complex.cpow_zero]
  rw [LocalSatakeTransform, ← mul_assoc, e, one_mul]
theorem orbit_formula (hS : SatakeTransformFacts) (hR : RealGL2BasicProperties) {μ : Measure (GLv (Fin 2) v)} {α : Fˣ} {h : ℕ} {f : FiniteAdelicGL2 F → ℂ}
    {x y : GLv (Fin 2) v → ℂ} {J : Type} [Fintype J] {a : J → ℂ} {n : J → ℕ} {r : J → RP F → ℝ}
    {B : RP F → ℝ × ℝ → ℂ} {b : RP F → Bool} {t : J → RP F → RealGL2 → ℂ} (hμ : μ.IsHaarMeasure)
    (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) (h0 : 0 < h) (hA : PositiveLevelUnit v α h f) (hf : IsLocallyConstantCompactSupport₂ f) (hx : HasPowerSumSatakeTransform v h x) (hy : IsSphericalTestFunction v y)
    (hT : ∀ j w, HasWeightType₂ (kw (b w)) (kw (b w)) (t j w) ∧
      ∀ s ρ, AbelTransform₂ (t j w) s ρ = B w (s - n j * lg α w, ρ - r j w) + B w (s - n j * lg α w, ρ + r j w))
    (ν : Measure (U0 F)) [ν.IsHaarMeasure] (X Y : AdelicGL2₂ F) (a₀ b₀ : Fˣ) (k : ℤ) :
    ∃ (C : ℂ) (μ₀ : Fin 2 → ℤ) (s₀ r₀ : RP F → ℝ), ∀ m : ℤ × ℤ,
      ∫ u : U0 F, (∑ j, tn (t j) (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))))
        (X * el (diagonalUnit₄ (α ^ m.1 * a₀) (α ^ m.2 * b₀)) k * u.1 * Y) ∂ν = C * term (lg α) a n r (LocalSatakeTransform v y) μ₀ h s₀ r₀ B m := by
  obtain ⟨ν', T, K, hν', hTd, hK, hred⟩ := red ν Y
  haveI := hν'
  obtain ⟨c, hc⟩ := integral_unipotent_pureTensor_eq_prod v ν'
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = X * iF F T := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = el (diagonalUnit₄ a₀ b₀) k := ⟨_, rfl⟩
  choose ζ s₀ r₀ hrw using fun w => rw_real hR (X₁.1.1 w * E₀.1.1 w) (Y.1.1 w) (kw (b w))
  obtain ⟨μ₀, hvw⟩ := vw (aw v α) h hA.val (cp v (X₁.2 * E₀.2))
  obtain ⟨O, hO⟩ : ∃ O, O = ∫ b : PartAwayFromRealAndPlace (F := F) v, f (off v (X₁.2 * E₀.2 * b.1.1.2 * K)) ∂vo v := ⟨_, rfl⟩
  have hsp := fun j => (localSatakeTransform_iteratedConvolution hS hμ h1 h0 hx hy (n j)).1
  have hs := QuaternionJacquetLanglands.SpectralTestFunctions.sum_log_realPlaces_eq_mul_log_residueCard v α h hA.pos hA.val hA.unit
  refine ⟨c * (∏ w, ζ w) * (SymplecticTransfer.qv v : ℂ) ^ (((μ₀ 0 : ℂ) - μ₀ 1) / 2) * O, μ₀, s₀, r₀, fun m => ?_⟩
  rw [E_eq, ← hE₀]
  obtain ⟨R, hR'⟩ : ∃ R, R = rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2)) := ⟨_, rfl⟩
  have hdia : IsDiagonalGL2 (E₀ * rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))).2 := by
    rw [hE₀, ← E_eq]
    exact (QuaternionJacquetLanglands.DiagonalParts.el_dia_components_diagonal _ _ _).2.2
  let P : J → RP F → ℂ := fun j w => B w (s₀ w + (m.1 + m.2 - n j) * lg α w, r₀ w + (m.1 - m.2) * lg α w / 2 - r j w) +
    B w (s₀ w + (m.1 + m.2 - n j) * lg α w, r₀ w + (m.1 - m.2) * lg α w / 2 + r j w)
  let M : Fin 2 → ℤ := μ₀ + (h : ℤ) • dm m
  have hj : ∀ j, ∫ u : U0 F, tn (t j) (tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) (X * (E₀ * rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))) * u.1 * Y) ∂ν =
      c * ((∏ w, (ζ w * (Real.exp (-((m.1 - m.2) * lg α w / 2)) : ℝ) * P j w)) *
        (((SymplecticTransfer.qv v : ℂ) ^ (((M 0 : ℂ) - M 1) / 2) * LocalSatakeTransform v (iteratedConvolution₂ v μ y x (n j)) M) * O)) := fun j => by
    rw [hred _ X _ hdia, ← hX₁, piece v hA hc X₁ E₀ Y hK (t j) _ (hsp j).2 m, hvw _ (hsp j).2 m, integral_unipotent_eq_mul_satakeTransform, ← hO]
    congr 2
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [ratG_dia_zpow_real_component hA.pos w m, hrw w (t j w) (hT j w).1, (hT j w).2]
    have e1 : s₀ w + (m.1 + m.2) * lg α w - n j * lg α w = s₀ w + (m.1 + m.2 - n j) * lg α w := by ring
    rw [e1]
  have hint : ∀ j, Integrable (fun u : U0 F => tn (t j) (tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j)))
      (X * (E₀ * rationalToAdelicGL₄ F _ (diagonalUnit₄ (α ^ m.1) (α ^ m.2))) * u.1 * Y)) ν := fun j =>
    int_U (continuous_pureTensor_tensorAtPlace v (fun w => (hT j w).1.cc.1) hf.1.continuous (hsp j).1.1.continuous)
      (hasCompactSupport_tn_ten v (fun w => (hT j w).1.cc.2) hf.2 (hsp j).1.2) ν _ _
  have hsum : ∀ g : AdelicGL2₂ F, (∑ j, tn (t j) (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j)))) g =
      ∑ j, a j * tn (t j) (tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))) g := fun g => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tn, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hsum]
  rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
  simp only [integral_const_mul, hj]
  rw [term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : ∏ w, (ζ w * ((Real.exp (-((m.1 - m.2) * lg α w / 2)) : ℝ) : ℂ) * P j w) =
      (∏ w, ζ w) * ((Real.exp (-∑ w : RP F, (m.1 - m.2) * lg α w / 2) : ℝ) : ℂ) * ∏ w, P j w := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    push_cast
    rfl
  rw [e2, localSatakeTransform_iterated_eq_sum_choose hS hμ h1 h0 hx hy (n j) μ₀ m]
  have e3 := sc_cancel v hs μ₀ m
  calc _ = c * (∏ w, ζ w) * (((Real.exp (-∑ w : RP F, (m.1 - m.2) * lg α w / 2) : ℝ) : ℂ) *
        (SymplecticTransfer.qv v : ℂ) ^ (((M 0 : ℂ) - M 1) / 2)) * O * (a j * ((∑ k ∈ Finset.range (n j + 1), ((n j).choose k : ℂ) *
          LocalSatakeTransform v y (μ₀ + (h : ℤ) • dm (m.1 - k, m.2 - ((n j : ℤ) - k)))) * ∏ w, P j w)) := by ring
    _ = _ := by rw [e3]
theorem lv2 (hS : SatakeTransformFacts) (hR : RealGL2BasicProperties) : ConstantTermVanishingFamily := by
  intro F _ _ _ v μ α h f x y J _ a n r B b t hμ h1 h0 hA hf hx hy H hT U hU ν hν X Y
  obtain rfl := QuaternionJacquetLanglands.DiagonalParts.eq_unipotentRadical_of_mem hU
  haveI := hν
  have hα1 : ∀ i : ℤ, α ^ i = 1 → i = 0 := fun i hi => by
    have q1 := SymplecticTransfer.one_lt_residueCard₇ v
    have hq : 1 < SymplecticTransfer.qv v ^ h := one_lt_pow₀ q1 h0.ne'
    have x0 : 0 < (SymplecticTransfer.qv v ^ h)⁻¹ := inv_pos.2 (pow_pos (SymplecticTransfer.residueCard_pos₃ v) h)
    have x1 : (SymplecticTransfer.qv v ^ h)⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hq).ne
    have e : aw v α ^ i = 1 := by
      have : aw v α ^ i = aw v (α ^ i) := (map_zpow (Units.map (algebraMap F (Fv F v)).toMonoidHom) α i).symm
      rw [this, hi]; exact map_one _
    have e2 : ((SymplecticTransfer.qv v ^ h)⁻¹) ^ i = ((SymplecticTransfer.qv v ^ h)⁻¹) ^ (0 : ℤ) := by
      have := congrArg (fun u : (Fv F v)ˣ => ‖u.val‖) e
      simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_one, norm_one] at this
      rw [show ‖(aw v α).val‖ = (SymplecticTransfer.qv v ^ h)⁻¹ from hA.val] at this
      rw [this, zpow_zero]
    exact zpow_right_injective₀ x0 x1 e2
  letI act : AddAction (ℤ × ℤ) (Fˣ × Fˣ × ℤ) :=
    { vadd := fun m p => (α ^ m.1 * p.1, α ^ m.2 * p.2.1, p.2.2)
      zero_vadd := fun p => by
        show (α ^ (0 : ℤ) * p.1, α ^ (0 : ℤ) * p.2.1, p.2.2) = p
        simp
      add_vadd := fun m m' p => by
        show (α ^ (m.1 + m'.1) * p.1, α ^ (m.2 + m'.2) * p.2.1, p.2.2) =
          (α ^ m.1 * (α ^ m'.1 * p.1), α ^ m.2 * (α ^ m'.2 * p.2.1), p.2.2)
        rw [_root_.zpow_add, _root_.zpow_add, mul_assoc, mul_assoc] }
  refine tsum_orbits (G := ℤ × ℤ) (fun m p e => ?_) _ fun p => ?_
  · have e1 : α ^ m.1 * p.1 = p.1 := congrArg Prod.fst e
    have e2 : α ^ m.2 * p.2.1 = p.2.1 := congrArg (fun q : Fˣ × Fˣ × ℤ => q.2.1) e
    exact Prod.ext (hα1 _ (mul_eq_right.1 e1)) (hα1 _ (mul_eq_right.1 e2))
  · obtain ⟨a₀, b₀, k⟩ := p
    obtain ⟨C, μ₀, s₀, r₀, hF⟩ := orbit_formula v hS hR hμ h1 h0 hA hf hx hy hT ν X Y a₀ b₀ k
    obtain ⟨s, hs0, hs1⟩ := orbit_id (lg α) a n r H (LocalSatakeTransform v y) ((hS F v μ hμ h1).2 y hy).1 μ₀ h h0 s₀ r₀ B
    refine ⟨s, fun m hm => ?_, ?_⟩
    · have := hF m
      rw [hs0 m hm, mul_zero] at this
      exact this
    · have : ∀ m ∈ s, ∫ u : U0 F, (∑ j, tn (t j) (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))))
          (X * el (diagonalUnit₄ (α ^ m.1 * a₀) (α ^ m.2 * b₀)) k * u.1 * Y) ∂ν = C * term (lg α) a n r (LocalSatakeTransform v y) μ₀ h s₀ r₀ B m :=
        fun m _ => hF m
      refine (Finset.sum_congr rfl this).trans ?_
      rw [← Finset.mul_sum, hs1, mul_zero]
end QuaternionJacquetLanglands.ConstantTermVanishing₂
end
end
