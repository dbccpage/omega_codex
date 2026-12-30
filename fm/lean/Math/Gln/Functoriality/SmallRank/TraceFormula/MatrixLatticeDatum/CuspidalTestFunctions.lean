import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Statements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.TwistedOrbitalVanishing
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA Cusp)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryBaseChange.RegularElementLinearAlgebra UnitaryBaseChange.AdelicMatching
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothedCuspFormBound
theorem cusp_sum {H κ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {𝒩 : Set (Subgroup H)} (hc : ∀ U ∈ 𝒩, IsClosed (U : Set H)) (S : Finset κ) (T : κ → H → ℂ)
    (h : ∀ k ∈ S, Continuous (T k) ∧ HasCompactSupport (T k) ∧ CuspFn 𝒩 (T k)) :
    CuspFn 𝒩 fun x => ∑ k ∈ S, T k x := by
  intro U hU ν hν x y
  have int : ∀ k ∈ S, Integrable (fun u : U => T k (x * u.1 * y)) ν := fun k hk => by
    obtain ⟨c, s, -⟩ := h k hk
    have e : Topology.IsClosedEmbedding (fun u : U => x * u.1 * y) :=
      ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp
        (hc U hU).isClosedEmbedding_subtypeVal
    exact (c.comp e.continuous).integrable_of_hasCompactSupport (s.comp_isClosedEmbedding e)
  rw [integral_finsetSum S int]
  exact Finset.sum_eq_zero fun k hk => (h k hk).2.2 U hU ν hν x y
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅) (w : Pl E)
def rm (x : FiniteAdelicUnits₃ E 𝔅) : FiniteAdelicUnits₃ E 𝔅 := x * (Z.inc w (prW w x))⁻¹
theorem placeProj_removePlace (x : FiniteAdelicUnits₃ E 𝔅) : prW w (rm Z w x) = 1 := by
  rw [rm, map_mul, map_inv, Z.inc_self, mul_inv_cancel]
theorem prW_rm_of_ne (x : FiniteAdelicUnits₃ E 𝔅) {u : Pl E} (h : u ≠ w) : prW u (rm Z w x) = prW u x := by
  rw [rm, map_mul, map_inv, Z.inc_ne _ _ _ h, inv_one, mul_one]
theorem removePlace_congr {x y : FiniteAdelicUnits₃ E 𝔅} (h : ∀ u, u ≠ w → prW u x = prW u y) : rm Z w x = rm Z w y :=
  Z.ext _ _ fun u => by
    by_cases e : u = w
    · subst e; rw [placeProj_removePlace, placeProj_removePlace]
    · rw [prW_rm_of_ne _ _ _ e, prW_rm_of_ne _ _ _ e, h u e]
theorem removePlace_idem (x : FiniteAdelicUnits₃ E 𝔅) : rm Z w (rm Z w x) = rm Z w x := removePlace_congr Z w fun u e => prW_rm_of_ne Z w x e
theorem continuous_removePlace [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] : Continuous (rm Z w (𝔅 := 𝔅)) :=
  continuous_id.mul (((Z.inc_cont w).comp (Z.cont w)).inv)
variable {Z w} {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W) (hw : w ∉ Z.SB) (g : LocalOddGL n w)
def fl (x : FiniteAdelicUnits₃ E 𝔅) (t : LocalOddGL n w) : ℂ := τ.φ (rm Z w x * localGLInclusion Z hw (g * t * g⁻¹))
theorem localSlice_removePlace (x : FiniteAdelicUnits₃ E 𝔅) : fl τ hw g (rm Z w x) = fl τ hw g x := by
  unfold fl; rw [removePlace_idem]
theorem rm_mem_level_subgroup {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) : rm Z w j ∈ L.J := (mem_J Z).2 fun u => by
  by_cases e : u = w
  · subst e; rw [placeProj_removePlace]; exact one_mem _
  · rw [prW_rm_of_ne _ _ _ e]; exact (mem_J Z).1 hj u
theorem localSlice_mul_of_mem_level (x : FiniteAdelicUnits₃ E 𝔅) {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) : fl τ hw g (x * j) = fl τ hw g x := by
  funext t
  unfold fl
  have e : rm Z w (x * j) * localGLInclusion Z hw (g * t * g⁻¹) = rm Z w x * localGLInclusion Z hw (g * t * g⁻¹) * rm Z w j :=
    Z.ext _ _ fun u => by
      by_cases h : u = w
      · subst h; simp only [map_mul, placeProj_removePlace, one_mul, mul_one]
      · simp only [map_mul, prW_rm_of_ne _ _ _ h, placeProj_localGLInclusion_of_ne Z hw _ h, mul_one]
  rw [e]
  exact (biJ τ _ (rm_mem_level_subgroup hj) _).2
theorem finite_range_localSlice [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] : (Set.range (fl τ hw g)).Finite := by
  have hl := locallyConstant_compactSupport_twistedTest τ
  have hJ := level_isOpen_and_isCompact L
  have R : IsCompact (rm Z w '' tsupport τ.φ) := hl.2.isCompact.image (continuous_removePlace Z w)
  obtain ⟨T, -, hT⟩ := R.elim_nhds_subcover (fun x => (fun y => x⁻¹ * y) ⁻¹' (L.J : Set (FiniteAdelicUnits₃ E 𝔅))) fun x _ =>
    ((continuous_const.mul continuous_id).isOpen_preimage _ hJ.1).mem_nhds (by simp [one_mem])
  refine ((T.finite_toSet.image (fl τ hw g)).insert (fun _ => 0)).subset ?_
  rintro _ ⟨h, rfl⟩
  by_cases h0 : fl τ hw g h = fun _ => 0
  · exact Or.inl h0
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
    have m : rm Z w h ∈ rm Z w '' tsupport τ.φ := ⟨rm Z w h * localGLInclusion Z hw (g * t * g⁻¹), subset_tsupport _ ht, by
      rw [← removePlace_idem Z w h]
      exact (removePlace_congr Z w fun u e => by rw [map_mul, placeProj_localGLInclusion_of_ne Z hw _ e, mul_one]).trans (removePlace_idem Z w _)⟩
    obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.1 (hT m)
    refine Or.inr ⟨x, hx, ?_⟩
    calc fl τ hw g x = fl τ hw g (x * (x⁻¹ * rm Z w h)) := (localSlice_mul_of_mem_level τ hw g x hm).symm
      _ = fl τ hw g (rm Z w h) := by rw [mul_inv_cancel_left]
      _ = fl τ hw g h := localSlice_removePlace τ hw g h
theorem cuspLoc_fl (cu : τ.Cusp w) (x : FiniteAdelicUnits₃ E 𝔅) : SimpleTraceFormula.CuspLoc (fl τ hw g x) := by
  have := phi_cusp τ hw cu (rm Z w x * localGLInclusion Z hw g) (localGLInclusion Z hw g⁻¹)
  convert this using 1
  funext t
  simp only [fl, map_mul, mul_assoc]
end UnitaryBaseChange.SmoothedCuspFormBound
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA Cusp)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryBaseChange.RegularElementLinearAlgebra UnitaryBaseChange.AdelicMatching
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothedCuspFormBound
theorem tens_cpt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {a : X → ℂ} {b : Y → ℂ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) : HasCompactSupport fun p : X × Y => a p.1 * b p.2 :=
  HasCompactSupport.intro (ha.isCompact.prod hb.isCompact) fun p hp => by
    by_cases h1 : p.1 ∈ tsupport a
    · have h2 : p.2 ∉ tsupport b := fun h2 => hp ⟨h1, h2⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (q : MatFr A Z)
  {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W) {w : Pl E} (hw : w ∉ Z.SB)
theorem testFunction_eq_localSlice (x : FiniteAdelicUnits₃ E 𝔅) : τ.φ x = fl τ hw (q.g w) x (SimpleTraceFormula.cp w (q.e x)) := by
  unfold fl
  rw [← q.loc w hw x]
  show _ = τ.φ (rm Z w x * Z.inc w (ai Z hw (Z.gl hw (prW w x))))
  rw [ai_gl_eq_self, rm, inv_mul_cancel_right]
theorem localSlice_mul_placeInclusion₂ (g : LocalOddGL n w) (y : SimpleTraceFormula.GF E (2 * n + 1)) (s : LocalOddGL n w) :
    fl τ hw g (q.e.symm (y * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w s).2)) = fl τ hw g (q.e.symm y) := by
  have e : rm Z w (q.e.symm (y * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w s).2)) = rm Z w (q.e.symm y) := removePlace_congr Z w fun u e => by
    have hu : u ∉ Z.SB := by rw [q.SB]; simp
    have i : Function.Injective (Z.gl hu) := Function.LeftInverse.injective (ai_gl_eq_self Z hu)
    apply i
    rw [q.loc u hu, q.loc u hu]
    simp only [ContinuousMulEquiv.apply_symm_apply, map_mul]
    rw [show SimpleTraceFormula.cp u (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w s).2 = 1 from AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e s, mul_one]
  unfold fl
  rw [e]
def LocalFunctionIndicator (f : LocalOddGL n w → ℂ) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := if fl τ hw (q.g w) x = f then 1 else 0
def SliceFibrePart (f : LocalOddGL n w → ℂ) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := LocalFunctionIndicator q τ hw f x * f (SimpleTraceFormula.cp w (q.e x))
theorem sliceFibrePart_of_eq {f : LocalOddGL n w → ℂ} {x : FiniteAdelicUnits₃ E 𝔅} (h : fl τ hw (q.g w) x = f) : SliceFibrePart q τ hw f x = τ.φ x := by
  rw [SliceFibrePart, LocalFunctionIndicator, if_pos h, one_mul, ← h, ← testFunction_eq_localSlice]
theorem sliceFibrePart_of_ne {f : LocalOddGL n w → ℂ} {x : FiniteAdelicUnits₃ E 𝔅} (h : ¬ fl τ hw (q.g w) x = f) : SliceFibrePart q τ hw f x = 0 := by
  rw [SliceFibrePart, LocalFunctionIndicator, if_neg h, zero_mul]
theorem Bf_mul_right_of_mem (f : LocalOddGL n w → ℂ) {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) (x : FiniteAdelicUnits₃ E 𝔅) : SliceFibrePart q τ hw f (x * j) = SliceFibrePart q τ hw f x := by
  by_cases h : fl τ hw (q.g w) x = f
  · rw [sliceFibrePart_of_eq q τ hw h, sliceFibrePart_of_eq q τ hw ((localSlice_mul_of_mem_level τ hw _ x hj).trans h)]
    exact (biJ τ j hj x).2
  · rw [sliceFibrePart_of_ne q τ hw h, sliceFibrePart_of_ne q τ hw (by rwa [localSlice_mul_of_mem_level τ hw _ x hj])]
theorem LCC_Bf [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] (f : LocalOddGL n w → ℂ) : IsLocallyConstantCompactSupport₂ (SliceFibrePart q τ hw f) := by
  have hl := lc_of_right (level_isOpen_and_isCompact L).1 fun k hk x => Bf_mul_right_of_mem q τ hw f hk x
  refine ⟨hl, cpt_of_lc hl (locallyConstant_compactSupport_twistedTest τ).2.isCompact fun x hx => ?_⟩
  by_cases h : fl τ hw (q.g w) x = f
  · have hx' : SliceFibrePart q τ hw f x ≠ 0 := hx
    rw [sliceFibrePart_of_eq q τ hw h] at hx'
    exact subset_tsupport _ hx'
  · exact absurd (sliceFibrePart_of_ne q τ hw h) hx
theorem matrixLatticeDatum_cuspidal (d : MatrixLatticeDatum.LatticeDatumChoices₂ A Z) : MatrixLatticeDatum.ClCusp d := by
  intro a ac as W u c L τ ok hc
  obtain ⟨w, hwc⟩ := hc
  have cu := ok.2 w hwc
  have hw : w ∉ Z.SB := by rw [d.q.SB]; simp
  have := d.lgF
  have := d.hS.lgA
  have := d.lgH
  let S := (finite_range_localSlice τ hw (d.q.g w)).toFinset
  let T : (LocalOddGL n w → ℂ) → GA E (Fin (2 * n + 1)) → ℂ := fun f x =>
    (a (MatrixLatticeDatum.eI A d.q.gi x.1) * LocalFunctionIndicator d.q τ hw f (d.q.e.symm x.2)) * f (SimpleTraceFormula.cp w x.2)
  have e : d.g.tensorTestFunction₂ a τ.φ = fun x => ∑ f ∈ S, T f x := funext fun x => by
    show a (MatrixLatticeDatum.eI A d.q.gi x.1) * τ.φ (d.q.e.symm x.2) = _
    rw [Finset.sum_eq_single (fl τ hw (d.q.g w) (d.q.e.symm x.2))]
    · rw [testFunction_eq_localSlice d.q τ hw (d.q.e.symm x.2)]
      simp [T, LocalFunctionIndicator]
    · intro f _ hne
      simp [T, LocalFunctionIndicator, Ne.symm hne]
    · intro hn
      exact absurd ((finite_range_localSlice τ hw (d.q.g w)).mem_toFinset.2 ⟨_, rfl⟩) hn
  have key : CuspFn (AdelicUnipotentRadicals E (2 * n + 1)) fun x => ∑ f ∈ S, T f x := by
    refine cusp_sum d.hS.closed S T fun f hf => ?_
    have lcc := LCC_Bf d.q τ hw f
    have eT : T f = (fun p : A.ArchimedeanGLProduct × FiniteAdelicUnits₃ E 𝔅 => a p.1 * SliceFibrePart d.q τ hw f p.2) ∘ MatrixLatticeDatum.eH d.q := funext fun x => by
      show (a (MatrixLatticeDatum.eI A d.q.gi x.1) * LocalFunctionIndicator d.q τ hw f (d.q.e.symm x.2)) * f (SimpleTraceFormula.cp w x.2) =
        a (MatrixLatticeDatum.eI A d.q.gi x.1) * (LocalFunctionIndicator d.q τ hw f (d.q.e.symm x.2) * f (SimpleTraceFormula.cp w (d.q.e (d.q.e.symm x.2))))
      rw [ContinuousMulEquiv.apply_symm_apply, mul_assoc]
    have c1 : Continuous (T f) := by
      rw [eT]
      exact ((ac.comp continuous_fst).mul (lcc.1.continuous.comp continuous_snd)).comp (MatrixLatticeDatum.eH d.q).continuous
    have c2 : HasCompactSupport (T f) := by
      rw [eT]
      exact (tens_cpt as lcc.2).comp_homeomorph (MatrixLatticeDatum.eH d.q).toHomeomorph
    refine ⟨c1, c2, ?_⟩
    obtain ⟨x0, rfl⟩ := (finite_range_localSlice τ hw (d.q.g w)).mem_toFinset.1 hf
    refine d.hS.cuspFn w (fun y => a (MatrixLatticeDatum.eI A d.q.gi y.1) * LocalFunctionIndicator d.q τ hw _ (d.q.e.symm y.2)) _ (fun y s => ?_)
      (cuspLoc_fl τ hw _ cu x0) c1 c2
    have h1 : (y * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w s).1 = y.1 := by rw [Prod.fst_mul, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst, mul_one]
    rw [h1]
    congr 1
    unfold LocalFunctionIndicator
    rw [Prod.snd_mul, localSlice_mul_placeInclusion₂]
  rw [e]
  exact key
end UnitaryBaseChange.SmoothedCuspFormBound
namespace UnitaryBaseChange.MatrixLatticeDatum
theorem clCusp {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (d : LatticeDatumChoices₂ A Z) : ClCusp d :=
  SmoothedCuspFormBound.matrixLatticeDatum_cuspidal d
end UnitaryBaseChange.MatrixLatticeDatum
end
end
