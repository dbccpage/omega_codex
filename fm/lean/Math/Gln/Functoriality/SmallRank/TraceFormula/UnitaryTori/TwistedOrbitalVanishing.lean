import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.RegularSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.DoubleCosets
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open scoped TensorProduct Topology
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary chosenPlaceAbove₂ ixE evO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
open UnitaryBaseChange.Ct SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)
theorem half_ne {w : Pl E} (wW : w ∈ W.W) : cP w ≠ w := (W.spec w).2 (.inl wW)
theorem zero_cusp {w : Pl E} : SimpleTraceFormula.CuspLoc (fun _ : LocalOddGL n w => (0 : ℂ)) := fun c hc _ _ ν hν x y => by simp
theorem phi_cusp {w : Pl E} (hw : w ∉ Z.SB) (cu : τ.Cusp w) (c₁ c₂ : FiniteAdelicUnits₃ E 𝔅) :
    SimpleTraceFormula.CuspLoc fun h => τ.φ (c₁ * localGLInclusion Z hw h * c₂) := by
  have wW := cu.1
  have same : ∀ h h' u, u ≠ w → prW u (c₁ * localGLInclusion Z hw h * c₂) = prW u (c₁ * localGLInclusion Z hw h' * c₂) := fun h h' u e => by
    simp only [map_mul, placeProj_localGLInclusion_of_ne Z hw _ e]
  have hne : ∀ u, cP u ∈ W.W → u ≠ w := fun u hu e => W.disj w wW (e ▸ hu)
  let P : LocalOddGL n w → Prop := fun h => (∀ v (hv : ¬ Split v), Z.prI hv (c₁ * localGLInclusion Z hw h * c₂) ∈ DoubleCosetSet₃ (L.Jv v) (τ.t v)) ∧
    ∀ u, cP u ∈ W.W → prW u (c₁ * localGLInclusion Z hw h * c₂) ∈ L.Jw u
  have iff : ∀ h, P h ↔ P 1 := fun h => by
    have a : ∀ h h' v (hv : ¬ Split v), Z.prI hv (c₁ * localGLInclusion Z hw h * c₂) = Z.prI hv (c₁ * localGLInclusion Z hw h' * c₂) := fun h h' v hv =>
      inertProjection_congr Z hv fun u e => same _ _ u fun e' => half_ne wW (e' ▸ e)
    refine and_congr (forall_congr' fun v => forall_congr' fun hv => by rw [a h 1 v hv]) (forall_congr' fun u => ?_)
    exact imp_congr_right fun hu => by rw [same h 1 u (hne u hu)]
  by_cases hP : P 1
  · have : (fun h => τ.φ (c₁ * localGLInclusion Z hw h * c₂)) = fun h => τ.F (c₁ * localGLInclusion Z hw h * c₂) :=
      funext fun h => if_pos ((iff h).2 hP)
    rw [this]
    exact F_cusp hw τ cu c₁ c₂
  · have : (fun h => τ.φ (c₁ * localGLInclusion Z hw h * c₂)) = fun _ => 0 :=
      funext fun h => if_neg fun c => hP ((iff h).1 c)
    rw [this]
    exact zero_cusp
variable (A : UnitaryBaseChange.Arc (E := E) 𝔅 (2 * n + 1))
theorem gN_rat_eq_gl_prW_nrmT {w : Pl E} (hw : w ∉ Z.SB) (b : 𝔅ˣ) : gN Z hw (rat b) = Z.gl hw (prW w (rat (twistedNorm₂ b))) := by
  unfold gN twistedNorm₂
  rw [map_mul rat, map_inv rat, rat_star']
  rfl
theorem g_poly {w : Pl E} (hw : w ∉ Z.SB) (γ : 𝔅ˣ) (hd : (minpoly E γ.val).natDegree = 2 * n + 1) :
    (Z.gl hw (prW w (rat γ))).val.charpoly = (minpoly E γ.val).map (algebraMap E (Fv E w)) := by
  rw [gl_val, UnitaryBaseChange.AdelicMatching.prW_rat_val_eq_one_tmul]
  exact UnitaryBaseChange.UnitaryGeometricSide.charpoly_tmul_eq_minpoly_map (Z.ψ w hw).toAlgHom (Z.ψ w hw).injective γ.val hd
theorem g_sep {w : Pl E} (hw : w ∉ Z.SB) {γ : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) (2 * n + 1) γ) :
    (Z.gl hw (prW w (rat γ))).val.charpoly.Separable := by
  rw [g_poly hw γ hr.2]; exact hr.1.map
theorem g_ne {w : Pl E} (hw : w ∉ Z.SB) {γ : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) (2 * n + 1) γ)
    (hi : ¬ Irreducible (minpoly E γ.val)) : ¬ SimpleTraceFormula.Ell (Z.gl hw (prW w (rat γ))) := fun h => hi (by
  rw [SimpleTraceFormula.Ell, g_poly hw γ hr.2] at h
  exact Polynomial.Monic.irreducible_of_irreducible_map _ _ (minpoly.monic (Algebra.IsIntegral.isIntegral _)) h)
theorem twistedOrbitalIntegral_eq_zero_of_cusp (S : SoftAt A) (am : AdelicMatchingAt Z) (prp : EllipticOrbitsProperAt A) (sco : SimpleTraceFormula.SupercuspidalCoefficients) {w : Pl E} (cu : τ.Cusp w) (hn : 1 ≤ n)
    (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (hμ : μ.IsHaarMeasure) (hμ' : μ.IsMulRightInvariant) (b : 𝔅ˣ)
    (hr : IsRegularSemisimpleUnit (E := E) (2 * n + 1) (twistedNorm₂ b)) (he : A.EllI (twistedNorm₂ b)) (hi : ¬ Irreducible (minpoly E (twistedNorm₂ b).val)) :
    discreteQuotientIntegral ((twC b).map rat) μ (fun x => τ.φ (star x * rat b * x)) = 0 := by
  obtain ⟨wW, hw, -⟩ := id cu
  have hc := half_ne wW
  have lgH : LG (FiniteAdelicUnits₃ E 𝔅) := S.2.2.1
  have lgG : LG (FiniteAdelicUnitaryGroup₃ E 𝔅) := S.2.2.2.1
  have uhμ : IsTwoSidedHaarMeasure μ := ((S.2.2.2.2.2.2.2.1 μ hμ hμ').1)
  have cs : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → _) := Units.continuous_iff.2
    ⟨S.2.1.comp Units.continuous_val, S.2.1.comp Units.continuous_coe_inv⟩
  obtain ⟨-, -, -, -, lφ, -, -, -⟩ := am L W τ
  set δ : FiniteAdelicUnits₃ E 𝔅 := rat b with hδ
  let _ : MeasurableSpace (LocalOddGL n w) := borel _
  have : LG (LocalOddGL n w) := SimpleTraceFormula.gl_borel
  let μC : Measure (LocalOddGL n w) := Measure.haar
  have : IsTwoSidedHaarMeasure μC := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear μC
  set g := gN Z hw δ with hg
  have hg' : g = Z.gl hw (prW w (rat (twistedNorm₂ b))) := gN_rat_eq_gl_prW_nrmT hw b
  have hsep : g.val.charpoly.Separable := hg' ▸ g_sep hw hr
  have hE : ¬ SimpleTraceFormula.Ell g := hg' ▸ g_ne hw hr hi
  have cC : IsClosed (SimpleTraceFormula.ElementCentralizer g : Set (LocalOddGL n w)) := Set.isClosed_centralizer _
  have : LG (SimpleTraceFormula.ElementCentralizer g) := LG.sub _ cC
  have cm := SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local (by omega) hsep
  let ν₁ : Measure (SimpleTraceFormula.ElementCentralizer g) := Measure.haar
  have : IsTwoSidedHaarMeasure ν₁ := IsTwoSidedHaarMeasure.of_comm' ν₁ fun x y => Subtype.ext (cm _ x.2 _ y.2)
  have ci : Continuous (iH Z hw hc δ) := by
    have a := continuous_localGLInclusion Z hw
    show Continuous fun s => localGLInclusion Z hw s * ((ConjugatePlacePart Z (w := w) δ)⁻¹ * (star (localGLInclusion Z hw s))⁻¹ * ConjugatePlacePart Z (w := w) δ)
    exact a.mul ((continuous_const.mul (cs.comp a).inv).mul continuous_const)
  have ΛT : (twC b).map (rat (E := E)) ≤ twC δ := by
    rintro _ ⟨t, ht, rfl⟩
    show star (rat t) * δ * rat t = δ
    rw [hδ, ← rat_star', ← map_mul, ← map_mul]
    exact congrArg _ ht
  have iT : ∀ s ∈ SimpleTraceFormula.ElementCentralizer g, iH Z hw hc δ s ∈ twC δ := fun s hs => iH_stab Z hw hc δ hs
  have pΛ : ∀ l ∈ (twC b).map (rat (E := E)), pW Z hw l ∈ SimpleTraceFormula.ElementCentralizer g := by
    rintro _ ⟨t, ht, rfl⟩
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    have := (nrm_comm (show star t * b * t = b from ht)).eq
    show pW Z hw (rat t) * g = g * pW Z hw (rat t)
    rw [hg']
    show pW Z hw (rat t) * pW Z hw (rat (twistedNorm₂ b)) = pW Z hw (rat (twistedNorm₂ b)) * pW Z hw (rat t)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, this]
  refine UnitaryBaseChange.CocompactLatticeVanishing.van (μC := μC) cC cm ν₁ ci (continuous_localGLProjection Z hw) (iH_pi Z hw hc δ) (T := twC δ) (dsc_of_regular_unit A S (by omega) hr he)
    (comm_H A (by omega) hr he) ?_ ΛT iT pΛ ?_ ?_ ?_ ?_ ?_ ?_
  · exact isClosed_eq ((cs.mul continuous_const).mul continuous_id) continuous_const
  · intro l hl s
    refine stab_comm Z hw hc δ (show _ ∈ twC δ from mul_mem (inv_mem (iT _ (pΛ l hl))) (ΛT hl)) ?_ s
    rw [map_mul, map_inv, iH_w Z hw hc, pW, MonoidHom.comp_apply, ai_gl_eq_self, inv_mul_cancel]
  · exact lφ.1.continuous.measurable.comp (Continuous.measurable ((cs.mul continuous_const).mul continuous_id))
  · intro t ht x
    have ht' : star t * δ * t = δ := ht
    show τ.φ (star (t * x) * δ * (t * x)) = _
    rw [star_mul, show star x * star t * δ * (t * x) = star x * (star t * δ * t) * x by group, ht']
  · obtain ⟨C, hC⟩ := lφ.1.continuous.bounded_above_of_compact_support lφ.2
    exact ⟨C, fun x => hC _⟩
  · obtain ⟨Q, hQ, h⟩ := prp.1 b hr he _ lφ.2
    refine ⟨Q, hQ, fun x hx => h x ?_⟩
    show ((star x)⁻¹)⁻¹ * rat b * x ∈ tsupport τ.φ
    rw [inv_inv]
    exact subset_tsupport _ hx
  · intro y
    have eF : ∀ s, τ.φ (star (iH Z hw hc δ s * y) * δ * (iH Z hw hc δ s * y)) =
        τ.φ ((star y * star (ConjugatePlacePart Z (w := w) δ)) * localGLInclusion Z hw (s⁻¹ * g * s) * (ConjugatePlacePart Z (w := w) δ * δo Z (w := w) δ * y)) := fun s => by
      rw [star_mul, show star y * star (iH Z hw hc δ s) * δ * (iH Z hw hc δ s * y) =
        star y * (star (iH Z hw hc δ s) * δ * iH Z hw hc δ s) * y by group, stab Z hw hc, TwistedConjugateElement]
      congr 1
      group
      rfl
    simp only [eF]
    have ecl : Topology.IsClosedEmbedding fun h => (star y * star (ConjugatePlacePart Z (w := w) δ)) * localGLInclusion Z hw h * (ConjugatePlacePart Z (w := w) δ * δo Z (w := w) δ * y) :=
      cl_translate (UnitaryBaseChange.CocompactLatticeVanishing.i_cl (continuous_localGLInclusion Z hw) (continuous_localGLProjection Z hw) (pW_incA_eq_self Z hw)) _ _
    have lc : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun h => τ.φ ((star y * star (ConjugatePlacePart Z (w := w) δ)) * localGLInclusion Z hw h * (ConjugatePlacePart Z (w := w) δ * δo Z (w := w) δ * y)) :=
      ⟨lφ.1.comp_continuous ecl.continuous, lφ.2.comp_isClosedEmbedding ecl⟩
    exact (sco E w (2 * n + 1) μC (by omega)).1 _ lc (phi_cusp τ hw cu _ _) g hsep hE ν₁ inferInstance
end UnitaryBaseChange.RegularElementLinearAlgebra
end
end
section
open scoped TensorProduct Topology
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov cP Split LocalOddUnitary chosenPlaceAbove₂ ixE evO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section
namespace UnitaryBaseChange.RegularElementLinearAlgebra
open UnitaryBaseChange.Ct SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
  {w : Pl E} (hw : w ∉ Z.SB) (hc : cP w ≠ w)
def iG : LocalOddGL n w →* FiniteAdelicUnitaryGroup₃ E 𝔅 := (UnitaryBaseChange.InertHeckeOperators.iS Z hc).comp (ai Z hw)
def pG : FiniteAdelicUnitaryGroup₃ E 𝔅 →* LocalOddGL n w := (pW Z hw).comp (UnitarySubgroupOfUnits _).subtype
theorem unitaryInclusion_val₃ (s) : (iG Z hw hc s).1 = localGLInclusion Z hw s * (star (localGLInclusion Z hw s))⁻¹ := rfl
theorem pG_iG_eq_self (s) : pG Z hw (iG Z hw hc s) = s := by
  show Z.gl hw (prW w (UnitaryBaseChange.InertHeckeOperators.iS Z hc _).1) = s
  rw [UnitaryBaseChange.InertHeckeOperators.prW_iS, frame_frameSection]
theorem prW_iG_eq_one_of_ne (s) {u} (h : u ≠ w) (h' : u ≠ cP w) : prW u (iG Z hw hc s).1 = 1 := UnitaryBaseChange.InertHeckeOperators.prW_iS_of_ne Z hc _ h h'
theorem commute_iG_of_pG_eq_one {L : FrameLevel₂ Z} {x : FiniteAdelicUnitaryGroup₃ E 𝔅} (h : pG Z hw x = 1) (s) : Commute x (iG Z hw hc s) := by
  have e : prW w x.1 = 1 := by
    have : ai Z hw (pG Z hw x) = 1 := by rw [h, map_one]
    rwa [show pG Z hw x = Z.gl hw (prW w x.1) from rfl, ai_gl_eq_self] at this
  exact ((UnitaryBaseChange.InertHeckeOperators.placeFactor_splitUnitary L hc).comm _ x e).symm
variable {Z} {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)
theorem f_cusp (hw : w ∉ Z.SB) (cu : τ.Cusp w) (c₁ c₂ : FiniteAdelicUnitaryGroup₃ E 𝔅) :
    SimpleTraceFormula.CuspLoc fun h => τ.f (c₁ * iG Z hw (half_ne cu.1) h * c₂).1 := by
  have wW := cu.1
  have hc := half_ne wW
  have same : ∀ h h' u, u ≠ w → u ≠ cP w → prW u (c₁ * iG Z hw hc h * c₂).1 = prW u (c₁ * iG Z hw hc h' * c₂).1 := fun h h' u e e' => by
    simp only [Subgroup.coe_mul, map_mul, prW_iG_eq_one_of_ne Z hw hc _ e e']
  let P : LocalOddGL n w → Prop := fun h => ∀ v (hv : ¬ Split v), Z.prI hv (c₁ * iG Z hw hc h * c₂).1 ∈ DoubleCosetSet₃ (L.Jv v ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (τ.t v))
  have iff : ∀ h, P h ↔ P 1 := fun h => forall_congr' fun v => forall_congr' fun hv => by
    rw [inertProjection_congr Z hv (x := (c₁ * iG Z hw hc h * c₂).1) (y := (c₁ * iG Z hw hc 1 * c₂).1) fun u e => same _ _ u
      (fun e' => hc (e' ▸ e)) fun e' => hc (by rw [e', cc] at e; exact e.symm)]
  have dep : ∀ h, τ.F (c₁ * iG Z hw hc h * c₂).1 = τ.F (c₁.1 * localGLInclusion Z hw h * c₂.1) := fun h => τ.dep _ _ fun u hu => by
    have hu' : u ≠ cP w := fun e => W.disj w wW (by have := hu; rw [e] at this; exact this)
    simp only [Subgroup.coe_mul, map_mul, unitaryInclusion_val₃, map_inv, sA_ne Z hw _ hu', inv_one, mul_one]
  by_cases hP : P 1
  · have : (fun h => τ.f (c₁ * iG Z hw hc h * c₂).1) = fun h => τ.F (c₁.1 * localGLInclusion Z hw h * c₂.1) :=
      funext fun h => (if_pos ((iff h).2 hP)).trans (dep h)
    rw [this]
    exact F_cusp hw τ cu _ _
  · have : (fun h => τ.f (c₁ * iG Z hw hc h * c₂).1) = fun _ => 0 :=
      funext fun h => if_neg fun c => hP ((iff h).1 c)
    rw [this]
    exact zero_cusp
variable (A : UnitaryBaseChange.Arc (E := E) 𝔅 (2 * n + 1))
theorem unitaryOrbitalIntegral_eq_zero (S : SoftAt A) (am : AdelicMatchingAt Z) (prp : EllipticOrbitsProperAt A) (sco : SimpleTraceFormula.SupercuspidalCoefficients) {w : Pl E} (cu : τ.Cusp w) (hn : 1 ≤ n)
    (μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) (hμ : μ.IsHaarMeasure) (hμ' : μ.IsMulRightInvariant) (b : UnitarySubgroupOfUnits 𝔅)
    (hr : IsRegularSemisimpleUnit (E := E) (2 * n + 1) b.1) (he : A.EllI b.1) (hi : ¬ Irreducible (minpoly E b.1.val)) :
    discreteQuotientIntegral ((Subgroup.centralizer {b}).map rationalUnitaryInclusion) μ (fun x => τ.f (x⁻¹ * rationalUnitaryInclusion b * x).1) = 0 := by
  obtain ⟨wW, hw, -⟩ := id cu
  have hc := half_ne wW
  have lgH : LG (FiniteAdelicUnits₃ E 𝔅) := S.2.2.1
  have lgG : LG (FiniteAdelicUnitaryGroup₃ E 𝔅) := S.2.2.2.1
  have uhμ : IsTwoSidedHaarMeasure μ := S.2.2.2.2.2.2.2.2.1 μ hμ hμ'
  have cs : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → _) := Units.continuous_iff.2
    ⟨S.2.1.comp Units.continuous_val, S.2.1.comp Units.continuous_coe_inv⟩
  obtain ⟨-, -, -, lf, -, -, -, -⟩ := am L W τ
  set γ : FiniteAdelicUnitaryGroup₃ E 𝔅 := rationalUnitaryInclusion b with hγ
  let _ : MeasurableSpace (LocalOddGL n w) := borel _
  have : LG (LocalOddGL n w) := SimpleTraceFormula.gl_borel
  let μC : Measure (LocalOddGL n w) := Measure.haar
  have : IsTwoSidedHaarMeasure μC := SimpleTraceFormula.isTwoSidedHaarMeasure_generalLinear μC
  set g := pG Z hw γ with hg
  have hg' : g = Z.gl hw (prW w (rat b.1)) := rfl
  have hsep : g.val.charpoly.Separable := hg' ▸ g_sep hw hr
  have hE : ¬ SimpleTraceFormula.Ell g := hg' ▸ g_ne hw hr hi
  have cC : IsClosed (SimpleTraceFormula.ElementCentralizer g : Set (LocalOddGL n w)) := Set.isClosed_centralizer _
  have : LG (SimpleTraceFormula.ElementCentralizer g) := LG.sub _ cC
  have cm := SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local (by omega) hsep
  let ν₁ : Measure (SimpleTraceFormula.ElementCentralizer g) := Measure.haar
  have : IsTwoSidedHaarMeasure ν₁ := IsTwoSidedHaarMeasure.of_comm' ν₁ fun x y => Subtype.ext (cm _ x.2 _ y.2)
  have ci : Continuous (iG Z hw hc) := by
    have a := continuous_localGLInclusion Z hw
    refine Continuous.subtype_mk (f := fun s => localGLInclusion Z hw s * (star (localGLInclusion Z hw s))⁻¹) (a.mul (cs.comp a).inv) _
  have cp : Continuous (pG Z hw) := (continuous_localGLProjection Z hw).comp continuous_subtype_val
  set γ₀ := (iG Z hw hc g)⁻¹ * γ with hγ₀
  have p0 : pG Z hw γ₀ = 1 := by rw [hγ₀, map_mul, map_inv, pG_iG_eq_self, inv_mul_cancel]
  have c0 : ∀ s, Commute γ₀ (iG Z hw hc s) := commute_iG_of_pG_eq_one (L := L) Z hw hc p0
  have eγ : γ = iG Z hw hc g * γ₀ := by rw [hγ₀]; group
  have conj : ∀ s, (iG Z hw hc s)⁻¹ * γ * iG Z hw hc s = iG Z hw hc (s⁻¹ * g * s) * γ₀ := fun s => by
    rw [eγ, map_mul, map_mul, map_inv]
    calc (iG Z hw hc s)⁻¹ * (iG Z hw hc g * γ₀) * iG Z hw hc s = (iG Z hw hc s)⁻¹ * iG Z hw hc g * (γ₀ * iG Z hw hc s) := by group
      _ = (iG Z hw hc s)⁻¹ * iG Z hw hc g * (iG Z hw hc s * γ₀) := congrArg _ (c0 s).eq
      _ = _ := by group
  have ΛT : (Subgroup.centralizer {b}).map (rationalUnitaryInclusion (E := E)) ≤ Subgroup.centralizer {γ} := by
    rintro _ ⟨t, ht, rfl⟩
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    rw [hγ, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 ht]
  have iT : ∀ s ∈ SimpleTraceFormula.ElementCentralizer g, iG Z hw hc s ∈ Subgroup.centralizer {γ} := fun s hs => by
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    have e := Subgroup.mem_centralizer_singleton_iff.1 hs
    have e' : iG Z hw hc s * iG Z hw hc g = iG Z hw hc g * iG Z hw hc s := by rw [← map_mul, ← map_mul, e]
    rw [eγ]
    calc iG Z hw hc s * (iG Z hw hc g * γ₀) = iG Z hw hc g * (iG Z hw hc s * γ₀) :=
          (mul_assoc _ _ _).symm.trans ((congrArg (· * γ₀) e').trans (mul_assoc _ _ _))
      _ = iG Z hw hc g * (γ₀ * iG Z hw hc s) := congrArg _ (c0 s).eq.symm
      _ = iG Z hw hc g * γ₀ * iG Z hw hc s := (mul_assoc _ _ _).symm
  have pΛ : ∀ l ∈ (Subgroup.centralizer {b}).map (rationalUnitaryInclusion (E := E)), pG Z hw l ∈ SimpleTraceFormula.ElementCentralizer g := fun l hl => by
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    rw [hg, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 (ΛT hl)]
  refine UnitaryBaseChange.CocompactLatticeVanishing.van (μC := μC) cC cm ν₁ ci cp (pG_iG_eq_self Z hw hc) (T := Subgroup.centralizer {γ}) (dsc_of_regular_unitary A S (by omega) hr he)
    (comm_G A (by omega) hr he) (Set.isClosed_centralizer _) ΛT iT pΛ ?_ ?_ ?_ ?_ ?_ ?_
  · intro l hl s
    exact commute_iG_of_pG_eq_one (L := L) Z hw hc (by rw [map_mul, map_inv, pG_iG_eq_self, inv_mul_cancel]) s
  · exact lf.1.continuous.measurable.comp (Continuous.measurable (by fun_prop))
  · intro t ht x
    have e := Subgroup.mem_centralizer_singleton_iff.1 ht
    show τ.f ((t * x)⁻¹ * γ * (t * x)).1 = _
    rw [show (t * x)⁻¹ * γ * (t * x) = x⁻¹ * (t⁻¹ * (γ * t)) * x by group, ← e]
    congr 2
    group
  · obtain ⟨C, hC⟩ := lf.1.continuous.bounded_above_of_compact_support lf.2
    exact ⟨C, fun x => hC _⟩
  · obtain ⟨Q, hQ, h⟩ := prp.2 b hr he _ lf.2
    refine ⟨Q, hQ, fun x hx => h x ?_⟩
    exact subset_tsupport _ hx
  · intro y
    have eF : ∀ s, τ.f ((iG Z hw hc s * y)⁻¹ * γ * (iG Z hw hc s * y)).1 =
        τ.f (y⁻¹ * iG Z hw hc (s⁻¹ * g * s) * (γ₀ * y)).1 := fun s => by
      rw [show (iG Z hw hc s * y)⁻¹ * γ * (iG Z hw hc s * y) = y⁻¹ * ((iG Z hw hc s)⁻¹ * γ * iG Z hw hc s) * y by group, conj]
      congr 2
      group
    simp only [eF]
    have ecl : Topology.IsClosedEmbedding fun h => y⁻¹ * iG Z hw hc h * (γ₀ * y) :=
      cl_translate (UnitaryBaseChange.CocompactLatticeVanishing.i_cl ci cp (pG_iG_eq_self Z hw hc)) _ _
    have lc : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun h => τ.f (y⁻¹ * iG Z hw hc h * (γ₀ * y)).1 :=
      ⟨lf.1.comp_continuous ecl.continuous, lf.2.comp_isClosedEmbedding ecl⟩
    exact (sco E w (2 * n + 1) μC (by omega)).1 _ lc (f_cusp τ hw cu _ _) g hsep hE ν₁ inferInstance
end UnitaryBaseChange.RegularElementLinearAlgebra
namespace UnitaryBaseChange
theorem twistedOrbitalIntegral_eq_zero_of_reducible : RegularVanishing := by
  intro soft am lm prpa sco E _ _ _ n 𝔅 _ _ _ _ _ A Z unr hn W u c L τ ok case
  have S : SoftAt A := soft E 𝔅 (2 * n + 1) A (by omega)
  have AM' : AdelicMatchingAt Z := am lm soft E n 𝔅 A Z unr hn
  have hdiv : ∀ γ : 𝔅ˣ, (∀ x : 𝔅, x ≠ 0 → IsUnit x) → Irreducible (minpoly E γ.val) := fun γ hd => by
    have := A.simple
    have : NoZeroDivisors 𝔅 := ⟨fun {a b} e => by
      by_contra c
      push Not at c
      obtain ⟨h1, h2⟩ := c
      obtain ⟨u, rfl⟩ := hd a h1
      exact h2 (by simpa using e)⟩
    have : IsDomain 𝔅 := NoZeroDivisors.to_isDomain _
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  refine ⟨fun b x h => RegularElementLinearAlgebra.reg_φ τ ok.1 b x h, fun b x h => RegularElementLinearAlgebra.reg_f τ ok.1 b x h, fun μ hμ hμ' b hr he hg => ?_,
    fun μ hμ hμ' b hr he hg => ?_⟩
  · have hi : ¬ Irreducible (minpoly E (twistedNorm₂ b).val) := fun h => hg ⟨h, hr.2, he⟩
    rcases case with ⟨m, ⟨w, hw⟩⟩ | ⟨d, -, -⟩
    · exact RegularElementLinearAlgebra.twistedOrbitalIntegral_eq_zero_of_cusp τ A S AM' (prpa soft E n 𝔅 A Z unr hn (.inl m)).1 sco (ok.2 w hw) hn μ hμ hμ' b hr he hi
    · exact (hi (hdiv _ d)).elim
  · have hi : ¬ Irreducible (minpoly E b.1.val) := fun h => hg ⟨h, hr.2, he⟩
    rcases case with ⟨m, ⟨w, hw⟩⟩ | ⟨d, -, -⟩
    · exact RegularElementLinearAlgebra.unitaryOrbitalIntegral_eq_zero τ A S AM' (prpa soft E n 𝔅 A Z unr hn (.inl m)).1 sco (ok.2 w hw) hn μ hμ hμ' b hr he hi
    · exact (hi (hdiv _ d)).elim
end UnitaryBaseChange
end
end
