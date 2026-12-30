import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalDivisionAlgebraNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Landherr
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras

open scoped NumberField TensorProduct Matrix Topology Classical UnitaryBaseChange
open NumberField Filter
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG jG Datum act)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems.GlobalTypeForms
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)}

theorem chi_cont {w : AutomorphyLiftingStatement.Pl E} (χ : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ)
    (hχ : ∀ u : (DefiniteUnitaryGroup.Ew E w)ˣ, Valued.v (u : DefiniteUnitaryGroup.Ew E w) = 1 → χ u = 1) : Continuous χ := by
  have h3 : Units.val ⁻¹' {z : DefiniteUnitaryGroup.Ew E w | Valued.v z = 1} ∈ 𝓝 (1 : (DefiniteUnitaryGroup.Ew E w)ˣ) :=
    (Units.continuous_val.continuousAt (x := (1 : (DefiniteUnitaryGroup.Ew E w)ˣ))).preimage_mem_nhds
      (by rw [Units.val_one]; exact UnitaryFormsExistence.nhds_v1 w)
  refine continuous_of_continuousAt_one _ ?_
  refine (tendsto_const_nhds (x := χ 1)).congr' ?_
  filter_upwards [h3] with u hu
  rw [map_one, hχ u hu]

theorem irreducible_unramified_twist (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) {w : AutomorphyLiftingStatement.Pl E} {d : ℕ} {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ}
    (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (χ : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ)
    (hχ : ∀ u : (DefiniteUnitaryGroup.Ew E w)ˣ, Valued.v (u : DefiniteUnitaryGroup.Ew E w) = 1 → χ u = 1) : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep (UnitaryFormsExistence.twR nf r χ) := by
  refine ⟨?_, hr.2.1, fun V hV => hr.2.2 V fun g v hv => ?_⟩
  · have : IsModuleTopology (AdelicSymplecticBasics.Fv E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
    have : IsTopologicalRing (DefiniteUnitaryGroup.LocalAlgebraAt B w) := IsModuleTopology.isTopologicalRing (AdelicSymplecticBasics.Fv E w) _
    change IsOpen ((UnitaryFormsExistence.twR nf r χ).ker : Set (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h1 : {g : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ | r g = 1} ∈ 𝓝 1 := hr.1.mem_nhds (map_one r)
    have e : (UnitaryBaseChange.topologicalSpace_localAlgebra B w : TopologicalSpace (DefiniteUnitaryGroup.LocalAlgebraAt B w)) = moduleTopology (DefiniteUnitaryGroup.Ew E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := rfl
    have hc : Continuous fun x : DefiniteUnitaryGroup.LocalAlgebraAt B w => DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x := by
      rw [e]; exact nf.cont (DefiniteUnitaryGroup.Ew E w)
    have h2 : {x : DefiniteUnitaryGroup.LocalAlgebraAt B w | Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x) = 1} ∈ 𝓝 (1 : DefiniteUnitaryGroup.LocalAlgebraAt B w) :=
      hc.continuousAt.preimage_mem_nhds (by rw [nf.one (DefiniteUnitaryGroup.Ew E w)]; exact UnitaryFormsExistence.nhds_v1 w)
    have h3 : Units.val ⁻¹' {x : DefiniteUnitaryGroup.LocalAlgebraAt B w | Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x) = 1} ∈ 𝓝 (1 : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) :=
      (Units.continuous_val.continuousAt (x := (1 : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ))).preimage_mem_nhds (by rw [Units.val_one]; exact h2)
    filter_upwards [h1, h3] with g a b
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have e2 : UnitaryFormsExistence.twR nf r χ g = (χ (UnitaryFormsExistence.reducedNormUnitsHom nf w g) : ℂ) • r g := rfl
    have e3 : χ (UnitaryFormsExistence.reducedNormUnitsHom nf w g) = 1 := hχ _ b
    rw [e2, e3, show r g = 1 from a, Units.val_one, one_smul]
  · have e : r g *ᵥ v = ((χ (UnitaryFormsExistence.reducedNormUnitsHom nf w g) : ℂ)⁻¹) • (UnitaryFormsExistence.twR nf r χ g *ᵥ v) := by
      simp only [UnitaryFormsExistence.twR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_mulVec, smul_smul]
      rw [inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [e]
    exact V.smul_mem _ (hV g v hv)

theorem jacquetLanglands_twist (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) {w : AutomorphyLiftingStatement.Pl E} {d : ℕ} {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ}
    {σ : Rp (GLv (Fin N) w)} (hJL : SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ)
    (χ : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ) (hcont : Continuous χ) :
    SimpleTraceFormula.JLs (v := w) (fun g => (UnitaryFormsExistence.twR nf r χ g).trace) (AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det)) := by
  obtain ⟨a, ha, H⟩ := hJL
  refine ⟨a, ha, fun g g' hm => ?_⟩
  have := LocalCoefficients.SteinbergJacquetFiltration.hasChar_tw (H g g' hm) (LocalCoefficients.SteinbergJacquetFiltration.nh hcont)
  convert this using 1
  show a * ((χ (UnitaryFormsExistence.reducedNormUnitsHom nf w g') : ℂ) • r g').trace = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * (a * (r g').trace)
  rw [Matrix.trace_smul, UnitaryFormsExistence.match_det nf g g' hm, smul_eq_mul]
  ring

theorem semisimple_of_irreducible₃ {H : Type} [Group H] {n : ℕ} {ρ : H →* Mat n ℂ} (h : WeilDeligneTheory.Irred ρ) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ := fun U hU => by
  rcases h.2 U hU with rfl | rfl
  · exact ⟨⊤, fun g v _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g v hv => by
      rw [Submodule.mem_bot] at hv; subst hv; simp, isCompl_top_bot⟩

theorem iso_of_tr {H : Type} [Group H] {d d' : ℕ} {ρ : H →* Mat d ℂ} {ρ' : H →* Mat d' ℂ}
    (h : WeilDeligneTheory.Irred ρ) (h' : WeilDeligneTheory.Irred ρ') (e : ∀ g, (ρ g).trace = (ρ' g).trace) :
    ∃ (hd : d' = d) (X : GL (Fin d) ℂ), ∀ g, X.val * ρ g = (hd ▸ ρ') g * X.val := by
  have e1 := e 1
  simp only [map_one, Matrix.trace_one, Fintype.card_fin] at e1
  have hd : d' = d := by exact_mod_cast e1.symm
  subst hd
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (semisimple_of_irreducible₃ h) (semisimple_of_irreducible₃ h') (funext e)
  exact ⟨rfl, X, hX⟩

theorem typeOf_core (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hD : Datum B N C S) (hN : 0 < N) {F : DefiniteUnitaryGroup.Frame N B C S}
    (FF : DefiniteUnitaryGroup.FrameFacts F) {κ : Type} [Fintype κ] [DecidableEq κ] {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    {w : AutomorphyLiftingStatement.Pl E} (hw : w ∈ S) {σ σ' : Rp (GLv (Fin N) w)} (hL : UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ') (hUT : DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ)
    {d : ℕ} {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ} (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (hJL : SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ) :
    ∃ j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ), Function.Injective j ∧ (∀ y, j y ∈ π) ∧
      ∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j y) := by
  obtain ⟨hσ', d', r', hr', hJL', j', j0, hjπ, hj⟩ := hL
  obtain ⟨χ, hχ, e, he⟩ := hUT
  have nf := DefiniteUnitaryGroup.reducedNormStatement_holds N E B hN hD.central hD.dim
  have hc := chi_cont χ hχ
  have h2 := irreducible_unramified_twist nf hr χ hχ
  have h3 : SimpleTraceFormula.JLs (v := w) (fun g => (UnitaryFormsExistence.twR nf r χ g).trace) σ' := by
    obtain ⟨a, ha, H⟩ := jacquetLanglands_twist nf hJL χ hc
    exact ⟨a, ha, fun g g' m => DefiniteUnitaryGroup.HasChar.iso ⟨e.symm, fun g y => e.injective (by simp [he])⟩ (H g g' m)⟩
  have : IsModuleTopology (AdelicSymplecticBasics.Fv E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
  have := hD.central
  obtain ⟨d0, r0, -, -, -, -, hu⟩ := J E w N (DefiniteUnitaryGroup.LocalAlgebraAt B w) hN (hD.div w hw) (SimpleTraceFormula.DivisionAlgebraAdeles.cen_w w) (SimpleTraceFormula.DivisionAlgebraAdeles.fin_w w hD.dim) σ' hσ'
  obtain ⟨hd, X, hX⟩ := iso_of_tr h2.2 hr'.2 fun g => by
    rw [hu _ _ h2 h3 g, hu _ _ hr' hJL' g]
  subst hd
  obtain ⟨ι, -, hιr, hι, -⟩ := FF.iota w (hD.spl w hw).1
  have hinj : Function.Injective j' := by
    have hk := hr'.2.2 (LinearMap.ker j') fun g v hv => by
      have := hj (ι g) (hιr ▸ ⟨g, rfl⟩) v
      rw [hι] at this
      rw [LinearMap.mem_ker, this, LinearMap.mem_ker.1 hv, map_zero]
    rcases hk with hk | hk
    · exact LinearMap.ker_eq_bot.1 hk
    · exact absurd (LinearMap.ker_eq_top.1 hk) j0
  refine ⟨j' ∘ₗ X.val.mulVecLin, ?_, fun y => hjπ _, fun g hg y => ?_⟩
  · refine hinj.comp fun a b h => ?_
    have := congrArg (fun v => (X⁻¹).val *ᵥ v) h
    simpa [Matrix.mulVec_mulVec] using this
  · have e1 : UnitaryFormsExistence.twR nf r χ (prG C w g) = r (prG C w g) := by
      have e2 : χ (UnitaryFormsExistence.reducedNormUnitsHom nf w (prG C w g)) = 1 := hχ _ hg.2
      show (χ (UnitaryFormsExistence.reducedNormUnitsHom nf w (prG C w g)) : ℂ) • r (prG C w g) = _
      rw [e2]; simp
    have e3 := hX (prG C w g)
    rw [e1] at e3
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, e3, ← Matrix.mulVec_mulVec, hj g hg.1]
end
end TameTaylorWilesSystems.GlobalTypeForms

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
open TameTaylorWilesSystems.GlobalTypeForms
theorem typeOf (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer) : TypeOf := by
  intro E _ _ B _ _ _ _ _ N C S A un ho _ D l π _ w hw σ σ' _ hL hUT d r hr hJL
  obtain ⟨F, -⟩ := UnitaryBaseChange.LandherrOddDegree.mkFrame (B := B) C (N := N) ho.pos ho un D.central D.dim D.spl D.div D.split
    (J0 := 1) Matrix.transpose_one (one_mul 1)
  exact typeOf_core J D ho.pos F.facts hw hL hUT hr hJL
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
