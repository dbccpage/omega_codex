import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.HyperspecialSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Realisation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.SplitPlaceSequence
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂ orb)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act HasNonzeroFixedVector Hyp)
open UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.AdelicMatching UnitaryBaseChange.LocC
open AutomorphyLiftingStatement (conjPlace cPl_cPl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
theorem half_ex {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E)) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) :
    ∃ T ⊆ S, (∀ w ∈ T, cP w ≠ w ∧ cP w ∉ T) ∧ ∀ w ∈ S, w ∈ T ∨ cP w ∈ T := by
  refine ⟨S.filter fun w => WellOrderingRel w (cP w), Finset.filter_subset _ _, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    refine ⟨(hS w h1).1, fun h3 => ?_⟩
    have h4 := (Finset.mem_filter.1 h3).2
    rw [show cP (cP w) = w from cPl_cPl w] at h4
    exact asymm h2 h4
  · have h1 := (hS w hw).1
    rcases trichotomous_of (WellOrderingRel (α := Pl E)) w (cP w) with h | h | h
    · exact .inl (Finset.mem_filter.2 ⟨hw, h⟩)
    · exact (h1 h.symm).elim
    · refine .inr (Finset.mem_filter.2 ⟨(hS w hw).2, ?_⟩)
      rwa [show cP (cP w) = w from cPl_cPl w]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S} {Z : Fr E n B}
theorem mem_maximalCompact_of_valued_nrd_eq_one (Nf : DefiniteUnitaryGroup.ReducedNormProperties (2 * n + 1) E B) (fz : FZ F Z) {w : Pl E} (hw : w ∈ S) {x : (LocalisedAlgebra B w)ˣ}
    (h : Valued.v (DefiniteUnitaryGroup.reducedNorm₂ (2 * n + 1) (DefiniteUnitaryGroup.Ew E w) (x : LocalisedAlgebra B w)) = 1) : x ∈ Z.K w := by
  have h2 : Valued.v (DefiniteUnitaryGroup.reducedNorm₂ (2 * n + 1) (DefiniteUnitaryGroup.Ew E w) ((x⁻¹ : (LocalisedAlgebra B w)ˣ) : LocalisedAlgebra B w)) = 1 := by
    have e := Nf.mul (DefiniteUnitaryGroup.Ew E w) (x : LocalisedAlgebra B w) ((x⁻¹ : (LocalisedAlgebra B w)ˣ) : LocalisedAlgebra B w)
    rw [Units.mul_inv, Nf.one] at e
    have e2 := congrArg Valued.v e
    rwa [map_one, map_mul, h, one_mul, eq_comm] at e2
  exact (fz.km w x).2 ⟨(F.O_div w hw _).2 h.le, (F.O_div w hw _).2 h2.le⟩
theorem definiteUnitary_descent_of_hypotheses (H : Hy) (s4 : TameTaylorWilesSystems.UnitaryDatumConstruction₂.ConstituentContainingType) : UnitaryBaseChangeDescent := by
  intro E _ _ B _ _ _ _ _ N C S A unr ho h1 D
  obtain ⟨n, rfl⟩ := ho
  obtain rfl : C = UnitaryLift.cA E := adConj_unique _ _
  intro l Pi hu hcs hwt hsc hsph
  have hn : 1 ≤ n := by omega
  obtain ⟨F, Z, M, i, MH, I, m, s, P⟩ := pack (S := S) H A unr hn D (archWeightOf l D.central D.dim)
  have rz := isFormRealisation_of_injective (M := M) (i := i) P.af.1 P.af.2.2
  have hsg : ∀ i p, (arcOf A D.central D.dim).sg i p = 1 := fun _ _ => rfl
  have cen := D.central
  have Nf : DefiniteUnitaryGroup.ReducedNormProperties (2 * n + 1) E B := DefiniteUnitaryGroup.reducedNormStatement_holds _ _ _ (by omega) D.central D.dim
  have jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer := H.inp.2.2.2.2.2.2.2.2.2.2.2.1
  have gl : BaseChangeAndInduction.Glob := H.inp.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨T, hTS, hT1, hT2⟩ := half_ex S D.spl
  obtain ⟨w₀, hw₀, hw₀S⟩ := (UnitaryTraceComparison.Gl.split_inf E).exists_notMem_finset S
  have ex : ∀ w, ∃ (d : ℕ) (r : (LocalisedAlgebra B w)ˣ →* Mat d ℂ), w ∈ S → SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧
      SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) (Pi.loc w) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨d, r, a, b, -⟩ := jl E w (2 * n + 1) (LocalisedAlgebra B w) (by omega) (D.div w hw) (SimpleTraceFormula.DivisionAlgebraAdeles.cen_w w)
        (SimpleTraceFormula.DivisionAlgebraAdeles.fin_w w D.dim) (Pi.loc w) (hsc w hw)
      exact ⟨d, r, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, 1, fun h => (hw h).elim⟩
  choose d r hr using ex
  obtain ⟨Nn, hN, hSp, hloc⟩ := H.exf E n B _ Z (archWeightOf l D.central D.dim) M i unr hn hsg P.af P.hm T w₀ d r hT1 hw₀
    (fun h => hw₀S (hTS h)) (fun h => hw₀S (by
      have := (D.spl _ (hTS h)).2
      rwa [show AutomorphyLiftingStatement.conjPlace E (cP w₀) = w₀ from cPl_cPl w₀] at this))
    (fun w hw => ⟨(hr w (hTS hw)).1.2.1, (hr w (hTS hw)).1.1⟩)
  have hrange : AlgebraicAutomorphicForms (UnitaryLift.cA E) l = LinearMap.range (phiOf M i) := algebraicAutomorphicForms_eq_range l P.af
  have const : ConstA (C := UnitaryLift.cA E) l (Nn.map (phiOf M i)) :=
    ⟨hrange ▸ LinearMap.map_le_range, irreducible_map_of_isFormRealisation rz hN⟩
  have ju : ∀ w ∈ T, ∃ σ', LocalJacquetLanglandsComponent (C := UnitaryLift.cA E) (Nn.map (phiOf M i)) w σ' := fun w hw => by
    obtain ⟨ρ, hL, t, t0, ht⟩ := hloc w hw
    have hc := (hT1 w hw).1
    have hwS := hTS hw
    obtain ⟨-, ir, j, j0, jN, jh⟩ := (LocB.localComponent_unitary_iff_occurs Z M Nn hc ρ).1 hL
    have jinj := intertwiner_injective_of_irreducible ir j0 jh
    obtain ⟨σ', h4, -⟩ := s4 E B _ (UnitaryLift.cA E) S A unr ⟨n, rfl⟩ h1 D l _ const w hwS (Pi.loc w) (hsc w hwS) (d w) (r w)
      (hr w hwS).1 (hr w hwS).2 (phiOf M i ∘ₗ j ∘ₗ t) (fun e => t0 (LinearMap.ext fun y => jinj (rz.inj (by
        have := LinearMap.congr_fun e y
        simpa using this)))) (fun y => ⟨_, jN _, rfl⟩) (fun g hg y => by
          obtain ⟨x, rfl⟩ := finAdelicUnitaryEquiv.surjective g
          have k : prW w x.1 ∈ Z.K w := mem_maximalCompact_of_valued_nrd_eq_one Nf P.fz hwS hg.2
          simp only [LinearMap.comp_apply]
          rw [← rz.eqv, proj_finAdelicUnitaryEquiv, ht _ k y, jh, LocB.jG_prW_eq_self_of_trivial_away Z hc x ((finAdelicUnitaryEquiv_mem_local_iff w x).1 hg.1)])
    exact ⟨σ', h4⟩
  have key : ∀ w (σ : Rp (GLv (Fin (2 * n + 1)) w)), LocalJacquetLanglandsComponent (C := UnitaryLift.cA E) (Nn.map (phiOf M i)) w σ →
      ∃ ρ σ, IsSplitLocalComponent₂ M Nn w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ := fun w σ h => by
    obtain ⟨ρ, l1, l2⟩ := locG_of_localJacquetLanglandsComponent (n := n) rz LinearMap.map_le_range h
    rw [comap_map' rz] at l1
    exact ⟨ρ, σ, l1, l2⟩
  have tyA : TyA Z M Nn := fun w hw => by
    have hwS : w ∈ S := P.fz.sb ▸ hw
    rcases hT2 w hwS with h | h
    · obtain ⟨σ', h'⟩ := ju w h
      exact key _ _ h'
    · obtain ⟨σ', h'⟩ := ju _ h
      obtain ⟨e, he⟩ := DefiniteUnitaryForms₃.exists_localConjugation (UnitaryLift.cA E) (cP w)
      obtain ⟨σ'', hs⟩ := star_ex e he.1 σ'
      have h2 := localJacquetLanglandsComponent_of_isStar P.ff Nf (by omega) (hT1 _ h).1 he hs h'
      have key' : ∀ u, u = w → ∀ σ : Rp (GLv (Fin (2 * n + 1)) u), LocalJacquetLanglandsComponent (C := UnitaryLift.cA E) (Nn.map (phiOf M i)) u σ →
          ∃ ρ σ, IsSplitLocalComponent₂ M Nn w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ := by
        rintro _ rfl σ h; exact key _ σ h
      exact key' _ (cPl_cPl w) _ h2
  have dn := H.dn H.inp H.up E n B (arcOf A D.central D.dim) Z ∅ l.a M MH I _ m s unr hn P.id P.hp
  have hl0 := dn.1 ⟨Nn, hN, fun w hw => by simp at hw, tyA⟩
  obtain ⟨N', hN', rel, sp', loc'⟩ := dn.2.1 hl0 Pi ⟨hu, hcs, hwt⟩
    (fun w hw => hsc w (by simpa [P.fz.sb] using hw)) hsph
  refine ⟨N'.map (phiOf M i), ⟨hrange ▸ LinearMap.map_le_range, irreducible_map_of_isFormRealisation rz hN'⟩,
    baseChange_of_isFormRealisation gl P.fz rz hN' P.hm unr rel, fun w hw => ?_, fun w hc H' hH' => Fx_map_of_spherical P.fz rz hN' unr sp' hc hH'⟩
  obtain ⟨ρ, h2, h3⟩ := loc' w (P.fz.sb.symm ▸ hw)
  exact localJacquetLanglandsComponent_of_locG rz h2 h3
end DefiniteUnitaryForms₃
end UnitaryBaseChange
