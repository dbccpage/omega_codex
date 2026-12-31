import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.LocalNorms
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}

theorem exists_le (hd : d.Prime) (tc : IsTotallyComplex k) (o : BaseChangeAndInduction.ov C.le v = {w}) : ∃ e : SimpleTraceFormula.LocalCyclicExtension v w d, Over C e := by
  let _ := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  obtain ⟨_, fr, ⟨t, -, ht⟩, ex, sp, -⟩ := SimpleTraceFormula.eta k k' d s σ η C hd tc
  have ns : ¬ SimpleTraceFormula.Splits k' v := fun h => hd.ne_one (by
    have := BaseChangeAndInduction.UnitarityOfLifts.card_split C hd v ((sp v).2 h)
    rw [o] at this; exact this.symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hd.pos
  obtain ⟨b⟩ := (SimpleTraceFormula.local_field_facts_hold k k' t m 1 hd fr ht one_pos).2.2.2.2.2 ∅ {v} (by simp) (by simpa using ns)
  have h := b.le_ext ⟨v, Finset.mem_singleton_self v⟩
  have hw : _ ∈ BaseChangeAndInduction.ov C.le v := BaseChangeAndInduction.mem_placesOver₆.2 ((ex _ _).1 ⟨_, h⟩)
  rw [o, Finset.mem_singleton] at hw
  subst hw
  exact ⟨b.le ⟨v, Finset.mem_singleton_self v⟩, o, h.1, h.2⟩

theorem isNorm_iff (hd : d.Prime) (tc : IsTotallyComplex k) {e : SimpleTraceFormula.LocalCyclicExtension v w d} (o : Over C e) (x : (Fv k v)ˣ) : IsNorm e x.1 ↔ η.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) = 1 := by
  have hw := BaseChangeAndInduction.mem_placesOver₆.1 (o.ov.ge (Finset.mem_singleton_self w))
  have h (y) : ∏ i ∈ Finset.range d, (e.s ^ i) y = e.ι ((AutomorphicTensorProduct.xv C.le v w hw).nm (WeilDeligneTheory.ptV k' w) y) :=
    ((PrimeDegreeNorms.main e.ι e.s hd e.ord e.fix).1 y).trans (congrArg e.ι
      (WeilDeligneTheory.F.localNorm_eq₂ (x := AutomorphicTensorProduct.xv C.le v w hw) (y := WeilDeligneTheory.ptV k' w) C.le (f := e.ι) ⟨o.cont, o.ext⟩ y).symm)
  rw [← η.loc_apply v x]
  refine Iff.trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩ (AutomorphicTensorProduct.loc_eq_one_iff C hd v w hw x).symm
  · have y0 : y ≠ 0 := by
      rintro rfl
      rw [Finset.prod_eq_zero (f := fun i : ℕ => (e.s ^ i) 0) (Finset.mem_range.2 hd.pos) (map_zero (e.s ^ 0))] at hy
      exact x.ne_zero ((map_eq_zero e.ι).1 hy.symm)
    exact ⟨(Units.mk0 y y0 : (Fv k' w)ˣ), e.ι.injective (hy.symm.trans (h y))⟩
  · exact ⟨b.1, (h b.1).trans (congrArg e.ι hb.symm)⟩

theorem ell_norm (hd : d.Prime) (tc : IsTotallyComplex k) {e : SimpleTraceFormula.LocalCyclicExtension v w d} (o : Over C e) {γ : GLv (Fin n) v} (ell : SimpleTraceFormula.Ell γ) (h : IsNorm e γ.val.det) :
    ∃ δ, Commute δ (e.j n γ) ∧ SimpleTraceFormula.nrm (e.θ n) d δ = e.j n γ :=
  (PrimeDegreeNorms.main e.ι e.s hd e.ord e.fix).2 (PrimeDegreeNorms.hasSymbols (LocalCorrespondence.lf v)) n γ ell h

end ArtinSoluble.X.CyclicBaseChange₂
