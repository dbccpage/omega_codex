import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.Statements.Sections.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace ConstantFieldIsoTransport

open B PuncturedLineFrobeniusOrbits

variable {k k1 : Type} [Field k] [Field k1]

def pb {n : ℕ} (th : k1 ≃+* k) (b : Fin n → Option k) : Fin n → Option k1 :=
  fun i => (b i).map th.symm

theorem option_map_pb {n : ℕ} (th : k1 ≃+* k) (b : Fin n → Option k) (i : Fin n) :
    Option.map th (pb th b i) = b i := by
  unfold pb; cases b i <;> simp

theorem ptNorm_pb {n : ℕ} (th : k1 ≃+* k) (b : Fin n → Option k) (hb : PtNorm b) : PtNorm (pb th b) := by
  refine ⟨fun i j h => hb.1 ?_, fun i => ?_⟩
  · have := congrArg (Option.map th) h
    rwa [option_map_pb, option_map_pb] at this
  · obtain ⟨h0, h1, h2⟩ := hb.2 i
    refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
    · simp [pb, h0 hi]
    · simp [pb, h1 hi]
    · simp [pb, h2 hi]

theorem fix_top (l : ℕ) {n : ℕ} (b : Fin n → Option k) (σ : MarkedLineGaloisGroup l b) : σ ∈ lineCoverFixingSubgroup l b (tM l b) := by
  have hb : IntermediateField.adjoin (RatFunc k) {tM l b} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ _)
  rw [lineCoverFixingSubgroup, hb, IntermediateField.fixingSubgroup_bot]
  trivial

def fixingSubgroupEquivGaloisGroup (l : ℕ) {n : ℕ} (b : Fin n → Option k) : lineCoverFixingSubgroup l b (tM l b) ≃ₜ* MarkedLineGaloisGroup l b where
  toFun := Subtype.val
  invFun := fun σ => ⟨σ, fix_top l b σ⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

theorem over_iff (l : ℕ) {n : ℕ} (b : Fin n → Option k)
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b)) (x : Option k) :
    hasValueAtValuationRing l b (tM l b) W.1 x ↔ twOverSet k (RatFunc k) {V | OverPt x V} _ W.1 := by
  constructor
  · intro h
    let V : HPlace k (RatFunc k) :=
      ⟨W.1.comap (algebraMap (RatFunc k) (MarkedLineTower l b)), fun c => W.2.2 c,
        comap_ne_top_of_isAlgebraic₂ W.1 W.2.1⟩
    exact ⟨V, (CoordinateValueAtPlace.overPt_iff_hasValueAtValuationRing l b W.1 V rfl x).2 h, rfl⟩
  · rintro ⟨V, hV, hWV⟩
    exact (CoordinateValueAtPlace.overPt_iff_hasValueAtValuationRing l b W.1 V hWV x).1 hV

end ConstantFieldIsoTransport
end HR
end G
end PadicSections
