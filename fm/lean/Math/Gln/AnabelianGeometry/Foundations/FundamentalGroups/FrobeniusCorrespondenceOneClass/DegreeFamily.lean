import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism

noncomputable section

namespace PadicSections
namespace G

open HE

theorem toAdd_degreeHomFamily {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) (hd : IsProfiniteDegree deg)
    (g : G) (n : ℕ) (hn : 0 < n) :
    Multiplicative.toAdd (degreeHomFamily deg hd n g) = (deg g).1 ⟨n, hn⟩ := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k => rfl

theorem isOpen_ker_degreeHomFamily {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) (hd : IsProfiniteDegree deg)
    (n : ℕ) : IsOpen ((degreeHomFamily deg hd n).ker : Set G) := by
  cases n with
  | zero => simp [degreeHomFamily]
  | succ k =>
    have : ((degreeHomFamily deg hd (k + 1)).ker : Set G) = {g | (deg g).1 k.succPNat = 0} := by
      ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker]; rfl
    rw [this]; exact (hd k.succPNat).2

theorem charP_of_algebra_field (p : ℕ) (ka K : Type) [Field ka] [CharP ka p] [Field K] [Algebra ka K] :
    CharP K p :=
  charP_of_injective_algebraMap (algebraMap ka K).injective p

theorem isClosed_stabilizer_algEquiv {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (y : L) : IsClosed (MulAction.stabilizer (L ≃ₐ[K] L) y : Set (L ≃ₐ[K] L)) := by
  haveI : FiniteDimensional K (IntermediateField.adjoin K {y}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hle : (IntermediateField.adjoin K {y}).fixingSubgroup ≤ MulAction.stabilizer (L ≃ₐ[K] L) y := by
    intro σ hσ
    exact (mem_fixingSubgroup_iff _).mp hσ y (IntermediateField.mem_adjoin_simple_self K y)
  exact Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _))

theorem isClosed_fixingSubgroup_of_isAlgebraic {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (E : IntermediateField K L) : IsClosed (E.fixingSubgroup : Set (L ≃ₐ[K] L)) := by
  have : (E.fixingSubgroup : Set (L ≃ₐ[K] L)) =
      ⋂ y ∈ (E : Set L), (MulAction.stabilizer (L ≃ₐ[K] L) y : Set (L ≃ₐ[K] L)) := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_iInter, MulAction.mem_stabilizer_iff]
    exact mem_fixingSubgroup_iff _
  rw [this]
  exact isClosed_biInter fun y _ => isClosed_stabilizer_algEquiv y

theorem isClosed_partnerLevelGroup (p l : ℕ) [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K)
    (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) : IsClosed (LevelConstantsFixingSubgroup p l D e1 m b : Set (RatFuncZModGaloisGroup p)) :=
  isClosed_fixingSubgroup_of_isAlgebraic _

theorem compactSpace_partnerLevelGroup (hC : AbsoluteGaloisCompact) (p l : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (D : HE.Datum K) (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) : CompactSpace (LevelConstantsFixingSubgroup p l D e1 m b) := by
  have := hC (RatFunc (ZMod p))
  exact isCompact_iff_compactSpace.mp (isClosed_partnerLevelGroup p l D e1 m b).isCompact

theorem levelPartnersInLevelGroup_holds : LevelPartnersInLevelGroup := by
  intro p l _ K _ D e1 t m b g x h
  have h0 := Set.mem_iInter₂.mp h ∅ Set.finite_empty
  exact (closure_minimal (fun q hq => hq.2.1)
    ((isClosed_partnerLevelGroup p l D e1 m b).preimage continuous_snd)) h0

end G
end PadicSections

end
