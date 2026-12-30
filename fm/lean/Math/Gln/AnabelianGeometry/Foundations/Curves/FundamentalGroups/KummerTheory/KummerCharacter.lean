import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.StabilizerFixesRoot
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.PlaceBelow

noncomputable section

namespace PadicSections
namespace K
namespace KummerCharacterOfRoot

open ConstantRootsOfUnity

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

theorem quot_const [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E)
    (hw : w ^ n = algebraMap F E h) (τ σ : E ≃ₐ[F] E) : σ (τ w / w) = τ w / w := by
  by_cases hw0 : w = 0
  · simp [hw0]
  have hh : algebraMap F E h ≠ 0 := by rw [← hw]; exact pow_ne_zero _ hw0
  have h1 : (τ w / w) ^ n = 1 := by
    rw [div_pow, ← map_pow, hw, τ.commutes, div_self hh]
  obtain ⟨c, hc⟩ := rootConst ((algebraMap F E).comp (algebraMap Om F)) n hn _ h1
  rw [← hc]
  exact σ.commutes _

def chi [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E) (hw0 : w ≠ 0)
    (hw : w ^ n = algebraMap F E h) : (E ≃ₐ[F] E) →* Eˣ where
  toFun τ := Units.mk0 (τ w / w) (div_ne_zero ((map_ne_zero τ).2 hw0) hw0)
  map_one' := by ext; simp [hw0]
  map_mul' σ τ := by
    ext
    simp only [Units.val_mk0, Units.val_mul, AlgEquiv.mul_apply]
    have e : τ w = (τ w / w) * w := by field_simp
    conv_lhs => rw [e, map_mul, quot_const (Om := Om) n hn h w hw τ σ]
    ring

theorem mem_ker [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E) (hw0 : w ≠ 0)
    (hw : w ^ n = algebraMap F E h) (τ : E ≃ₐ[F] E) :
    τ ∈ (chi (Om := Om) n hn h w hw0 hw).ker ↔ τ w = w := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change τ w / w = 1 ↔ _
  exact div_eq_one_iff_eq hw0

theorem ker_open [IsAlgClosed Om] [CharZero Om] (halg : Algebra.IsAlgebraic F E) (n : ℕ)
    (hn : 0 < n) (h : F) (w : E) (hw0 : w ≠ 0) (hw : w ^ n = algebraMap F E h) :
    IsOpen ((chi (Om := Om) n hn h w hw0 hw).ker : Set (E ≃ₐ[F] E)) := by
  have : FiniteDimensional F (IntermediateField.adjoin F {w}) :=
    IntermediateField.adjoin.finiteDimensional (halg.isAlgebraic w).isIntegral
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin F {w}))
  intro τ hτ
  rw [mem_ker]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ w
    (IntermediateField.mem_adjoin_simple_self F w)

theorem ker_index [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E)
    (hw0 : w ≠ 0) (hw : w ^ n = algebraMap F E h) : (chi (Om := Om) n hn h w hw0 hw).ker.index ∣ n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [Subgroup.index_ker]
  have hle : (chi (Om := Om) n hn h w hw0 hw).range ≤ rootsOfUnity n E := by
    rintro _ ⟨τ, rfl⟩
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    change (τ w / w) ^ n = 1
    have hh : algebraMap F E h ≠ 0 := by rw [← hw]; exact pow_ne_zero _ hw0
    rw [div_pow, ← map_pow, hw, τ.commutes, div_self hh]
  obtain ⟨ξ, hξ⟩ := prim Om n hn
  have hξE := hξ.map_of_injective ((algebraMap F E).comp (algebraMap Om F)).injective
  exact (Subgroup.card_dvd_of_le hle).trans (dvd_of_eq hξE.card_rootsOfUnity)

end KummerCharacterOfRoot
end K
end PadicSections

end
