import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.Generators
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors

noncomputable section

namespace PadicSections
namespace G
namespace PicardDivisibleDivisorFunctions

open B

variable (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def U (l : ℕ) : Subgroup Fˣ where
  carrier := {h | ∃ E : HDiv K F, IsDivOf K F (h : F) (l • E)}
  one_mem' := ⟨0, fun V t _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨E, hE⟩ ⟨E', hE'⟩
    exact ⟨E + E', by rw [smul_add]; simpa using isDivOf_mul_add₇ hE hE'⟩
  inv_mem' := by
    rintro a ⟨E, hE⟩
    exact ⟨-E, by rw [smul_neg]; simpa using isDivOf_inv₄ hE⟩

variable {K} {l : ℕ}

def E (h : U (F := F) K l) : HDiv K F := Classical.choose h.2

theorem E_spec (h : U (F := F) K l) : IsDivOf K F ((h : Fˣ) : F) (l • E h) :=
  Classical.choose_spec h.2

theorem E_eq (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t) (hl : l ≠ 0) {h : U (F := F) K l}
    {D : HDiv K F} (hD : IsDivOf K F ((h : Fˣ) : F) (l • D)) : E h = D :=
  smul_right_injective (HDiv K F) hl (eq_of_isDivOf_of_isDivOf hU (E_spec h) hD)

theorem E_deg (hdp : ∀ D ∈ Prin K F, HDiv.deg D = 0) (hl : l ≠ 0) (h : U (F := F) K l) :
    E h ∈ DegreeZeroDivisors K F := by
  have h0 : degHom K F (l • E h) = 0 := hdp _ ⟨_, (h : Fˣ).ne_zero, E_spec h⟩
  rw [map_nsmul, nsmul_eq_mul] at h0
  rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
  exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hl)

def picardTorsionClass (hdp : ∀ D ∈ Prin K F, HDiv.deg D = 0) (hl : l ≠ 0) (h : U (F := F) K l) :
    Pic0Tors K F l :=
  ⟨QuotientAddGroup.mk ⟨E h, E_deg hdp hl h⟩, by
    show l • (QuotientAddGroup.mk _ : PicardZero K F) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨_, (h : Fˣ).ne_zero, ?_⟩
    simpa using E_spec h⟩

end PicardDivisibleDivisorFunctions
end G
end PadicSections
