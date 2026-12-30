import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs03
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open HE

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def relativeNormalCore (H U : Subgroup (HE.GK K)) : Subgroup (HE.GK K) where
  carrier := {x | x ∈ H ∧ ∀ h ∈ H, h * x * h⁻¹ ∈ U}
  one_mem' := ⟨H.one_mem, fun h _ => by simp [U.one_mem]⟩
  mul_mem' := fun {x y} hx hy => ⟨H.mul_mem hx.1 hy.1, fun h hh => by
    have := U.mul_mem (hx.2 h hh) (hy.2 h hh); convert this using 1; group⟩
  inv_mem' := fun {x} hx => ⟨H.inv_mem hx.1, fun h hh => by
    have := U.inv_mem (hx.2 h hh); convert this using 1; group⟩

theorem relativeNormalCore_open [CompactSpace (HE.GK K)] {H U : Subgroup (HE.GK K)}
    (hH : IsOpen (H : Set (HE.GK K))) (hU : IsOpen (U : Set (HE.GK K))) :
    IsOpen (relativeNormalCore H U : Set (HE.GK K)) := by
  have hHc : IsCompact (H : Set (HE.GK K)) := (Subgroup.isClosed_of_isOpen H hH).isCompact
  have h2 : IsOpen {x : HE.GK K | ∀ h ∈ (H : Set (HE.GK K)), h * x * h⁻¹ ∈ U} := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    exact hHc.eventually_forall_of_forall_eventually fun h hh =>
      ((continuous_snd.mul continuous_fst).mul continuous_snd.inv).continuousAt.eventually_mem
        (hU.mem_nhds (hx₀ h hh))
  exact hH.inter h2

theorem exists_uniform_conj_pow_mem [CompactSpace (HE.GK K)] {H U : Subgroup (HE.GK K)}
    (hH : IsOpen (H : Set (HE.GK K))) (hU : IsOpen (U : Set (HE.GK K))) (l : ℕ) (b : HE.GK K)
    (hb : ∀ h ∈ H, ∃ e : ℕ, h * b ^ l ^ e * h⁻¹ ∈ U) :
    ∃ e : ℕ, ∀ h ∈ H, h * b ^ l ^ e * h⁻¹ ∈ U := by
  have hHc : IsCompact (H : Set (HE.GK K)) := (Subgroup.isClosed_of_isOpen H hH).isCompact
  let O : ℕ → Set (HE.GK K) := fun e => {h | h * b ^ l ^ e * h⁻¹ ∈ U}
  have hO : ∀ e, IsOpen (O e) := fun e =>
    hU.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  have hmono : ∀ i j, i ≤ j → ∀ h, h ∈ O i → h ∈ O j := by
    intro i j hij h hh
    show h * b ^ l ^ j * h⁻¹ ∈ U
    have : l ^ j = l ^ i * l ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
    rw [this, pow_mul, ← conj_pow]
    exact U.pow_mem hh _
  obtain ⟨t, ht⟩ := hHc.elim_finite_subcover O hO (fun h hh => Set.mem_iUnion.2 (hb h hh))
  refine ⟨t.sup id, fun h hh => ?_⟩
  obtain ⟨i, hi, hhi⟩ := Set.mem_iUnion₂.1 (ht hh)
  exact hmono i _ (Finset.le_sup (f := id) hi) h hhi

end AffineCurveCorrespondences
end G
end PadicSections
