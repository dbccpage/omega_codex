import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.ConstantFieldDegree

noncomputable section

namespace PadicSections
namespace G
namespace LabelledCurveModuli

open B HR

theorem openSubgroupActsOnConstants_holds : OpenSubgroupActsOnConstants := by
  intro p ka K _ _ _ _ _ hp hFF H hHo
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : ExpChar (HE.Cl K) p := ExpChar.prime hp
  obtain ⟨M, hMfin, hMU⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) (H : Set (HE.GK K))).1
    (hHo.mem_nhds H.one_mem)
  have := hMfin
  have hMH : ∀ t ∈ M.fixingSubgroup, t ∈ H := fun t ht => hMU ht
  obtain ⟨d0, hd0, hd⟩ := constantsAreFrobeniusRoots_holds p ka K hFF M inferInstance
  obtain ⟨dg, hdg, -⟩ := constantDegreeExists_holds p K
  have key := key_constant_field_degree H M hMH d0 hd0 hd dg hdg
  obtain ⟨g0, hg0M, hg0⟩ := constant_field_degree_on_fixingSubgroup frobeniusPowerLifts_holds profiniteDegreeOfLevels_holds absoluteGaloisCompact_holds M d0 hd
    (ProfiniteInteger.ofNat d0) (fun n => ⟨1, by simp [ProfiniteInteger.ofNat, ZMod.val_natCast]⟩)
  have hg0q : ∀ x ∈ HE.kSet (K := K) p, g0 x = x ^ (p ^ d0) := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := hx
    rw [hg0 ⟨n, hn⟩ x ⟨n, hn, hxn⟩ hxn]
    show x ^ (p ^ ((d0 : ZMod n)).val) = _
    rw [ZMod.val_natCast, ← pow_pow_eq_pow_pow_mod₅ hxn]
  classical
  let S : ℕ → Prop := fun j => ∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ j)
  have hex : ∃ j, 1 ≤ j ∧ S j := ⟨d0, hd0, g0, hMH g0 hg0M, hg0q⟩
  have hf : 1 ≤ Nat.find hex ∧ S (Nat.find hex) := Nat.find_spec hex
  have hdiv : ∀ j, S j → Nat.find hex ∣ j := by
    intro j hj
    have hm := frobenius_on_constants_mod H (Nat.find hex) j hf.2 hj
    have hlt : j % Nat.find hex < Nat.find hex := Nat.mod_lt _ (by omega)
    have hn := Nat.find_min hex hlt
    have h0 : j % Nat.find hex = 0 := by
      by_contra hne
      exact hn ⟨by omega, hm⟩
    exact Nat.dvd_of_mod_eq_zero h0
  refine ⟨Nat.find hex, hf.1, fun s hs x _ hxf => ?_, hf.2⟩
  obtain ⟨g, hg, i, hgi, hsi⟩ := key s hs
  obtain ⟨k, hk⟩ := hdiv d0 ⟨g0, hMH g0 hg0M, hg0q⟩
  obtain ⟨k', hk'⟩ := hdiv i ⟨g, hg, hgi⟩
  have hxd : x ^ (p ^ d0) = x := by
    rw [pow_pow_eq_pow_pow_mod₅ hxf, hk, Nat.mul_mod_right, pow_zero, pow_one]
  rw [hsi x hxd, pow_pow_eq_pow_pow_mod₅ hxf, hk', Nat.mul_mod_right, pow_zero, pow_one]

end LabelledCurveModuli
end G
end PadicSections
