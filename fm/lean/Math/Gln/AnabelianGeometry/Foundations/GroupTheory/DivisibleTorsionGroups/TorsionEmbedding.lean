import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.DivisibleTorsionGroups.PruferInjective

noncomputable section

namespace PadicSections
namespace G

def zmodToPrufer (l : ℕ) [Fact l.Prime] : ZMod l →+ PadicQuotientInt l :=
  ZMod.lift l ⟨zmultiplesHom (PadicQuotientInt l) (pruferInvPrime l), by
    rw [zmultiplesHom_apply]; exact prime_smul_pruferInvPrime l⟩

theorem zmodToPrufer_intCast (l : ℕ) [Fact l.Prime] (k : ℤ) :
    zmodToPrufer l (k : ZMod l) = k • pruferInvPrime l := by
  rw [zmodToPrufer, ZMod.lift_coe, zmultiplesHom_apply]

theorem zmodToPrufer_injective (l : ℕ) [Fact l.Prime] : Function.Injective (zmodToPrufer l) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [zmodToPrufer_intCast] at ha
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k l).2 (dvd_of_zsmul_pruferInvPrime_eq_zero l k ha)

theorem torsion_exists_zmodToPrufer_eq_of_nsmul_eq_zero (l : ℕ) [Fact l.Prime] (x : PadicQuotientInt l) (hx : l • x = 0) :
    ∃ a : ZMod l, zmodToPrufer l a = x := by
  obtain ⟨n, rfl⟩ := exists_eq_nsmul_pruferInvPrime l x hx
  refine ⟨((n : ℤ) : ZMod l), ?_⟩
  rw [zmodToPrufer_intCast, natCast_zsmul]

def zmodToPruferPi (l : ℕ) [Fact l.Prime] (r : ℕ) :
    (Fin r → ZMod l) →+ (Fin r → PadicQuotientInt l) :=
  AddMonoidHom.compLeft (zmodToPrufer l) (Fin r)

theorem zmodToPruferPi_apply (l : ℕ) [Fact l.Prime] (r : ℕ) (a : Fin r → ZMod l) (i : Fin r) :
    zmodToPruferPi l r a i = zmodToPrufer l (a i) := rfl

theorem zmodToPruferPi_inj (l : ℕ) [Fact l.Prime] (r : ℕ) :
    Function.Injective (zmodToPruferPi l r) := by
  intro a b h
  funext i
  apply zmodToPrufer_injective l
  rw [← zmodToPruferPi_apply, ← zmodToPruferPi_apply, h]

theorem zmodToPruferPi_tors (l : ℕ) [Fact l.Prime] (r : ℕ) (x : Fin r → PadicQuotientInt l)
    (hx : l • x = 0) : ∃ a, zmodToPruferPi l r a = x := by
  have h : ∀ i, ∃ a : ZMod l, zmodToPrufer l a = x i := fun i =>
    torsion_exists_zmodToPrufer_eq_of_nsmul_eq_zero l (x i) (by rw [← Pi.smul_apply, hx, Pi.zero_apply])
  choose a ha using h
  exact ⟨a, funext ha⟩

theorem zmodToPruferPi_prim (l : ℕ) [Fact l.Prime] (r : ℕ) (x : Fin r → PadicQuotientInt l) :
    ∃ c : ℕ, (l ^ c) • x = 0 := by
  choose c hc using fun i => padicQuotientInt_exists_pow_nsmul_eq_zero l (x i)
  refine ⟨∑ i, c i, funext fun i => ?_⟩
  have hle : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  rw [Pi.smul_apply, Pi.zero_apply, ← Nat.sub_add_cancel hle, pow_add, mul_smul, hc i, smul_zero]

end G
end PadicSections
