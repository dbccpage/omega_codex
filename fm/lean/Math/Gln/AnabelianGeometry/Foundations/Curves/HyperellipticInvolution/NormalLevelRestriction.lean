import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.KummerPrimaryComponent

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace FixedFieldRestriction

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

theorem ord_pow (l : ℕ) [hl : Fact l.Prime] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X)
    (J : Finset X) (a : ℕ) (ha : (Sab d ρ (J : Set X)).relIndex d.ker = l ^ a)
    (hn : (Sab d ρ (J : Set X)).Normal) (χ : Sab d ρ (∅ : Set X) →* kˣ)
    (hχ : ∀ g : Sab d ρ (∅ : Set X), (g : G) ∈ Sab d ρ (J : Set X) → χ g = 1) :
    ∃ s : ℕ, orderOf χ = l ^ s := by
  have ha' : (Sab d ρ (J : Set X)).relIndex (Sab d ρ (∅ : Set X)) = l ^ a := by
    rw [PrimaryKummerClasses.stabilizer_empty_eq_ker]; exact ha
  have : ((Sab d ρ (J : Set X)).subgroupOf (Sab d ρ (∅ : Set X))).Normal := hn.subgroupOf _
  have hp : χ ^ (l ^ a) = 1 := by
    refine MonoidHom.ext fun g => ?_
    rw [MonoidHom.pow_apply, ← map_pow, MonoidHom.one_apply]
    apply hχ
    have := Subgroup.pow_index_mem ((Sab d ρ (J : Set X)).subgroupOf (Sab d ρ (∅ : Set X))) g
    rw [← Subgroup.relIndex, ha'] at this
    exact Subgroup.mem_subgroupOf.1 this
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hl.out).1 (orderOf_dvd_of_pow_eq_one hp)
  exact ⟨s, hs⟩

theorem map_mem_fixedField_of_normal (ρ : G →* RingAut X) (N : Subgroup G) (hn : N.Normal) (g : G) (z : X)
    (hz : z ∈ Fxd ρ N) : ρ g z ∈ Fxd ρ N := by
  intro h hh
  have h1 : g⁻¹ * h * g ∈ N := by simpa using hn.conj_mem h hh g⁻¹
  have h2 := hz _ h1
  have e : ρ h (ρ g z) = ρ g (ρ (g⁻¹ * h * g) z) := by
    change (ρ h * ρ g) z = (ρ g * ρ (g⁻¹ * h * g)) z
    rw [← map_mul, ← map_mul]
    congr 2
    group
  rw [e, h2]

def res (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X)
    (hρ : ∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c))
    (N : Subgroup G) (hn : N.Normal) (hfx : (fx k ρ N : Set X) = Fxd ρ N) (g : G)
    (hg : g ∈ d.ker) : fx k ρ N ≃ₐ[k] fx k ρ N where
  toFun z := ⟨ρ g z, by
    have : (z : X) ∈ (fx k ρ N : Set X) := z.2
    rw [hfx] at this
    change ρ g z ∈ (fx k ρ N : Set X)
    rw [hfx]; exact map_mem_fixedField_of_normal ρ N hn g z this⟩
  invFun z := ⟨ρ g⁻¹ z, by
    have : (z : X) ∈ (fx k ρ N : Set X) := z.2
    rw [hfx] at this
    change ρ g⁻¹ z ∈ (fx k ρ N : Set X)
    rw [hfx]; exact map_mem_fixedField_of_normal ρ N hn g⁻¹ z this⟩
  left_inv z := by
    apply Subtype.ext
    change (ρ g⁻¹ * ρ g) z = z
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv z := by
    apply Subtype.ext
    change (ρ g * ρ g⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  map_mul' x y := by
    apply Subtype.ext
    simp
  map_add' x y := by
    apply Subtype.ext
    simp
  commutes' c := by
    apply Subtype.ext
    change ρ g (algebraMap k X c) = algebraMap k X c
    rw [hρ, MonoidHom.mem_ker.1 hg]; rfl

theorem res_apply (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X)
    (hρ : ∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c))
    (N : Subgroup G) (hn : N.Normal) (hfx : (fx k ρ N : Set X) = Fxd ρ N) (g : G)
    (hg : g ∈ d.ker) (z : fx k ρ N) : ((res d ρ hρ N hn hfx g hg z : fx k ρ N) : X) = ρ g z := rfl

end FixedFieldRestriction

end PadicSections.G.Mv
