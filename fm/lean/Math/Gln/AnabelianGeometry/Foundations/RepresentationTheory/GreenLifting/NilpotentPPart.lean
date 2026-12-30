import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace GroupElementPrimePart

section PiPart

variable {ι : Type} [DecidableEq ι] {M : ι → Type} [∀ i, Group (M i)]

def kill (i : ι) : (∀ j, M j) →* (∀ j, M j) where
  toFun x j := if j = i then 1 else x j
  map_one' := by funext j; split_ifs <;> rfl
  map_mul' x y := by
    funext j
    simp only [Pi.mul_apply]
    split_ifs <;> simp

def keep (i : ι) (x : ∀ j, M j) : ∀ j, M j := fun j => if j = i then x j else 1

theorem kill_mul_keep (i : ι) (x : ∀ j, M j) : kill i x * keep i x = x := by
  funext j
  simp only [kill, keep, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply]
  split_ifs <;> simp

theorem commute_kill_keep (i : ι) (x : ∀ j, M j) : Commute (kill i x) (keep i x) := by
  show kill i x * keep i x = keep i x * kill i x
  funext j
  simp only [kill, keep, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply]
  split_ifs <;> simp

theorem keep_pow (i : ι) (x : ∀ j, M j) (N : ℕ) (h : x i ^ N = 1) : keep i x ^ N = 1 := by
  funext j
  simp only [Pi.pow_apply, keep, Pi.one_apply]
  split_ifs with hj
  · subst hj; exact h
  · exact one_pow N

end PiPart

theorem exists_partAwayFromIdempotent {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (p : ℕ)
    [hp : Fact p.Prime] (hdvd : p ∣ Nat.card G) :
    ∃ (φ : G →* G) (N : ℕ), φ.range ≠ ⊤ ∧
      ∀ g : G, ∃ z : G, g = φ g * z ∧ Commute (φ g) z ∧ z ^ (p ^ N) = 1 := by
  classical
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 5).mp ‹Group.IsNilpotent G›
  have hmem : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, Nat.card_pos.ne'⟩
  let i : (Nat.card G).primeFactors := ⟨p, hmem⟩
  let φ : G →* G := (e.toMonoidHom.comp (kill i)).comp e.symm.toMonoidHom
  refine ⟨φ, (Nat.card G).factorization p, ?_, ?_⟩
  · have hpos : 0 < (Nat.card G).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp.out Nat.card_pos.ne' hdvd
    let P0 : Sylow p G := default
    have h1 : 1 < Nat.card P0 := by
      rw [Sylow.card_eq_multiplicity]
      exact Nat.one_lt_pow hpos.ne' hp.out.one_lt
    have : Nontrivial P0 := Finite.one_lt_card_iff_nontrivial.mp h1
    have : Nontrivial (∀ P : Sylow p G, ↥P) := Pi.nontrivial_at P0
    obtain ⟨y, hy⟩ := exists_ne (1 : ∀ P : Sylow p G, ↥P)
    intro htop
    have hmemR : e (Pi.mulSingle i y) ∈ φ.range := htop ▸ Subgroup.mem_top _
    obtain ⟨g', hg'⟩ := hmemR
    have h2 := congrArg (fun w => e.symm w i) hg'
    simp [φ, kill] at h2
    exact hy h2.symm
  · intro g
    refine ⟨e (keep i (e.symm g)), ?_, ?_, ?_⟩
    · have h3 := congrArg e (kill_mul_keep i (e.symm g))
      rw [map_mul, e.apply_symm_apply] at h3
      exact h3.symm
    · exact (commute_kill_keep i (e.symm g)).map e
    · rw [← map_pow, keep_pow, map_one]
      funext P
      show (e.symm g i P) ^ (p ^ (Nat.card G).factorization p) = 1
      rw [← Sylow.card_eq_multiplicity P]
      exact pow_card_eq_one'

end GroupElementPrimePart
end G
end PadicSections
