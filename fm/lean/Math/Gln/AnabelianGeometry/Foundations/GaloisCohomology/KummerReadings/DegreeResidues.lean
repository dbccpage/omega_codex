import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes

noncomputable section

namespace PadicSections
namespace G

open HE

def degreeResidueHom {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) (hd : IsProfiniteDegree deg)
    (n : ℕ+) : G →* Multiplicative (ZMod n) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd ((deg g).1 n)) (fun g h => by
    show Multiplicative.ofAdd ((deg (g * h)).1 n) = _
    rw [(hd n).1 g h]; rfl)

theorem degreeResidueHom_apply {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger)
    (hd : IsProfiniteDegree deg) (n : ℕ+) (g : G) :
    Multiplicative.toAdd (degreeResidueHom deg hd n g) = (deg g).1 n := rfl

theorem degreeResidueHom_open {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger)
    (hd : IsProfiniteDegree deg) (n : ℕ+) : IsOpen ((degreeResidueHom deg hd n).ker : Set G) := by
  have : ((degreeResidueHom deg hd n).ker : Set G) = {g | (deg g).1 n = 0} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_setOf_eq]
    constructor
    · intro h; have := congrArg Multiplicative.toAdd h; exact this
    · intro h; exact congrArg Multiplicative.ofAdd h
  rw [this]; exact (hd n).2

theorem map_eq_one_of_isProRElement_coprime {G' : Type} [Group G'] [TopologicalSpace G'] {n : ℕ+} (r : ℕ)
    (φ : G' →* Multiplicative (ZMod n)) (hker : IsOpen (φ.ker : Set G')) (y : G')
    (hy : IsProRElement r y) (hcop : Nat.Coprime r n) : φ y = 1 := by
  obtain ⟨k, hk⟩ := hy φ.ker ⟨hker, inferInstance⟩
  rw [MonoidHom.mem_ker, map_pow] at hk
  have h2 : ((r ^ k : ℕ) : ZMod n) * Multiplicative.toAdd (φ y) = 0 := by
    have := congrArg Multiplicative.toAdd hk
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at this
    exact this
  have hu : IsUnit ((r ^ k : ℕ) : ZMod n) :=
    (ZMod.unitOfCoprime (r ^ k) (Nat.Coprime.pow_left k hcop)).isUnit
  have := (hu.mul_right_eq_zero).1 h2
  exact congrArg Multiplicative.ofAdd this

theorem coprime_totient_prime_pow (l r b : ℕ) (hl : l.Prime) (hr : r.Prime) (hrl : l < r) (hb : 1 ≤ b) :
    Nat.Coprime r (Nat.totient (l ^ b)) := by
  rw [Nat.Prime.coprime_iff_not_dvd hr, Nat.totient_prime_pow hl (by omega)]
  intro h
  rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
  · have := (Nat.prime_dvd_prime_iff_eq hr hl).1 (hr.dvd_of_dvd_pow h1)
    omega
  · have := Nat.le_of_dvd (by have := hl.two_le; omega) h1
    omega

variable {K : Type} [Field K] {p l : ℕ} [hp : Fact p.Prime] {D : Datum K}

theorem mem_galoisSubgroup_of_degree_totient_eq_zero (hl : l.Prime) (hpl : p ≠ l) (m b : ℕ) (hb : 1 ≤ b) (y : GK K)
    (hyK : y ∈ (D.Km m).fixingSubgroup) (a : ProfiniteInteger) (ha : CDegIs p y a)
    (hkill : a.1 ⟨Nat.totient (l ^ b), Nat.totient_pos.2 (pow_pos hl.pos b)⟩ = 0) :
    y ∈ GLa l D m b := by
  rw [mem_levelGroup_iff_mem_fixingSubgroup, mem_fixingSubgroup_iff]
  intro z hz
  rcases hz with hz | hz
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hyK z hz
  · obtain ⟨h1, h2⟩ := pow_pow_totient_prime_pow_eq_self p l b hp.out hl hpl hb z hz
    have hks : z ∈ kSet (K := K) p := ⟨_, h1, h2⟩
    have := ha ⟨Nat.totient (l ^ b), Nat.totient_pos.2 (pow_pos hl.pos b)⟩ z hks h2
    rw [hkill, ZMod.val_zero, pow_zero, pow_one] at this
    exact this

end G
end PadicSections
