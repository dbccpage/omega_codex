import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.MultiplicationByL
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum

namespace PadicSections
namespace G

variable {l c : ℕ} {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}

abbrev continuousZModChar (H : Subgroup G) (n : ℕ) : Type :=
  {f : H →* Multiplicative (ZMod n) // IsOpen ((f.ker : Subgroup H) : Set H)}

theorem ker_le_ker_comp₂ {M N : Type} [Monoid M] [Monoid N] (φ : M →* N) (f : H →* M) :
    f.ker ≤ (φ.comp f).ker := by
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  simp [hx]

noncomputable def divPrimeValue (hd : l ∣ l ^ (c + 1)) (e : H →* Multiplicative (ZMod (l ^ (c + 1))))
    (he : ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (e x)) = 0) (x : H) : ZMod (l ^ c) :=
  Classical.choose ((zmodMulPrime_range c hd _).mp (he x))

theorem divPrimeValue_spec (hd : l ∣ l ^ (c + 1)) (e : H →* Multiplicative (ZMod (l ^ (c + 1))))
    (he : ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (e x)) = 0) (x : H) :
    zmodMulPrime l c (divPrimeValue hd e he x) = Multiplicative.toAdd (e x) :=
  Classical.choose_spec ((zmodMulPrime_range c hd _).mp (he x))

noncomputable def characterDivPrime (hl : l.Prime) (hd : l ∣ l ^ (c + 1))
    (e : H →* Multiplicative (ZMod (l ^ (c + 1))))
    (he : ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (e x)) = 0) :
    H →* Multiplicative (ZMod (l ^ c)) where
  toFun x := Multiplicative.ofAdd (divPrimeValue hd e he x)
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    apply zmodMulPrime_inj hl c
    rw [divPrimeValue_spec, map_zero, map_one, toAdd_one]
  map_mul' a b := by
    rw [← ofAdd_add]
    congr 1
    apply zmodMulPrime_inj hl c
    rw [map_add, divPrimeValue_spec, divPrimeValue_spec, divPrimeValue_spec, map_mul, toAdd_mul]

theorem characterDivPrime_spec (hl : l.Prime) (hd : l ∣ l ^ (c + 1))
    (e : H →* Multiplicative (ZMod (l ^ (c + 1))))
    (he : ∀ x, ZMod.castHom hd (ZMod l) (Multiplicative.toAdd (e x)) = 0) (x : H) :
    zmodMulPrime l c (Multiplicative.toAdd (characterDivPrime hl hd e he x)) =
      Multiplicative.toAdd (e x) :=
  divPrimeValue_spec hd e he x

end G
end PadicSections
