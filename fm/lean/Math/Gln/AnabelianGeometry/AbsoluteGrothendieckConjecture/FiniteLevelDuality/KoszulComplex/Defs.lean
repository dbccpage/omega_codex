import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Ext
variable {A : Type} [CommRing A] (t : ℕ)

def koszulSign₂ (B : Finset (Fin t)) (i : Fin t) : ℤ := (-1) ^ (B.filter (· < i)).card

def koszulWedgeOperator (i : Fin t) (u : Finset (Fin t) → A) : Finset (Fin t) → A :=
  fun B => if i ∈ B then (koszulSign₂ t B i : A) * u (B.erase i) else 0
end Ext

variable (t k : ℕ)

def KdK (u : Finset (Fin t) → KoszulGroupRing p t k) : Finset (Fin t) → KoszulGroupRing p t k :=
  fun B => ∑ i, KoszulGenerator p t k i * koszulWedgeOperator t i u B

abbrev KoszulMultiComplex := (Fin t → ℕ) → KoszulGroupRing p t k

def IsInKoszulDegree (n : ℕ) (f : KoszulMultiComplex p t k) : Prop := ∀ α : Fin t → ℕ, ∑ i, α i ≠ n → f α = 0

def koszulSign (α : Fin t → ℕ) (i : Fin t) : ℤ := (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), α l)

def kc (i : Fin t) (n : ℕ) : KoszulGroupRing p t k := if Even n then KoszulGenerator p t k i else KoszulNormElement p t k i

def KoszulDifferential₂ (f : KoszulMultiComplex p t k) : KoszulMultiComplex p t k := fun α =>
  ∑ i, if α i = 0 then 0 else
    (koszulSign t α i : KoszulGroupRing p t k) * kc p t k i (α i - 1) * f (Function.update α i (α i - 1))

def koszulSupport (α : Fin t → ℕ) : Finset (Fin t) := Finset.univ.filter (fun i => α i = 1)

def KoszulScalingMap (x u : Finset (Fin t) → KoszulGroupRing p t k) : KoszulMultiComplex p t k := fun α =>
  if ∀ i, α i ≤ 1 then x (koszulSupport t α) * u (koszulSupport t α) else 0

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
