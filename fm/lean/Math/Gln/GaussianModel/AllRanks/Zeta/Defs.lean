import Gln.GaussianModel.AllRanks.Chart.Admissible
import Gln.GaussianModel.AllRanks.Zeta.Root

noncomputable section

namespace Grand.Zeta

open 𝔸 Matrix
open scoped ComplexConjugate

structure Datum (n : ℕ) [HasField n] (s : ℂ) (o N : ℕ) (ℓ : Fin 2 → ℕ) extends Root n s o where
  test : Test (Fin n × Fin (frank n)) ℂ
  level : test.level ∣ N
  admissible : Tube.Admissible ℓ test

structure Zero (n : ℕ) [HasField n] where
  s : ℂ
  lower : (frank n - 1) / 2 < s.re
  upper : s.re < frank n / 2
  o : ℕ
  N : ℕ
  ne_zero : N ≠ 0
  ℓ : Fin 2 → ℕ
  prime (i) : (ℓ i).Prime
  ne : ℓ 0 ≠ ℓ 1
  dvd (i) : ℓ i ∣ N
  first : Datum n s o N ℓ
  second : Datum n s o N ℓ
  label_ne : ∃ g ∈ linearGL n, first.label first.test g.1 ≠ 0
  label_dual : ∀ g ∈ linearGL n, second.label second.test (inverseTransposeOverField g).1 = (absDet g ^ (2 * s.re) : ℝ) * conj (first.label first.test g.1)

end Grand.Zeta
