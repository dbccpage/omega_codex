import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.Statements

namespace PadicSections
namespace G

open PadicSections.B
open Classical

noncomputable def frobeniusTwistedProduct {A ι : Type} [CommRing A] [Fintype ι] (M : Matrix ι ι A) (q : ℕ) : Matrix ι ι A :=
  ((List.range (Fintype.card ι)).map (fun i => M.map (· ^ q ^ i))).prod

abbrev PoleBasisIndex (B m : ℕ) (n : Fin m → ℤ) (j : ℤ) : Type :=
  {x : Fin B × Fin m // 1 ≤ (x.1 : ℕ) ∧ (m : ℤ) * (x.1 : ℕ) - n x.2 < j}

noncomputable def semilinearMulMatrix {A : Type} [CommRing A] (B m : ℕ) (n : Fin m → ℤ) (j : ℤ) (q : ℕ)
    (P : Fin m → Fin m → Polynomial A) : Matrix (PoleBasisIndex B m n j) (PoleBasisIndex B m n j) A :=
  fun r s => if (r.1.1 : ℕ) ≤ (s.1.1 : ℕ) * q then (P s.1.2 r.1.2).coeff ((s.1.1 : ℕ) * q - (r.1.1 : ℕ)) else 0

def SemilinearMatrixMapRingHom : Prop := ∀ (A A' : Type) [CommRing A] [CommRing A'] (g : A →+* A') (B m : ℕ) (n : Fin m → ℤ)
  (j : ℤ) (q : ℕ) (P : Fin m → Fin m → Polynomial A),
  (semilinearMulMatrix B m n j q P).map g = semilinearMulMatrix B m n j q (fun i i' => (P i i').map g) ∧
  ∀ M : Matrix (PoleBasisIndex B m n j) (PoleBasisIndex B m n j) A, (frobeniusTwistedProduct M q).map g = frobeniusTwistedProduct (M.map g) q

def RankEqTwistedProductRank : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L),
  IsStableRankSetting k L p al {c} →
  ∀ (t : L) (m B : ℕ) (y : Fin m → L) (n : Fin m → ℤ) (j h : ℤ) (H : L) (P : Fin m → Fin m → Polynomial k),
  1 ≤ m → t ∈ regularOffPlace c → HasPoleOrderAt c t m →
  (∀ i, y i ∈ regularOffPlace c ∧ y i ≠ 0 ∧ HasPoleOrderAt c (y i) (n i)) → Function.Injective (fun i => (n i : ZMod m)) →
  (∀ z ∈ regularOffPlace c, ∃ p' : Fin m → Polynomial k, z = ∑ i, Polynomial.aeval t (p' i) * y i) →
  1 ≤ j → (∀ i, j ≤ (m : ℤ) * B - n i) →
  H ∈ regularOffPlace c → H ≠ 0 → HasPoleOrderAt c H h → h < ((p ^ al - 1 : ℕ) : ℤ) * j →
  (∀ i', H * y i' ^ (p ^ al) = ∑ i'', Polynomial.aeval t (P i' i'') * y i'') →
  IsFunctionStableRank c (p ^ al) H (frobeniusTwistedProduct (semilinearMulMatrix B m n j (p ^ al) P) (p ^ al)).rank

end G
end PadicSections
