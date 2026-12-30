import Mathlib
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
abbrev WeightLattice (n : ℕ) := Fin n → ℤ
abbrev WeightLaurentPolynomials (n : ℕ) := AddMonoidAlgebra ℤ (WeightLattice n)
variable {n : ℕ}
def tm (η : WeightLattice n) : WeightLaurentPolynomials n := .single η 1
def mp (s : WeightLattice n →+ WeightLattice n) : WeightLaurentPolynomials n →+* WeightLaurentPolynomials n := AddMonoidAlgebra.mapDomainRingHom ℤ s
def bar : WeightLaurentPolynomials n →+* WeightLaurentPolynomials n := mp (-AddMonoidHom.id _)
structure ChamberGroup (n : ℕ) where
  W : Type
  [gr : Group W]
  [fi : Fintype W]
  [ac : DistribMulAction W (WeightLattice n)]
  fa : ∀ w : W, (∀ η : WeightLattice n, w • η = η) → w = 1
  J : Type
  [fj : Fintype J]
  l : J → WeightLattice n →+ ℤ
  dom : ∀ η : WeightLattice n, ∃ w : W, ∀ j (w' : W), l j (w' • w • η) ≤ l j (w • η)
  rho : ∃ ρ : WeightLattice n, ∀ ν : WeightLattice n, (∀ i, |ν i| ≤ 1) → ∀ j (w : W), l j (w • (ρ + ν)) ≤ l j (ρ + ν)
  bd : ∃ c : ℕ, ∀ (η : WeightLattice n) (a : ℕ), (∀ j, |l j η| ≤ a) ∨ (∀ j (w : W), l j (w • η) ≤ a) → ∀ i, |η i| ≤ c * a
attribute [instance] ChamberGroup.gr ChamberGroup.fi ChamberGroup.ac ChamberGroup.fj
namespace ChamberGroup
variable (y : ChamberGroup n)
def Dom (η : WeightLattice n) : Prop := ∀ j (w : y.W), y.l j (w • η) ≤ y.l j η
def act (w : y.W) : WeightLaurentPolynomials n →+* WeightLaurentPolynomials n := mp (DistribSMul.toAddMonoidHom _ w)
theorem act_act (w w' : y.W) (f : WeightLaurentPolynomials n) : y.act w (y.act w' f) = y.act (w * w') f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of η => simp [act, mp, mul_smul]
  | add a b p q => simp only [map_add, p, q]
  | smul r a p => simp only [map_zsmul, p]
def R0 : Subring (WeightLaurentPolynomials n) := ⨅ w, (y.act w).eqLocus (RingHom.id _)
theorem mem_invariants_iff {f} : f ∈ y.R0 ↔ ∀ w, y.act w f = f := by simp [R0, Subring.mem_iInf]
def tr (f : WeightLaurentPolynomials n) : y.R0 := ⟨∑ w, y.act w f, y.mem_invariants_iff.2 fun w => by simp only [map_sum, act_act]; exact Equiv.sum_comp (Equiv.mulLeft w) fun w => y.act w f⟩
end ChamberGroup
structure Dat (y : ChamberGroup n) where
  A : Type
  [cr : CommRing A]
  s : A →+* A
  E : Type
  b : Module.Basis E ℤ A
  o : E
  one : b o = 1
  pos : ∀ u v w, 0 ≤ b.repr (b u * b v) w
  du : ∀ u, ∃ v, s (b u) = b v
  ort : ∀ u v, b.repr (b u * s (b v)) o = if u = v then 1 else 0
  ι : y.R0 →+* A
  ιs : ∀ f g : y.R0, g.1 = bar f.1 → ι g = s (ι f)
  hP : ∀ f, 0 ≤ b.repr (ι (y.tr (f * bar f))) o
  hB : ∀ η v, b.repr (ι (y.tr (tm η)) * v * s (ι (y.tr (tm η)) * v)) o ≤ Fintype.card y.W ^ 2 * b.repr (v * s v) o
  S : Set (A →+* WeightLaurentPolynomials n)
  hF : ∀ Φ ∈ S, (∀ f, Φ (ι f) = f.1) ∧ ∀ u, Φ (b u) ≠ 0 ∧ ∀ η, 0 ≤ (Φ (b u)).coeff η
  inj : ∀ v, (∀ Φ ∈ S, Φ v = 0) → v = 0
  hT : ∀ η, y.Dom η → ∃ P P' : y.R0, y.tr (tm η) = P - P' ∧ 0 ≤ b.repr (ι P) ∧ 0 ≤ b.repr (ι P') ∧ ∀ ν, P.1.coeff ν ≠ 0 ∨ P'.1.coeff ν ≠ 0 → ∀ j, y.l j ν ≤ y.l j η
  gen : ∀ u, ∃ P : y.R0, 0 ≤ b.repr (ι P) ∧ b.repr (ι P) u ≠ 0
attribute [instance] Dat.cr
def Out (y : ChamberGroup n) (ε : y.R0 → ℤ) : Prop := ∃ (h : WeightLaurentPolynomials n) (V : Subgroup y.W), h ≠ 0 ∧ (∀ w ∈ V, y.act w (h * bar h) = h * bar h) ∧
  (∀ η, ∃ g : WeightLaurentPolynomials n, algebraMap _ (FractionRing (WeightLaurentPolynomials n)) g = ∑ w : V, algebraMap _ _ (y.act w (tm η)) / algebraMap _ _ (y.act w (bar h))) ∧
  ∀ f : y.R0, Nat.card V * ε f = (h * bar h * f.1).coeff 0
namespace Dat
variable {y : ChamberGroup n} (d : Dat y)
def ε (v : d.A) : ℤ := d.b.repr v d.o
def m (η : WeightLattice n) : d.A := d.ι (y.tr (tm η))
def IsChamberCharacterMap (G : d.A →+ WeightLaurentPolynomials n) : Prop := ∀ v η, (G v).coeff η = d.ε (v * d.s (d.m η))
def SpansOverInvariantFractions (B : Finset d.E) : Prop := d.o ∈ B ∧ ∀ v, ∃ (D : y.R0) (r : d.E → y.R0), D ≠ 0 ∧ d.ι D * v = ∑ u ∈ B, d.ι (r u) * d.b u
def IsClosedBlockSet (G : d.A →+ WeightLaurentPolynomials n) (B : Finset d.E) : Prop := ∃ C : ℕ, ∀ u, ∀ e ∈ B, ∀ e' ∈ B, ∀ η η', y.Dom η → y.Dom η' →
  (G (d.b u * d.s (d.b e))).coeff η ≠ 0 → (G (d.b u * d.s (d.b e'))).coeff η' ≠ 0 → ∀ i, |η i - η' i| ≤ C
def IsOrthonormalOnChamber (io : WeightLattice n → d.A) : Prop := ∀ η, y.Dom η → (∃ u, io η = d.b u ∨ io η = -d.b u) ∧ ∀ η', y.Dom η' → η ≠ η' → d.ε (io η * d.s (io η')) = 0
def IsChamberSection (J : WeightLaurentPolynomials n →+ d.A) (h : WeightLaurentPolynomials n) : Prop := (∀ (r : y.R0) f, J (r.1 * f) = d.ι r * J f) ∧ d.IsOrthonormalOnChamber (fun η => J (tm η)) ∧ ∀ f, d.ε (J f) = (h * f).coeff 0
end Dat
end UnramifiedPlaces.ChamberAlternants
