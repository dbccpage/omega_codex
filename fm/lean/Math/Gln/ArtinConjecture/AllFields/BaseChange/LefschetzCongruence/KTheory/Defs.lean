import Mathlib
noncomputable section
namespace ArtinAllFields.ComplexKTheory
open CategoryTheory Matrix
open scoped Kronecker TensorProduct

section Ring
variable (R : Type) {S : Type} [CommRing R] [CommRing S]

structure Idem where
  n : ℕ
  e : Matrix (Fin n) (Fin n) R
  idem : e * e = e

open FreeCommRing in
inductive Rel : FreeCommRing (Idem R) → Prop
  | iso (P Q : Idem R) (a : Matrix (Fin P.n) (Fin Q.n) R) (b : Matrix (Fin Q.n) (Fin P.n) R) :
    a * b = P.e → b * a = Q.e → Rel (of P - of Q)
  | add (P Q T : Idem R) (ε : Fin T.n ≃ Fin P.n ⊕ Fin Q.n) :
    T.e = (fromBlocks P.e 0 0 Q.e).submatrix ε ε → Rel (of T - (of P + of Q))
  | mul (P Q T : Idem R) (ε : Fin T.n ≃ Fin P.n × Fin Q.n) : T.e = (P.e ⊗ₖ Q.e).submatrix ε ε → Rel (of T - of P * of Q)
  | one (P : Idem R) : P.n = 1 → P.e = 1 → Rel (of P - 1)

def K0 : Type := FreeCommRing (Idem R) ⧸ Ideal.span {x | Rel R x}

instance : CommRing (K0 R) := inferInstanceAs (CommRing (_ ⧸ _))

variable {R}

def cls {ι : Type} [Fintype ι] (e : Matrix ι ι R) (he : e * e = e) : K0 R :=
  Ideal.Quotient.mk _ (FreeCommRing.of ⟨_, e.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm, by simp [he]⟩)

abbrev Idem.map (f : R →+* S) (P : Idem R) : Idem S := ⟨P.n, P.e.map f, by rw [← Matrix.map_mul, P.idem]⟩

theorem Rel.map (f : R →+* S) {x} (h : Rel R x) : Rel S (FreeCommRing.map (Idem.map f) x) := by
  cases h with simp only [_root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_one, FreeCommRing.map_of]
  | iso P Q a b h h' => exact .iso (P.map f) (Q.map f) (a.map f) (b.map f) (by simp [← h]) (by simp [← h'])
  | add P Q T ε h => exact .add (P.map f) (Q.map f) (T.map f) ε (by simp [h, ← submatrix_map, fromBlocks_map])
  | mul P Q T ε h => exact .mul (P.map f) (Q.map f) (T.map f) ε (by ext; simp [h])
  | one P h h' => exact .one (P.map f) h (by simp [h'])

def K0.map (f : R →+* S) : K0 R →+* K0 S :=
  Ideal.quotientMap _ (FreeCommRing.map (Idem.map f)) (Ideal.span_le.2 fun _ h => Ideal.subset_span (Rel.map f h))

end Ring

section Top
variable (p : ℕ) [Fact p.Prime] (Γ : Type) {Γ' : Type} [Group Γ] [Group Γ'] (Y : Type) {Y' : Type} [TopologicalSpace Y]
  [TopologicalSpace Y']

abbrev K := K0 C(Y, ℂ)

abbrev PadicKTheory := ℤ_[p] ⊗[ℤ] K Y

structure Cocycle where
  ι : Type
  [fintype : Fintype ι]
  φ : ι → C(Y, ℝ)
  sum_sq : ∀ y, ∑ i, φ i y ^ 2 = 1
  z : ι → ι → Γ
  mul : ∀ y i j k, φ i y ≠ 0 → φ j y ≠ 0 → φ k y ≠ 0 → z i j * z j k = z i k

attribute [instance] Cocycle.fintype

variable {Γ Y}

def pull (f : C(Y', Y)) : K Y →+* K Y' := K0.map (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom

def padicPullback (f : C(Y', Y)) : PadicKTheory p Y →ₗ[ℤ_[p]] PadicKTheory p Y' := (pull f).toAddMonoidHom.toIntLinearMap.baseChange _

def Cocycle.map (s : Γ →* Γ') (c : Cocycle Γ Y) : Cocycle Γ' Y :=
  { c with z := fun i j => s (c.z i j), mul := fun y i j k hi hj hk => by rw [← _root_.map_mul, c.mul y i j k hi hj hk] }

def Cocycle.IsPull (f : C(Y', Y)) (c' : Cocycle Γ Y') (c : Cocycle Γ Y) : Prop :=
  ∃ b : c'.ι → c.ι → Γ, ∀ y i' j' i j, c'.φ i' y ≠ 0 → c'.φ j' y ≠ 0 → c.φ i (f y) ≠ 0 → c.φ j (f y) ≠ 0 →
    c'.z i' j' * b j' j = b i' i * c.z i j

def Cocycle.matrix (c : Cocycle Γ Y) (χ : Γ →* ℂ) : Matrix c.ι c.ι C(Y, ℂ) :=
  Matrix.of fun i j => ⟨fun y => (c.φ i y : ℂ) * c.φ j y * χ (c.z i j), by fun_prop⟩

theorem Cocycle.matrix_idem (c : Cocycle Γ Y) (χ : Γ →* ℂ) : c.matrix χ * c.matrix χ = c.matrix χ := by
  ext i k y
  have h : ∑ j, (c.φ j y : ℂ) ^ 2 = 1 := by exact_mod_cast c.sum_sq y
  rw [← one_mul (c.matrix χ i k y), ← h, Finset.sum_mul, Matrix.mul_apply, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : c.φ i y = 0; · simp [matrix, hi]
  by_cases hj : c.φ j y = 0; · simp [matrix, hj]
  by_cases hk : c.φ k y = 0; · simp [matrix, hk]
  simp [matrix, ← c.mul y i j k hi hj hk]; ring

def Cocycle.line (c : Cocycle Γ Y) (χ : Γ →* ℂ) : K Y := cls _ (c.matrix_idem χ)

variable (Γ) in
structure CharClass where
  val : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y], Cocycle Γ Y → PadicKTheory p Y
  natural : ∀ {Y Y' : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Y'] [CompactSpace Y'] [T2Space Y']
    (f : C(Y', Y)) (c' : Cocycle Γ Y') (c : Cocycle Γ Y), c'.IsPull f c → padicPullback p f (val c) = val c'

abbrev FinSub (Z : SSet.{0}) := {A : Z.Subcomplex // SSet.Finite A.toSSet}

def PadicCompletedKTheory (Z : SSet.{0}) : Submodule ℤ_[p] (∀ A : FinSub Z, PadicKTheory p (SSet.toTop.obj A.1.toSSet)) :=
  ⨅ (A : FinSub Z) (A' : FinSub Z) (h : A.1 ≤ A'.1),
    LinearMap.eqLocus (padicPullback p (SSet.toTop.map (SSet.Subcomplex.homOfLE h)).hom ∘ₗ LinearMap.proj A') (LinearMap.proj A)

def PadicCompletedKTheory.IsPull {Z Z' : SSet.{0}} (f : Z' ⟶ Z) (x' : PadicCompletedKTheory p Z') (x : PadicCompletedKTheory p Z) : Prop :=
  ∀ (A' : FinSub Z') (A : FinSub Z) (u : A'.1.toSSet ⟶ A.1.toSSet), u ≫ A.1.ι = A'.1.ι ≫ f →
    padicPullback p (SSet.toTop.map u).hom (x.1 A) = x'.1 A'

end Top

abbrev ComplexProjectiveSpace (ι : Type) [Fintype ι] := {e : Matrix ι ι ℂ // e * e = e ∧ eᴴ = e ∧ e.trace = 1}

def hopf (ι : Type) [Fintype ι] : K (ComplexProjectiveSpace ι) :=
  cls (Matrix.of fun i j => ⟨fun e => e.1 i j, continuous_subtype_val.matrix_elem i j⟩) (by
    ext i j e; simpa [Matrix.mul_apply] using congrFun₂ e.2.1 i j)

end ArtinAllFields.ComplexKTheory
