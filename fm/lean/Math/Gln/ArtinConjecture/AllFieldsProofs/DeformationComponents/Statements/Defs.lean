import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPathDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

section
variable {𝒦 : PField p} {n : ℕ}

open Classical in
def toL (V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)) : PadicHodge.LRep p (n + 1) := fun g =>
  if h : g ∈ 𝒦.fixingSubgroup then
    if hu : IsUnit (V ⟨g, h⟩).det then Matrix.GeneralLinearGroup.mk'' (V ⟨g, h⟩) hu else 1
  else 1

def pt {E : PField p} {B : Dom E} {G : Type} (ρ : G → Mat n B) (b : B.Pt) : G → Mat n (PadicAlgCl p) :=
  fun s => (ρ s).map b.f

variable (𝒦) in
def Roots (V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)) (α : Fin (n + 1) → PadicAlgCl p) : Prop :=
  ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (toL V) (resDeg 𝒦) A ∧ A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i))
end

structure IsMap {E : PField p} {B B' : Dom E} (f : B →+* B') : Prop where
  lin : ∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap _ B' a
  loc : IsLocalHom f

structure IsFamMap (C : Const p) {𝒦 : PField p} {E : PField p} {I : Type} {B B' : Dom E} (f : B →+* B')
    (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B.Pt → PadicAlgCl p)
    (w' : B') (ρ' : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B') (z' : I → Fin C.N → B'.Pt → PadicAlgCl p) : Prop
    extends IsMap f where
  w : f w = w'
  rep : ∀ u s, (ρ u s).map f = ρ' u s
  mark : ∀ u i (b' : B'.Pt) (b : B.Pt), b.f = b'.f.comp f → z' u i b' = z u i b

section
variable {E : PField p} {B : Dom E}
def ptAlg (b : B.Pt) : B →ₐ[IntegerSubring₂ E] PadicAlgCl p where
  toRingHom := b.f
  commutes' a := b.lin a
def bar (b : B.Pt) : PadicAlgCl p ⊗[IntegerSubring₂ E] B →ₐ[PadicAlgCl p] PadicAlgCl p :=
  Algebra.TensorProduct.lift (AlgHom.id (PadicAlgCl p) (PadicAlgCl p)) (ptAlg b) fun _ _ => Commute.all _ _
variable (B) in
def GeomIrr : Prop := ∀ c d : PadicAlgCl p ⊗[IntegerSubring₂ E] B, (∀ b : B.Pt, bar b c * bar b d = 0) →
  (∀ b : B.Pt, bar b c = 0) ∨ ∀ b : B.Pt, bar b d = 0
end

structure IsComp (𝒦 : PField p) {n : ℕ} (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) {E : PField p} (X : Dom E)
    (ρ : 𝒦.fixingSubgroup → Mat n X) : Prop where
  lift : IsLift ρ
  crys : ∀ x : X.Pt, IsCrys 𝒦 m (toL (pt ρ x))
  geo : GeomIrr X
  gen : ∀ (a : X) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : X | ∃ s i j, c = ρ s i j},
    a - q ∈ IsLocalRing.maximalIdeal X ^ k
  max : ∀ E' ≥ E, ∀ (B : Dom E') (ρ' : 𝒦.fixingSubgroup → Mat n B), IsLift ρ' →
    (∀ b : B.Pt, IsCrys 𝒦 m (toL (pt ρ' b))) → (∃ (b : B.Pt) (x : X.Pt), pt ρ' b = pt ρ x) →
    ∀ b : B.Pt, ∃ x : X.Pt, pt ρ' b = pt ρ x

def rsize (C : Const p) (𝒦 : PField p) (w : ℕ) (a : PadicAlgCl p) : ℝ :=
  ‖a‖ / (p : ℝ) ^ ((resDeg 𝒦 : ℤ) * (C.h 0 + ((w / 2 : ℕ) : ℤ)))

def FrobPoly (C : Const p) (𝒦 : PField p) {E : PField p} {X : Dom E} (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X)
    (P : Polynomial X) (k : ℕ) : Prop :=
  P.Monic ∧ P.natDegree = C.N ∧ ∀ x : X.Pt, ∃ α, Roots 𝒦 (pt ρ x) α ∧
    P.map x.f = ∏ i, (Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ k * α i))

section S
variable (C : Const p) (𝒦 : PField p) {E : PField p} (ϖ : IntegerSubring₂ E) {I : Type} (B : Dom E)

def piM : Ideal B := Ideal.span {algebraMap (IntegerSubring₂ E) B ϖ} * IsLocalRing.maximalIdeal B

def TopGen (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B) : Prop :=
  ∀ (a : B) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : B | algebraMap (IntegerSubring₂ E) B ϖ * c = w ∨
      (∃ u i, algebraMap (IntegerSubring₂ E) B ϖ * c = z u i - 1) ∨ (∃ u s i j, algebraMap (IntegerSubring₂ E) B ϖ * c = (ρ u s - 1) i j)},
    a - q ∈ IsLocalRing.maximalIdeal B ^ k

structure DilationQuotientFamily (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B) : Prop where
  lift : ∀ u, IsLift (ρ u)
  hw : w ∈ piM ϖ B
  hz : ∀ u i, z u i - 1 ∈ piM ϖ B
  hrep : ∀ u s i j, (ρ u s - 1) i j ∈ piM ϖ B
  gen : TopGen C 𝒦 ϖ B w ρ z

def psiRoots (w : ℕ) (z : Fin C.N → PadicAlgCl p) (i : Fin C.N) : PadicAlgCl p :=
  if i.val = 0 then (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ)))) * z (Fin.last _)
  else (p : PadicAlgCl p) ^ (-((resDeg 𝒦 : ℤ) * C.h ⟨i.val - 1, by omega⟩)) * z ⟨i.val - 1, by omega⟩

variable {C 𝒦 B}
def CrysPt (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B) (b : B.Pt) : Prop :=
  ∃ w' : ℕ, b.f w = w' ∧ (p ^ 2 - 1) ∣ w' ∧ (w' = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < w') ∧
    ∀ u, IsCrys 𝒦 (hodge C w') (toL (pt (ρ u) b)) ∧ Roots 𝒦 (pt (ρ u) b) (psiRoots C 𝒦 w' fun i => b.f (z u i))

def IsCrysFam (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B) : Prop :=
  B.Dense (CrysPt w ρ z)

def crystallineFamilyDimension (C : Const p) (𝒦 : PField p) (I : Type) [Finite I] : ℕ :=
  Nat.card I * (C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2))

def Through (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B) (w₀ : PadicAlgCl p)
    (V : I → 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) (z₀ : I → Fin C.N → PadicAlgCl p) : Prop :=
  ∃ b : B.Pt, b.f w = w₀ ∧ (fun u => pt (ρ u) b) = V ∧ ∀ u i, b.f (z u i) = z₀ u i
end S

def UnramifiedQuadraticBase (C : Const p) : PField p := IntermediateField.adjoin ℚ_[p] {C.B.j C.B.root}

def Hsum (C : Const p) (w : ℕ) (i : ℕ) : ℤ := (if i = 0 then 0 else (w : ℤ)) + 2 * ∑ l : Fin C.N with l.val < i, C.h l

def TwoPow (K L : PField p) : Prop :=
  K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧ ∃ k : ℕ, Module.finrank ℚ_[p] L = 2 ^ k * Module.finrank ℚ_[p] K

def ContainsCompanionCrystallineReps (C : Const p) (𝒦 : PField p) (w : ℕ) {E : PField p} {X : Dom E} (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) : Prop :=
  ∀ (E' : PField p) (a : Fin C.N → PadicAlgCl p), FiniteDimensional ℚ_[p] E' → UnramifiedQuadraticBase C ≤ E' →
    resDeg E' = resDeg (UnramifiedQuadraticBase C) → (∀ i, a i ∈ E' ∧ ‖a i‖ ≤ 1) → ‖a (Fin.last _)‖ = 1 → (∀ i ≠ Fin.last _, ‖a i‖ < 1) →
    ∀ β : Fin C.N → PadicAlgCl p, ∏ i, (Polynomial.X - Polynomial.C (β i)) =
        Polynomial.X ^ C.N - ∑ i : Fin C.N, Polynomial.C (a i * (p : PadicAlgCl p) ^ (-Hsum C w (i.val + 1))) *
          Polynomial.X ^ (C.N - (i.val + 1)) →
      ∃ x : X.Pt, (∃ L : PField p, TwoPow (E ⊔ E') L ∧ ∀ c, x.f c ∈ L) ∧ Roots 𝒦 (pt ρ x) fun i => β i ^ (resDeg 𝒦 / 2)

end ArtinAllFieldsProofs.CrystallinePath
