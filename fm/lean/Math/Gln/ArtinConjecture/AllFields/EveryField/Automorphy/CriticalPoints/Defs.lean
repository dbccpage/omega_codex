import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

variable (O C) in
def Bounded : Prop := ∀ a : O, ‖algebraMap O C a‖ ≤ 1

variable (C) in
structure Over [Algebra (OO W) C] (𝔱 : ComplexChoices W D) : Prop where
  le : Bounded (OO W) C
  j : ∀ u a, algebraMap (OO W) C (Pat.ultraLimitHom W fun _ => 𝔱.j u a) = algebraMap (PadicAlgCl p) C a

def centre {U : Type} [CommRing U] [Algebra O U] {R : ArtinLocalAlgebra C} [Algebra O R] [IsScalarTower O C R] (y : U →ₐ[O] R) : U →ₐ[O] C := (R.r.restrictScalars O).comp y

section
variable {R : Type} (P : Blk D R) {u : DistinguishedWildPrimes D} (e : 𝒦.fixingSubgroup ≃ₜ* Dec u.1.1)
def repAt (s : 𝒦.fixingSubgroup) : Mat (2 * D.b) R := EveryFieldAutomorphy.side (P.c u) (e s)
def chrAt (s : 𝒦.fixingSubgroup) : Fin D.N → R := P.δ u (if up u.1.1 then e s else (e s)⁻¹)

variable (C) [CommRing R] [Algebra C R]
def DetAt : Prop := ∀ (s : L.Blk.weil 𝒦) (l : ℂ_[p]), ‖l‖ ≤ ‖(p : ℂ_[p])‖ → NormedSpace.exp l ^ (p ^ 2 - 1) = (EveryFieldAutomorphy.chi D.toConst s : ℂ_[p]) ^ (p ^ 2 - 1) →
  ∀ m, P.w ^ m = 0 → (repAt P e (L.Blk.weilToGalois s)).det = (∑ k ∈ .range m, (algebraMap _ C l ^ k / k.factorial) • P.w ^ k) * ∏ i, chrAt P e (L.Blk.weilToGalois s) i
def PeriodsAt : Prop := ∀ i ≠ Fin.last _, HasPeriod C fun s => chrAt P e s i • (repAt P e s⁻¹).transpose
end

structure General {U : Type} [CommRing U] [Algebra O U] (𝔓 : Ideal U) (X : Set U) (z : U →ₐ[O] C) : Prop where
  fin : Module.Finite O z.range
  le : 𝔓 ≤ RingHom.ker z
  out : ∀ a ∈ X, z a = 0 → a ∈ 𝔓

variable (O D C) in
def Gen : Set (PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C) := {v₀ | (Module.Finite O v₀.range ∧ genericParallelLegIdeal O D ≤ RingHom.ker v₀ ∧ HasLocalConditionAtP ((uB O D).map (v₀.comp (blockAlgHom O D)))) ∧
  ∀ a, v₀ (Ser.X O a) ∈ Set.range (algebraMap (PadicAlgCl p) C)}
def Mostly (Φ : (PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C) → Prop) : Prop := ∃ g : ℕ → _, (∀ i, g i ∉ genericParallelLegIdeal O D) ∧ ∀ v₀ ∈ Gen O D C, (∀ i, v₀ (g i) ≠ 0) → Φ v₀

section
variable (C) (V : ℕ → Ideal (𝔹 O D))

def IsChi (χ : DetChar O D) : Prop := ∀ (R : ArtinLocalAlgebra C) [Algebra O R] [IsScalarTower O C R] (y : 𝔹 O D →ₐ[O] R), Module.Finite O (centre y).range →
  blks O D ≤ RingHom.ker y → IsNilpotent (y (uB O D).w) →
  (∀ u : DistinguishedWildPrimes D, ∃ (𝒦 : PField p) (_ : FiniteDimensional ℚ_[p] 𝒦) (e : 𝒦.fixingSubgroup ≃ₜ* Dec u.1.1), IsPin D e ∧ DetAt C ((uB O D).map y) e) → χ.ideal ≤ RingHom.ker y

variable {C} in
def HoldsAt (z : 𝔹 O D →ₐ[O] C) : Prop := ∀ (R : ArtinLocalAlgebra C) [Algebra O R] [IsScalarTower O C R] (y : 𝔹 O D →ₐ[O] R), centre y = z →
  blks O D ⊔ parallelBlockIdeal O D ≤ RingHom.ker y → letI P := (uB O D).map y
  (∀ u : DistinguishedWildPrimes D, ∃ (𝒦 : PField p) (_ : FiniteDimensional ℚ_[p] 𝒦) (e : 𝒦.fixingSubgroup ≃ₜ* Dec u.1.1), IsPin D e ∧ DetAt C P e ∧ PeriodsAt C P e) →
  ∃ (m : ℕ) (y' : 𝔹 O D →ₐ[O] R), V m ≤ RingHom.ker y' ∧ letI P' := (uB O D).map y'
    P'.w = P.w ∧ P'.δ = P.δ ∧ ∀ u, ∃ γ : Mat _ R, γ.map R.r = 1 ∧ ∀ g, P.c u g * γ = γ * P'.c u g
end

section
variable {R : Type} [CommRing R]
def sym (s : Fin n → R) (y : El n R) : Mat n R := .of fun i k => (∏ j with (i.1 ≤ j.1 ↔ j.1 < k.1), s j) * y.y i k
def toLast (s : Fin n → R) (P : Sol D.K n R) : EveryFieldAutomorphy.Sol D.K n R := ⟨sym s ∘ P.x, P.η, sym s ∘ P.j, fun v => sym s ∘ P.c v⟩
def datOf (π : Par D.K n R) (P : EveryFieldAutomorphy.Sol D.K n R) : Dat D.K n R := ⟨π, P.η, fun v i => (P.x (frob v.1) - 1).charpoly.coeff i⟩
end

structure Model (S : D.K.Lev) (z : PlainUniversalRingEmpty O D n →ₐ[O] C) where
  E : PField p
  [fd : FiniteDimensional ℚ_[p] E]
  P : Pl D Empty n (IntegerSubring₂ E)
  isPlainSolution₂ : IsPlainSolution 0 D.F (IntegerSubring₂ E) S P
  small : ∀ a, ¬ IsUnit (P.co a)
  eq : (uP O D Empty n).map z = P.map fun a => algebraMap (PadicAlgCl p) C a.1
  s : Fin n → IntegerSubring₂ E
  sq : ∀ j, s j ^ 2 = P.t j
  ne : ∀ j, s j ≠ 0
def Model.sol {z : PlainUniversalRingEmpty O D n →ₐ[O] C} (M : Model S z) : EveryFieldAutomorphy.Sol D.K n (PadicAlgCl p) := (toLast M.s M.P.toSol).map Subtype.val

def Carried {Y} (U : Pins D Y 𝒦) : Prop := ∀ v : InV D, (U.π v).1 = base D v ∧ ∀ s, (U.e v s).1.1 * carry D v = carry D v * (U.e (U.π v) s).1.1

structure IsMarked {B : Dom E} (π : Par D.K (2 * D.b) B) (m : InV D → Fin D.N → B.Pt → PadicAlgCl p) : Prop where
  small : ∀ a, ¬ IsUnit (π.co a)
  chr : ∀ v i, IsChar (π.δ v · i)
  wt : ∀ (v : InV D) (g : Dec v.1.1) i (b : B.Pt), g.1.1 ∈ v.1.1.place.I → b.f (π.δ v (if up v.1.1 then g else g⁻¹) i) = EveryFieldAutomorphy.toQ (D.K.ε g.1) ^ D.h i
  mark : ∀ (v : InV D) (g : Dec v.1.1) i b, g.1 = frob v.1.1 → b.f (π.δ v (if up v.1.1 then g else g⁻¹) i) = EveryFieldAutomorphy.toQ (D.K.ε g.1) ^ D.h i * m v i b

variable (C) in
def JetsOn (I : ℕ → Ideal (𝕋 O D.K n)) {B : Dom E} (d : Dat D.K n B) (b : B.Pt) : Prop := ∀ (R : ArtinLocalAlgebra C) [Algebra O R] [IsScalarTower O C R] (f : B →+* R),
  (∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap C R (algebraMap (PadicAlgCl p) C a)) → (∀ a, R.r (f a) = algebraMap _ C (b.f a)) →
  ∃ (m : ℕ) (g : 𝕋 O D.K n →ₐ[O] R), I m ≤ RingHom.ker g ∧ (uT O D.K n).map g = d.map f

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
