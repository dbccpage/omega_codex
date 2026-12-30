import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} (F : Fld E₁) (n : ℕ) (R : Type)

abbrev Cmp : Type := ∀ v : WildPrime F, Dec v.1 → Mat n R

@[ext] structure Sol where
  x : F.G → Mat n R
  η : TamePrime F → Fin (n + 1) → R
  j : WildPrime F → Mat n R
  c : Cmp F n R

variable {F n R}
@[simps] def Sol.map {R' : Type} (P : Sol F n R) (f : R → R') : Sol F n R' :=
  ⟨fun g => (P.x g).map f, fun v i => f (P.η v i), fun v => (P.j v).map f, fun v g => (P.c v g).map f⟩

variable [CommRing R] (S : F.Lev)
@[simps] def Sol.of (r : 𝔾 p → Mat n R) : Sol F n R := ⟨fun g => r g, 0, 1, fun _ g => r g.1⟩

structure IsSol (P : Sol F n R) : Prop where
  rep : IsLift P.x
  comp : ∀ v, IsLift (P.c v)
  unr : ∀ g ∈ inertiaOff F.G S.set, P.x g = 1
  chart : ∀ v : TamePrime F, P.x (tau v.1) = 1 + ∑ i, P.η v i • (P.x (frob v.1) - 1) ^ i.1
  η_res : ∀ v i, ¬ IsUnit (P.η v i)
  η_zero : ∀ v : TamePrime F, v.1 ∉ S.primes → P.η v = 0
  j_res : ∀ v, IsResiduallyTrivial (P.j v)
  frame : ∀ (v : WildPrime F) (g : Dec v.1), P.x g * P.j v = P.j v * P.c v g

def DetTrivialOnTorsion (c : Cmp F n R) : Prop := ∀ (v : WildPrime F) (g : Dec v.1), ↑g ∈ Tors v.1 → (c v g).det = 1

structure IsTri {v : F.Prime} (c : Dec v → Mat n R) : Prop where
  tri : ∀ g i k, Out (up v) i k → c g i k = 0
  tors : ∀ g : Dec v, ↑g ∈ Tors v → ∀ i, c g i i = 1
structure IsTriQ {v : F.Prime} (c : Dec v → Mat n (PadicAlgCl p)) : Prop extends IsTri c, IsLiftQ c where
  avoids : Pairwise fun i k => ∃ g, c g i i ≠ toQ (F.ε g.1) * c g k k

variable (p n) in
abbrev Arc : Type := 𝔾 p → Mat n (PowerSeries (ZMod p))

def Near (y : Arc p n) (Q : Sol F n (PadicAlgCl p)) : Prop := ∃ (E : PField p) (B : Dom E) (P : Sol F n B) (b : B.Pt),
  IsSol S P ∧ P.map b.f = Q ∧ (∀ v g i k, P.c v g i k ∈ Set.range (algebraMap (IntegerSubring₂ E) B)) ∧
  ∃ f : B →+* PowerSeries (AlgebraicClosure (ZMod p)), IsLocalHom f ∧ (∀ g, (P.x g).map f = (y g).map (PowerSeries.map (algebraMap _ _))) ∧
    ∀ v : TamePrime F, y (tau v.1) = 1 → ∀ i, f (P.η v i) = 0

def Versal (y : Arc p n) : Prop := ∀ (E : PField p) (L : Dom E) (c : Cmp F n L), (∀ v, IsLift (c v)) → DetTrivialOnTorsion c →
  ∃ (B : Dom E) (i : L →ₐ[IntegerSubring₂ E] B) (P : Sol F n B), IsLocalHom i ∧ IsSol S P ∧ (∀ v g, P.c v g = (c v g).map i) ∧
    (∀ (l : L.Pt) Q, Near S y Q → (∀ v g, Q.c v g = (c v g).map l.f) → ∃ b : B.Pt, (∀ a, b.f (i a) = l.f a) ∧ P.map b.f = Q) ∧
    ∀ Z, L.Dense Z → B.Dense fun b => Near S y (P.map b.f) ∧ ∃ l, Z l ∧ ∀ a, b.f (i a) = l.f a

variable (D : Setting p) (Z : Set (Place p))

def Cong (J : Submodule R (Mat n R)) (a b : Mat n R) : Prop := ∃ e ∈ J, a = (1 + e) * b

structure IsPar (𝔠 : Place p → Ideal R) (J : Submodule R (Mat n R)) (x : 𝔾 p → Mat n R) : Prop where
  cont : IsCont R fun g : D.k.toSubgroup => x g
  res : ∀ g ∈ D.k, IsResiduallyTrivial (x g)
  mul : ∀ g ∈ D.k, ∀ h ∈ D.k, Cong J (x (g * h)) (x g * x h)
  pol : ∀ g ∈ D.k, Cong J (x (complexConjugation p * g * complexConjugation p) * (x g).transpose) 1
  unr : ∀ w ∉ Z, ∀ g ∈ w.I, g ∈ D.k → Cong J (x g) 1
  chart : ∀ q : Marked p, q.w ∈ Z → q.IsOver D.k → ∃ e ∈ 𝔠 q.w • (Algebra.adjoin R {x q.φ}).toSubmodule, Cong J (x q.τ) (1 + e)

structure IsFirstOrderSurjectiveSolution (j : ℕ) (I : Ideal (PowerSeries (ZMod p))) (y : Arc p n) : Prop
    extends IsPar D Z (fun _ => .span {PowerSeries.X ^ j}) (I • ⊤) y where
  det : ∀ g ∈ D.k, (y g).det - 1 ∈ I
  wild : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ D.k → y g = 1
  onto : ∀ X : Mat n (ZMod p), X.trace = 0 → ∃ g ∈ D.Γ, (y g).map (PowerSeries.coeff 1) = X

def Indep {ι : Type} (y : ι → Arc p n) : Prop :=
  ∀ X : ι → Mat n (ZMod p), (∀ i, (X i).trace = 0) → ∃ g ∈ D.Γ, ∀ i, (y i g).map (PowerSeries.coeff 1) = X i

def Apart (r : 𝔾 p → Mat n R) (y : Arc p n) : Prop :=
  ∀ X : Mat n (ZMod p), X.trace = 0 → ∃ g ∈ D.Γ, r g = 1 ∧ (y g).map (PowerSeries.coeff 1) = X

structure IsOrder (𝒜 : Subalgebra R (Mat n R)) (c x : 𝔾 p → Mat n R) : Prop where
  gen : ∃ s : Finset (Mat n R), s.card ≤ 2 * (n + 1) ^ 2 ∧ Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule
  transpose : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜
  normal : ∀ g ∈ D.k, ∀ a ∈ 𝒜, c g * a * c g⁻¹ ∈ 𝒜
  mem : ∀ g ∈ D.k, x g * c g⁻¹ ∈ 𝒜
  span : Submodule.span R (x '' D.Γ) = 𝒜.toSubmodule
  wild : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ D.k → x g = c g

variable (n) in
def Full : Prop := ∀ (R : Type) [CommRing R] [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)], ¬ IsUnit (p : R) →
  ∀ (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R) (𝔠 : Place p → Ideal R) (c x), (∀ w, 𝔟 ≤ 𝔠 w ∧ 𝔠 w ≠ ⊤ ∧ ∀ g ∈ D.F, 𝔠 (g • w) = 𝔠 w) →
    IsOrder D 𝒜 c x → IsPar D Z 𝔠 ⊥ c →
    IsPar D Z 𝔠 (𝔟 • 𝒜.toSubmodule) x → ∃ x', IsPar D Z 𝔠 ⊥ x' ∧ (∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x' g) (x g)) ∧
      ∀ w ∈ pPlaces p, ∃ γ ∈ D.k, ∃ e ∈ 𝔟 • 𝒜.toSubmodule, ∀ g ∈ (γ • w).D, g ∈ D.k → x' g * (1 + e) = (1 + e) * c g

structure IsParPt (S : D.K.Lev) (z : Sol D.K n (PadicAlgCl p)) : Prop where
  int : ∃ (E : PField p) (P : Sol D.K n (IntegerSubring₂ E)) (ρ : 𝔾 p → Mat n (IntegerSubring₂ E)), FiniteDimensional ℚ_[p] E ∧ IsSol S P ∧
    P.map Subtype.val = z ∧ (∀ g : D.K.G, ρ g = P.x g) ∧ IsLift (fun g : D.k.toSubgroup => ρ g) ∧
    ∀ g ∈ D.k, ρ (complexConjugation p * g * complexConjugation p) * (ρ g).transpose = 1
  span : Submodule.span (PadicAlgCl p) (z.x '' {g | g.1 ∈ D.Γ}) = ⊤
  sep : ∀ v ∈ S.primes, ¬ Wild v → (z.x (frob v)).charpoly.Separable

open PowerSeries in
structure IsLink (K : Subgroup (𝔾 p)) (j : ℕ) (r : 𝔾 p → Mat n R) (y : Arc p n) (x : 𝔾 p → Mat n R⟦X⟧) : Prop where
  cont : IsLocallyConstant fun g : K => x g
  mul : ∀ g ∈ K, ∀ h ∈ K, ∀ i k, ∀ m < j, (p : R) ^ j ∣ coeff m ((x (g * h) - x g * x h) i k)
  unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ K, ∀ i k, ∀ m < j, (p : R) ^ j ∣ coeff m ((x g - 1) i k)
  left : ∀ g ∈ K, ∀ i k, (p : R) ^ j ∣ coeff 0 (x g i k) - r g i k
  right : ∀ g ∈ K, ∀ i k, ∀ m < j, ¬ IsUnit (coeff m (x g i k) - ((coeff m (y g i k)).val : R))
  frame : ∀ w ∈ pPlaces p, ∃ e : Mat n R⟦X⟧, (∀ i k, coeff 0 (e i k) = 0) ∧
    ∀ g ∈ w.D ⊓ K, ∀ i k, ∀ m < j, (p : R) ^ j ∣ coeff m ((x g * (1 + e) - (1 + e) * (r g).map PowerSeries.C) i k)

variable (T T' : Finset ℕ)

variable (p) in
def above : Set (Place p) := {w | ∃ l ∈ T, w.char = Filter.Germ.const l}

structure Step (F₁ F₂ : LimitField p) : Prop where
  galois : IsGaloisExt F₁.toSubgroup F₂
  prime : (F₂.toSubgroup.relIndex F₁).Prime
  split : ∀ w ∈ above p T, w.Split F₁ F₂
  ram : ∃ w ∉ above p T', w.IsFixed ∧ ¬ w.Unram F₁ F₂
abbrev Steps : LimitField p → LimitField p → Prop := Relation.ReflTransGen (Step T T')

def Further (D' : Setting p) : Prop := ∃ (F' : LimitField p) (h : D.IsExt F'), Steps T T' D.F F' ∧ D' = D.extend h

structure Guards : Prop where
  notMem : p ∉ T
  mem : p ∈ T'
  unr : UnramOutside D.F.toSubgroup D.L₀ (above p T')

end ArtinAllFields.EF.EveryFieldAutomorphy
