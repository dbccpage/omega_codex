import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Polynomial MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative

abbrev spec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)

section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

variable (κ F) in
abbrev Div : Type := Pl κ F →₀ ℤ
def deg (D : Div κ F) : ℤ := D.sum fun _ n => n

def Value {X : Scheme.{0}} (x : Spec (.of F) ⟶ X) (V : Pl κ F) (y : Spec (.of κ) ⟶ X) : Prop :=
  ∃ (z : Spec (.of V.1) ⟶ X) (ev : V.1 →+* κ), (∀ c, ev ⟨_, V.2.1 c⟩ = c) ∧
    spec V.1.subtype ≫ z = x ∧ spec ev ≫ z = y

structure IsModel (C : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C) : Prop where
  proper : IsProper C.hom
  smooth : SmoothOfRelativeDimension 1 C.hom
  integral : IsIntegral C.left
  field : IsIso (Scheme.stalkClosedPointTo (R := .of F) ξ.left)

variable {K : Type} [Field K] [Algebra K κ] [Algebra K F] {A : AbelianVariety K}

variable (κ F A) in
abbrev DivHom : Type := Multiplicative (Div κ F) →* (specOver K κ ⟶ A.X)

def IsSum (x : specOver K F ⟶ A.X) (s : DivHom κ F A) : Prop := ∀ V, Value x.left V (s (ofAdd (Finsupp.single V 1))).left

structure IsJacobian (x : specOver K F ⟶ A.X) (s : DivHom κ F A) : Prop where
  sum : IsSum x s
  onto (y) : ∃ D, deg D = 0 ∧ s (ofAdd D) = y
  ker (D) : deg D = 0 → (s (ofAdd D) = 1 ↔ (D : Pic κ F) = 0)

def Lifts (J : Finset F) (σ : Gal(κ/K)) (t : RingAut F) : Prop := (∀ c, t (algebraMap κ F c) = algebraMap κ F (σ c)) ∧ ∀ z ∈ J, t z = z

def Commutes (J : Finset F) (s : DivHom κ F A) (σ : Gal(κ/K)) : Prop := ∀ (t : RingAut F) (r : Pl κ F → Pl κ F), Lifts J σ t →
  (∀ W, (r W).1 = W.1.comap t.symm.toRingHom) → ∀ D, deg D = 0 → s (ofAdd (D.mapDomain r)) = specAut σ ≫ s (ofAdd D)
end

def AllFn (P : ∀ (κ F : Type) [Field κ] [Field F] [Algebra κ F], Prop) : Prop :=
  ∀ (κ F : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Field F] [Algebra κ F], Fn κ F → P κ F
def AllTower (P : ∀ (K κ F : Type) [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F] [Algebra K F] [IsScalarTower K κ F], Prop) : Prop :=
  AllFn fun κ F => ∀ (K : Type) [Field K] [Algebra K κ] [Algebra K F] [IsScalarTower K κ F], P K κ F

def const {K κ : Type} (F : Type) [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F] [Algebra K F] [IsScalarTower K κ F]
    {X : Over (Spec (.of K))} (c : specOver K κ ⟶ X) : specOver K F ⟶ X :=
  Over.homMk (U := specOver K F) (V := specOver K κ) (spec (algebraMap κ F)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]) ≫ c

structure StValue : Prop where
  unique : AllTower fun K κ F => ∀ (X : Over (Spec (.of K))) [IsProper X.hom] (x : specOver K F ⟶ X) (V : Pl κ F),
    ∃ y : specOver K κ ⟶ X, ∀ y', Value x.left V y' ↔ y' = y.left
  sum : AllTower fun K κ F => ∀ (A : AbelianVariety K) (x : specOver K F ⟶ A.X), ∃! s : DivHom κ F A, IsSum x s
  mul : AllTower fun K κ F => ∀ (A : AbelianVariety K) (x x' : specOver K F ⟶ A.X) (V : Pl κ F) (y y' : specOver K κ ⟶ A.X),
    Value x.left V y.left → Value x'.left V y'.left → Value (x * x').left V (y * y').left ∧ Value (x⁻¹).left V (y⁻¹).left
  const : AllFn fun κ F => ∀ (X : Scheme.{0}) (c : Spec (.of κ) ⟶ X) (V : Pl κ F), Value (spec (algebraMap κ F) ≫ c) V c
  comap : AllFn fun κ F => AllFn fun κ' F' => ∀ (g : κ →+* κ') (e : F →+* F') (X : Scheme.{0}) (x : Spec (.of F) ⟶ X) (y : Spec (.of κ) ⟶ X)
    (V : Pl κ F) (W : Pl κ' F'), (∀ c, e (algebraMap κ F c) = algebraMap κ' F' (g c)) → V.1 = W.1.comap e → Value x V y →
      Value (spec e ≫ x) W (spec g ≫ y)
  smooth : ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] (x : specOver K F ⟶ X),
    ∃ T : Finset F, (∀ (Ω : Type) [Field Ω] (e e' : F →+* Ω), (∀ c, e (algebraMap K F c) = e' (algebraMap K F c)) → (∀ z ∈ T, e z = e' z) →
      spec e ≫ x.left = spec e' ≫ x.left) ∧ ∀ L : IntermediateField K F, ↑T ⊆ (L : Set F) → ∃ x₀ : specOver K L ⟶ X, SectionsAndComplements.Jac.const F x₀ = x
  near : AllTower fun K κ F => ∀ (A : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A) (J : Finset F), IsSum x s →
    IntermediateField.adjoin κ (J : Set F) = ⊤ → ∃ T : Finset κ, ∀ σ : Gal(κ/K), (∀ c ∈ T, σ c = c) → Commutes J s σ

structure StModel : Prop where
  model : AllFn fun κ F => ∃ (C : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C), IsModel C ξ
  field : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (C : Over (Spec (.of κ))) [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left],
    ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (ξ : specOver κ F ⟶ C), Fn κ F ∧ IsModel C ξ
  points : AllFn fun κ F => ∀ (C : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C), IsModel C ξ →
    ∃ pt : Pl κ F ≃ (specOver κ κ ⟶ C), ∀ V, Value ξ.left V (pt V).left
  extend : AllFn fun κ F => ∀ (C X : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C) [IsProper X.hom], IsModel C ξ →
    Function.Bijective fun f : C ⟶ X => ξ ≫ f
  ext : AllTower fun K κ F => ∀ (X : Over (Spec (.of K))) [IsProper X.hom] (x x' : specOver K F ⟶ X),
    (∀ V : Pl κ F, ∃ y, Value x.left V y ∧ Value x'.left V y) → x = x'
  cases : AllFn fun κ F => ∀ (C : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C) (Ω : Type) [Field Ω] [Algebra κ Ω] (y : specOver κ Ω ⟶ C), IsModel C ξ →
    (∃ c : specOver κ κ ⟶ C, y = const Ω c) ∨ ∃ e : F →ₐ[κ] Ω, y.left = spec (e : F →+* Ω) ≫ ξ.left

def IsDiv {κ F : Type} [Field κ] [Field F] [Algebra κ F] (f : F) (D : Div κ F) : Prop :=
  f ≠ 0 ∧ ∀ V t, Un V t → V.1.valuation f = V.1.valuation t ^ D V

structure StDivisor : Prop where
  discrete : AllFn fun κ F => Infinite (Pl κ F) ∧ ∀ V : Pl κ F, IsDiscreteValuationRing V.1 ∧ ∃ t ≠ 0, Un V t
  div : AllFn fun κ F => ∀ f : F, f ≠ 0 → ∃! D : Div κ F, IsDiv f D
  principal : AllFn fun κ F => ∀ D : Div κ F, ((D : Pic κ F) = 0 ↔ ∃ f, IsDiv f D) ∧ (IsOfFinAddOrder (D : Pic κ F) → deg D = 0)
  riemann : AllFn fun κ F => ∃ g : ℕ, ∀ (D : Div κ F), deg D = g → ∃ Q : Fin g → Pl κ F, (D : Pic κ F) = (∑ i, Finsupp.single (Q i) 1 : Div κ F)
  fibre : AllFn fun κ F => ∀ (f : F) (D : Div κ F) (L : Type) [Field L] [Algebra κ L] (u : L) (W : Pl κ L) (I : Type) [Fintype I] (e : I → F →ₐ[κ] L)
    (r : I → Pl κ F), Fn κ L → IsDiv f D → Transcendental κ f → Function.Injective e → (∀ i, e i f = u) →
      Fintype.card I = Module.finrank (IntermediateField.adjoin κ {f}) F → W.1.valuation u < 1 → (∀ i, (r i).1 = W.1.comap (e i : F →+* L)) →
      ∑ i, Finsupp.single (r i) 1 = D.filter fun V => 0 < D V

def StAbel : Prop := AllTower fun K κ F => ∀ (A : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A), IsSum x s →
  ∀ D : Div κ F, (D : Pic κ F) = 0 → s (ofAdd D) = 1

def StPicard : Prop := AllFn fun κ F => ∃ (A : AbelianVariety κ) (x : specOver κ F ⟶ A.X) (s : DivHom κ F A), IsSum x s ∧
  ∀ D, deg D = 0 → s (ofAdd D) = 1 → (D : Pic κ F) = 0

def StGenerate : Prop := AllFn fun κ F => ∀ (A : AbelianVariety κ) (x : specOver κ F ⟶ A.X) (s : DivHom κ F A), IsSum x s →
  ∃ (B : AbelianVariety κ) (i : B.X ⟶ A.X) (x' : specOver κ F ⟶ B.X) (s' : DivHom κ F B), IsMonHom i ∧ IsClosedImmersion i.left ∧ IsSum x' s' ∧
    (∀ D, deg D = 0 → s' (ofAdd D) ≫ i = s (ofAdd D)) ∧ ∀ y, ∃ D, deg D = 0 ∧ s' (ofAdd D) = y

def StClosed : Prop := AllFn fun κ F => ∃ (A : AbelianVariety κ) (x : specOver κ F ⟶ A.X) (s : DivHom κ F A), IsJacobian x s

def StAlbaneseClosed : Prop := AllFn fun κ F => ∀ (A B : AbelianVariety κ) (x : specOver κ F ⟶ A.X) (s : DivHom κ F A) (x' : specOver κ F ⟶ B.X)
  (s' : DivHom κ F B), IsJacobian x s → IsSum x' s' → ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ ∀ D, deg D = 0 → s (ofAdd D) ≫ φ = s' (ofAdd D)

structure StDescend : Prop where
  ext : ∀ (K κ : Type) [Field K] [Field κ] [Algebra K κ] [IsAlgClosed κ] (A : AbelianVariety K) (Y : Scheme.{0}) [Y.IsSeparated] (φ ψ : A.X.left ⟶ Y),
    (∀ y : specOver K κ ⟶ A.X, y.left ≫ φ = y.left ≫ ψ) → φ = ψ
  hom : ∀ (K κ : Type) [Field K] [CharZero K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (A B : AbelianVariety K) (A' B' : AbelianVariety κ)
    (pr : A'.X.left ⟶ A.X.left) (qr : B'.X.left ⟶ B.X.left) (φ' : A'.X ⟶ B'.X), IsBaseChange (algebraMap K κ) A.X A'.X pr →
    IsBaseChange (algebraMap K κ) B.X B'.X qr → IsMonHom φ' → (∀ (σ : Gal(κ/K)) (y y' : A'.Pt), y'.left ≫ pr = spec (σ : κ →+* κ) ≫ y.left ≫ pr →
      y'.left ≫ φ'.left ≫ qr = spec (σ : κ →+* κ) ≫ y.left ≫ φ'.left ≫ qr) → ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ φ'.left ≫ qr = pr ≫ φ.left
  spread : ∀ (K κ : Type) [Field K] [CharZero K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (B : AbelianVariety κ) (T : Finset κ),
    ∃ (L : IntermediateField K κ) (A : AbelianVariety L) (pr : B.X.left ⟶ A.X.left), FiniteDimensional K L ∧ IsGalois K L ∧ ↑T ⊆ (L : Set κ) ∧
      IsBaseChange (algebraMap L κ) A.X B.X pr

def StGenerates : Prop := AllTower fun K κ F => ∀ (A : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A), IsSum x s →
  (∀ y, ∃ D, deg D = 0 ∧ s (ofAdd D) = y) → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra κ Ω] [IsScalarTower K κ Ω],
    Subgroup.closure (Set.range (const (κ := κ) (X := A.X) Ω) ∪ {y | ∃ e : F →ₐ[κ] Ω, y.left = spec (e : F →+* Ω) ≫ x.left}) = ⊤

structure StConstants : Prop where
  point : ∀ (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] (X : Over (Spec (.of K))),
    Function.Injective (const (κ := L) (X := X) M) ∧ ∀ x : specOver K M ⟶ X, IsGalois L M → (∀ t : Gal(M/L), spec (t : M →+* M) ≫ x.left = x.left) →
      x ∈ Set.range (const (κ := L) M)
  pushout : ∀ (K κ F₀ F : Type) [Field K] [CharZero K] [Field κ] [Field F₀] [Field F] [Algebra K κ] [IsAlgClosure K κ] [Algebra K F₀] [Algebra K F]
    [Algebra κ F] [Algebra F₀ F] [IsScalarTower K κ F] [IsScalarTower K F₀ F] [Algebra.IsPushout K κ F₀ F], Fn K F₀ → Fn κ F ∧ IsGalois F₀ F ∧
    (∃ J : Finset F, IntermediateField.adjoin κ (J : Set F) = ⊤ ∧ (∀ σ : Gal(κ/K), ∃ t, Lifts J σ t) ∧
      ∀ t : RingAut F, (∃ σ : Gal(κ/K), Lifts J σ t) ↔ ∀ z : F₀, t (algebraMap F₀ F z) = algebraMap F₀ F z) ∧
    ∀ V : Pl K F₀, (∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F₀ c) < 1) → ∃! W : Pl κ F, W.1.comap (algebraMap F₀ F) = V.1

def Jacobian : Prop := AllTower fun K κ F => Algebra.IsAlgebraic K κ → ∀ J : Finset F, IntermediateField.adjoin κ (J : Set F) = ⊤ →
  (∀ σ : Gal(κ/K), ∃ t, Lifts J σ t) → ∃ (A : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A), IsJacobian x s ∧ ∀ σ, Commutes J s σ

def Albanese : Prop := AllTower fun K κ F => Algebra.IsAlgebraic K κ → ∀ (J : Finset F) (A B : AbelianVariety K) (x : specOver K F ⟶ A.X) (s : DivHom κ F A)
  (x' : specOver K F ⟶ B.X) (s' : DivHom κ F B), (∀ σ : Gal(κ/K), ∃ t, Lifts J σ t) → IsJacobian x s → IsSum x' s' → (∀ σ, Commutes J s σ) →
    (∀ σ, Commutes J s' σ) → ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ ∀ D, deg D = 0 → s (ofAdd D) ≫ φ = s' (ofAdd D)

def AllLocal (P : ∀ (R K κ : Type) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Field κ] [Algebra K κ], ValuationSubring κ → Prop) : Prop :=
  ∀ (R K κ : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)] [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (w : ValuationSubring κ),
    (∀ a : K, algebraMap K κ a ∈ w ↔ a ∈ (algebraMap R K).range) → P R K κ w

def ActsAs {K κ : Type} [Field K] [Field κ] [Algebra K κ] (w : ValuationSubring κ) (q : ℕ) (σ : Gal(κ/K)) : Prop := ∀ a ∈ w, w.valuation (σ a - a ^ q) < 1

def HasModel (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (A : AbelianVariety K) : Prop :=
  ∃ (𝒜 : AbelianScheme R) (pr : A.X.left ⟶ 𝒜.X.left), IsBaseChange (algebraMap R K) 𝒜.X A.X pr

def LocalModel : Prop := AllLocal fun R K κ _ _ _ _ _ _ w => ∀ (A : AbelianVariety K) (p : ℕ), 1 < p → IsUnit (p : R) →
  (∀ σ : Gal(κ/K), ActsAs w 1 σ → ∀ (y : specOver K κ ⟶ A.X) (m : ℕ), y ^ p ^ m = 1 → specAut σ ≫ y = y) → HasModel R A

def LocalWeil : Prop := AllLocal fun R K κ _ _ _ _ _ _ w => ∀ A : AbelianVariety K, HasModel R A →
  ∃ P : ℤ[X], P.Monic ∧ (∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = Nat.card (IsLocalRing.ResidueField R)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (S : Coord ℓ n (specOver K κ ⟶ A.X)) (σ : Gal(κ/K)) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]), IsUnit (ℓ : R) →
      S.Induces S (specAut σ ≫ ·) M → (ActsAs w 1 σ → M = 1) ∧ (ActsAs w (Nat.card (IsLocalRing.ResidueField R)) σ → M.charpoly = P.map (Int.castRingHom _))

end SectionsAndComplements.Jac
