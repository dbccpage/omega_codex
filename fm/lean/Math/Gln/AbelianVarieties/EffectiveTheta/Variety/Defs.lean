import Mathlib

namespace AbelianTheorem

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type := Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def GoodAt [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (A.toGrp ≅ (Over.pullback (specMap (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def UnramifiedAt (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic →+* PadicAlgCl p)
  (s : Algebraic ≃ₐ[K] Algebraic) (n : ℕ) (P : A.Point (algebraMap K Algebraic)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap (s : Algebraic →+* Algebraic) ≫ P.left = P.left

def GoodOff [NumberField K] (b : ℕ) (δ : 𝓞 K) : Prop := A.dimension ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.GoodAt w

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i => value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m) (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

def IsCone (o : Fin m → Algebraic) (Z : Set (Fin m → Algebraic)) : Prop :=
  ∃ c : A.Charts m, c.Coordinates 1 o ∧ ∀ y, (∃ P, c.Coordinates P y) ↔ y ≠ 0 ∧ y ∈ Z

def IsPeriods (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.dimension → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.Point σ)) (U : _) (t : Fin A.dimension → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety

def Siegel (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def periods (Ω : Siegel g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def IsFactor (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ periods Ω) ∧ ∀ z ∈ periods Ω, Q *ᵥ z ∈ Λ

def Covers (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ periods Ω) ∧ ∀ z ∈ periods Ω, k • N *ᵥ z ∈ Λ

noncomputable def thetaNull (Ω : Siegel g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def ThetaNullsBounded (Ω : Siegel g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : Ground) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), thetaNull Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def Linear (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.GoodAt w) → A.IsPeriods σ Λ → k ≠ 0 → let D := c (A.dimension, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : Siegel (8 * A.dimension), IsFactor Λ Ω ∧ ThetaNullsBounded Ω D H) ∧ ∀ Ω, Covers Λ Ω k → ThetaNullsBounded Ω D H

def Torsion (t : ℕ → ℕ → ℕ) : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : AbelianVariety F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d → {P : A.Point (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def Count (H : ℕ → ℕ → ℕ) : Prop := ∀ b n (K : Ground) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (AbelianVariety K), l.length ≤ H b n ∧
    ∀ A : AbelianVariety K, A.GoodOff b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev Code (X : Type) := List X × List (List (X × List ℕ))

def Presents {X : Type} (v : X → Algebraic) (x : Code X) (A : AbelianVariety K) : Prop := A.IsCone (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def HasTable (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

abbrev Program := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (Code (Fin n → ℚ))

def IsComputable (Φ : Program) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (Code (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def Lists (Φ : Program) (Q : ∀ {X : Type}, (X → Prop) → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, HasTable β T → δ ≠ 0 →
    (∀ x ∈ Φ T (β.equivFun δ) b, ∃ A : AbelianVariety K, A.GoodOff b δ ∧ Presents (β.equivFun.symm ·) x A) ∧
      ∀ A : AbelianVariety K, A.GoodOff b δ → Q fun x => x ∈ Φ T (β.equivFun δ) b ∧ Presents (β.equivFun.symm ·) x A

def FieldWords (K : Ground) : Prop := (∃ n β T, HasTable (K := K) (n := n) β T) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def VarietyWords [NumberField K] (A : AbelianVariety K) : Prop := topologicalKrullDim A.X.left = A.dimension ∧
  (∀ w, A.GoodAt w ↔ A.UnramifiedAt w) ∧ {w | ¬ A.GoodAt w}.Finite ∧ (∀ σ, ∃ Λ, A.IsPeriods σ Λ) ∧
    ∀ B : AbelianVariety K, (∀ m o (Z : Set (Fin m → _)), A.IsCone o Z → (B.IsCone o Z ↔ Nonempty (A.toGrp ≅ B.toGrp))) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.GoodOff b δ → B.GoodOff b δ

def Occurs (g : ℕ) (P : ∀ {K : Ground} [NumberField K], AbelianVariety K → Prop) : Prop :=
  ∃ (K : Ground) (_ : NumberField K) (A : AbelianVariety K), A.dimension = g ∧ P A

def Words : Prop := (∀ (K : Ground) [NumberField K], FieldWords K ∧ ∀ A : AbelianVariety K, VarietyWords A) ∧
  (∀ (F : Type) [Field F] (A : AbelianVariety F), ∃ g : ℕ, topologicalKrullDim A.X.left = g) ∧
  ∀ g, (∀ Ω : Siegel g, thetaNull Ω ≠ 0) ∧ (Occurs g fun A => ∃ σ Λ Ω, A.IsPeriods σ Λ ∧ Covers Λ Ω 1) ∧
    (Occurs (g + 1) fun A => ∃ w, ¬ A.GoodAt w) ∧
      ∀ n : ℕ, n ≠ 0 → Occurs g fun A => {P : A.Point (RingHom.id _) | P ^ n = 1}.encard = (n ^ (2 * g) : ℕ)

end AbelianTheorem
