import Mathlib


namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
noncomputable section

abbrev Pt {K : Type*} [Field K] (W : WeierstrassCurve K) (L : Type*) [Field L] [Algebra K L] :=
  (W.baseChange L).toAffine.Point

def ptMap {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') : Pt W L →+ Pt W L' :=
  Affine.Point.map (W' := W.toAffine) f

def xc {R : Type*} [CommRing R] {W : Affine R} : W.Point → R
  | .zero => 0
  | .some x _ _ => x

def yc {R : Type*} [CommRing R] {W : Affine R} : W.Point → R
  | .zero => 0
  | .some _ y _ => y

def IsIsogeny {K : Type*} [Field K] (W W' : WeierstrassCurve K)
    (φ : Pt W (AlgebraicClosure K) →+ Pt W' (AlgebraicClosure K)) : Prop :=
  ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) K, ∀ᶠ P in Filter.cofinite,
    let ev := MvPolynomial.aeval (R := K) ![xc P, yc P]
    ev q₁ ≠ 0 ∧ ev q₂ ≠ 0 ∧ φ P ≠ 0 ∧ xc (φ P) = ev p₁ / ev q₁ ∧ yc (φ P) = ev p₂ / ev q₂

section Velu
variable {K : Type*} [Field K] {W : WeierstrassCurve K}

def veluGx (Q : W.toAffine.Point) : K := 3 * xc Q ^ 2 + 2 * W.a₂ * xc Q + W.a₄ - W.a₁ * yc Q
def veluGy (Q : W.toAffine.Point) : K := -2 * yc Q - W.a₁ * xc Q - W.a₃
def veluV (Q : W.toAffine.Point) : K :=
  if 2 • Q = 0 then veluGx Q else 2 * veluGx Q - W.a₁ * veluGy Q
def veluU (Q : W.toAffine.Point) : K := veluGy Q ^ 2

def veluCurve (S : Finset W.toAffine.Point) : WeierstrassCurve K :=
  ⟨W.a₁, W.a₂, W.a₃, W.a₄ - 5 * ∑ Q ∈ S, veluV Q,
    W.a₆ - (W.a₁ ^ 2 + 4 * W.a₂) * ∑ Q ∈ S, veluV Q - 7 * ∑ Q ∈ S, (veluU Q + xc Q * veluV Q)⟩

def veluX (S : Finset W.toAffine.Point) {F : Type*} [Field F] [Algebra K F] (x : F) : F :=
  x + ∑ Q ∈ S, (veluV Q • (x - algebraMap K F (xc Q))⁻¹ +
    veluU Q • ((x - algebraMap K F (xc Q)) ^ 2)⁻¹)

def veluY (S : Finset W.toAffine.Point) {F : Type*} [Field F] [Algebra K F] (x y : F) : F :=
  y - ∑ Q ∈ S, (veluU Q • ((2 * y + W.a₁ • x + algebraMap K F W.a₃) /
      (x - algebraMap K F (xc Q)) ^ 3) +
    veluV Q • ((W.a₁ • (x - algebraMap K F (xc Q)) + y - algebraMap K F (yc Q)) /
      (x - algebraMap K F (xc Q)) ^ 2) +
    (W.a₁ * veluU Q - veluGx Q * veluGy Q) • ((x - algebraMap K F (xc Q)) ^ 2)⁻¹)
end Velu

section Tate
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

inductive Kodaira
  | I (n : ℕ) | II | III | IV | Istar (n : ℕ) | IVstar | Obj13 | IIstar

def Kodaira.components : Kodaira → ℕ
  | .I 0 => 1 | .I (n + 1) => n + 1 | .II => 1 | .III => 2 | .IV => 3
  | .Istar n => n + 5 | .IVstar => 7 | .Obj13 => 8 | .IIstar => 9

def redPoly (a b c d : R) : (ResidueField R)[X] :=
  (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).map (residue R)

inductive Tate (π : R) : WeierstrassCurve R → Kodaira → ℕ → Prop
  | good (V) : ¬π ∣ V.Δ → Tate π V (.I 0) 1
  | mult (V n) : π ∣ V.a₃ → π ∣ V.a₄ → π ∣ V.a₆ → ¬π ∣ V.b₂ → π ^ n ∣ V.Δ → ¬π ^ (n + 1) ∣ V.Δ →
      Tate π V (.I n) (if (redPoly 0 1 V.a₁ (-V.a₂)).Splits then n else if Odd n then 1 else 2)
  | two (V) : π ∣ V.a₃ → π ∣ V.a₄ → π ∣ V.a₆ → π ∣ V.b₂ → ¬π ^ 2 ∣ V.a₆ → Tate π V .II 1
  | three (V) : π ∣ V.a₃ → π ∣ V.a₄ → π ^ 2 ∣ V.a₆ → π ∣ V.b₂ → ¬π ^ 3 ∣ V.b₈ → Tate π V .III 2
  | four (V a₃ a₆) : V.a₃ = π * a₃ → π ∣ V.a₄ → V.a₆ = π ^ 2 * a₆ → π ∣ V.b₂ → π ^ 3 ∣ V.b₈ →
      ¬π ^ 3 ∣ V.b₆ → Tate π V .IV (if (redPoly 0 1 a₃ (-a₆)).Splits then 3 else 1)
  | star0 (a₁ a₂ a₃ a₄ a₆) : (redPoly 1 a₂ a₄ a₆).Separable →
      Tate π ⟨π * a₁, π * a₂, π ^ 2 * a₃, π ^ 2 * a₄, π ^ 3 * a₆⟩ (.Istar 0)
        (1 + (redPoly 1 a₂ a₄ a₆).roots.card)
  | starOdd (k a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₂ → (redPoly 0 1 a₃ (-a₆)).Separable →
      Tate π ⟨π * a₁, π * a₂, π ^ (k + 2) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 4) * a₆⟩
        (.Istar (2 * k + 1)) (if (redPoly 0 1 a₃ (-a₆)).Splits then 4 else 2)
  | starEven (k a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₂ → (redPoly 0 a₂ a₄ a₆).Separable →
      Tate π ⟨π * a₁, π * a₂, π ^ (k + 3) * a₃, π ^ (k + 3) * a₄, π ^ (2 * k + 5) * a₆⟩
        (.Istar (2 * k + 2)) (if (redPoly 0 a₂ a₄ a₆).Splits then 4 else 2)
  | fourStar (a₁ a₂ a₃ a₄ a₆) : (redPoly 0 1 a₃ (-a₆)).Separable →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 2 * a₃, π ^ 3 * a₄, π ^ 4 * a₆⟩ .IVstar
        (if (redPoly 0 1 a₃ (-a₆)).Splits then 3 else 1)
  | threeStar (a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₄ →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 3 * a₄, π ^ 5 * a₆⟩ .Obj13 2
  | twoStar (a₁ a₂ a₃ a₄ a₆) : ¬π ∣ a₆ →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 4 * a₄, π ^ 5 * a₆⟩ .IIstar 1
  | change (V T c) (γ : VariableChange R) : Tate π (γ • V) T c → Tate π V T c
  | rescale (a₁ a₂ a₃ a₄ a₆ T c) : Tate π ⟨a₁, a₂, a₃, a₄, a₆⟩ T c →
      Tate π ⟨π * a₁, π ^ 2 * a₂, π ^ 3 * a₃, π ^ 4 * a₄, π ^ 6 * a₆⟩ T c

variable (R) in
def tamagawa {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ℕ :=
  (AddSubgroup.closure {P : (W.minimal R).toAffine.Point | ∀ x y : R, P ≠ 0 →
    xc P = algebraMap R K x → yc P = algebraMap R K y →
    ((W.minimal R).reduction R).toAffine.Nonsingular (residue R x) (residue R y)}).index
end Tate

section Conductor
variable {K : Type*} [Field K]

variable (K) in
def ramGroup {L : Type*} [Field L] [Algebra K L] (B : ValuationSubring L) (i : ℕ) :
    Set (L ≃ₐ[K] L) :=
  {σ | ∀ x ∈ B, ∃ b ∈ maximalIdeal B ^ (i + 1), (b : L) = σ x - x}

def divisionField (W : WeierstrassCurve K) (ℓ : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {z | ∃ P : Pt W (AlgebraicClosure K), ℓ • P = 0 ∧ (z = xc P ∨ z = yc P)}

def tameConductor (W : WeierstrassCurve K) (A : ValuationSubring (AlgebraicClosure K)) (ℓ : ℕ) : ℚ :=
  2 - Nat.log ℓ (Nat.card {P : Pt W (AlgebraicClosure K) //
    ∃ t : ℕ → Pt W (AlgebraicClosure K), t 0 = 0 ∧ t 1 = P ∧ (∀ n, ℓ • t (n + 1) = t n) ∧
      ∀ σ ∈ ramGroup K A 0, ∀ n, ptMap W (σ : _ →ₐ[K] _) (t n) = t n})

def wildConductor (W : WeierstrassCurve K) (A : ValuationSubring (AlgebraicClosure K)) (ℓ : ℕ) : ℚ :=
  let G := ramGroup K (A.comap (algebraMap (divisionField W ℓ) (AlgebraicClosure K)))
  ∑ᶠ i : ℕ, (Nat.card (G (i + 1)) : ℚ) / Nat.card (G 0) *
    (2 - Nat.log ℓ (Nat.card {P : Pt W (divisionField W ℓ) //
      ℓ • P = 0 ∧ ∀ σ ∈ G (i + 1), ptMap W (σ : _ →ₐ[K] _) P = P}))
end Conductor

section Selmer
variable {K : Type*} [Field K] (W : WeierstrassCurve K)

def LocallyTrivial (F : Type*) [Field F] [Algebra K F]
    (c : Gal(AlgebraicClosure K/K) → Pt W (AlgebraicClosure K)) : Prop :=
  ∀ ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F, ∃ P : Pt W (AlgebraicClosure F),
    ∀ (τ : Gal(AlgebraicClosure F/F)) (σ : Gal(AlgebraicClosure K/K)),
      (∀ x, ι (σ x) = τ (ι x)) →
        ptMap W ι (c σ) = ptMap W (τ.restrictScalars K : _ →ₐ[K] _) P - P

def locallyTrivial (F : Type*) [Field F] [Algebra K F] :
    AddSubgroup (Gal(AlgebraicClosure K/K) → Pt W (AlgebraicClosure K)) where
  carrier := {c | LocallyTrivial W F c}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := fun h h' ι => by
    obtain ⟨P, hP⟩ := h ι
    obtain ⟨Q, hQ⟩ := h' ι
    exact ⟨P + Q, fun τ σ e => by simp only [Pi.add_apply, map_add, hP τ σ e, hQ τ σ e]; abel⟩
  neg_mem' := fun h ι => by
    obtain ⟨P, hP⟩ := h ι
    exact ⟨-P, fun τ σ e => by simp only [Pi.neg_apply, map_neg, hP τ σ e]; abel⟩

def cocycles (M : AddSubgroup (Pt W (AlgebraicClosure K))) :
    AddSubgroup (Gal(AlgebraicClosure K/K) → Pt W (AlgebraicClosure K)) where
  carrier := {c | IsLocallyConstant c ∧ (∀ σ, c σ ∈ M) ∧
    ∀ σ τ, c (σ * τ) = c σ + ptMap W (σ : _ →ₐ[K] _) (c τ)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ => M.zero_mem, by simp⟩
  add_mem' := fun h h' => ⟨h.1.add h'.1, fun σ => M.add_mem (h.2.1 σ) (h'.2.1 σ), fun σ τ => by
    simp only [Pi.add_apply, map_add, h.2.2 σ τ, h'.2.2 σ τ]; abel⟩
  neg_mem' := fun h => ⟨h.1.neg, fun σ => M.neg_mem (h.2.1 σ), fun σ τ => by
    simp only [Pi.neg_apply, map_neg, h.2.2 σ τ]; abel⟩

def coboundaries (M : AddSubgroup (Pt W (AlgebraicClosure K))) :
    AddSubgroup (Gal(AlgebraicClosure K/K) → Pt W (AlgebraicClosure K)) :=
  M.map (AddMonoidHom.pi fun σ => ptMap W (σ : _ →ₐ[K] _) - AddMonoidHom.id _)

open NumberField IsDedekindDomain in
def selmerCocycles [NumberField K] (M : AddSubgroup (Pt W (AlgebraicClosure K))) :=
  cocycles W M ⊓ (⨅ v : HeightOneSpectrum (𝓞 K), locallyTrivial W (v.adicCompletion K)) ⊓
    ⨅ v : InfinitePlace K, locallyTrivial W v.Completion

abbrev Selmer [NumberField K] (M : AddSubgroup (Pt W (AlgebraicClosure K))) :=
  selmerCocycles W M ⧸ (coboundaries W M).addSubgroupOf (selmerCocycles W M)

def cubic : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

def descent (P : W.toAffine.Point) : K[X] :=
  if P = 0 then 1 else if yc P = 0 then C (xc P) - X + cubic W /ₘ (X - C (xc P)) else C (xc P) - X

def InDescentImage (F : Type*) [Field F] [Algebra K F] (a : AdjoinRoot (cubic W)) : Prop :=
  ∃ (g : K[X]) (P : Pt W F) (b : F[X]), AdjoinRoot.mk _ g = a ∧
    cubic (W.baseChange F) ∣ g.map (algebraMap K F) - descent (W.baseChange F) P * b ^ 2

def IsKummerClass (c : Gal(AlgebraicClosure K/K) → Pt W (AlgebraicClosure K))
    (a : AdjoinRoot (cubic W)) : Prop :=
  ∃ β : (AdjoinRoot (cubic W) →ₐ[K] AlgebraicClosure K) → AlgebraicClosure K,
    (∀ θ, β θ ^ 2 = θ a) ∧ ∀ (σ : Gal(AlgebraicClosure K/K)) θ, σ (β θ) =
      (if c σ = 0 ∨ xc (c σ) = σ (θ (AdjoinRoot.root _)) then 1 else -1) *
        β ((σ : _ →ₐ[K] _).comp θ)
end Selmer

section TateCurve
variable {K : Type*} [NormedField K]

def tateS (k : ℕ) (q : K) : K := ∑' n : ℕ, (n + 1 : K) ^ k * q ^ (n + 1) / (1 - q ^ (n + 1))

def tateCurve (q : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -5 * tateS 3 q, -(5 * tateS 3 q + 7 * tateS 5 q) / 12⟩

def tateX (u q : K) : K := (∑' n : ℤ, q ^ n * u / (1 - q ^ n * u) ^ 2) - 2 * tateS 1 q

def tateY (u q : K) : K := (∑' n : ℤ, (q ^ n * u) ^ 2 / (1 - q ^ n * u) ^ 3) + tateS 1 q
end TateCurve

end
end Map
