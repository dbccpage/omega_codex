import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.Statements.MoretBailly.TotallySplit
open Polynomial Matrix EllipticTateModule
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
section defs
variable {K : Type} [Field K]
def IsTorsionBasis₂ (W : WeierstrassCurve K) (l : ℕ) (β : (Fin 2 → ZMod l) →+ Pt W) : Prop :=
  Function.Injective β ∧ ∀ P : Pt W, l • P = 0 → P ∈ Set.range β
def Eqv (W : WeierstrassCurve K) {l : ℕ} (β : (Fin 2 → ZMod l) →+ Pt W) (g : Matrix (Fin 2) (Fin 2) (ZMod l))
    (σ : K → K) (M : Matrix (Fin 2) (Fin 2) (ZMod l)) : Prop := ∀ m, β (g *ᵥ (M *ᵥ m)) = pm W W σ (β (g *ᵥ m))
def yc {W : WeierstrassCurve K} : Pt W → K
  | .zero => 0
  | .some _ y _ => y
def HasIntegralCoefficients₃ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (W : WeierstrassCurve K) : Prop :=
  v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1
abbrev AlgClosureRatFunc (K : Type) [Field K] : Type := AlgebraicClosure (FractionRing K[X])
structure PlaceOverPoint₂ (a : K) where
  O : ValuationSubring (AlgClosureRatFunc K)
  π : AlgClosureRatFunc K → K
  rd : IsResidueEmbedding O.valuation π
  pol : ∀ p : K[X], algebraMap K[X] (AlgClosureRatFunc K) p ∈ O ∧ π (algebraMap K[X] (AlgClosureRatFunc K) p) = p.eval a
def Geo (h : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K) : Prop := ∀ p : K[X], h (algebraMap K[X] (AlgClosureRatFunc K) p) = algebraMap K[X] (AlgClosureRatFunc K) p
end defs
structure Fam {F : Type} [Field F] (W : WeierstrassCurve F[X]) : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  s₂ : W.a₂.comp (-X) = -W.a₂
  s₄ : W.a₄.comp (-X) = W.a₄
  s₆ : W.a₆.comp (-X) = -W.a₆
  z₄ : W.a₄.eval 0 = -1
  n₂ : W.a₂.eval 1 = 1
  n₄ : W.a₄.eval 1 = 0
  n₆ : W.a₆.eval 1 = 0
  d₆ : (derivative W.a₆).eval 1 ≠ 0
section fam
variable {F : Type} [Field F] (Fb : Type) [Field Fb] [Algebra F Fb] (W : WeierstrassCurve F[X])
def gen : WeierstrassCurve (AlgClosureRatFunc Fb) := W.map ((algebraMap Fb[X] (AlgClosureRatFunc Fb)).comp (mapRingHom (algebraMap F Fb)))
def spc (a : Fb) : WeierstrassCurve Fb := W.map (eval₂RingHom (algebraMap F Fb) a)
end fam
def ev2 {F : Type} [Field F] {k : Type} [Field k] [Algebra F k] (Φ : F[X][Y]) (a b : k) : k :=
  (Φ.map (mapRingHom (algebraMap F k))).evalEval a b
structure Lev (F Fb : Type) [Field F] [Field Fb] [Algebra F Fb] (l : Fin 2 → ℕ)
    (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))) : Prop where
  prime : ∀ i, (l i).Prime
  odd : ∀ i, l i ≠ 2
  ne : l 0 ≠ l 1
  opn : ∃ N : IntermediateField F Fb, FiniteDimensional F N ∧ ∀ σ ∈ N.fixingSubgroup, ∀ i, ρ i σ = 1

def AuxiliaryCurveExists : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (S : Type) [Finite S] [Nonempty S] (k : S → Type) [∀ v, NontriviallyNormedField (k v)] [∀ v, ProperSpace (k v)]
  [∀ v, Algebra F (k v)] (Ω : S → Type) [∀ v, Field (Ω v)] [∀ v, Algebra (k v) (Ω v)] (j : ∀ v, Fb →+* Ω v)
  (D : S → Set (Fb ≃ₐ[F] Fb)), ¬ IsSquare (-1 : F) → DenseRange (fun (x : F) (v : S) => algebraMap F (k v) x) →
  (∀ v x, j v (algebraMap F Fb x) = algebraMap (k v) (Ω v) (algebraMap F (k v) x)) →
  (∀ v x, (∀ σ ∈ D v, σ x = x) → j v x ∈ Set.range (algebraMap (k v) (Ω v))) →
  ∀ (E E₁ : WeierstrassCurve F), E.a₁ = 0 → E.a₃ = 0 → E.Δ ≠ 0 → E₁.a₁ = 0 → E₁.a₃ = 0 → E₁.Δ ≠ 0 →
  ∀ (l : Fin 2 → ℕ) (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))), Lev F Fb l ρ →
  ∀ β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (E.map (algebraMap F Fb)), (∀ i, IsTorsionBasis₂ _ _ (β i)) →
  (∀ i (σ : Fb ≃ₐ[F] Fb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det) → ∀ S₀ : Set S,
  (∀ v ∈ S₀, ∀ i, ∃ g, g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ (β i) g σ (ρ i σ).val) →
  (∀ v ∉ S₀, ∀ i (β₁ : (Fin 2 → ZMod (l i)) →+ Pt (E₁.map (algebraMap F Fb))), IsTorsionBasis₂ _ _ β₁ →
    ∃ g, g.det = 1 ∧ ∀ σ ∈ D v, Eqv _ β₁ g σ (ρ i σ).val) →
  ∀ U : ∀ v, Set (k v × k v × k v), (∀ v, IsOpen (U v)) →
  (∀ v ∈ S₀, (algebraMap F _ E.a₂, algebraMap F _ E.a₄, algebraMap F _ E.a₆) ∈ U v) →
  (∀ v ∉ S₀, (algebraMap F _ E₁.a₂, algebraMap F _ E₁.a₄, algebraMap F _ E₁.a₆) ∈ U v) →
  ∃ (N : IntermediateField F Fb) (A : WeierstrassCurve Fb), FiniteDimensional F N ∧ Normal F N ∧
    (∀ v, ∀ x ∈ N, j v x ∈ Set.range (algebraMap (k v) (Ω v))) ∧
    A.a₁ = 0 ∧ A.a₃ = 0 ∧ A.Δ ≠ 0 ∧ A.a₂ ∈ N ∧ A.a₄ ∈ N ∧ A.a₆ ∈ N ∧
    (∀ i, ∃ α : (Fin 2 → ZMod (l i)) →+ Pt A, IsTorsionBasis₂ A _ α ∧ ∀ σ ∈ N.fixingSubgroup, Eqv A α 1 σ (ρ i σ).val) ∧
    ∀ v (σ : Fb ≃ₐ[F] Fb), ∃ p ∈ U v, j v (σ A.a₂) = algebraMap _ _ p.1 ∧ j v (σ A.a₄) = algebraMap _ _ p.2.1 ∧
      j v (σ A.a₆) = algebraMap _ _ p.2.2

namespace T
def UnitOrderTorsionIntegral : Prop := ∀ (K : Type) [Field K] (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  (W : WeierstrassCurve K) (P : Pt W) (n : ℕ), W.Δ ≠ 0 → HasIntegralCoefficients₃ v W → v n = 1 → n • P = 0 → v (xc P) ≤ 1 ∧ v (yc P) ≤ 1
def NodalInertiaUnipotent : Prop := ∀ (K K' : Type) [Field K] [Field K'] [CharZero K'] (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) (π : K → K') (W : WeierstrassCurve K) (l : ℕ), IsResidueEmbedding v π → W.Δ ≠ 0 → W.a₁ = 0 → W.a₃ = 0 →
  v W.a₆ < 1 → W.a₆ ≠ 0 → v (W.a₂ - 1) ≤ v W.a₆ → v W.a₄ ≤ v W.a₆ → l.Prime → l ≠ 2 →
  (∀ h : K ≃+* K, W.map (h : K →+* K) = W → (∀ z, v (h z) = v z) → (∀ z, v z ≤ 1 → π (h z) = π z) →
    ∀ P : Pt W, l • P = 0 → pm W W h (pm W W h P - P) = pm W W h P - P) ∧
  (Nat.card {P : Pt W // l • P = 0} = l ^ 2 → ∃ P : Pt W, l • P = 0 ∧ v (xc P) < 1 ∧ v (yc P) < 1 ∧
    ¬ (v (xc P) ≤ v W.a₆ ∧ v (yc P) ≤ v W.a₆))
def PlacesDetectIntegrality : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], (∀ a : K, Nonempty (PlaceOverPoint₂ a)) ∧
  (∀ z : AlgClosureRatFunc K, (∀ (a : K) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral K[X] z) ∧
  (∀ z : AlgClosureRatFunc K, IsIntegral K[X] z → (∀ h, Geo h → h z = z) → z ∈ Set.range (algebraMap K[X] (AlgClosureRatFunc K))) ∧
  ∀ θ : K[X] ≃+* K[X], ∃ g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K, ∀ p, g (algebraMap K[X] (AlgClosureRatFunc K) p) = algebraMap K[X] (AlgClosureRatFunc K) (θ p)
def DecompositionGroupsLarge : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (a : K) (p : PlaceOverPoint₂ a) (σ : K ≃+* K)
  (θ : K[X] ≃+* K[X]), (∀ q : K[X], (θ q).eval a = σ (q.eval a)) → ∃ g : AlgClosureRatFunc K ≃+* AlgClosureRatFunc K,
  (∀ q, g (algebraMap K[X] (AlgClosureRatFunc K) q) = algebraMap K[X] (AlgClosureRatFunc K) (θ q)) ∧ (∀ z, g z ∈ p.O ↔ z ∈ p.O) ∧
    ∀ z ∈ p.O, p.π (g z) = σ (p.π z)
def InertiaFieldUnramified₂ : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (a : K) (p : PlaceOverPoint₂ a),
  (∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → ∀ z, p.O.valuation (h z) = p.O.valuation z ∧
    (z ∈ p.O → p.π (h z) = p.π z)) ∧
  ∀ x, p.O.valuation x < 1 → (∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → h x = x) →
    p.O.valuation x ≤ p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) (X - C a))
def TwoTransvections : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : Subgroup (GL (Fin 2) (ZMod l))) (u : GL (Fin 2) (ZMod l))
  (𝒳 : Set (GL (Fin 2) (ZMod l))), u ∈ N → u ≠ 1 → (u.val - 1) * (u.val - 1) = 0 →
  (∀ x ∈ 𝒳, ∀ n ∈ N, x * n * x⁻¹ ∈ N) → (∀ w : Fin 2 → ZMod l, w ≠ 0 → ∃ x ∈ 𝒳, ∀ c : ZMod l, x.val *ᵥ w ≠ c • w) →
  ∀ g : GL (Fin 2) (ZMod l), g.val.det = 1 → g ∈ N
def TorsionBasisReduction : Prop := (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (W : WeierstrassCurve K) (l : ℕ), l.Prime →
    W.Δ ≠ 0 → (∃ β, IsTorsionBasis₂ W l β) ∧ Finite {β // IsTorsionBasis₂ W l β} ∧ ∀ β, IsTorsionBasis₂ W l β →
      (∀ β', IsTorsionBasis₂ W l β' → ∃ g : GL (Fin 2) (ZMod l), ∀ m, β' m = β (g.val *ᵥ m)) ∧
      (∀ g : GL (Fin 2) (ZMod l), ∃ β', IsTorsionBasis₂ W l β' ∧ ∀ m, β' m = β (g.val *ᵥ m)) ∧
      ∀ f : Pt W →+ Pt W, Function.Injective f → ∃! g : GL (Fin 2) (ZMod l), ∀ m, f (β m) = β (g.val *ᵥ m)) ∧
  ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosed Fb]
    (W : WeierstrassCurve F[X]) (a : Fb) (p : PlaceOverPoint₂ a), (spc Fb W a).Δ ≠ 0 → (gen Fb W).Δ ≠ 0 ∧
    ∃ r : Pt (gen Fb W) →+ Pt (spc Fb W a), (∀ (n : ℕ) P, n ≠ 0 → n • P = 0 → xc P ∈ p.O ∧ yc P ∈ p.O ∧
      xc (r P) = p.π (xc P) ∧ yc (r P) = p.π (yc P) ∧ (r P = 0 → P = 0)) ∧
      ∀ l : ℕ, l.Prime → (∀ α, IsTorsionBasis₂ (gen Fb W) l α → IsTorsionBasis₂ _ l (r.comp α)) ∧
        ∀ β, IsTorsionBasis₂ (spc Fb W a) l β → ∃! α, IsTorsionBasis₂ (gen Fb W) l α ∧ r.comp α = β
def GeometricMonodromyStatement : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (W : WeierstrassCurve F[X]), ¬ IsSquare (-1 : F) → Fam W → ∀ l l' : ℕ, l.Prime → l'.Prime → l ≠ 2 → l' ≠ 2 → l ≠ l' →
  ∀ α, IsTorsionBasis₂ (gen Fb W) l α → ∀ g : Matrix (Fin 2) (Fin 2) (ZMod l), g.det = 1 → ∃ h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb, Geo h ∧
    Eqv _ α 1 h g ∧ ∀ P : Pt (gen Fb W), l' • P = 0 → pm _ _ h P = P
def EquivariantSeparatingFunctions : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (M J : Type) [Fintype M] [Finite J] (act : (Fb ≃ₐ[F] Fb) →* Equiv.Perm M) (N : IntermediateField F Fb),
  FiniteDimensional F N → (∀ σ ∈ N.fixingSubgroup, act σ = 1) → ∀ δ : J → M → Fb, (∀ s, δ s ≠ 0) →
  ∃ c : M → Fb, (∀ σ m, c (act σ m) = σ (c m)) ∧ ∀ s, ∑ m, c m * δ s m ≠ 0
def GeometricIrreducibilityAndFamily : Prop := (∀ (F : Type) [Field F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] (Φ : F[X][Y]),
    Φ.Monic → Irreducible (Φ.map (mapRingHom (algebraMap F Fb))) →
    ∀ (k : Type) [Field k] [Algebra F k], Irreducible (Φ.map (mapRingHom (algebraMap F k)))) ∧
  ∀ (F : Type) [Field F] [CharZero F] (E E₁ : WeierstrassCurve F), E.a₁ = 0 → E.a₃ = 0 → E₁.a₁ = 0 → E₁.a₃ = 0 →
    ∃ W : WeierstrassCurve F[X], Fam W ∧ W.map (evalRingHom 2) = E ∧ W.map (evalRingHom 3) = E₁
def TwistedCurvePlaneModel₂ : Prop := ∀ (F : Type) [Field F] [CharZero F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb]
  (W : WeierstrassCurve F[X]), ¬ IsSquare (-1 : F) → Fam W → (spc Fb W 2).Δ ≠ 0 → (spc Fb W 3).Δ ≠ 0 →
  ∀ (l : Fin 2 → ℕ) (ρ : ∀ i, (Fb ≃ₐ[F] Fb) →* GL (Fin 2) (ZMod (l i))), Lev F Fb l ρ →
  ∀ β : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W 2), (∀ i, IsTorsionBasis₂ _ _ (β i)) →
  (∀ i (σ : Fb ≃ₐ[F] Fb) M, Eqv _ (β i) 1 σ M → M.det = (ρ i σ).val.det) →
  ∃ Φ Ψ : F[X][Y], Φ.Monic ∧ Irreducible (Φ.map (mapRingHom (algebraMap F Fb))) ∧ Φ ∣ Ψ ∧
    (∀ a b : Fb, (spc Fb W a).Δ ≠ 0 → ev2 Φ a b = 0 → ev2 (derivative Ψ) a b ≠ 0 →
      ∀ i, ∃ α : (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W a), IsTorsionBasis₂ _ _ α ∧
        ∀ σ : Fb ≃ₐ[F] Fb, σ a = a → σ b = b → Eqv _ α 1 σ (ρ i σ).val) ∧
    (∀ g : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (g i).det = 1) → ∃ b : Fb, ev2 Φ 2 b = 0 ∧
      ev2 (derivative Ψ) 2 b ≠ 0 ∧ ∀ σ : Fb ≃ₐ[F] Fb, (∀ i, Eqv _ (β i) (g i) σ (ρ i σ).val) → σ b = b) ∧
    ∃ β₁ : ∀ i, (Fin 2 → ZMod (l i)) →+ Pt (spc Fb W 3), (∀ i, IsTorsionBasis₂ _ _ (β₁ i)) ∧
      ∀ g : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (g i).det = 1) → ∃ b : Fb, ev2 Φ 3 b = 0 ∧
      ev2 (derivative Ψ) 3 b ≠ 0 ∧ ∀ σ : Fb ≃ₐ[F] Fb, (∀ i, Eqv _ (β₁ i) (g i) σ (ρ i σ).val) → σ b = b
end T
end MoretBaillyTheory
