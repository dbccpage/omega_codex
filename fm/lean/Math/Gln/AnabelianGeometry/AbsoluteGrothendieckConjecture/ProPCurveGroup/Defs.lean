import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AnyGenus.Defs

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Fld
variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {Ω : Type} [Field Ω] [Algebra M Ω]
def Ine (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω) : Prop :=
  O.comap (algebraMap M Ω) = V.1 ∧ ∀ z : Ω, z ∈ O ↔ δ z ∈ O
def FixesMaxProPUnramifiedExtension (S : Finset (Place k M)) (γ : Ω ≃ₐ[M] Ω) : Prop := ∀ N : Subgroup (Ω ≃ₐ[M] Ω), N.Normal →
  IsOpen (N : Set (Ω ≃ₐ[M] Ω)) → (∃ e : ℕ, N.index = p ^ e) →
  (∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → Ine V O δ → δ ∈ N) → γ ∈ N
def Grp (S : Finset (Place k M)) {F : Type} [Group F] [TopologicalSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ ∀ γ : Ω ≃ₐ[M] Ω, π γ = 1 ↔ FixesMaxProPUnramifiedExtension p S γ
def Eps (ε : ℕ → k) : Prop := ∀ e : ℕ, IsPrimitiveRoot (ε e) (p ^ e) ∧ ε (e + 1) ^ p = ε e
def NuO (ε : ℕ → k) (V : Place k M) (O : ValuationSubring Ω) (γ : Ω ≃ₐ[M] Ω) : Prop := Ine V O γ ∧
  ∀ (t : M) (e : ℕ) (r : Ω), IsUnif V t → r ^ p ^ e = algebraMap M Ω t →
    γ r = algebraMap M Ω (algebraMap k M (ε e)) * r
def IsCanonicalGeneratorAt₂ (ε : ℕ → k) (V : Place k M) (γ : Ω ≃ₐ[M] Ω) : Prop := ∃ O : ValuationSubring Ω, NuO p ε V O γ
def IsCuspGeneratorFamily (ε : ℕ → k) (S : Finset (Place k M)) {F : Type} [Group F] (π : (Ω ≃ₐ[M] Ω) →* F) {n : ℕ}
    (b : Fin n → Place k M) (x : Fin n → F) : Prop :=
  Function.Injective b ∧ (∀ V : Place k M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧
    ∀ c : Fin n, ∃ γ : Ω ≃ₐ[M] Ω, IsCanonicalGeneratorAt₂ p ε (b c) γ ∧ IsConj (π γ) (x c)
end Fld

section Gp
variable {F : Type} [Group F] [TopologicalSpace F]
def Pre {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop := rel α β x = 1 ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (a b : Fin g → P) (ξ : Fin n → P),
    rel a b ξ = 1 → ∃! t : F →* P, IsLocallyConstant t ∧ (∀ i : Fin g, t (α i) = a i) ∧
      (∀ i : Fin g, t (β i) = b i) ∧ ∀ c : Fin n, t (x c) = ξ c
def IsLocallyConstantCharacter (m : ℕ) (U : Subgroup F) (l : F → ZMod m) : Prop :=
  IsLocallyConstant (fun u : U => l u) ∧ ∀ u ∈ U, ∀ v ∈ U, l (u * v) = l u + l v
def Vals {n : ℕ} (x : Fin n → F) : Prop := ∀ (e : ℕ) (a : Fin n → ZMod (p ^ e)),
  (∃ l : F → ZMod (p ^ e), IsLocallyConstantCharacter (p ^ e) ⊤ l ∧ ∀ c : Fin n, l (x c) = a c) ↔ ∑ c : Fin n, a c = 0
def CuspValuesSumZeroPadicInt {n : ℕ} (x : Fin n → F) : Prop := ∀ a : Fin n → ℤ_[p],
  (∃ l : F → ℤ_[p], IsHom p ⊤ l ∧ ∀ c : Fin n, l (x c) = a c) ↔ ∑ c : Fin n, a c = 0
def CuspValuesSumZeroOnKernel {n : ℕ} (x : Fin n → F) : Prop := ∀ (κ : F → ZMod p) (U : Subgroup F), IsLocallyConstantCharacter p ⊤ κ → κ ≠ 0 →
  (∀ v : F, v ∈ U ↔ κ v = 0) → (∀ c : Fin n, κ (x c) = 0) → ∀ a : Fin n → ZMod p → ZMod p,
    ∑ c : Fin n, ∑ j : ZMod p, a c j = 0 →
    ∃ l : F → ZMod p, IsLocallyConstantCharacter p U l ∧ ∀ (c : Fin n) (t : F), l (t * x c * t⁻¹) = a c (κ t)
def Heis (κ κ' μ : F → ZMod p) : Prop := IsLocallyConstantCharacter p ⊤ κ ∧ IsLocallyConstantCharacter p ⊤ κ' ∧ IsLocallyConstant μ ∧
  ∀ v w : F, μ (v * w) = μ v + μ w + κ v * κ' w
def CupProductNondegenerateAt {n : ℕ} (x : Fin n → F) (c0 : Fin n) : Prop := ∀ κ : F → ZMod p, IsLocallyConstantCharacter p ⊤ κ → κ ≠ 0 →
  (∀ c : Fin n, κ (x c) = 0) → ∃ κ' μ : F → ZMod p, Heis p κ κ' μ ∧ (∀ c : Fin n, κ' (x c) = 0) ∧ μ (x c0) ≠ 0 ∧
    ∀ c : Fin n, c ≠ c0 → μ (x c) = 0
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
def Act (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) : Prop :=
  IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ Continuous (fun q : G1 × F => ρ1 q.1 q.2) ∧
  (∀ τ : padicInertiaSubgroup p, τ ∈ H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1) ∧
  ∀ (τ : H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = ρ τ
def HasHodgeTateWeightsLeOne (ρ : H0 →* MulAut F) (U : Subgroup F) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H U ∧
    ∀ φ : U → ℂ_[p], isContinuousHomToCp p U φ → ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p]) (k : Fin n → ℤ),
      (∀ i : Fin n, isCyclotomicEigenHom p ρ U H (k i) (ψ i) ∧ k i ≤ 1) ∧ φ = fun u : U => ∑ i : Fin n, c i * ψ i u
end Gp

section Ar
variable {G1 : Subgroup (padicAbsGaloisGroup p)} (M : Type) [Field M] [Algebra (Qb p) M] {Ω : Type} [Field Ω] [Algebra M Ω]
def Sec (s : G1 →* RingAut Ω) : Prop :=
  (∀ (σ : G1) (c : Qb p), s σ (algebraMap M Ω (algebraMap (Qb p) M c)) =
    algebraMap M Ω (algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c))) ∧
  (∀ (σ : G1) (z : M), ∃ z' : M, s σ (algebraMap M Ω z) = algebraMap M Ω z') ∧
  ∀ z : Ω, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → s σ z = z
variable {M}
def Fx (s : G1 →* RingAut Ω) (V : Place (Qb p) M) : Prop :=
  ∀ (σ : G1) (z z' : M), s σ (algebraMap M Ω z) = algebraMap M Ω z' → (z ∈ V.1 ↔ z' ∈ V.1)
def IsConjugationAction₂ (s : G1 →* RingAut Ω) {F : Type} [Group F] (π : (Ω ≃ₐ[M] Ω) →* F) (ρ1 : G1 →* MulAut F) : Prop :=
  ∀ (σ : G1) (γ γ' : Ω ≃ₐ[M] Ω), (∀ z : Ω, γ' (s σ z) = s σ (γ z)) → π γ' = ρ1 σ (π γ)
end Ar

section Ln
variable {k : Type} [Field k] [CharZero k] {M : Type} [Field M] [Algebra (RatFunc k) M] [Algebra k M]
def IsBranchLocusOverLine (D : Finset k) (S : Finset (Place k M)) : Prop :=
  2 ≤ D.card ∧ (∀ V : Place k M, V ∈ S ↔ LiesOverInfty V ∨ ∃ a ∈ D, LiesOver V (X - C a)) ∧
  (∀ (a : k) (V : Place k M), a ∉ D → LiesOver V (X - C a) →
    IsUnif V (algebraMap (RatFunc k) M (RatFunc.X - RatFunc.C a))) ∧
  ∃ a ∈ D, ∀ V : Place k M, LiesOver V (X - C a) → IsUnif V (algebraMap (RatFunc k) M (RatFunc.X - RatFunc.C a))
end Ln

def CoreStatement₂ : Prop := p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
    (s : G1 →* RingAut Ω) (π : (Ω ≃ₐ[M] Ω) →* F) (D : Finset (Qb p)) (S : Finset (Place (Qb p) M)) (ε : ℕ → Qb p)
    (n R : ℕ) (b : Fin n → Place (Qb p) M) (x : Fin n → F) (e : Fin R → (⊤ : Subgroup F)),
    IsBranchLocusOverLine D S → Grp p S π → Eps p ε → IsCuspGeneratorFamily p ε S π b x → ProP p F → FreeSys p ⊤ R e → CuspValuesSumZeroPadicInt p x →
    Act p ρ1 ρ → Sec p M s → (∀ V ∈ S, Fx p s V) → IsConjugationAction₂ p s π ρ1 →
    (∀ σ : G1, s σ (algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)) =
      algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)) →
    Module.finrank (RatFunc (Qb p)) M * (D.card - 1) + 1 ≤ R ∧
      (Module.finrank (RatFunc (Qb p)) M * (D.card - 1) + 1 = R → HasHodgeTateWeightsLeOne p ρ ⊤)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
