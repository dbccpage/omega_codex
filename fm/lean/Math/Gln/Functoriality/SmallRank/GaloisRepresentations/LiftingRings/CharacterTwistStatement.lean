import Mathlib

namespace LiftingRingComputation

open Representation

universe u

section Defs
variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

def twist (ρ : Representation C G V) (χ : G →* Cˣ) : Representation C G V where
  toFun g := (χ g : C) • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

def characterRep (θ : G →* Cˣ) : Representation C G C := twist (Representation.trivial C G C) θ

noncomputable def detChar (ρ : Representation C G V) : G →* Cˣ :=
  (LinearMap.det.comp ρ).toHomUnits

def Ind (H : Subgroup G) (θ : H →* Cˣ) : Representation C G (coindV H.subtype (characterRep θ)) :=
  coind H.subtype (characterRep θ)

noncomputable def inducedTwistDet (H : Subgroup G) (θ : H →* Cˣ) :
    Representation C G (coindV H.subtype (characterRep θ)) := twist (Ind H θ) (detChar (Ind H θ))

def IsInvariantForm (ρ : Representation C G V) (B : LinearMap.BilinForm C V) : Prop :=
  ∀ g a b, B (ρ g a) (ρ g b) = B a b

def Distinct (I H : Subgroup G) (θ : H →* Cˣ) : Prop :=
  ∀ w : G, w ∉ H → ∃ a b : H, (a : G) ∈ I ∧ (b : G) = w * a * w⁻¹ ∧ θ a ≠ θ b

def InducedDetTwistProperties (m : ℕ) (I H : Subgroup G) (θ : H →* Cˣ) : Prop :=
  Module.finrank C (coindV H.subtype (characterRep θ)) = m ∧
  (inducedTwistDet H θ).IsIrreducible ∧
  (∃ B, IsInvariantForm (inducedTwistDet H θ) B ∧ B.IsSymm ∧ B.Nondegenerate ∧
    (∀ B', IsInvariantForm (inducedTwistDet H θ) B' → ∃ c : C, B' = c • B) ∧
    (∀ B', IsInvariantForm (Ind H θ) B' ↔ IsInvariantForm (inducedTwistDet H θ) B')) ∧
  (∀ g, LinearMap.det (inducedTwistDet H θ g) = 1) ∧
  (∀ (V : Type u) [AddCommGroup V] [Module C V] (ρ : Representation C G V) (v : V),
    Module.finrank C V = m → v ≠ 0 → (∀ h : H, ρ h v = (θ h : C) • v) →
    Nonempty (ρ.Equiv (Ind H θ))) ∧
  (∀ (V : Type u) [AddCommGroup V] [Module C V] (ρ : Representation C G V) (v : V)
    (χ : G →* Cˣ), Module.finrank C V = m → v ≠ 0 →
    (∀ h : H, (h : G) ∈ I → ρ h v = ((θ h : C) * (χ h : C)) • v) → ρ.IsIrreducible)

end Defs

def UnitSquare : Prop :=
  ∀ (O L : Type u) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field L] [Algebra O L]
    [IsFractionRing O L] (ϖ y : O) (a : L), Prime ϖ → ϖ ∣ 2 →
    a ^ 2 = algebraMap O L (1 + ϖ * y) → ϖ ∣ y

def Mackey : Prop :=
  ∀ (C G : Type u) [Field C] [Group G] (m : ℕ) (I H : Subgroup G) [I.Normal] [H.Normal]
    (θ : H →* Cˣ), Odd m → H.index = m → I ≤ H → θ ^ 2 = 1 → Distinct I H θ → InducedDetTwistProperties m I H θ

structure Dyadic (F Ω W : Type u) [Field F] [Field Ω] [Algebra F Ω] [Group W] (m : ℕ) where
  𝒪 : ValuationSubring Ω
  ϖ : F
  x : Ω
  α : Ω
  K : IntermediateField F Ω
  L : IntermediateField F Ω
  ι : W →* (Ω ≃ₐ[F] Ω)
  stable : ∀ (σ : Ω ≃ₐ[F] Ω), ∀ a ∈ 𝒪, σ a ∈ 𝒪
  two : 𝒪.valuation 2 < 1
  ϖ_ne : ϖ ≠ 0
  ϖ_lt : 𝒪.valuation (algebraMap F Ω ϖ) < 1
  unif : ∀ a ∈ L, 𝒪.valuation a < 1 → 𝒪.valuation a ≤ 𝒪.valuation (algebraMap F Ω ϖ)
  le : K ≤ L
  normalK : Normal F K
  normalL : Normal F L
  deg : Module.finrank F K = m
  xK : x ∈ K
  xO : x ∈ 𝒪
  xk : ∀ a : F, ¬ 𝒪.valuation (x - algebraMap F Ω a) < 1
  sq : α ^ 2 = 1 + algebraMap F Ω ϖ * x
  inertia : L.fixingSubgroup ≤ ι.range
  frob : ∃ w, ι w ∉ K.fixingSubgroup

def InducedTwistIrreducibleOrthogonal : Prop :=
  ∀ (F Ω W C : Type u) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [Group W]
    [Field C] (m : ℕ) (D : Dyadic F Ω W m), m.Prime → Odd m → (2 : C) ≠ 0 →
    ∃ θ : (D.K.fixingSubgroup.comap D.ι) →* Cˣ,
      (∀ h : D.K.fixingSubgroup.comap D.ι, (D.ι h D.α = D.α ∧ θ h = 1) ∨ (D.ι h D.α = -D.α ∧ θ h = -1)) ∧
      (D.K.fixingSubgroup.comap D.ι).index = m ∧
      Distinct (D.L.fixingSubgroup.comap D.ι) _ θ ∧
      InducedDetTwistProperties m (D.L.fixingSubgroup.comap D.ι) _ θ

def Clifford : Prop :=
  ∀ (C G V : Type u) [Field C] [Group G] [AddCommGroup V] [Module C V] (m : ℕ)
    (ρ : Representation C G V) (N : Subgroup G) [N.Normal], m.Prime → Module.finrank C V = m →
    ρ.IsIrreducible →
    Representation.IsIrreducible (ρ.comp N.subtype) ∨ (∀ n ∈ N, ∃ c : C, ∀ v, ρ n v = c • v) ∨
      ∃ (H : Subgroup G) (χ : H →* Cˣ), N ≤ H ∧ H.index = m ∧ Nonempty (ρ.Equiv (Ind H χ))

noncomputable def matRep {C G : Type u} [Field C] [Group G] {m : ℕ} (r : G →* GL (Fin m) C) :
    Representation C G (Fin m → C) :=
  (Matrix.toLinAlgEquiv' (R := C) (n := Fin m)).toMonoidHom.comp ((Units.coeHom _).comp r)

def SelfDualPrimeRankStrongIrreducibility : Prop :=
  ∀ (F C : Type u) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field C]
    [TopologicalSpace C] [IsTopologicalDivisionRing C] [T2Space C] (m : ℕ)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin m) C)
    (ε : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Cˣ)
    (HT : IntermediateField F (AlgebraicClosure F) → Multiset ℤ),
    m.Prime → Odd m → (∀ i j, Continuous fun s => (r s).val i j) →
    (Continuous fun s => (ε s : C)) → (matRep r).IsIrreducible →
    (HT ⊥).Nodup →
    (∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L → HT L = HT ⊥) →
    (∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L →
      (∀ s ∈ L.fixingSubgroup, ∃ c : C, ∀ v, matRep r s v = c • v) →
      ∃ a, HT L = Multiset.replicate m a) →
    (∀ (M : IntermediateField F (AlgebraicClosure F)) (χ : M.fixingSubgroup →* Cˣ)
      (v : Fin m → C), FiniteDimensional F M →
      (∀ (M₀ : Subfield M) [CharZero M₀], ¬ NumberField.IsCMField M₀) →
      (Continuous fun s => (χ s : C)) → v ≠ 0 → (∀ s, matRep r s.1 v = (χ s : C) • v) →
      ∃ k : ℤ, IsOfFinOrder (χ * (ε.comp M.fixingSubgroup.subtype) ^ (-k))) →
    ∀ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L →
      Representation.IsIrreducible ((matRep r).comp L.fixingSubgroup.subtype)

end LiftingRingComputation
