import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ IsPlaceOverPoint AtI Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Can CanI Out IsEmbeddingOverBase)
noncomputable section

def IsLargeCircleMonodromy {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (g : G) : Prop :=
  ∃ (T : ℝ) (sL sT sR sB : ℂ → (R →ₐ[ℂ] ℂ)), 0 < T ∧
    CurveFundamentalGroupGenerators.Sec x {u : ℂ | u.re < -T} sL ∧ CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < u.im} sT ∧
    CurveFundamentalGroupGenerators.Sec x {u : ℂ | T < u.re} sR ∧ CurveFundamentalGroupGenerators.Sec x {u : ℂ | u.im < -T} sB ∧
    ∀ u : ℂ, (u.re < -T → T < u.im → sL u = sT u) ∧ (T < u.re → T < u.im → sT u = sR u) ∧
      (u.re < -T → u.im < -T → sL u = sB u) ∧ (T < u.re → u.im < -T → CurveFundamentalGroupGenerators.Rel ρ g (sR u) (sB u))

section Ln
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
def Adm {m : ℕ} (y : Fin m → K) (V : Subgroup (Geo K Ω)) : Prop := V.Normal ∧ IsOpen (V : Set (Geo K Ω)) ∧
  ∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → δ ∈ V
def FixesMaximalUnramifiedOutside {m : ℕ} (y : Fin m → K) (γ : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ h : γ ∈ Geo K Ω,
  ∀ V : Subgroup (Geo K Ω), Adm K y V → (⟨γ, h⟩ : Geo K Ω) ∈ V
def Grp {m : ℕ} (y : Fin m → K) {F : Type} [Group F] [TopologicalSpace F] (π : Geo K Ω →* F) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ ∀ γ : Geo K Ω, π γ = 1 ↔ FixesMaximalUnramifiedOutside K y (γ : Ω ≃ₐ[RatFunc K] Ω)
def IsInertiaGeneratingTuple {m : ℕ} (y : Fin m → K) (δ : Fin (m + 1) → Geo K Ω) : Prop :=
  (∀ c : Fin m, ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧
    Ine K O (δ c.castSucc : Ω ≃ₐ[RatFunc K] Ω)) ∧
  (∃ O : ValuationSubring Ω, AtI K O ∧ Ine K O (δ (Fin.last m) : Ω ≃ₐ[RatFunc K] Ω)) ∧
  ∀ V : Subgroup (Geo K Ω), Adm K y V → (List.ofFn δ).prod ∈ V ∧ Subgroup.closure (Set.range δ) ⊔ V = ⊤
variable (Ω) in
def Quo {m : ℕ} (y : Fin m → K) : Prop := ∀ (G : Type) [Group G] [Finite G] (g : Fin m → G),
  Subgroup.closure (Set.range g) = ⊤ → ∃ q : Geo K Ω →* G, Function.Surjective q ∧ Adm K y q.ker
variable {K}
def Sys (ζ : ℕ+ → Ω) : Prop :=
  (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) ∧ ∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M
variable (K)
def AreCanonicalGenerators {m : ℕ} (y : Fin m → K) (ζ : ℕ+ → Ω) (ν : Fin (m + 1) → Geo K Ω) : Prop :=
  (∀ c : Fin m, Can K ζ (algebraMap K Ω (y c)) (ν c.castSucc : Ω ≃ₐ[RatFunc K] Ω)) ∧
  CanI K ζ (ν (Fin.last m) : Ω ≃ₐ[RatFunc K] Ω)
end Ln

section Rs
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] (ι : Kb k →+* Ω)
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω'] (ι' : Kb k →+* Ω')
  (J : Ω →+* Ω') (res : (Ω' ≃ₐ[RatFunc K] Ω') →* (Ω ≃ₐ[RatFunc k] Ω))
structure IsRestrictionAlongEmbedding : Prop where
  cst : ∀ s : Kb k, J (ι s) = ι' s
  mapCoordinate : J (algebraMap (RatFunc k) Ω RatFunc.X) = algebraMap (RatFunc K) Ω' RatFunc.X
  eqv : ∀ (γ : Ω' ≃ₐ[RatFunc K] Ω') (z : Ω), J (res γ z) = γ (J z)
  cont : Continuous res
  geo : ∀ γ ∈ Geo K Ω', res γ ∈ Geo k Ω
  onto : ∀ δ ∈ Geo k Ω, ∃ γ ∈ Geo K Ω', res γ = δ
structure RestrictionRespectsInertia : Prop where
  out : ∀ (m : ℕ) (y : Fin m → k) (γ : Ω' ≃ₐ[RatFunc K] Ω'), Out K (fun c : Fin m => algebraMap k K (y c)) γ →
    res γ = 1 ∨ Out k y (res γ)
  up : ∀ (m : ℕ) (y : Fin m → k) (δ : Ω ≃ₐ[RatFunc k] Ω), Out k y δ →
    ∃ γ : Ω' ≃ₐ[RatFunc K] Ω', Out K (fun c : Fin m => algebraMap k K (y c)) γ ∧ ∃ g ∈ Geo k Ω, res γ = g * δ * g⁻¹
  ine : ∀ (O : ValuationSubring Ω') (γ : Ω' ≃ₐ[RatFunc K] Ω'), Ine K O γ → Ine k (O.comap J) (res γ)
  liesOverPoint₄ : ∀ (O : ValuationSubring Ω') (a : k), IsPlaceOverPoint K O (algebraMap K Ω' (algebraMap k K a)) →
    IsPlaceOverPoint k (O.comap J) (algebraMap k Ω a)
  atI : ∀ O : ValuationSubring Ω', AtI K O → AtI k (O.comap J)
  can : ∀ (ε : ℕ+ → Kb k) (a : k) (ν : Ω' ≃ₐ[RatFunc K] Ω'),
    Can K (fun M : ℕ+ => ι' (ε M)) (algebraMap K Ω' (algebraMap k K a)) ν →
    Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω a) (res ν)
  canI : ∀ (ε : ℕ+ → Kb k) (ν : Ω' ≃ₐ[RatFunc K] Ω'), CanI K (fun M : ℕ+ => ι' (ε M)) ν →
    CanI k (fun M : ℕ+ => ι (ε M)) (res ν)
end Rs

section Mp
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ}
  (x : Fin (m + 3) → E) (K : Type) [Field K] [Algebra k K] (y : Fin (m + 2) → K) {Ω : Type} [Field Ω] [Algebra K Ω]
  [Algebra (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E)
def MpA : Prop := IsEmbeddingOverBase K ι ∧ Continuous π ∧
  (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb k), ι (pr (π γ) z) = γ (ι z)) ∧
  (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Out K y γ → π γ = 1) ∧
  (∀ c : Fin (m + 2), ∃ (ν : Ω ≃ₐ[RatFunc K] Ω), ∃ f ∈ pr.ker,
    Can K (fun M : ℕ+ => ι (ε M)) (algebraMap K Ω (y c)) ν ∧ π ν = f * x c.castSucc * f⁻¹) ∧
  (∃ (ν : Ω ≃ₐ[RatFunc K] Ω), ∃ f ∈ pr.ker,
    CanI K (fun M : ℕ+ => ι (ε M)) ν ∧ π ν = f * x (Fin.last (m + 2)) * f⁻¹) ∧
  ∀ f ∈ pr.ker, ∃ γ ∈ Geo K Ω, π γ = f
end Mp

section Top
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ}
  (x : Fin (m + 3) → E) (y : Fin (m + 2) → k) {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra (RatFunc k) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E)
def IsMarkedUnramifiedLineGroup : Prop := MpA pr ε x k y ι π ∧ Function.Surjective π ∧
  ∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ FixesMaximalUnramifiedOutside k y γ
end Top

section Lq
variable (p : ℕ) [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] (π0 : E →* (⊤ : Subgroup (padicAbsGaloisGroup p)))
  {m : ℕ} (x : Fin (m + 1) → π0.ker) (y : Fin m → ℚ_[p]) {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω]
  [Algebra (RatFunc ℚ_[p]) Ω] (ι0 : Qb p →+* Ω) (ζ : ℕ+ → Ω) (φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E)
def IsMarkedLineQuotient : Prop := (∀ c : ℚ_[p], ι0 (algebraMap ℚ_[p] (Qb p) c) = algebraMap ℚ_[p] Ω c) ∧
  Continuous φ ∧ Function.Surjective φ ∧
  (∀ (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (s : Qb p), ι0 ((π0 (φ γ) : padicAbsGaloisGroup p) s) = γ (ι0 s)) ∧
  (∀ γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω, Out ℚ_[p] y γ → φ γ = 1) ∧ Sys ζ ∧
  (∀ c : Fin m, ∃ (ν : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (f : π0.ker), Can ℚ_[p] ζ (algebraMap ℚ_[p] Ω (y c)) ν ∧
    φ ν = ((f * x c.castSucc * f⁻¹ : π0.ker) : E)) ∧
  ∃ (ν : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (f : π0.ker), CanI ℚ_[p] ζ ν ∧ φ ν = ((f * x (Fin.last m) * f⁻¹ : π0.ker) : E)
end Lq

end
end AbsoluteGrothendieck.PuncturedLineGroup
