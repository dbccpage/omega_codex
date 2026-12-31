import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {C G W W' : Type} [Field C] [Group G] [AddCommGroup W] [Module C W] [AddCommGroup W'] [Module C W']
def hm (ρ : G → End C W) (ρ' : G → End C W') (y : G) : End C (W →ₗ[C] W') := LinearMap.llcomp C W W' W' (ρ' y) ∘ₗ LinearMap.lcomp C W' (ρ y⁻¹)
def hz (z : (End C W)ˣ) (z' : (End C W')ˣ) : (End C (W →ₗ[C] W'))ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv ((LinearMap.GeneralLinearGroup.toLinearEquiv z).arrowCongr (LinearMap.GeneralLinearGroup.toLinearEquiv z'))
def ex (c : G → W) : (G →₀ C) →ₗ[C] W := Finsupp.linearCombination C c
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (O : OpenSubgroup X.F) {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (ρ : X.F → End ℂ_[p] W)
abbrev o1 : X.F → End ℂ_[p] ℂ_[p] := 1
def P2 (z : (End ℂ_[p] W)ˣ) : Prop := IsInnerPart ζ O ρ z ∧ IsInnerPart ζ O (hm ρ o1) (hz z 1)
def KillsModuleAndUnit (a : X.F →₀ ℂ_[p]) : Prop := (∀ y ∈ a.support, y ∈ O) ∧ ex ρ a = 0 ∧ ex (1 : X.F → ℂ_[p]) a = 0
def HasNoTrivialFactor : Prop := ∀ O' ≤ O, 1 ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O')
abbrev rj {ι : Type} [Fintype ι] [DecidableEq ι] (r : X.E → Matrix ι ι ℚ_[p]) (y : X.F) : End ℂ_[p] (ι → ℂ_[p]) := toLin' (bc (r (X.M.j y)))
def IsInnerPartRemoved (ζ' : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop := IsSemisimplePoint ζ' ∧ ∀ (m : ℕ) (r : X.E → Matrix (Fin m) (Fin m) ℚ_[p]), IsOpenSubgroupRepresentation r → ∃ O z, IsInnerPart ζ O (rj r) z ∧ toLin' (mz ζ r) = toLin' (mz ζ' r) * z
end
def A2 (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), ((X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) → OpenSubgroup X.F → ∀ (W W' : Type) [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'],
  (X.F → End ℂ_[p] W) → (X.F → End ℂ_[p] W') → Prop) : Prop := ForallFunctionalAndModule fun p _ g n X ζ O W _ _ => ∀ (W' : Type) [AddCommGroup W'] [Module ℂ_[p] W'] ρ ρ', IsAdmissibleRepresentation₂ O ρ → IsAdmissibleRepresentation₂ O ρ' → T p g n X ζ O W W' ρ ρ'
def CocycleFaithfulRestrictionLifting : Prop := A2 fun p _ _ _ _ _ O W W' _ _ _ _ ρ ρ' => (∀ ψ : W →ₗ[ℂ_[p]] W', (∀ V, ∃ O' ≤ O ⊓ V, ∀ c, IsAdmissibleCocycle O' ρ c → Bd O' ρ' (ψ ∘ c)) → ψ = 0) ∧ (∀ O' ≤ O, ∀ c, IsAdmissibleCocycle O ρ c → Bd O' ρ c → Bd O ρ c) ∧
  (∃ V, ∀ O' ≤ O ⊓ V, Nontrivial W → ∃ c : Fin 2 → _, (∀ i, IsAdmissibleCocycle O' ρ (c i)) ∧ ∀ a : Fin 2 → ℂ_[p], Bd O' ρ (∑ i, a i • c i) → a = 0) ∧
  ∀ ψ : W →ₗ[ℂ_[p]] W', (∀ y ∈ O, ψ ∘ₗ ρ y = ρ' y ∘ₗ ψ) → Function.Surjective ψ → HasNoTrivialFactor O ρ → ∀ c', IsAdmissibleCocycle O ρ' c' → ∃ c, IsAdmissibleCocycle O ρ c ∧ ∀ y ∈ O, ψ (c y) = c' y
def ConjugatingPairFirstFacts : Prop := A2 fun p _ _ _ X ζ O W W' _ _ _ _ ρ ρ' => IsAdmissibleRepresentation₂ O (hm ρ ρ') ∧ ∀ z z', IsSemisimpleConjugatingPair ζ O ρ z → (IsSemisimpleConjugatingPair ζ O ρ' z' → IsSemisimpleConjugatingPair ζ O (hm ρ ρ') (hz z z')) ∧
  (∀ c, IsAdmissibleCocycle O ρ c → (∀ c', Tr ζ O c c' → IsAdmissibleCocycle O ρ (fun y => z.inv (c' y)) ∧ (Bd O ρ c ↔ Bd O ρ fun y => z.inv (c' y))) ∧
    ∃ (s : Finset ℂ_[p]) (d : ℂ_[p] → X.F → W), (∀ y ∈ O, c y = ∑ b ∈ s, d b y) ∧ ∀ b ∈ s, b ≠ 0 ∧ IsAdmissibleCocycle O ρ (d b) ∧ Tr ζ O (d b) fun y => b • z.1 (d b y)) ∧
  (∀ O' ≤ O, IsSemisimpleConjugatingPair ζ O' ρ z ∧ (IsInnerPart ζ O' ρ z ↔ IsInnerPart ζ O ρ z)) ∧ ∀ ψ : W →ₗ[ℂ_[p]] W', (∀ y ∈ O, ψ ∘ₗ ρ y = ρ' y ∘ₗ ψ) → IsInnerPart ζ O ρ z →
    (IsInnerPart ζ O ρ' z' → ψ ∘ₗ z.1 = z'.1 ∘ₗ ψ) ∧ (Function.Bijective ψ → ψ ∘ₗ z.1 = z'.1 ∘ₗ ψ → IsInnerPart ζ O ρ' z')
def ForallRepresentationWithFunctional (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), ((X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) → OpenSubgroup X.F → ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W], (X.F → End ℂ_[p] W) → Prop) : Prop :=
  ForallFunctionalAndModule fun p _ g n X ζ O W _ _ => ∀ ρ, TracesAreFixed ζ → T p g n X ζ O W ρ
def V1 : Prop := ForallRepresentationWithFunctional fun _ _ _ _ _ ζ O _ _ _ ρ => IsSimpleOnOpenSubgroups O ρ → (∃ O' ≤ O, ∃ z, IsSemisimpleConjugatingPair ζ O' ρ z) ∧ ∀ z, IsSemisimpleConjugatingPair ζ O ρ z → IsInnerPart ζ O (hm ρ ρ) (hz z z)
def V2 : Prop := ForallRepresentationWithFunctional fun p _ _ _ X ζ O W _ _ ρ => ∀ z, IsSemisimpleConjugatingPair ζ O ρ z → HasNoTrivialFactor O ρ → (∀ t, (∀ y ∈ O, Commute t (ρ y)) → ∃ s : ℂ_[p], t = s • 1) → ∃ β : (X.F → W) →ₗ[ℂ_[p]] (X.F → Dual ℂ_[p] W) →ₗ[ℂ_[p]] ℂ_[p],
  ∀ v v' w w', IsAdmissibleCocycle O ρ v → IsAdmissibleCocycle O (hm ρ o1) v' → β v v' = 0 → Tr ζ O v w → Tr ζ O v' w' → ∃ O' ≤ O, ∀ a a', KillsModuleAndUnit O' ρ a → KillsModuleAndUnit O' ρ a' →
    ex (fun y => v' y ∘ₗ ρ y) a (ex v a') = ex (fun y => w' y ∘ₗ z.1 ∘ₗ ρ y) a (z.inv (ex w a'))
def V3 : Prop := ForallFunctionalAndModule fun p _ _ _ _ _ O W _ _ => ∀ ρ : _ → End ℂ_[p] W, IsAdmissibleRepresentation₂ O ρ → HasNoTrivialFactor O ρ → (∀ (v : _ → W) (K : Submodule ℂ_[p] W), IsAdmissibleCocycle O ρ v → (∀ a, KillsModuleAndUnit O ρ a → ex v a ∈ K) → ∃ w, ∀ y ∈ O, v y - (ρ y w - w) ∈ K) ∧
  ∀ v', IsAdmissibleCocycle O (hm ρ o1) v' → (∀ a, KillsModuleAndUnit O ρ a → ex (fun y => v' y ∘ₗ ρ y) a = 0) → Bd O (hm ρ o1) v'
def S2 : Prop := ForallRepresentationWithFunctional fun _ _ _ _ _ ζ O _ _ _ ρ => IsSimpleOnOpenSubgroups O ρ → ∃ O' ≤ O, ∃ z, P2 ζ O' ρ z
def S3 : Prop := A2 fun _ _ _ _ _ ζ O _ _ _ _ _ _ ρ ρ' => ∀ z z', TracesAreFixed ζ → IsSimpleOnOpenSubgroups O ρ → IsSimpleOnOpenSubgroups O ρ' → P2 ζ O ρ z → P2 ζ O ρ' z' → IsInnerPart ζ O (hm ρ ρ') (hz z z')
def SU : Prop := ForallRepresentationWithFunctional fun p _ _ _ X ζ O W _ _ ρ => ∀ z, IsSemisimpleConjugatingPair ζ O ρ z → Nontrivial W → ∃ O' ≤ O, ∃ (K : Submodule ℂ_[p] W) (σ : X.F → End ℂ_[p] K) (u : _), IsSimpleOnOpenSubgroups O' σ ∧ IsSemisimpleConjugatingPair ζ O' σ u ∧ (∀ w, (u.1 w).1 = z.1 w ∧ ∀ y ∈ O', (σ y w).1 = ρ y w) ∧
  ∃ (τ : X.F → End ℂ_[p] (W ⧸ K)) (t : _), IsSemisimpleConjugatingPair ζ O' τ t ∧ ∀ w, t.1 (K.mkQ w) = K.mkQ (z.1 w) ∧ ∀ y ∈ O', τ y (K.mkQ w) = K.mkQ (ρ y w)
def InnerPartExistsMultiplicative : Prop := A2 fun _ _ _ _ _ ζ O _ _ _ _ _ _ ρ ρ' => TracesAreFixed ζ → ∀ z, (IsSemisimpleConjugatingPair ζ O ρ z → ∃ O' ≤ O, ∃ u, IsInnerPart ζ O' ρ u ∧ Commute u z) ∧ ∀ z', IsInnerPart ζ O ρ z → IsInnerPart ζ O ρ' z' → IsInnerPart ζ O (hm ρ ρ') (hz z z')
def X1 : Prop := ForallFunctionalAndModule fun p _ _ _ X ζ _ _ _ _ => TracesAreFixed ζ → ∃ ζ', IsInnerPartRemoved ζ ζ' ∧ ∀ f ∈ MatrixCoefficientGerms p X.E, IsLocallyInvariantUnder X.M.j.toMonoidHom.range f → ζ' f = ζ f
def X2 : Prop := ForallFunctionalAndModule fun _ _ _ _ X ζ _ _ _ _ => ∀ ζ' D, IsInnerPartRemoved ζ ζ' → CommutesModuloSubgroup ζ D X.M.j.toMonoidHom.range → CommutesModuloSubgroup ζ' D ⊥
def InnerMapLifting : Prop := ∀ (C W : Type) [Field C] [IsAlgClosed C] [AddCommGroup W] [Module C W] [Module.Finite C W], (∀ s t : End C W, s.IsSemisimple → t.IsSemisimple → Commute s t → IsNilpotent (s - t) → s = t) ∧
  ∀ (A : Subalgebra C (End C W)) (z : (End C W)ˣ) (ξ u : End C W), z.1.IsSemisimple → (∀ a ∈ A, z * a * z.inv ∈ A ∧ Commute ξ a ∧ ∃ b ∈ A, z * a * z.inv * u - u * a = b * ξ) → ξ ∈ A → u ∈ A → IsNilpotent ξ → Commute ξ z → IsUnit u →
    (∃ P : Polynomial C, P.Separable ∧ ∃ b ∈ A, Polynomial.aeval u P = b * ξ) → ∃ b ∈ A, (u + b * ξ).IsSemisimple ∧ Commute (u + b * ξ) z ∧ ∀ a ∈ A, z * a * z.inv * (u + b * ξ) = (u + b * ξ) * a
abbrev ch {p : ℕ} [Fact p.Prime] {Γ : Type} (η : Γ → ℤ_[p]ˣ) (e : Γ) : ℂ_[p] := algebraMap ℚ_[p] _ (η e : ℤ_[p])
def CyclicExtensionStatement : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X _ => ∀ (N : Type) [Group N] [TopologicalSpace N] [Pf N] (q : N →ₜ* X.E) (c : Multiplicative ℤ_[p] →ₜ* N) (D : Subgroup X.E) (ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) J, X.HasInfiniteOrderExponent → X.IsGeometricSubgroup D → Function.Surjective q →
  (∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ ∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (X.χ (X.M.π (q x)) * s))) → J = (X.M.π.comp q).toMonoidHom.ker → IsSemisimplePoint ζ → TracesAreFixed (ζ ∘ₗ LinearMap.funLeft _ _ q) → ζ (ch fun x => X.χ (X.M.π (q x))) = 1 →
  CommutesModuloSubgroup ζ (D.comap q.toMonoidHom) J → ∃ ζ', IsSemisimplePoint ζ' ∧ CommutesModuloSubgroup ζ' (D.comap q.toMonoidHom) ⊥ ∧ ∀ f ∈ MatrixCoefficientGerms p N, IsLocallyInvariantUnder J f → ζ' f = ζ f
def E1 : Prop := ForallFunctionalAndModule fun _ _ g _ X ζ _ _ _ _ => TracesAreFixed ζ → IsIdentityOnLayerHomology (KernelConj X.M) ζ ∧ (g ≠ 0 → ζ (ch fun e => X.χ (X.M.π e)) = 1)
def FreeFactorsInOpenSubgroups : Prop := ForallOpenSubgroupOddPrime fun p _ _ n X O => n ≠ 0 → (∀ y ∈ O, y ≠ 1 → ∃ O' ≤ O, ∃ (k : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p 0 (k + 2) O'), S.c 0 (ofAdd 1) = y) ∧
  ∀ (T : Type) [Group T] [TopologicalSpace T] [Pf T] (_ : CuspidalExtension.ProPSurfaceGroup p 0 3 T) (t : T →ₜ* X.F) (T' : OpenSubgroup T) (l : T → ℂ_[p]), Function.Injective t → IsZeroExtendedHom T'.toSubgroup l →
    ∃ (V : OpenSubgroup X.F) (l' : _), IsZeroExtendedHom V.toSubgroup l' ∧ l' ∘ t = l
def F1 : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X _ => ∀ (U : Up X) (ζ : (MovingCuspNormalizer U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) ζ₂, X.HasInfiniteOrderExponent → IsSemisimplePoint ζ → ζ (ch fun x => X.χ (nb U x)) = 1 → ζ₂ = ζ ∘ₗ LinearMap.funLeft _ _ (MovingCuspNormalizer U).subtype → TracesAreFixed (X := U.fo) ζ₂ → IsInnerPartRemoved (X := U.fo) ζ₂ ζ₂
def OfF : Prop := (K3 → CocyclesFromValues₂ → CocycleFaithfulRestrictionLifting) ∧ (K3 → K4 → CocycleFaithfulRestrictionLifting → ConjugatingPairFirstFacts) ∧ (K3 → K4 → CocycleFaithfulRestrictionLifting → ConjugatingPairFirstFacts → V1) ∧ (OpenSubgroupIsSurfaceGroup₂ → K3 → K4 → RepresentationsFromValues → V2) ∧ (K3 → K4 → CocycleFaithfulRestrictionLifting → ConjugatingPairFirstFacts → V1 → V2 → V3 → S2 ∧ S3) ∧ (K3 → K4 → ConjugatingPairFirstFacts → V1 → SU) ∧ (K3 → K4 → CocycleFaithfulRestrictionLifting → ConjugatingPairFirstFacts → S2 → S3 → SU → InnerPartExistsMultiplicative) ∧
  (K1 → K2 → NaturalFamilyIsPoint → K3 → K4 → ConjugatingPairFirstFacts → V1 → InnerPartExistsMultiplicative → X1) ∧ (K1 → K2 → K3 → K4 → AdmissibleSpaceThickening → CocycleFaithfulRestrictionLifting → ConjugatingPairFirstFacts → X2) ∧ (K1 → K2 → NaturalFamilyIsPoint → K3 → K4 → ConjugatingPairFirstFacts → InnerPartExistsMultiplicative → X1 → X2 → InnerMapLifting → CyclicExtensionStatement) ∧ (K1 → K3 → K4 → AdmissibleSpaceThickening → E1) ∧ (OpenSubgroupIsSurfaceGroup₂ → FreeFactorsInOpenSubgroups) ∧
  (MarkedExtensions₂.SurfaceGroupCuspidalElements → K1 → K2 → K3 → K4 → RepresentationsFromValues → X1 → InnerMapLifting → FreeFactorsInOpenSubgroups → F1) ∧ (MarkedExtensions₂.SurfaceGroupCuspidalElements → MarkedExtensions₂.MovingCuspBasicProperties → K1 → K4 → AdmissibleSpaceThickening → TracesFixedStatement → X2 → CyclicExtensionStatement → E1 → FreeFactorsInOpenSubgroups → F1 → CuspTowerSemisimplePointStatement)
end ProPGrothendieck.IR.J2
