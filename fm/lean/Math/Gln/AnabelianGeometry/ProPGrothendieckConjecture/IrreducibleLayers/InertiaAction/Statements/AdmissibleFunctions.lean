import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.OpenSubgroupRepresentation

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Kronecker
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (O : OpenSubgroup X.F)
  {W A : Type} [AddCommGroup W] [Module ℂ_[p] W] [Ring A] [Algebra ℂ_[p] A]
def FunctionalOperator : End ℂ_[p] (X.F → ℂ_[p]) := LinearMap.pi fun y => ζ ∘ₗ LinearMap.funLeft _ _ (KernelConj X.M · y)
def IsStableFunctionSpace₂ (S : Submodule ℚ_[p] (X.F → ℚ_[p])) : Prop := FiniteDimensional ℚ_[p] S ∧ (∀ f ∈ S, Continuous f ∧ (∀ y ∉ O, f y = 0) ∧ ∀ x ∈ O, (f <| x * ·) ∈ S ∧ (f <| · * x) ∈ S) ∧ ∀ᶠ e in 𝓝 1, ∀ f ∈ S, f ∘ KernelConj X.M e ∈ S
def HasCoordinatesInSpan (S : Submodule ℚ_[p] (X.F → ℚ_[p])) (c : X.F → W) : Prop := ∀ l : Dual ℂ_[p] W, (O : Set X.F).indicator (l ∘ c) ∈ Submodule.span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (X.F → ℚ_[p])))
def IsAdmissibleFunction (c : X.F → W) : Prop := Module.Finite ℂ_[p] W ∧ ∃ S, IsStableFunctionSpace₂ O S ∧ HasCoordinatesInSpan O S c
def Tr (c c' : X.F → W) : Prop := ∀ l : Dual ℂ_[p] W, ∀ y ∈ O, l (c' y) = FunctionalOperator ζ (l ∘ c) y
def IsAdmissibleRepresentation₂ (ρ : X.F → A) : Prop := IsAdmissibleFunction O ρ ∧ ρ 1 = 1 ∧ ∀ x ∈ O, ∀ y ∈ O, ρ (x * y) = ρ x * ρ y
variable (ρ : X.F → End ℂ_[p] W)
def IsAdmissibleCocycle (c : X.F → W) : Prop := IsAdmissibleFunction O c ∧ ∀ x ∈ O, ∀ y ∈ O, c (x * y) = c x + ρ x (c y)
def Bd (c : X.F → W) : Prop := ∃ w, ∀ y ∈ O, c y = ρ y w - w
def IsSemisimpleConjugatingPair (z : (End ℂ_[p] W)ˣ) : Prop := IsAdmissibleRepresentation₂ O ρ ∧ z.1.IsSemisimple ∧ Tr ζ O ρ fun y => z * ρ y * z.inv
def IsInnerPart (z : (End ℂ_[p] W)ˣ) : Prop := IsSemisimpleConjugatingPair ζ O ρ z ∧ ∀ O' ≤ O, ∀ c c', IsAdmissibleCocycle O' ρ c → Tr ζ O' c c' → Bd O' ρ fun y => z.inv (c' y) - c y
def IsSimpleOnOpenSubgroups : Prop := Nontrivial W ∧ IsAdmissibleRepresentation₂ O ρ ∧ ∀ O' ≤ O, Submodule.span ℂ_[p] (ρ '' O') = ⊤
def TracesAreFixed : Prop := ∀ (O : OpenSubgroup X.F) (B : Type) [CommRing B] [Algebra ℂ_[p] B] (m : ℕ) (ρ : X.F → Matrix (Fin m) (Fin m) B), IsAdmissibleRepresentation₂ O ρ → ∃ O' ≤ O, Tr ζ O' (trace ∘ ρ) (trace ∘ ρ)
end
def ForallProfiniteGroup (T : ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ], T p Γ
def K1 : Prop := ForallProfiniteGroup fun p _ Γ _ _ => (1 ∈ MatrixCoefficientGerms p Γ ∧ ∀ f ∈ MatrixCoefficientGerms p Γ, (f ·⁻¹) ∈ MatrixCoefficientGerms p Γ ∧ (∀ h, h =ᶠ[𝓝 1] f → h ∈ MatrixCoefficientGerms p Γ) ∧ ∀ h ∈ MatrixCoefficientGerms p Γ, f * h ∈ MatrixCoefficientGerms p Γ) ∧
  (∀ J : Subgroup Γ, J.Normal → ∀ f ∈ MatrixCoefficientGerms p Γ, IsLocallyInvariantUnder J f → f ∈ Submodule.span ℂ_[p] {h | ∃ (m : ℕ) (ρ : Γ →* Matrix (Fin m) (Fin m) ℚ_[p]) (i k : _), Continuous ρ ∧ (∀ᶠ x in 𝓝 1, x ∈ J → ρ x = 1) ∧ h =ᶠ[𝓝 1] fun e => algebraMap _ _ (ρ e i k)}) ∧
  (∀ (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]), IsOpenSubgroupRepresentation ρ → ∃ (k : ℕ) (r : Γ →* Matrix (Fin k) (Fin k) ℚ_[p]) (A : Matrix (Fin k) (Fin m) ℚ_[p]) (B : Matrix (Fin m) (Fin k) ℚ_[p]), Continuous r ∧ B * A = 1 ∧ ∀ᶠ e in 𝓝 1, A * ρ e = r e * A ∧ ρ e * B = B * r e) ∧
  ∀ (B : Type) [Group B] [TopologicalSpace B] [Pf B] (q : Γ →* B), Continuous q → (∀ f ∈ MatrixCoefficientGerms p B, f ∘ q ∈ MatrixCoefficientGerms p Γ) ∧ (∀ ζ, IsSemisimplePoint (p := p) ζ → IsSemisimplePoint (ζ ∘ₗ LinearMap.funLeft _ _ q)) ∧
    (Function.Surjective q → ∀ f ∈ MatrixCoefficientGerms p Γ, IsLocallyInvariantUnder q.ker f → ∃ h ∈ MatrixCoefficientGerms p B, f =ᶠ[𝓝 1] h ∘ q)
def K2 : Prop := ForallProfiniteGroup fun p _ Γ _ _ => ∀ ζ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℚ_[p]), IsSemisimplePoint ζ → IsOpenSubgroupRepresentation ρ → (∀ i k, (fun e => algebraMap _ _ (ρ e i k)) ∈ MatrixCoefficientGerms p Γ) ∧
  mz ζ ρ * mz ζ (ρ ·⁻¹) = 1 ∧ End.IsSemisimple (toLin' (mz ζ ρ))
def NaturalFamilyIsFunctional : Prop := ForallProfiniteGroup fun p _ Γ _ _ => ∀ z : SurfaceGroupOuterActions.Fam p Γ, (∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : Γ →* Matrix ι ι ℚ_[p]) (ρ' : Γ →* Matrix κ κ ℚ_[p]) (A : Matrix κ ι ℚ_[p]), Continuous ρ → Continuous ρ' →
  (∀ᶠ e in 𝓝 1, A * ρ e = ρ' e * A) → bc A * z ι ρ = z κ ρ' * bc A) → ∃ ζ, (∀ f, f =ᶠ[𝓝 1] 0 → ζ f = 0) ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Γ →* Matrix ι ι ℚ_[p]), Continuous ρ → mz ζ ρ = z ι ρ
def NaturalFamilyIsPoint : Prop := ForallProfiniteGroup fun p _ Γ _ _ => ∀ z : SurfaceGroupOuterActions.Fam p Γ, (∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : Γ →* Matrix ι ι ℚ_[p]) (ρ' : Γ →* Matrix κ κ ℚ_[p]), Continuous ρ → Continuous ρ' →
  End.IsSemisimple (toLin' (z ι ρ)) ∧ z ι 1 = 1 ∧ (∀ A : Matrix κ ι ℚ_[p], (∀ᶠ e in 𝓝 1, A * ρ e = ρ' e * A) → bc A * z ι ρ = z κ ρ' * bc A) ∧ ∀ r : Γ →* Matrix (ι × κ) (ι × κ) ℚ_[p], (∀ e, r e = ρ e ⊗ₖ ρ' e) → z _ r = z ι ρ ⊗ₖ z κ ρ') →
  ∃ ζ, IsSemisimplePoint ζ ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Γ →* Matrix ι ι ℚ_[p]), Continuous ρ → mz ζ ρ = z ι ρ
def ForallOpenSubgroupOddPrime (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), OpenSubgroup X.F → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] g n X O, p ≠ 2 → T p g n X O
def ForallFunctionalAndModule (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), ((X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) → OpenSubgroup X.F → ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W], Prop) : Prop :=
  ForallOpenSubgroupOddPrime fun p _ g n X O => ∀ ζ (W : Type) [AddCommGroup W] [Module ℂ_[p] W], IsSemisimplePoint ζ → T p g n X ζ O W
def OpenSubgroupIsSurfaceGroup₂ : Prop := ForallOpenSubgroupOddPrime fun p _ g n _ O => ∃ h k, Nonempty (CuspidalExtension.ProPSurfaceGroup p h k O) ∧ (k = 0 ↔ n = 0) ∧ 2 * h + k = O.toSubgroup.index * (2 * g + n - 2) + 2
def K3 : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X O => ∀ (W W' W'' : Type) [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] [AddCommGroup W''] [Module ℂ_[p] W''] [Module.Finite ℂ_[p] W''] (c : X.F → W) (c' : X.F → W'),
  (∀ d : X.F → W'', (IsLocallyConstant (fun y : O => d y) ∨ ∀ l : Dual ℂ_[p] W'', IsAdmissibleFunction O (l ∘ d)) → IsAdmissibleFunction O d) ∧ (IsAdmissibleFunction O c → (∀ O' ≤ O, IsAdmissibleFunction O' c) ∧ IsAdmissibleFunction O (c ·⁻¹) ∧ (∀ u, (∀ y, KernelConj X.M u y ∈ O ↔ y ∈ O) → IsAdmissibleFunction O (c ∘ KernelConj X.M u)) ∧ (∀ l : Dual ℂ_[p] W, ContinuousOn (l ∘ c) O) ∧
    (IsAdmissibleFunction O c' → IsAdmissibleFunction O (fun y => (c y, c' y)) ∧ ∀ b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'', IsAdmissibleFunction O fun y => b (c y) (c' y)))
def K4 : Prop := ForallFunctionalAndModule fun p _ _ _ X ζ O W _ _ => ∀ c : X.F → W, IsAdmissibleFunction O c → (∀ l : Dual ℂ_[p] W, ∀ y ∈ O, (fun e => l (c (KernelConj X.M e y))) ∈ MatrixCoefficientGerms p X.E) ∧ (∃ c', Tr ζ O c c') ∧ (∀ c' S, Tr ζ O c c' → IsStableFunctionSpace₂ O S → HasCoordinatesInSpan O S c → HasCoordinatesInSpan O S c') ∧
  (∃ P : Polynomial ℂ_[p], P.Separable ∧ P.eval 0 ≠ 0 ∧ ∀ l : Dual ℂ_[p] W, ∀ y ∈ O, Polynomial.aeval (FunctionalOperator ζ) P (l ∘ c) y = 0) ∧
  ∀ (W' W'' : Type) [AddCommGroup W'] [Module ℂ_[p] W'] [AddCommGroup W''] [Module ℂ_[p] W''] (b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'') (d : X.F → W') c' d' (l : Dual ℂ_[p] W''), IsAdmissibleFunction O d → Tr ζ O c c' → Tr ζ O d d' →
    ∀ x ∈ O, ∀ y ∈ O, (ζ fun e => l (b (c (KernelConj X.M e x)) (d (KernelConj X.M e y)))) = l (b (c' x) (d' y))
def AdmissibleSpaceThickening : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X O => ∀ S, IsStableFunctionSpace₂ O S → ∃ S', IsStableFunctionSpace₂ O S' ∧ (∀ f, f ∈ S' ↔ Continuous f ∧ (∀ y ∉ O, f y = 0) ∧ ∀ a b : O →₀ ℚ_[p], (∀ h ∈ S, (a.sum fun x r => r * h x) = 0 ∧ (b.sum fun x r => r * h x) = 0) →
  (a.sum fun x r => b.sum fun y s => r * s * f (x * y)) = 0) ∧ ∀ f : X.F → ℂ_[p], ContinuousOn f O → (∀ a b : O →₀ ℚ_[p], (∀ h ∈ S, (a.sum fun x r => r * h x) = 0 ∧ (b.sum fun x r => r * h x) = 0) →
    (a.sum fun x r => b.sum fun y s => (r * s) • f (x * y)) = 0) → HasCoordinatesInSpan O S' f
def RepresentationsFromValues : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X O => ∀ h k (S : CuspidalExtension.ProPSurfaceGroup p h k O) (A A₀ : Type) [Ring A] [Algebra ℂ_[p] A] [Module.Finite ℂ_[p] A] [Ring A₀] [Algebra ℂ_[p] A₀] (φ : A →ₐ[ℂ_[p]] A₀) (ρ₀ : X.F → A₀) (u v : Fin h → Aˣ) (w : Fin k → Aˣ),
  IsNilpotent (RingHom.ker φ) → IsAdmissibleRepresentation₂ O ρ₀ → CuspidalExtension.rel u v w = 1 → (∀ i, φ (u i) = ρ₀ (S.a i) ∧ φ (v i) = ρ₀ (S.b i)) → (∀ i, φ (w i) = ρ₀ (S.c i (ofAdd 1))) →
  ∃ ρ : X.F → A, IsAdmissibleRepresentation₂ O ρ ∧ (∀ y ∈ O, φ (ρ y) = ρ₀ y) ∧ (∀ i, ρ (S.a i) = u i ∧ ρ (S.b i) = v i) ∧ ∀ i, ρ (S.c i (ofAdd 1)) = w i
def CocyclesFromValues₂ : Prop := ForallOpenSubgroupOddPrime fun p _ g n X O => ∃ (x : Fin (O.toSubgroup.index * (2 * g + n - 2) + 2) → O) (d : Fin (O.toSubgroup.index * (2 * g + n - 2) + 2) → O →₀ ℤ), ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W] (ρ : X.F → End ℂ_[p] W) δ, IsAdmissibleRepresentation₂ O ρ →
  (δ = fun i => (d i).sum fun y r => r • ρ y) → (∀ w : _ → W, ∑ i, δ i (w i) = 0 ↔ ∃ c, IsAdmissibleCocycle O ρ c ∧ ∀ i, c (x i) = w i) ∧ (∀ l : Dual ℂ_[p] W, (∀ i, l ∘ₗ δ i = 0) → ∀ y ∈ O, l ∘ₗ ρ y = l) ∧
    ∀ c, IsAdmissibleCocycle O ρ c → (∀ i, c (x i) = 0) → ∀ y ∈ O, c y = 0
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (O : OpenSubgroup X.F) {B : Type} [CommRing B] [Algebra ℂ_[p] B] {m : ℕ} (ρ : X.F → Matrix (Fin m) (Fin m) B)
abbrev mv (y : X.F) : End ℂ_[p] (Fin m → B) := (toLin' (ρ y)).restrictScalars _
def IsTraceOnCohomology (v : X.F → X.F) (t : B) : Prop := ∃ (r : ℕ) (c : Fin r → X.F → Fin m → B) (J : Matrix (Fin r) (Fin r) B), (∀ i, IsAdmissibleCocycle O (mv ρ) (c i) ∧ Bd O (mv ρ) (c i ∘ v - ∑ k, J k i • c k)) ∧ t = J.trace ∧
  ∀ d, IsAdmissibleCocycle O (mv ρ) d → ∃! a : Fin r → B, Bd O (mv ρ) (d - ∑ k, a k • c k)
end
def TM : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X O => ∃ x ∈ O, (∃ l : X.F → ℤ_[p], IsZeroExtendedHom O.toSubgroup l ∧ l x = 1) ∧ ∀ u, (∀ y, KernelConj X.M u y ∈ O ↔ y ∈ O) → ∃ R : (X.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ f b, IsAdmissibleFunction O f → (∀ y ∈ O, ‖f y‖ ≤ b) → ‖R f‖ ≤ b) ∧
  (∀ (B : Type) [CommRing B] [Algebra ℂ_[p] B] m (ρ : X.F → Matrix (Fin m) (Fin m) B), IsAdmissibleRepresentation₂ O ρ → IsUnit (ρ x - 1) → (∀ y ∈ O, ρ (KernelConj X.M u y) = ρ y) → ∃ t, IsTraceOnCohomology O ρ (KernelConj X.M u) t ∧ ∀ l : Dual ℂ_[p] B, R (l ∘ trace ∘ ρ) = l t) ∧
  ∀ (ψ : O.toSubgroup →* ℂ_[p]) (f : X.F → ℂ_[p]) v A, IsLocallyConstant ψ → ψ ≠ 1 → (∀ y, f y.1 = ψ y ∧ ψ (v y) = ψ y ∧ (v y).1 = KernelConj X.M u y) → IsActionOnCohomology ψ v A → R f = LinearMap.trace _ _ A
def CommutesWithCommutatorsOnCohomology : Prop := ForallFunctionalAndModule fun _ _ _ _ X ζ O W _ _ => ∀ D M S (ρ ρ' : X.F → End _ W) c c' c'', X.IsGeometricSubgroup D → CommutesModuloSubgroup ζ D X.M.j.toMonoidHom.range → M ≤ D → IsStableFunctionSpace₂ O S → (∀ e ∈ M, ∀ y ∈ O, KernelConj X.M e y ∈ O ∧ ∀ f ∈ S, f (KernelConj X.M e y) = f y) →
  IsAdmissibleRepresentation₂ O ρ → HasCoordinatesInSpan O S ρ → Tr ζ O ρ ρ' → (∀ f ∈ S, (∀ y ∈ O, f y = f 1) → f = 0) → IsAdmissibleCocycle O ρ c → Tr ζ O c c' → ∀ u ∈ ⁅M, M⁆, Tr ζ O (c ∘ KernelConj X.M u) c'' → Bd O ρ' (c'' - c' ∘ KernelConj X.M u)
def NoInvariantMeasure : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G] (x : G) (l : G →* Multiplicative ℤ_[p]) (a : ℕ) (b : ℝ) (R : (G → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), Continuous l → l x = ofAdd 1 →
  (∀ f, IsLocallyConstant f → (∀ y, ‖f y‖ ≤ 1) → ‖R f‖ ≤ b) → (∀ ψ : G →* ℂ_[p], IsLocallyConstant ψ → ψ x ^ p ^ a ≠ 1 → R ψ = 0) → ∀ ψ : G →* ℂ_[p], IsLocallyConstant ψ → R ψ = 0
def PolynomialMomentStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Type) (f : Y → ℂ_[p]) (β : ℂ_[p]) (R : Polynomial ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]), p ≠ 2 → β ≠ 1 → (∀ y, ‖f y - 1‖ ≤ (p : ℝ)⁻¹) →
  (∀ P, ∀ b ≥ 0, (∀ y, ‖P.eval (f y)‖ ≤ b) → ‖R P‖ ≤ b) → (∀ m, β ^ m ≠ 1 → R (.X ^ m) = 0) → R 1 = 0
def AdmissibleFirstOrderConstant : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X O => ∀ S, IsStableFunctionSpace₂ O S → ∃ V ≤ O, ∀ O' ≤ V, O'.toSubgroup.Normal → ∀ f : X.F → ℂ_[p], HasCoordinatesInSpan O S f → (∃ y ∈ O', f y ≠ 0) →
  ∃ q ∈ O', ∃ k, f q ≠ 0 ∧ ∀ y ∈ O', (∀ l : X.F → ZMod (p ^ k), IsZeroExtendedHom O'.toSubgroup l → l y = l q) → ‖f y / f q - 1‖ ≤ (p : ℝ)⁻¹
def TracesFixedStatement : Prop := ForallFunctionalAndModule fun _ _ _ _ X ζ _ _ _ _ => ∀ D, X.IsGeometricSubgroup D → CofinalCommutatorIndependence X D → CommutesModuloSubgroup ζ D X.M.j.toMonoidHom.range → TracesAreFixed ζ
def OfE : Prop := (K1 → K2) ∧ (K1 → NaturalFamilyIsFunctional → NaturalFamilyIsPoint) ∧ (NaturalFamilyIsPoint → CharacterPointExists) ∧ (K1 → K2 → K4) ∧ (OpenSubgroupIsSurfaceGroup₂ → AdmissibleSpaceThickening) ∧ (K3 → AdmissibleSpaceThickening → RepresentationsFromValues) ∧ (OpenSubgroupIsSurfaceGroup₂ → K3 → RepresentationsFromValues → CocyclesFromValues₂ ∧ TM) ∧ (K1 → K2 → K3 → K4 → AdmissibleSpaceThickening → CommutesWithCommutatorsOnCohomology) ∧ (OpenSubgroupIsSurfaceGroup₂ → AdmissibleFirstOrderConstant) ∧ (K3 → K4 → AdmissibleSpaceThickening → TM → CommutesWithCommutatorsOnCohomology → NoInvariantMeasure → PolynomialMomentStatement → AdmissibleFirstOrderConstant → TracesFixedStatement)
end ProPGrothendieck.IR.J2
