import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def IsAnalyticFunction₂ (f : X.F) : Prop := ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ f
def dv {K I : Type} [CommRing K] (δ : I → FreeAlgebra K I) (t : FreeAlgebra K I) : FreeAlgebra K I :=
  (FreeAlgebra.lift K (fun k => (⟨FreeAlgebra.ι K k, δ k⟩ : DualNumber (FreeAlgebra K I))) t).snd
variable (X) in
def SurfaceRelationIdeal : TwoSidedIdeal (GeneratorFreeAlgebra X) := .span {mu (FreeAlgebra.ι ℚ_[p]) (FreeAlgebra.ι ℚ_[p])}
variable (X) in
abbrev HomogeneousFreeAlgebraPart (m : ℕ) : Submodule ℚ_[p] (GeneratorFreeAlgebra X) := Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra X)) ^ m
def IsSupportedOffHandle {F : Type} [Zero F] {g : ℕ} (o : Fin g) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) : Prop := ∀ i k, M i k ≠ 0 → i.elim id id ≠ o ∧ k.elim id id ≠ o
def IsOffHandleLeadingTerm (o : Fin X.g) (m : ℕ) (M : Matrix X.I X.I ℚ_[p]) (δ : X.I → GeneratorFreeAlgebra X) : Prop := IsSupportedOffHandle o M ∧ IsHomogeneousLeadingTerm m δ ∧
  ∀ i ≠ .inr o, δ i = (fun t => ⁅FreeAlgebra.ι ℚ_[p] (.inl o : X.I), t⁆)^[m] (∑ k, M i k • FreeAlgebra.ι ℚ_[p] k)
def ActsOnHomomorphismsBy (e : X.E) (S : Matrix X.I X.I ℚ_[p]) : Prop := ∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → ∀ i, f (X.κ e (X.z i)) = ∑ k, S i k • f (X.z k)
def eu (e : X.E →₀ ℚ_[p]) (f : X.F) : X.F := e.sum fun u r => r • ActionLogarithm u f
def IsBoundedBiderivation₂ (T : X.F → X.F) : Prop := (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (T f)) ∧
  (∀ f h, IsAnalyticFunction₂ f → IsAnalyticFunction₂ h → T (f + h) = T f + T h ∧ T (f * h) = T f * h + f * T h) ∧
  (∀ f, IsAnalyticFunction₂ f → (∀ c : ℂ_[p], T (c • f) = c • T f) ∧ T f 1 = 0 ∧ (IsLocallyConstant f → T f = 0) ∧
    ((∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → ∀ q, T f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]))) ∧
  (∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c (T f)) ∧
  ∀ (κ : Type) (s : Finset κ) (u v : κ → X.F) f, IsAnalyticFunction₂ f → (∀ k ∈ s, IsAnalyticFunction₂ (u k) ∧ IsAnalyticFunction₂ (v k)) → (∀ x y, f (x * y) = ∑ k ∈ s, u k x * v k y) →
    ∀ x y, T f (x * y) = ∑ k ∈ s, (T (u k) x * v k y + u k x * T (v k) y)
end
section
variable {F : Type} [Field F] {g : ℕ}
def tv (v : Fin g ⊕ Fin g → F) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F := vecMulVec v (J (Fin g) F *ᵥ v)
def IsSupportedOnHandles (s : Fin g → Prop) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) : Prop := ∀ i k, M i k ≠ 0 → s (i.elim id id) ∧ s (k.elim id id)
def IsSymplecticSupportedOnHandles (s : Fin g → Prop) (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F) : Prop := M ∈ LieAlgebra.Symplectic.sp (Fin g) F ∧ IsSupportedOnHandles s M
end
section
variable {C n : Type} [Field C] [Fintype n] [DecidableEq n] {g : ℕ}
def fq {A : Type} [CommRing A] (N : ℕ) (a u : Matrix n n A) : A := ((fun t => ⁅a, t⁆)^[N] u * u).trace
def TangentKernelIsTranslation (m : ℕ) (Y : Fin g ⊕ Fin g → Matrix n n C) : Prop := ∀ (l₀ : ℕ) ξ, mu Y ξ + mu ξ Y = 0 →
  (∀ x u : Fin g ⊕ Fin g → C, mu x u = 0 → ∀ l ≥ l₀, (fq (m * l) (∑ k, x k • du Y ξ k) (∑ k, u k • du Y ξ k)).snd = 0) →
  ∃ (Z : Matrix n n C) (s : _ → C), ∀ k, ξ k = Z * Y k - Y k * Z + scalar n (s k)
def MatrixTupleGeneralPosition (m : ℕ) (Y : Fin g ⊕ Fin g → Matrix n n C) : Prop := ∃ (o o' : Fin g) (P : GL n C) (a : n → C) (V W : Matrix n n C), o ≠ o' ∧ Y (.inl o) * P = P * diagonal a ∧
  Y (.inl o') * P = P * V ∧ Y (.inr o') * P = P * W ∧ (∀ i j, i ≠ j → a i ≠ a j ∧ V i j * W j i ≠ V j i * W i j ∧ ∀ k l, (a i - a j) ^ m = (a k - a l) ^ m → s(i, j) = s(k, l)) ∧
  ∀ t : n → n → C, (∀ i j, t i j = -t j i) → (∀ i j, i ≠ j → ∑ k, (t i j + t j k + t k i) * (V i j * V j k * V k i - V j i * V i k * V k j) * ((a i - a k)⁻¹ + (a j - a k)⁻¹) = 0) →
    ∃ τ : n → C, ∀ i j, t i j = τ i - τ j
end
def K0 : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ (f h : X.F) (c : ℂ_[p]), IsAnalyticFunction₂ f → IsAnalyticFunction₂ h → IsAnalyticFunction₂ (f + h) ∧ IsAnalyticFunction₂ (c • f) ∧ IsAnalyticFunction₂ (f * h) ∧ (∀ e, IsAnalyticFunction₂ (f ∘ X.κ e)) ∧ ∀ x y : X.Q, IsAnalyticFunction₂ fun q : X.Q => f (x * q * y)) ∧
  (∀ u : FreeMagma X.E, IsBoundedBiderivation₂ (wd u)) ∧ (∀ w : GeometricWordSpace X, IsBoundedBiderivation₂ (ev w)) ∧ (∀ e : X.E →₀ ℚ_[p], IsBoundedBiderivation₂ (eu e)) ∧ (∀ w w' : GeometricWordSpace X, ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (ev w' f) - ev w' (ev w f)) ∧
  (∀ (w : GeometricWordSpace X) e, ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (eu e f) - eu e (ev w f)) ∧
  (∀ e e' : X.E →₀ ℚ_[p], (∀ u ∈ e.support, u ∈ X.G) → (∀ u ∈ e'.support, u ∈ X.G) → ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = eu e (eu e' f) - eu e' (eu e f)) ∧
  (∀ (w : GeometricWordSpace X) e, ∃ v, ∀ f, ev v (f ∘ X.κ e) = ev w f ∘ X.κ e) ∧ ∀ (w w' : GeometricWordSpace X) (c : ℚ_[p]) f, ev (w + c • w') f = ev w f + c • ev w' f
def HandleSymplecticLieAlgebra : Prop := ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (s : Fin g → Prop), (∀ v : Fin g ⊕ Fin g → F, ((∀ i, v i ≠ 0 → s (i.elim id id)) → IsSymplecticSupportedOnHandles s (tv v)) ∧ tv v * tv v = 0 ∧
    ∀ c : F, 1 + c • tv v ∈ symplecticGroup (Fin g) F) ∧
  (∀ M, IsSymplecticSupportedOnHandles s M → M ∈ Submodule.span F {A | ∃ v : _ → F, (∀ i, v i ≠ 0 → s (i.elim id id)) ∧ A = tv v} ∧ M ∈ Submodule.span F {A | ∃ B B' : Matrix _ _ F, IsSymplecticSupportedOnHandles s B ∧ IsSymplecticSupportedOnHandles s B' ∧ A = ⁅B, B'⁆}) ∧
  (∀ N : Submodule F (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F), (∀ A : Matrix _ _ F, IsSymplecticSupportedOnHandles s A → ∀ B ∈ N, ⁅A, B⁆ ∈ N) → ∀ B ∈ N, IsSymplecticSupportedOnHandles s B → B ≠ 0 → ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ N) ∧
  ∀ N : ℕ → Submodule F (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F), (∀ m (A : Matrix _ _ F), IsSymplecticSupportedOnHandles s A → ∀ B ∈ N m, ⁅A, B⁆ ∈ N m) → (∀ m l, ∀ A ∈ N m, ∀ B ∈ N l, ⁅A, B⁆ ∈ N (m + l)) →
    ∀ m ≥ 1, ∀ B ∈ N m, IsSupportedOnHandles s B → (¬ ∃ c : F, ∀ i k, s (i.elim id id) → B i k = scalar _ c i k) → ∃ k ≥ 1, Even k ∧ ∀ l ≥ 1, ∀ M, IsSymplecticSupportedOnHandles s M → M ∈ N (k * l)
def PadicCharacterCoordinates : Prop := M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∃ l : Fin g ⊕ Fin g → V →* Multiplicative ℤ_[p], (∀ i, Continuous (l i) ∧ ∀ k, (l i (z k)).toAdd = if i = k then 1 else 0) ∧
  (∀ x : _ → ℤ_[p], ∃ q, ∀ i, (l i q).toAdd = x i) ∧ (∀ f : V →* Multiplicative ℤ_[p], Continuous f → ∀ q, (f q).toAdd = ∑ i, (l i q).toAdd * (f (z i)).toAdd) ∧
  (∀ f : V → ℂ_[p], M.IsPolynomialOfDegreeLt 2 f ∧ f 1 = 0 ↔ ∀ q, f q = ∑ i, ((l i q).toAdd : ℚ_[p]) • f (z i)) ∧
  ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ x y : V, x * y * x⁻¹ * y⁻¹ ∈ D) → ∀ q, ((∀ i, (l i q).toAdd = 0) ∨ (∀ x : V, x ^ p ∈ D) ∧ ∀ i, (p : ℤ_[p]) ∣ (l i q).toAdd) → q ∈ D
def ActionBySymplecticSimilitudes : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ e, ∃ S, ActsOnHomomorphismsBy e S ∧ Sᵀ * J (Fin X.g) ℚ_[p] * S = ((X.χ e : ℤ_[p]) : ℚ_[p]) • J (Fin X.g) ℚ_[p] ∧ ∀ i k, ‖(S - 1) i k‖ < 1) ∧
  ∃ η > 0, ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∃ e ∈ X.G, ActsOnHomomorphismsBy e S
def NeighbourhoodOrbitsDense : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (o : Fin g) (η : ℝ) (P : MvPolynomial ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) ℂ_[p]), 0 < η →
  (∀ S ∈ symplecticGroup (Fin g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ u : Fin g ⊕ Fin g → ℚ_[p], u (.inr o) = 0 →
    P.eval (algebraMap ℚ_[p] ℂ_[p] ∘ Sum.elim (S · (.inl o)) (S *ᵥ u)) = 0) → ∀ x u, mu x u = 0 → P.eval (Sum.elim x u) = 0
def A1 : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ e M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (ActionLogarithm e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithm e f) atTop) ∧ ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → (∀ f, IsKilledByAugmentationPower O c f → ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ f) ∧
  ∀ f e, IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c (ActionLogarithm e f)
def A2 : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy ρ φ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ f, IsKilledByAugmentationPower O c f → ∃ x, f = cb φ x) ∧
    ((∀ e, ∀ q ∈ O, X.κ e q ∈ O) → ∀ x, IsKilledByAugmentationPower O c (cb φ x))
def R1 : Prop := M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α β : Fin g → GL n (PS p σ)), rel α β = 1 →
  (∀ i k l I, ‖(Sum.elim α β i).1 k l I‖ ≤ 1 ∧ ‖((Sum.elim α β i).1 - 1) k l 0‖ < 1) → ∃! ρ : V →* Matrix n n (PS p σ),
    (∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ ‖(ρ q - 1) k l 0‖ < 1) ∧ ∀ i, ρ (z i) = (Sum.elim α β i).1
def GroupAlgebraDegreeOneProjector : Prop := ForAllFrattiniTrivialActions fun p _ X => (∃ e : X.E →₀ ℚ_[p], ∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → eu e f = f) ∧
  ∀ M ∈ LieAlgebra.Symplectic.sp (Fin X.g) ℚ_[p], IsHomogeneousLeadingTerm 0 fun i => (∑ k, M i k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)
def ProjectorActionOnWords : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ e : X.E →₀ ℚ_[p], (∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → eu e f = f) → ∀ (w : GeometricWordSpace X) c, ∃ v : Fin c → GeometricWordSpace X,
  (∀ f, IsKilledByAugmentationPower ⊤ c f → ev w f = ∑ m, ev (v m) f ∧ ∀ m, ev (v m) (eu e f) - eu e (ev (v m) f) = (m : ℂ_[p]) • ev (v m) f) ∧ ∀ m : Fin c, m + 2 ≤ c → ∃ δ, HasLeadingTerm₃ (v m) m δ ∧ IsHomogeneousLeadingTerm m δ
def SurfaceLeadingTermLieRepresentative : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ m δ, IsHomogeneousLeadingTerm m δ → ∃ δ' : X.I → GeneratorFreeAlgebra X, IsHomogeneousLeadingTerm m δ' ∧ HasLeadingTerm₃ 0 m (δ - δ') ∧ ∀ i, δ' i ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra X) (Set.range (FreeAlgebra.ι ℚ_[p]))
def GradedRingOneRelation : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ m (δ : X.I → GeneratorFreeAlgebra X), (∀ i, δ i ∈ HomogeneousFreeAlgebraPart X (m + 1)) → (HasLeadingTerm₃ 0 m δ ↔ ∀ i, δ i ∈ SurfaceRelationIdeal X)
def LeadingTermCalculus₃ : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ m (δ δ' : X.I → GeneratorFreeAlgebra X) (c : ℚ_[p]), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m δ' → IsHomogeneousLeadingTerm m (δ + c • δ')) ∧
  (∀ m m' (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m' δ' → IsHomogeneousLeadingTerm (m + m') fun i => dv δ (δ' i) - dv δ' (δ i)) ∧
  (∀ m (δ : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → mu δ (FreeAlgebra.ι ℚ_[p]) + mu (FreeAlgebra.ι ℚ_[p]) δ ∈ SurfaceRelationIdeal X) ∧
  ∃ η > 0, ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ m (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ →
    (∀ i, ∑ k, S i k • δ' k = FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)) (δ i)) → IsHomogeneousLeadingTerm m δ'
def NoProjectiveDeformation : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (o : Fin g) (W : Type) (σ : W → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p])
  (A : W → Matrix {i : Fin g ⊕ Fin g // i.elim id id ≠ o} {i : Fin g ⊕ Fin g // i.elim id id ≠ o} (PowerSeries ℂ_[p])) (A₀ : W → Matrix _ _ ℂ_[p]) 
  (B : Matrix {i : Fin g ⊕ Fin g // i.elim id id ≠ o} {i : Fin g ⊕ Fin g // i.elim id id ≠ o} (PowerSeries ℂ_[p])) (L : PowerSeries ℂ_[p]) (t : ℂ_[p]), 2 ≤ g →
  (∀ M ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], ∃ w, σ w = M) → (∀ w w' (c : ℚ_[p]), (∃ u, σ u = σ w + c • σ w' ∧ A₀ u = A₀ w + c • A₀ w') ∧ ∃ u, σ u = ⁅σ w, σ w'⁆ ∧ A₀ u = ⁅A₀ w, A₀ w'⁆) →
  (∀ w, σ w = 0 → ∃ s, A₀ w = scalar _ s) → L.coeff 0 = 0 → L.coeff 1 = 1 → B.map PowerSeries.constantCoeff = 1 →
  (∀ w, IsSupportedOffHandle o (σ w) → (∃ s, (A w).map (fun x => L * PowerSeries.derivative (R := ℂ_[p]) x) - ⁅B, A w⁆ = scalar _ s) ∧ ∀ i k, (A w i k).coeff 0 = algebraMap _ _ (σ w i k) ∧
    (Summable fun j => ‖(A w i k).coeff j * t ^ j‖) ∧ HasSum (fun j => (A w i k).coeff j * t ^ j) (A₀ w i k)) → False
def NonscalarOffHandleTermExists : Prop := ForAllFrattiniTrivialActions fun p _ X => ∃ m ≥ 1, ∃ (o : Fin X.g) (M δ : _), IsOffHandleLeadingTerm o m M δ ∧ ¬ ∃ s : ℚ_[p], ∀ i k, i.elim id id ≠ o → M i k = scalar _ s i k
def EvenSymplecticOffHandleTerm : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (o : Fin X.g) m M δ, 1 ≤ m → Even m → M ∈ LieAlgebra.Symplectic.sp (Fin X.g) ℚ_[p] → IsOffHandleLeadingTerm o m M δ → ∃ δ', IsOffHandleLeadingTerm o m M δ' ∧
  mu δ' (FreeAlgebra.ι ℚ_[p]) + mu (FreeAlgebra.ι ℚ_[p]) δ' = 0 ∧ ∀ (φ : GeneratorFreeAlgebra X →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ' i) = 0
def C1 : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (n : Type) [Fintype n] [DecidableEq n] m (Y : X.I → Matrix n n ℂ_[p]), 1 ≤ m → Even m → 3 ≤ Fintype.card n → MemOpenCone X Y → ∀ η > 0,
  ∃ Z, MemOpenCone X Z ∧ MatrixTupleGeneralPosition m Z ∧ (∃ k, (Z k).trace ≠ 0) ∧ ∀ k l m, ‖Z k l m - Y k l m‖ ≤ η
def C2 : Prop := ∀ (C n : Type) [Field C] [CharZero C] [Fintype n] [DecidableEq n] (g m : ℕ) (Y : Fin g ⊕ Fin g → Matrix n n C), 1 ≤ m → Even m → MatrixTupleGeneralPosition m Y → TangentKernelIsTranslation m Y
def C3 : Prop := ForAllFrattiniTrivialActions fun p _ X => ∃ m ≥ 1, Even m ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] i (Y : X.I → Matrix n n ℂ_[p]), MemOpenCone X Y → TangentKernelIsTranslation m Y → (∃ k, (Y k).trace ≠ 0) → IsGenericConePoint X i Y
def SimilitudesLift : Prop := M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ (u v : Fin g → V) (c : ℤ_[p]),
  (∀ l m : V →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = c * om p (z ∘ .inl) (z ∘ .inr) l m) →
  (∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (Sum.elim u v i / z i)).toAdd) →
  ∃ κ : MulAut V, Continuous κ ∧ ∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ (z i)) = l (Sum.elim u v i)
theorem logarithm_bounds_of_parts (a : A1) (b : A2) : LogarithmConvergenceBounds := fun p _ X => ⟨(a p X).1, fun O c h => ⟨((a p X).2 O c h).1, ((a p X).2 O c h).2, b p X O c h⟩⟩
theorem gr_of (a : GroupAlgebraDegreeOneProjector) (b : ProjectorActionOnWords) (c : SurfaceLeadingTermLieRepresentative) : WordGrading := fun p _ X => let ⟨⟨e, h⟩, k⟩ := a p X; ⟨e, fun Eu u => by
  obtain rfl : Eu = eu e := funext u
  exact ⟨h, b p X e h, k, c p X⟩⟩
theorem co_of (a : C1) (b : C2) (c : C3) : GoodPointsDenseInCone := fun p _ X n _ _ i Y h y η e =>
  let ⟨m, m1, m2, k⟩ := c p X
  let ⟨Z, z1, z2, z3, z4⟩ := a p X n m Y m1 m2 h y η e
  ⟨Z, k n i Z z1 (b _ n _ m Z m1 m2 z2) z3, z4⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
