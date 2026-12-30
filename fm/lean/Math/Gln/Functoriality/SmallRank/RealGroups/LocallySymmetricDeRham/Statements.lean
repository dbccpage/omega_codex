import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
def AllSym (P : ∀ (G A ι κ Gf : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf], Sym G A ι κ → Prop) : Prop :=
  ∀ (G A ι κ Gf : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ), HasCompactOpenSubgroupBasis Gf → P G A ι κ Gf S
def Star : Prop := ∀ (ι : Type) [Fintype ι] [LinearOrder ι], ∃ st : Matrix (Finset ι) (Finset ι) ℝ, stᵀ * st = 1 ∧
  (∀ P Q, st P Q ≠ 0 → P = Qᶜ) ∧ (∀ a : Matrix ι ι ℝ, aᵀ * a = 1 → a.det = 1 → st * Lam a = Lam a * st) ∧
  ∃ s : ℝ, s * s = 1 ∧ ∀ i, st * eps ℝ i = s • ((eps ℝ i)ᵀ * st) ∧ st * (eps ℝ i)ᵀ = s • (eps ℝ i * st)
def Calc : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf),
  (∀ c c' (s : ℂ), Form S Γ L c → Form S Γ L c' → Form S Γ L (s • c + c') ∧ dExt S (s • c + c') = s • dExt S c + dExt S c' ∧
    dCod S (s • c + c') = s • dCod S c + dCod S c') ∧
  (∀ c, Form S Γ L c → Form S Γ L (dExt S c) ∧ Form S Γ L (dCod S c) ∧ dExt S (dExt S c) = 0 ∧ dCod S (dCod S c) = 0 ∧
    (HasCompactSupportMod Γ c → HasCompactSupportMod Γ (dExt S c) ∧ HasCompactSupportMod Γ (dCod S c)) ∧
    (∀ k, HasDegree₂ k c → HasDegree₂ (k + 1) (dExt S c) ∧ HasDegree₂ (k - 1) (dCod S c) ∧ (k = 0 → dCod S c = 0)) ∧
    (∀ k, Form S Γ L fun x P => if P.card = k then c x P else 0) ∧
    (∀ t ∈ L.hecke, Form S Γ L (heckeAction₂ t c) ∧ dExt S (heckeAction₂ t c) = heckeAction₂ t (dExt S c) ∧ dCod S (heckeAction₂ t c) = heckeAction₂ t (dCod S c) ∧
      (HasCompactSupportMod Γ c → HasCompactSupportMod Γ (heckeAction₂ t c))) ∧ (∀ t ∈ L.ideal, heckeAction₂ t c = 0) ∧
    ∀ f : G × Gf → ℝ, (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) → (∀ k ∈ S.K, ∀ x : G × Gf, f (x.1 * k, x.2) = f x) →
      dExt S (fun x => (f x : ℂ) • c x) = fun x => (f x : ℂ) • dExt S c x +
        ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • eps ℂ i *ᵥ c x) ∧
  (OpenLev L → ∀ c, IsContinuousForm S Γ L c → Continuous c) ∧
  ∀ g : Glob G Gf, Γ = latticeImage g → OpenLev L → (∀ c c', Form S Γ L c → Form S Γ L c' → HasCompactSupportMod Γ c ∨ HasCompactSupportMod Γ c' →
    formInnerProduct₂ g (dExt S c) c' = formInnerProduct₂ g c (dCod S c')) ∧
    ∀ c, IsContinuousForm S Γ L c → IsBoundedForm₂ c → formInnerProduct₂ g c c = 0 → c = 0
def GeodesicActionProperties : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ p : ParabolicData S, ∃ D, p.IsAdjointFlowMatrix D ∧ Continuous D ∧ D 0 = 1 ∧
  (∀ s t, D (s + t) = D s * D t) ∧ (p.IsContracting → ∀ t, 0 ≤ t → ∀ y, (D t *ᵥ y) ⬝ᵥ (D t *ᵥ y) ≤ y ⬝ᵥ y) ∧
  (∀ q ∈ p.P, ∀ k ∈ S.K, p.xi (q * k) = (S.adp k)ᵀ *ᵥ p.a ∧ ∀ t (y : Gf), p.flow t (q * k, y) = (q * S.ex p.A0 t * k, y)) ∧
  UnitaryBaseChange.IsLocallySmoothRestriction S.toLG p.xi ∧ Continuous (fun z : ℝ × G × Gf => p.flow z.1 z.2) ∧
  (p.IsContracting → ∃ C : ℝ, ∀ t, 0 ≤ t → ∀ (c : Frm G Gf ι) x, ‖p.pull D t c x‖ ≤ C * ‖c (p.flow t x)‖ ∧
    ‖p.pull D t (fun z => contr (p.xi z.1) *ᵥ c z) x‖ ≤ C * ‖c (p.flow t x)‖) ∧
  ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf), (∀ γ ∈ Γ, γ.1 ∈ p.P) →
    (∀ c, IsContinuousForm S Γ L c → (∀ y, Continuous fun z : ℝ × G => p.pull D z.1 c (z.2, y)) ∧
      (∀ t, IsContinuousForm S Γ L (p.pull D t c) ∧ IsContinuousForm S Γ L (p.htpy D t c)) ∧ IsContinuousForm S Γ L (fun z => contr (p.xi z.1) *ᵥ c z) ∧
      ∀ k t, HasDegree₂ k c → HasDegree₂ k (p.pull D t c) ∧ HasDegree₂ (k - 1) (p.htpy D t c) ∧ (k = 0 → p.htpy D t c = 0)) ∧
    ∀ c t, Form S Γ L c → Form S Γ L (p.pull D t c) ∧ Form S Γ L (p.htpy D t c) ∧ dExt S (p.pull D t c) = p.pull D t (dExt S c) ∧
      dExt S (p.htpy D t c) + p.htpy D t (dExt S c) = p.pull D t c - c
def SmoothingOperatorProperties : Prop := EulerPoincareHomotopicToIdentity → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ],
  (∀ Φ, EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf), (∀ c, IsContinuousForm S Γ L c → Form S Γ L (smoothingOperator μ Φ c) ∧
      (∀ k, HasDegree₂ k c → HasDegree₂ k (smoothingOperator μ Φ c)) ∧ (HasCompactSupportMod Γ c → HasCompactSupportMod Γ (smoothingOperator μ Φ c)) ∧ (Form S Γ L c → dExt S (smoothingOperator μ Φ c) = smoothingOperator μ Φ (dExt S c)) ∧
      ∀ c' (s : ℂ), IsContinuousForm S Γ L c' → smoothingOperator μ Φ (s • c + c') = s • smoothingOperator μ Φ c + smoothingOperator μ Φ c') ∧
    ∃ (Q : Set G) (C : ℝ), IsCompact Q ∧ ∀ (c : Frm G Gf ι), (∀ y, Continuous fun x => c (x, y)) → ∀ x B,
      (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) → ‖smoothingOperator μ Φ c x‖ ≤ C * B ∧ ‖dExt S (smoothingOperator μ Φ c) x‖ ≤ C * B) ∧
  (∀ Φ, EulerPoincareKernel S μ Φ → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf), g.μG = μ → OpenLev L → ∀ γ c', IsContinuousForm S (latticeImage g) L γ → IsBoundedForm₂ γ →
    Form S (latticeImage g) L c' → IsBoundedForm₂ c' → (∀ Z, IsBoundedForm₂ (dRight S Z c')) → dCod S c' = 0 → formInnerProduct₂ g (dExt S (smoothingOperator μ Φ γ)) c' = 0) ∧
  ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S μ Φ → (∀ x ∉ V, Φ x = 0) → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf), g.μG = μ →
    OpenLev L → ∀ c c', Form S (latticeImage g) L c → Form S (latticeImage g) L c' → dExt S c = 0 → dCod S c' = 0 →
      HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c' → formInnerProduct₂ g (smoothingOperator μ Φ c) c' = formInnerProduct₂ g c c'
def DecayingFormsCompactDifferential : Prop := Calc → GeodesicActionProperties → SmoothingOperatorProperties → EulerPoincareHomotopicToIdentity → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] Φ,
  EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m), L.K ≤ Kf → OpenLev L →
  ∀ β k, Form S Γ L β → HasDegree₂ k β → C.Dec β → HasCompactSupportMod Γ (dExt S β) → ∃ β₀ γ, Form S Γ L β₀ ∧ HasDegree₂ k β₀ ∧ HasCompactSupportMod Γ β₀ ∧
    IsContinuousForm S Γ L γ ∧ IsBoundedForm₂ γ ∧ β₀ = (smoothingOperator μ Φ)^[m] β - dExt S (smoothingOperator μ Φ γ)
def PoincareLemmaSymmetricSpace : Prop := Calc → Star → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S → Subsingleton Gf →
  let L := ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup Gf)
  (∀ c k, Form S ⊥ L c → HasDegree₂ k c → dExt S c = 0 → (k = 0 → ∀ x x', c x = c x') ∧ (k ≠ 0 → IsExactForm₂ S ⊥ L c)) ∧
  ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] c k, Form S ⊥ L c → HasDegree₂ k c → HasCompactSupportMod ⊥ c → dCod S c = 0 → (k = 0 → ∫ x, c (x, 1) ∅ ∂μ = 0) →
    ∃ β, Form S ⊥ L β ∧ HasCompactSupportMod ⊥ β ∧ dCod S β = c
structure RepComplex (T Γ : Type) [CommRing T] [Group Γ] : Type 1 where
  X : ℕ → Rep.{0} T Γ
  d : ∀ k, X k ⟶ X (k + 1)
  sq : ∀ k v, (d (k + 1)).hom ((d k).hom v) = 0
def Acyc {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) : Prop := ∀ k, ∀ x : groupCohomology M (k + 1), x = 0
def Res : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (M : Rep.{0} T Γ) (R : RepComplex T Γ) (e : M ⟶ R.X 0),
  Function.Injective e.hom → (∀ v, (R.d 0).hom v = 0 ↔ v ∈ Set.range e.hom) →
  (∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom) → (∀ k, Acyc (R.X k)) →
  ∃ cl : ∀ k, R.X k → groupCohomology M k,
    (∀ k x, ∃ v, (∀ γ, (R.X k).ρ γ v = v) ∧ (R.d k).hom v = 0 ∧ cl k v = x) ∧
    (∀ k v v' (t : T), (∀ γ, (R.X k).ρ γ v = v) → (R.d k).hom v = 0 → (∀ γ, (R.X k).ρ γ v' = v') → (R.d k).hom v' = 0 →
      cl k (t • v + v') = t • cl k v + cl k v') ∧
    (∀ v, (∀ γ, (R.X 0).ρ γ v = v) → (R.d 0).hom v = 0 → cl 0 v = 0 → v = 0) ∧
    ∀ k v, (∀ γ, (R.X (k + 1)).ρ γ v = v) → (R.d (k + 1)).hom v = 0 →
      (cl (k + 1) v = 0 ↔ ∃ u, (∀ γ, (R.X k).ρ γ u = u) ∧ (R.d k).hom u = v)
def Cmp : Prop := ∀ (Γ : Type) [Group Γ] (R R' : RepComplex ℂ Γ) (f : ∀ k, R.X k ⟶ R'.X k),
  (∀ k v, (f (k + 1)).hom ((R.d k).hom v) = (R'.d k).hom ((f k).hom v)) → (∀ k, Acyc (R.X k) ∧ Acyc (R'.X k)) →
  (∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom) → (∀ k v, (R'.d (k + 1)).hom v = 0 → v ∈ Set.range (R'.d k).hom) →
  (∀ v, (R.d 0).hom v = 0 → (f 0).hom v = 0 → v = 0) → (∀ v', (R'.d 0).hom v' = 0 → ∃ v, (R.d 0).hom v = 0 ∧ (f 0).hom v = v') →
  (∀ v, (R.d 0).hom v = 0 → (f 0).hom v = 0 → v = 0) ∧ ∀ k v u', (∀ γ, (R.X (k + 1)).ρ γ v = v) → (R.d (k + 1)).hom v = 0 →
    (∀ γ, (R'.X k).ρ γ u' = u') → (R'.d k).hom u' = (f (k + 1)).hom v → ∃ u, (∀ γ, (R.X k).ρ γ u = u) ∧ (R.d k).hom u = v
def RetractAcyclic : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M),
  (∀ (F : Γ → M) γ₀, σ (fun γ => M.ρ γ₀ (F (γ₀⁻¹ * γ))) = M.ρ γ₀ (σ F)) → (∀ v, σ (fun _ => v) = v) → Acyc M
def DeRhamIsomorphism₂ : Prop := Calc → PoincareLemmaSymmetricSpace → Res → RetractAcyclic → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S →
  ∀ (Γ : Subgroup (G × Gf)) r (z : CentralDirections S r) (Γ₀ 𝒢 T : Type) [Group Γ₀] [Group 𝒢] [CommRing T] [Algebra ℂ T] (i : Γ₀ →* 𝒢)
    (p : Gf →* 𝒢) (π : Γ →* Γ₀) (L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢) (a : L₀.Act T), Quot Γ z i p π L₀ → ∀ k, ∃ cl, ClMap Γ z i p a k cl
def Dual : Prop := Calc → PoincareLemmaSymmetricSpace → Cmp → RetractAcyclic → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S →
  ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ c k, Form S (latticeImage g) L c → HasDegree₂ k c →
    dExt S c = 0 → (∀ c', Form S (latticeImage g) L c' → HasDegree₂ k c' → HasCompactSupportMod (latticeImage g) c' → dCod S c' = 0 → formInnerProduct₂ g c c' = 0) →
    IsExactForm₂ S (latticeImage g) L c
def AllHarm (P : ∀ (G A ι κ Gf δ : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] [Unique δ] (S : Sym G A ι κ) (g : Glob G Gf)
    (M : AutomorphicComparison.Rp Gf), (M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) → Prop) : Prop :=
  AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (δ : Type) [Fintype δ] [DecidableEq δ] [Unique δ] (w : S.CoefficientSystem δ)
    (g : Glob G Gf) s₀ M i I, (∀ x, w.W x = 1) → g.SmoothedCuspFormsBounded₃ S → IsHarm g w s₀ M i I → P G A ι κ Gf δ S g M i
def EulerPoincareProperties : Prop := EulerPoincareExists ∧ EulerPoincareHomotopicToIdentity ∧ EulerPoincareCasimirEigenvalue ∧ EulerPoincareDecomposition
def HarmonicCochainsSmoothDecaying₂ : Prop := EulerPoincareProperties → Calc → SmoothingOperatorProperties → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i => ∃ h, HarmonicRepresentative (S := S) g i h ∧
  (∀ y, IsBoundedForm₂ (h y) ∧ ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → C.Dec (h y)) ∧
  (∀ y Z, IsBoundedForm₂ (dRight S Z (h y))) ∧
  (∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∀ y, smoothingOperator g.μG Φ (h y) = h y) ∧
  (∀ y k, ∃ y', h y' = fun x P => if P.card = k then h y x P else 0) ∧
  (∀ L y, IsIsotypicVector L M y ↔ Form S (latticeImage g) L (h y)) ∧
  (∀ (t : MonoidAlgebra ℂ Gf) y, h (M.π.asAlgebraHom t y) = heckeAction₂ t (h y)) ∧
  ∀ v : Finset ι → g.π.E, (∀ P, v P ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v) →
    (∀ u : Finset ι → g.π.E, (∀ P, S.SmV g.π1 (u P)) → (∀ k ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap u = u) →
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j) 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0 ∧
      ∑ P, inner ℂ (v P) ((∑ j, matrixTensorOperator (eps ℂ j)ᵀ 1 fun Q => S.DL g.π1 (S.Y j) (u Q)) P) = 0) →
    ∃ y, ∀ P, i y (P, default) = v P
def Hodge : Prop := EulerPoincareProperties → Calc → SmoothingOperatorProperties → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i => ∀ h, HarmonicRepresentative (S := S) g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → OpenLev L → ∀ Φ, EulerPoincareKernel S g.μG Φ → ∀ c k,
    Form S (latticeImage g) L c → HasDegree₂ (k + 1) c → IsBoundedForm₂ c → dExt S c = 0 → (∀ P, ∃ v, Repr g v fun x => c x P) →
    (∀ y, formInnerProduct₂ g c (h y) = 0) → ∃ β, Form S (latticeImage g) L β ∧ HasDegree₂ k β ∧ C.Dec β ∧ dExt S β = smoothingOperator g.μG Φ c
def DeRhamInputs₂ : Prop := EulerPoincareProperties ∧ Star ∧ Calc ∧ GeodesicActionProperties ∧ SmoothingOperatorProperties ∧ DecayingFormsCompactDifferential ∧ Dual ∧ HarmonicCochainsSmoothDecaying₂ ∧ Hodge
def HarmonicCuspFormsInject₂ : Prop := DeRhamInputs₂ → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i => ∀ h, HarmonicRepresentative (S := S) g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → OpenLev L → L.K ≤ Kf →
    ∀ y, IsIsotypicVector L M y → IsExactForm₂ S (latticeImage g) L (h y) → y = 0
def CuspidalClassesHarmonic : Prop := DeRhamInputs₂ → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i => IsStarShapedChart S → ∀ h, HarmonicRepresentative (S := S) g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → OpenLev L → L.K ≤ Kf → IsCompact (L.K : Set Gf) →
    CuspLev L g → ∀ c k, Form S (latticeImage g) L c → HasDegree₂ k c → dExt S c = 0 →
      ∃ y, IsIsotypicVector L M y ∧ HasDegree₂ k (h y) ∧ IsExactForm₂ S (latticeImage g) L (c - h y)
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
def DecStep : Prop := Calc → GeodesicActionProperties → SmoothingOperatorProperties → EulerPoincareHomotopicToIdentity → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] Φ,
  EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m), L.K ≤ Kf → OpenLev L →
  ∀ (J : Finset (Fin m)) (j₀ : Fin m) (T : ℝ) β k, Form S Γ L β → HasDegree₂ k β → C.Dec β → HasCompactSupportMod Γ (dExt S β) →
    j₀ ∉ J → (∀ x, (∃ j ∈ J, ∃ γ ∈ Γ, T ≤ C.b j (γ * x)) → β x = 0) →
    ∃ η T', IsContinuousForm S Γ L η ∧ IsBoundedForm₂ η ∧ Form S Γ L (smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η)) ∧
      HasDegree₂ k (smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η)) ∧ C.Dec (smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η)) ∧
      HasCompactSupportMod Γ (dExt S (smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η))) ∧
      ∀ x, (∃ j ∈ insert j₀ J, ∃ γ ∈ Γ, T' ≤ C.b j (γ * x)) → (smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η)) x = 0
def sub0 {G Gf : Type} [Group G] [Group Gf] (Γ : Subgroup (G × Gf)) (P : Subgroup G) : Subgroup (G × Gf) :=
  Γ ⊓ P.comap (MonoidHom.fst G Gf)
def CuspPrimitiveProperties : Prop := Calc → GeodesicActionProperties → SmoothingOperatorProperties → EulerPoincareHomotopicToIdentity → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] Φ,
  EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m), L.K ≤ Kf → OpenLev L →
  ∀ (j : Fin m) β k, Form S Γ L β → HasDegree₂ k β → C.Dec β → HasCompactSupportMod Γ (dExt S β) →
  ∃ η₀ : Frm G Gf ι, IsContinuousForm S (sub0 Γ (C.par j).P) L η₀ ∧ HasDegree₂ (k - 1) η₀ ∧
    (∃ B ε : ℝ, 0 < ε ∧ ∀ x, ‖η₀ x‖ ≤ B * Real.exp (-ε * C.b j x) ∧
      ∀ j', ∀ γ ∈ Γ, 0 < C.b j x → 0 < C.b j' (γ * x) → ‖η₀ x‖ ≤ B * Real.exp (-ε * C.b j' (γ * x))) ∧
    (∀ x, (∀ t, 0 ≤ t → β ((C.par j).flow t x) = 0) → η₀ x = 0) ∧
    (k = 0 → η₀ = 0) ∧ ∃ T : ℝ, ∀ x, T < C.b j x → dExt S (smoothingOperator μ Φ η₀) x = smoothingOperator μ Φ β x
end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} {L : ArithmeticGroupCohomology.Level ℂ Gf}

def ext (Γ : Subgroup (G × Gf)) (b : G × Gf → ℝ) (T : ℝ) (ζ : Frm G Gf ι) : Frm G Gf ι := fun x =>
  if h : ∃ γ ∈ Γ, T < b (γ * x) then ζ (h.choose * x) else 0

theorem ext_eq (C : Cusps S Γ Kf m) (j : Fin m) {T : ℝ} (hT : 0 ≤ T) {ζ : Frm G Gf ι}
    (hζ : ∀ γ ∈ sub0 Γ (C.par j).P, ∀ x, ζ (γ * x) = ζ x) {x : G × Gf} {γ : G × Gf} (hγ : γ ∈ Γ)
    (h : T < C.b j (γ * x)) : ext Γ (C.b j) T ζ x = ζ (γ * x) := by
  have hex : ∃ γ ∈ Γ, T < C.b j (γ * x) := ⟨γ, hγ, h⟩
  simp only [ext, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  set γ₁ := hex.choose
  have hm : γ * γ₁⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem h1)
  have e : γ * γ₁⁻¹ * (γ₁ * x) = γ * x := by group
  have hP := C.uniq j _ hm (γ₁ * x) (by linarith) (by rw [e]; linarith)
  rw [← e, hζ _ ⟨hm, hP⟩]

theorem ext_ne {b : G × Gf → ℝ} {T : ℝ} {ζ : Frm G Gf ι} {x : G × Gf} (h : ∀ γ ∈ Γ, ¬ T < b (γ * x)) :
    ext Γ b T ζ x = 0 := by
  have : ¬ ∃ γ ∈ Γ, T < b (γ * x) := fun ⟨γ, hγ, h'⟩ => h γ hγ h'
  simp only [ext, dif_neg this]

theorem ext_phiModuleDegree {b : G × Gf → ℝ} {T : ℝ} {ζ : Frm G Gf ι} {k : ℕ} (h : HasDegree₂ k ζ) : HasDegree₂ k (ext Γ b T ζ) := by
  intro x P hP
  simp only [ext]
  split_ifs
  · exact h _ P hP
  · rfl

theorem ext_bd {b : G × Gf → ℝ} {T : ℝ} {ζ : Frm G Gf ι} {B : ℝ} (hB0 : 0 ≤ B) (h : ∀ x, ‖ζ x‖ ≤ B) (x : G × Gf) :
    ‖ext Γ b T ζ x‖ ≤ B := by
  simp only [ext]
  split_ifs
  · exact h _
  · simpa using hB0

theorem isContinuousForm_extension (C : Cusps S Γ Kf m) (hK : L.K ≤ Kf) (j : Fin m) : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 ≤ T →
    ∀ ζ : Frm G Gf ι, IsContinuousForm S (sub0 Γ (C.par j).P) L ζ → (∀ w, ζ w ≠ 0 → T + M < C.b j w) →
    IsContinuousForm S Γ L (ext Γ (C.b j) T ζ) := by
  obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨Cl, hCl⟩ := C.lip (U ×ˢ {1}) (hU.prod isCompact_singleton)
  have hCl0 : 0 ≤ Cl := le_trans (abs_nonneg _) (hCl j 1 (1, 1) ⟨mem_of_mem_nhds hUn, rfl⟩)
  refine ⟨2 * Cl, by linarith, fun T hT ζ hζ hs => ?_⟩
  have hinv : ∀ γ ∈ sub0 Γ (C.par j).P, ∀ x, ζ (γ * x) = ζ x := hζ.1.inv
  have lipU : ∀ γ x (u : G), u ∈ U → |C.b j (γ * (x.1 * u, x.2)) - C.b j (γ * x)| ≤ Cl := by
    intro γ x u hu
    have := hCl j (γ * x) (u, 1) ⟨hu, rfl⟩
    have e : γ * x * (u, 1) = γ * (x.1 * u, x.2) := by ext <;> simp [mul_assoc]
    rwa [e] at this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk x
    have e : ∀ γ, C.b j (γ * (x.1 * k, x.2)) = C.b j (γ * x) := fun γ => by
      have := C.right j k hk 1 Kf.one_mem (γ * x)
      rw [mul_one] at this; rw [← this]; congr 1; ext <;> simp [mul_assoc]
    by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [ext_eq C j hT hinv hγ hb, ext_eq C j hT hinv hγ (by rw [e]; exact hb)]
      have := hζ.1.eqK k hk (γ * x)
      convert this using 3; ext <;> simp [mul_assoc]
    · rw [ext_ne (x := (x.1 * k, x.2)) (fun γ hγ h' => h ⟨γ, hγ, by rwa [e] at h'⟩),
        ext_ne (x := x) (fun γ hγ h' => h ⟨γ, hγ, h'⟩), Matrix.mulVec_zero]
  · intro γ' hγ' x
    by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * (γ' * x))
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [ext_eq C j hT hinv hγ hb, ext_eq C j hT hinv (Γ.mul_mem hγ hγ') (by rwa [mul_assoc]), mul_assoc]
    · rw [ext_ne (x := γ' * x) (fun γ hγ h' => h ⟨γ, hγ, h'⟩), ext_ne (x := x) (fun γ hγ h' =>
        h ⟨γ * γ'⁻¹, Γ.mul_mem hγ (Γ.inv_mem hγ'), by rwa [mul_assoc, inv_mul_cancel_left]⟩)]
  · intro u x
    have e : ∀ γ, C.b j (γ * (x.1, x.2 * u)) = C.b j (γ * x) := fun γ => by
      have := C.right j 1 S.K.one_mem u (hK u.2) (γ * x)
      rw [mul_one] at this; rw [← this]; congr 1; ext <;> simp [mul_assoc]
    by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [ext_eq C j hT hinv hγ hb, ext_eq C j hT hinv hγ (by rw [e]; exact hb)]
      have := hζ.1.lev u (γ * x)
      convert this using 2; ext <;> simp [mul_assoc]
    · rw [ext_ne (x := (x.1, x.2 * u)) (fun γ hγ h' => h ⟨γ, hγ, by rwa [e] at h'⟩),
        ext_ne (x := x) (fun γ hγ h' => h ⟨γ, hγ, h'⟩), smul_zero]
  · intro y
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have hnb : ∀ᶠ x in 𝓝 x₀, x₀⁻¹ * x ∈ U := by
      have : Tendsto (fun x => x₀⁻¹ * x) (𝓝 x₀) (𝓝 1) := by
        have := (continuous_mul_left x₀⁻¹).tendsto x₀
        rwa [inv_mul_cancel] at this
      exact this hUn
    have near : ∀ x, x₀⁻¹ * x ∈ U → ∀ γ, |C.b j (γ * (x, y)) - C.b j (γ * (x₀, y))| ≤ Cl := by
      intro x hx γ
      have := lipU γ (x₀, y) _ hx
      simpa [mul_inv_cancel_left] using this
    by_cases hA : ∃ γ ∈ Γ, T + Cl < C.b j (γ * (x₀, y))
    · obtain ⟨γ, hγ, hb⟩ := hA
      have hc : ContinuousAt (fun x => ζ (γ * (x, y))) x₀ := by
        have : (fun x : G => ζ (γ * (x, y))) = fun x => ζ (γ.1 * x, γ.2 * y) := rfl
        rw [this]; exact ((hζ.2 (γ.2 * y)).comp (continuous_const.mul continuous_id)).continuousAt
      refine hc.congr ?_
      filter_upwards [hnb] with x hx
      have := near x hx γ
      exact (ext_eq C j hT hinv hγ (by linarith [(abs_le.1 this).1])).symm
    · refine (continuousAt_const (y := (0 : Finset ι → ℂ))).congr ?_
      filter_upwards [hnb] with x hx
      by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * (x, y))
      · obtain ⟨γ, hγ, hb⟩ := h
        rw [ext_eq C j hT hinv hγ hb]
        by_contra hne
        have h1 := hs _ (Ne.symm hne)
        have h2 := near x hx γ
        exact hA ⟨γ, hγ, by linarith [(abs_le.1 h2).2]⟩
      · exact (ext_ne (x := (x, y)) (fun γ hγ h' => h ⟨γ, hγ, h'⟩)).symm

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
section aux
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem isContinuousForm_of_form {c : Frm G Gf ι} (h : Form S Γ L c) : IsContinuousForm S Γ L c := ⟨h.1, fun y => (h.2 y).cont⟩

theorem isContinuousForm_zero : IsContinuousForm S Γ L (0 : Frm G Gf ι) :=
  ⟨⟨fun k hk x => by simp, fun γ hγ x => by simp, fun u x => by simp⟩, fun y => continuous_const⟩

theorem isContinuousForm_add {c c' : Frm G Gf ι} (h : IsContinuousForm S Γ L c) (h' : IsContinuousForm S Γ L c') : IsContinuousForm S Γ L (c + c') :=
  ⟨⟨fun k hk x => by simp [Matrix.mulVec_add, h.1.eqK k hk x, h'.1.eqK k hk x],
    fun γ hγ x => by simp [h.1.inv γ hγ x, h'.1.inv γ hγ x],
    fun u x => by simp [h.1.lev u x, h'.1.lev u x, smul_add]⟩, fun y => (h.2 y).add (h'.2 y)⟩

theorem smoothingOperator_zero (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) : smoothingOperator μ Φ (0 : Frm G Gf ι) = 0 := by
  funext x; simp [smoothingOperator]

theorem dExt_zero : dExt S (0 : Frm G Gf ι) = 0 := by
  funext x; simp [dExt, dRight]

theorem isBoundedForm_add₂ {c c' : Frm G Gf ι} (h : IsBoundedForm₂ c) (h' : IsBoundedForm₂ c') : IsBoundedForm₂ (c + c') := by
  obtain ⟨B, hB⟩ := h; obtain ⟨B', hB'⟩ := h'
  exact ⟨B + B', fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩

end aux

theorem decayingFormsCompactDifferential_of_step (hs : DecStep) : DecayingFormsCompactDifferential := by
  intro hC hF hS hE G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hGf μ _ Φ hΦ Γ L Kf m C hK hL β k hβ hk hd hc
  obtain ⟨hS1, -⟩ := hS hE G A ι κ Gf S hGf μ
  obtain ⟨hSc, Q, Cq, hQ, hbd⟩ := hS1 Φ hΦ Γ L
  obtain ⟨hCl, hCd, -⟩ := hC G A ι κ Gf S hGf Γ L
  have hit : ∀ n, Form S Γ L ((smoothingOperator μ Φ)^[n] β) := by
    intro n; induction n with
    | zero => exact hβ
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hSc _ (isContinuousForm_of_form ih)).1
  have key : ∀ n ≤ m, ∃ η T, IsContinuousForm S Γ L η ∧ IsBoundedForm₂ η ∧
      Form S Γ L ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η)) ∧ HasDegree₂ k ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η)) ∧
      C.Dec ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η)) ∧ HasCompactSupportMod Γ (dExt S ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η))) ∧
      ∀ x, (∃ j : Fin m, j.val < n ∧ ∃ γ ∈ Γ, T ≤ C.b j (γ * x)) → ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η)) x = 0 := by
    intro n; induction n with
    | zero =>
      intro _
      refine ⟨0, 0, isContinuousForm_zero, ⟨0, fun x => by simp⟩, ?_⟩
      simp only [smoothingOperator_zero, dExt_zero, sub_zero, Function.iterate_zero, id]
      exact ⟨hβ, hk, hd, hc, fun x ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨η, T, hη, hηb, hF1, hD1, hDec1, hc1, hv1⟩ := ih (by omega)
      obtain ⟨η', T', hη', hηb', hF2, hD2, hDec2, hc2, hv2⟩ := hs hC hF hS hE G A ι κ Gf S hGf μ Φ hΦ Γ L Kf m C hK hL
        (Finset.univ.filter fun j : Fin m => j.val < n) ⟨n, by omega⟩ T _ k hF1 hD1 hDec1 hc1 (by simp)
        (fun x ⟨j, hj, γ, hγ, h⟩ => hv1 x ⟨j, (Finset.mem_filter.1 hj).2, γ, hγ, h⟩)
      have hsη : Form S Γ L (smoothingOperator μ Φ η) := (hSc η hη).1
      have hsη0 := isContinuousForm_of_form hsη
      have eq : (smoothingOperator μ Φ)^[n+1] β - dExt S (smoothingOperator μ Φ (smoothingOperator μ Φ η + η')) =
          smoothingOperator μ Φ ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η)) - dExt S (smoothingOperator μ Φ η') := by
        have e1 : smoothingOperator μ Φ ((smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η)) =
            smoothingOperator μ Φ ((smoothingOperator μ Φ)^[n] β) - smoothingOperator μ Φ (dExt S (smoothingOperator μ Φ η)) := by
          have := (hSc _ (isContinuousForm_of_form (hCd _ hsη).1)).2.2.2.2 _ (-1) (isContinuousForm_of_form (hit n))
          rw [show (smoothingOperator μ Φ)^[n] β - dExt S (smoothingOperator μ Φ η) = (-1 : ℂ) • dExt S (smoothingOperator μ Φ η) + (smoothingOperator μ Φ)^[n] β by
            rw [neg_one_smul]; abel, this, neg_one_smul]; abel
        have e2 : smoothingOperator μ Φ (dExt S (smoothingOperator μ Φ η)) = dExt S (smoothingOperator μ Φ (smoothingOperator μ Φ η)) := ((hSc _ hsη0).2.2.2.1 hsη).symm
        have e3 : smoothingOperator μ Φ (smoothingOperator μ Φ η + η') = smoothingOperator μ Φ (smoothingOperator μ Φ η) + smoothingOperator μ Φ η' := by
          have := (hSc _ hsη0).2.2.2.2 η' 1 hη'; rwa [one_smul, one_smul] at this
        have e4 : dExt S (smoothingOperator μ Φ (smoothingOperator μ Φ η) + smoothingOperator μ Φ η') = dExt S (smoothingOperator μ Φ (smoothingOperator μ Φ η)) + dExt S (smoothingOperator μ Φ η') := by
          have := (hCl _ _ 1 (hSc _ hsη0).1 (hSc _ hη').1).2.1; rwa [one_smul, one_smul] at this
        rw [Function.iterate_succ_apply', e1, e2, e3, e4]; abel
      obtain ⟨B, hB⟩ := hηb
      refine ⟨smoothingOperator μ Φ η + η', T', isContinuousForm_add hsη0 hη',
        isBoundedForm_add₂ ⟨Cq * B, fun x => (hbd η hη.2 x B (fun q _ => hB _)).1⟩ hηb', ?_⟩
      rw [eq]
      refine ⟨hF2, hD2, hDec2, hc2, fun x ⟨j, hj, γ, hγ, h⟩ => hv2 x ⟨j, ?_, γ, hγ, h⟩⟩
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases hjn : j.val < n
      · exact Or.inr ⟨Finset.mem_univ _, hjn⟩
      · exact Or.inl (Fin.ext (by show j.val = n; omega))
  obtain ⟨η, T, hη, hηb, hF1, hD1, hDec1, hc1, hv1⟩ := key m le_rfl
  refine ⟨_, η, hF1, hD1, ?_, hη, hηb, rfl⟩
  obtain ⟨Q, hQ, hQc⟩ := C.cpt T
  refine ⟨Q, hQ, fun x hx => hQc x fun j γ hγ => ?_⟩
  by_contra hlt
  exact hx (hv1 x ⟨j, j.2, γ, hγ, (not_le.1 hlt).le⟩)
end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspCutoffLimit

variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

variable {μ : Measure G} {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}

theorem form_res {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι} (P : Subgroup G) (h : Form S Γ L c) : Form S (stab Γ P) L c :=
  ⟨⟨h.1.eqK, fun γ hγ => h.1.inv γ (Subgroup.mem_inf.1 hγ).1, h.1.lev⟩, h.2⟩

theorem isContinuousForm_of_form_subgroup {Γ' : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι} (h : Form S Γ' L c) : IsContinuousForm S Γ' L c :=
  ⟨h.1, fun y => IsLocallySmoothRestriction.cont (h.2 y)⟩

theorem exp_pow (ε : ℝ) (n : ℕ) : Real.exp (-(ε / 2) * n) = Real.exp (-(ε / 2)) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem half_dec {C : Cusps S Γ Kf m} {β : Frm G Gf ι} {B ε : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖β x‖ ≤ B ∧ ∀ j, ‖β x‖ ≤ B * Real.exp (-ε * C.b j x)) (x : G × Gf) :
    ‖β x‖ ≤ B ∧ ∀ j, ‖β x‖ ≤ B * Real.exp (-(ε / 2) * C.b j x) := by
  refine ⟨(h x).1, fun j => ?_⟩
  have := geo_mean (norm_nonneg _) hB ((h x).2 j) (s₂ := 0) (by simpa using (h x).1)
  simpa using this

theorem deep_pts {C : Cusps S Γ Kf m} {j₀ : Fin m} {L : ArithmeticGroupCohomology.Level ℂ Gf} {D : ℝ → Matrix ι ι ℝ} {β : Frm G Gf ι}
    {C₀ B ε T₁ : ℝ} (F : FlowDecayData C j₀ L D β C₀ B ε) (hT₁ : ∀ x, T₁ < C.b j₀ x → dExt S β x = 0)
    (hhom : ∀ n : ℕ, dExt S ((C.par j₀).htpy D n β) + (C.par j₀).htpy D n (dExt S β) = (C.par j₀).pull D n β - β)
    (y : G × Gf) (h0 : 0 < C.b j₀ y) (h1 : T₁ < C.b j₀ y) (n : ℕ) :
    ‖((1 : ℂ) • dExt S ((C.par j₀).htpy D n β) + β) y‖ ≤ C₀ * B * Real.exp (-(ε / 2)) ^ n / (1 - Real.exp (-(ε / 2))) := by
  have hε := F.hε
  have hr : Real.exp (-(ε / 2)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(ε / 2) < 0 by linarith); rwa [Real.exp_zero] at this
  have hr0 := Real.exp_pos (-(ε / 2))
  have hz : (C.par j₀).htpy D n (dExt S β) y = 0 := by
    unfold ParabolicData.htpy
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at ht; exact ht.1
    have h2 := (F.bd t ht0 (dExt S β) y).2
    rw [hT₁ _ (by linarith [C.up j₀ y t ht0]), norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  have e : ((1 : ℂ) • dExt S ((C.par j₀).htpy D n β) + β) y = (C.par j₀).pull D n β y := by
    have := congrFun (hhom n) y
    simp only [Pi.add_apply, Pi.sub_apply, hz, add_zero] at this
    simp only [Pi.add_apply, one_smul, this, sub_add_cancel]
  rw [e]
  have h3 := (F.bd n (Nat.cast_nonneg n) β y).1
  have h4 := flow_a F y h0 n (Nat.cast_nonneg n)
  rw [exp_pow] at h4
  have hX : 0 ≤ C₀ * B * Real.exp (-(ε / 2)) ^ n := mul_nonneg (mul_nonneg F.hC F.hB) (pow_nonneg hr0.le n)
  have h5 : ‖(C.par j₀).pull D n β y‖ ≤ C₀ * B * Real.exp (-(ε / 2)) ^ n := by
    rw [mul_assoc]; exact h3.trans (mul_le_mul_of_nonneg_left h4 F.hC)
  refine h5.trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem deep_eq {C : Cusps S Γ Kf m} {j₀ : Fin m} {L : ArithmeticGroupCohomology.Level ℂ Gf} {D : ℝ → Matrix ι ι ℝ} {β : Frm G Gf ι}
    {C₀ B ε T₁ Cs Cl : ℝ} {Q : Set G} (F : FlowDecayData C j₀ L D β C₀ B ε) (hT₁ : ∀ x, T₁ < C.b j₀ x → dExt S β x = 0)
    (hl : ∀ j (w : G × Gf), ∀ q ∈ Q, |C.b j (w.1 * q, w.2) - C.b j w| ≤ Cl)
    (hβ₀ : IsContinuousForm S (stab Γ (C.par j₀).P) L β)
    (hhom : ∀ n : ℕ, dExt S ((C.par j₀).htpy D n β) + (C.par j₀).htpy D n (dExt S β) = (C.par j₀).pull D n β - β)
    (hh : ∀ n : ℕ, Form S (stab Γ (C.par j₀).P) L ((C.par j₀).htpy D n β))
    (hdd : ∀ c, Form S (stab Γ (C.par j₀).P) L c → Form S (stab Γ (C.par j₀).P) L (dExt S c))
    (hadd : ∀ c c', Form S (stab Γ (C.par j₀).P) L c → Form S (stab Γ (C.par j₀).P) L c' →
      dExt S ((1 : ℂ) • c + c') = (1 : ℂ) • dExt S c + dExt S c')
    (hfm : ∀ c, IsContinuousForm S (stab Γ (C.par j₀).P) L c → Form S (stab Γ (C.par j₀).P) L (smoothingOperator μ Φ c))
    (hcm : ∀ c, IsContinuousForm S (stab Γ (C.par j₀).P) L c → Form S (stab Γ (C.par j₀).P) L c → dExt S (smoothingOperator μ Φ c) = smoothingOperator μ Φ (dExt S c))
    (hln : ∀ c c', IsContinuousForm S (stab Γ (C.par j₀).P) L c → IsContinuousForm S (stab Γ (C.par j₀).P) L c' →
      smoothingOperator μ Φ ((1 : ℂ) • c + c') = (1 : ℂ) • smoothingOperator μ Φ c + smoothingOperator μ Φ c')
    (hbS : ∀ c : Frm G Gf ι, (∀ y, Continuous fun x => c (x, y)) → ∀ x B', (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B') →
      ‖smoothingOperator μ Φ c x‖ ≤ Cs * B' ∧ ‖dExt S (smoothingOperator μ Φ c) x‖ ≤ Cs * B')
    (w : G × Gf) (hw0 : Cl < C.b j₀ w) (hw1 : T₁ + Cl < C.b j₀ w) :
    dExt S (smoothingOperator μ Φ (ih (C.par j₀) D β)) w = smoothingOperator μ Φ β w := by
  have hη := ih_form F
  have hq : ∀ q ∈ Q, 0 < C.b j₀ (w.1 * q, w.2) ∧ T₁ < C.b j₀ (w.1 * q, w.2) := fun q hq => by
    have := (abs_le.1 (hl j₀ w q hq)).1
    constructor <;> linarith
  have hn : ∀ n : ℕ, ‖dExt S (smoothingOperator μ Φ (ih (C.par j₀) D β)) w - smoothingOperator μ Φ β w‖ ≤
      Cs * (C₀ * B * Real.exp (-(ε / 2)) ^ n / (1 - Real.exp (-(ε / 2)))) +
      Cs * (C₀ * B * Real.exp (-(ε / 2)) ^ n / (1 - Real.exp (-(ε / 2)))) := by
    intro n
    have fh := hh n
    have fh0 := isContinuousForm_of_form_subgroup fh
    have dh0 := isContinuousForm_of_form_subgroup (hdd _ fh)
    have le := hln _ _ hη fh0
    have lu := hln _ _ dh0 hβ₀
    have ld := hadd _ _ (hfm _ hη) (hfm _ fh0)
    have bu := (hbS ((1 : ℂ) • dExt S ((C.par j₀).htpy D n β) + β)
      (fun y => (continuous_const.smul (dh0.2 y)).add (hβ₀.2 y)) w _
      (fun q hq' => deep_pts F hT₁ hhom (w.1 * q, w.2) (hq q hq').1 (hq q hq').2 n)).1
    have be := (hbS ((1 : ℂ) • ih (C.par j₀) D β + (C.par j₀).htpy D n β)
      (fun y => (continuous_const.smul (hη.2 y)).add (fh0.2 y)) w _ (fun q hq' => by
        have := ih_small F (w.1 * q, w.2) (hq q hq').1 n
        simp only [Pi.add_apply, one_smul]
        rwa [add_comm] at this)).2
    have e : dExt S (smoothingOperator μ Φ (ih (C.par j₀) D β)) w - smoothingOperator μ Φ β w =
        dExt S (smoothingOperator μ Φ ((1 : ℂ) • ih (C.par j₀) D β + (C.par j₀).htpy D n β)) w -
          smoothingOperator μ Φ ((1 : ℂ) • dExt S ((C.par j₀).htpy D n β) + β) w := by
      rw [le, ld, lu, hcm _ fh0 fh]
      simp only [Pi.add_apply, one_smul]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add be bu)
  have hε2 : 0 < ε / 2 := by linarith [F.hε]
  have ht : Tendsto (fun n : ℕ => Cs * (C₀ * B * Real.exp (-(ε / 2)) ^ n / (1 - Real.exp (-(ε / 2)))) +
      Cs * (C₀ * B * Real.exp (-(ε / 2)) ^ n / (1 - Real.exp (-(ε / 2))))) atTop (𝓝 0) := by
    simpa using ((geo_tendsto (C₀ * B) (ε / 2) hε2).const_mul Cs).add ((geo_tendsto (C₀ * B) (ε / 2) hε2).const_mul Cs)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ht hn))

end CuspCutoffLimit

theorem cuspPrimitiveProperties_holds : CuspHeightOrbitBound.CuspPrimitiveProperties := by
  intro hCal hFl hSm hEP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hL μ _ Φ hΦ Γ L Kf m C hK hO j β k hβ hk hDec hc
  obtain ⟨B, ε, hε, hdec⟩ := hDec
  have hB : 0 ≤ B := (norm_nonneg _).trans (hdec 1).1
  obtain ⟨D, -, -, -, -, -, -, -, -, hbd, hΓ⟩ := hFl G A ι κ Gf S hL (C.par j)
  obtain ⟨C₁, hC₁⟩ := hbd (C.ctr j)
  have hsub : ∀ γ ∈ CuspCutoffLimit.stab Γ (C.par j).P, γ.1 ∈ (C.par j).P := fun γ hγ => (Subgroup.mem_inf.1 hγ).2
  obtain ⟨h0F, hfF⟩ := hΓ (CuspCutoffLimit.stab Γ (C.par j).P) L hsub
  have hβ' := CuspCutoffLimit.form_res (C.par j).P hβ
  have hβ0 := CuspCutoffLimit.isContinuousForm_of_form_subgroup hβ'
  obtain ⟨-, hpf, hio, hdg⟩ := h0F β hβ0
  have F : CuspCutoffLimit.FlowDecayData C j L D β (max C₁ 0) B ε := ⟨le_max_right _ _, hB, hε, fun t ht c x =>
    ⟨((hC₁ t ht c x).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      ((hC₁ t ht c x).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩,
    (h0F _ hio).1, fun t => (hpf t).2, hdec, fun γ hγ x => hβ.1.inv γ hγ x⟩
  have hε2 : 0 < ε / 2 := by linarith
  have F2 : CuspCutoffLimit.FlowDecayData C j L D β (max C₁ 0) B (ε / 2) :=
    ⟨F.hC, F.hB, hε2, F.bd, F.cf, F.hf, CuspCutoffLimit.half_dec hB hdec, F.invβ⟩
  obtain ⟨T₁, hT₁⟩ := CuspHeightOrbitBound.exists_height_vanishing_of_hasCompactSupportMod C j _ hc
  have sm := hSm hEP G A ι κ Gf S hL μ
  obtain ⟨lin, Q, Cs, hQ, hbS⟩ := sm.1 Φ hΦ (CuspCutoffLimit.stab Γ (C.par j).P) L
  obtain ⟨Cl, hCl0, hCl⟩ := CuspCutoffLimit.lipschitz_exists_height_bound_mul_compact C Q hQ
  have cal := hCal G A ι κ Gf S hL (CuspCutoffLimit.stab Γ (C.par j).P) L
  refine ⟨CuspCutoffLimit.ih (C.par j) D β, CuspCutoffLimit.ih_form F, ?_,
    ⟨max C₁ 0 * B / (1 - Real.exp (-(ε / 2))), ε / 2, hε2, fun x => ⟨?_, ?_⟩⟩,
    fun x hz => CuspCutoffLimit.ih_zero F x hz, fun h0 => ?_, max Cl (T₁ + Cl), fun x hx => ?_⟩
  · intro x P hP
    exact CuspCutoffLimit.ih_coord F x P fun n => (hdg k n hk).2.1 x P hP
  · refine (CuspCutoffLimit.norm_ih_le_of_exp_decay₂ F2 x (B * Real.exp (-(ε / 2) * C.b j x)) (ε / 2) hε2 (mul_nonneg hB (Real.exp_pos _).le)
      fun t ht => CuspCutoffLimit.near_flow F2 x _ le_rfl t ht).trans (le_of_eq ?_)
    ring
  · intro j' γ hγ h0 h1
    refine (CuspCutoffLimit.norm_ih_le_of_exp_decay₂ F x (B * Real.exp (-(ε / 2) * C.b j' (γ * x))) (ε / 2) hε2 (mul_nonneg hB (Real.exp_pos _).le)
      (CuspCutoffLimit.flow_b F x h0 hγ j')).trans (le_of_eq ?_)
    ring
  · funext x P
    exact CuspCutoffLimit.ih_coord F x P fun n => by rw [(hdg k n hk).2.2 h0]; rfl
  · obtain ⟨h1, h2⟩ := max_lt_iff.1 hx
    exact CuspCutoffLimit.deep_eq F hT₁ hCl hβ0 (fun n => (hfF β n hβ').2.2.2) (fun n => (hfF β n hβ').2.1)
      (fun c hc => (cal.2.1 c hc).1) (fun c c' h h' => (cal.1 c c' 1 h h').2.1) (fun c hc => (lin c hc).1)
      (fun c hc h' => (lin c hc).2.2.2.1 h') (fun c c' hc hc' => (lin c hc).2.2.2.2 c' 1 hc') hbS x h1 h2

end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormResolution
section defs
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)
def dG (n : G → Finset ι → ℂ) : G → Finset ι → ℂ := fun x => ∑ i, eps ℂ i *ᵥ deriv (fun t => n (x * S.ex (S.Y i) t)) 0
def BasicForms {r : ℕ} (z : CentralDirections S r) (k : ℕ) : Submodule ℂ (G → Finset ι → ℂ) where
  carrier := {n | UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n ∧ (∀ q ∈ S.K, ∀ x, complexify₂ (Lam (S.adp q)) *ᵥ n (x * q) = n x) ∧
    (∀ j x, contr (z.z j) *ᵥ n x = 0 ∧ ∀ t, n (x * S.ex (z.Z j) t) = n x) ∧ ∀ x P, P.card ≠ k → n x P = 0}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun q hq x => by simp [Matrix.mulVec_add, ha.2.1 q hq x, hb.2.1 q hq x],
    fun j x => ⟨by simp [Matrix.mulVec_add, (ha.2.2.1 j x).1, (hb.2.2.1 j x).1], fun t => by
      simp [(ha.2.2.1 j x).2 t, (hb.2.2.1 j x).2 t]⟩, fun x P h => by simp [ha.2.2.2 x P h, hb.2.2.2 x P h]⟩
  zero_mem' := ⟨smooth_const_lieGroup 0, fun q _ x => by simp, fun j x => ⟨by simp, fun t => rfl⟩, fun x P _ => rfl⟩
  smul_mem' s {a} ha := ⟨ha.1.comp (f := fun v => s • v) (contDiff_const_smul s), fun q hq x => by
      simp [Matrix.mulVec_smul, ha.2.1 q hq x], fun j x => ⟨by simp [Matrix.mulVec_smul, (ha.2.2.1 j x).1], fun t => by
      simp [(ha.2.2.1 j x).2 t]⟩, fun x P h => by simp [ha.2.2.2 x P h]⟩
end defs
def AdC : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ q ∈ S.K, q ∈ Subgroup.center G → S.adp q = 1
def BasicFormsDifferential : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ r (z : CentralDirections S r) k n,
  n ∈ BasicForms S z k → dG S n ∈ BasicForms S z (k + 1) ∧ dG S (dG S n) = 0
def ExG : Prop := Calc → PoincareLemmaSymmetricSpace → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S → ∀ r (z : CentralDirections S r),
  (∀ n, n ∈ BasicForms S z 0 → dG S n = 0 → ∀ x x', n x = n x') ∧
  ∀ k n, n ∈ BasicForms S z (k + 1) → dG S n = 0 → ∃ m ∈ BasicForms S z k, dG S m = n
def InvariantPartitionOfUnity : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (Γ : Subgroup (G × Gf)) r (z : CentralDirections S r)
  (Γ₀ 𝒢 : Type) [Group Γ₀] [Group 𝒢] (i : Γ₀ →* 𝒢) (p : Gf →* 𝒢) (π : Γ →* Γ₀) (L₀ : ArithmeticGroupCohomology.Level ℂ 𝒢), Quot Γ z i p π L₀ →
  ∃ f : G × Gf → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) ∧
    (∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x) ∧ (∀ j t, ∀ x : G × Gf, f (x.1 * S.ex (z.Z j) t, x.2) = f x) ∧
    (∀ u, p u ∈ L₀.K → ∀ x : G × Gf, f (x.1, x.2 * u) = f x) ∧
    (∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ₀ : Γ₀ | ∃ γ : Γ, π γ = γ₀ ∧ ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite) ∧
    ∀ σ : Γ₀ → Γ, (∀ γ₀, π (σ γ₀) = γ₀) → ∀ x, ∑ᶠ γ₀, f ((σ γ₀ : G × Gf)⁻¹ * x) = 1
end BasicFormResolution
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Pointwise
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CentrelessPartitionOfUnity
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
structure SmoothPartitionOfUnityMod (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (f : G × Gf → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  sm : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)
  rK : ∀ q ∈ S.K, ∀ x : G × Gf, f (x.1 * q, x.2) = f x
  rL : ∀ u ∈ L.K, ∀ x : G × Gf, f (x.1, x.2 * u) = f x
  lf : ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {γ : Γ | ∃ w ∈ W, f ((γ : G × Gf)⁻¹ * (w, x.2)) ≠ 0}.Finite
  sum : ∀ x, ∑ᶠ γ : Γ, f ((γ : G × Gf)⁻¹ * x) = 1
def trivialCentralDirections : CentralDirections S 0 where
  z := Fin.elim0
  orth i := i.elim0
  Z := Fin.elim0
  hZ j := j.elim0
  comm j := j.elim0
  l _ := 0
  l_mul _ _ := by simp
  l_smooth := smooth_const_lieGroup _
  l_K _ _ := rfl
  l_Y _ _ j := j.elim0
theorem eq_one_of_mem_trivialCentralDirections {s : G} (hs : s ∈ (trivialCentralDirections S).CentralFlowSubgroup) : s = 1 := by
  have e : {x | ∃ (j : Fin 0) (t : ℝ), x = S.ex ((trivialCentralDirections S).Z j) t} = (∅ : Set G) := by
    ext x; simp
  unfold CentralDirections.CentralFlowSubgroup at hs
  rw [e, Subgroup.closure_empty] at hs
  exact Subgroup.mem_bot.1 hs
variable (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem disc : Disc (latticeImage g) := fun Q hQ =>
  ((g.disc (g.e.symm '' Q) (hQ.image g.e.symm.continuous)).image g.e).subset (by
    rintro x ⟨hx, γ, hγ, rfl⟩
    exact ⟨γ, ⟨⟨_, hx, g.e.toMulEquiv.symm_apply_apply γ⟩, hγ⟩, rfl⟩)
def i0 : latticeImage g →* Gf := (MonoidHom.snd G Gf).comp (latticeImage g).subtype
theorem quot_trivialCentralDirections (hO : OpenLev L) (hK : IsCompact (L.K : Set Gf)) :
    Quot (latticeImage g) (trivialCentralDirections S) (i0 g) (MonoidHom.id Gf) (MonoidHom.id (latticeImage g)) L where
  ps := Function.surjective_id
  πs := Function.surjective_id
  cmp γ := rfl
  kerLeCenter := fun x hx => by
    have : x = 1 := hx
    rw [this]; exact Subgroup.one_mem _
  ker γ h := by
    have e : γ = 1 := h
    subst e
    exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp, Subgroup.one_mem _⟩
  opn := by
    obtain ⟨h1, J, hJo, hJc, hle, hχ⟩ := hO
    exact ⟨fun u => h1 _, J, hJo, hJc, fun u hu => hle hu, fun u hu => hχ u hu⟩
  cpt := ⟨L.K, hK, fun u hu => ⟨u, hu, rfl⟩⟩
  prop Q hQ := by
    refine ((disc g _ (hQ.mul hQ.inv)).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨γ, rfl, q, hq, q', hq', s, hs, h1, h2⟩
    refine ⟨?_, γ.2⟩
    have e : (γ : G × Gf) = q' * q⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      rw [eq_one_of_mem_trivialCentralDirections S hs, mul_one] at h1
      exact Prod.ext h1 h2
    show (γ : G × Gf) ∈ Q * Q⁻¹
    rw [e]
    exact Set.mul_mem_mul hq' (Set.inv_mem_inv.2 hq)
theorem exists_smoothPartitionOfUnityMod (hP : BasicFormResolution.InvariantPartitionOfUnity) (hl : HasCompactOpenSubgroupBasis Gf) (hO : OpenLev L) (hK : IsCompact (L.K : Set Gf)) :
    ∃ f, SmoothPartitionOfUnityMod S (latticeImage g) L f := by
  obtain ⟨f, h0, hs, hq, -, hu, hW, hsum⟩ := hP G A ι κ Gf S hl (latticeImage g) 0 (trivialCentralDirections S) (latticeImage g) Gf (i0 g)
    (MonoidHom.id _) (MonoidHom.id _) L (quot_trivialCentralDirections S g L hO hK)
  refine ⟨f, h0, hs, hq, fun u h => hu u h, fun x => ?_, hsum id fun _ => rfl⟩
  obtain ⟨W, hWx, hfin⟩ := hW x
  exact ⟨W, hWx, hfin.subset fun γ ⟨w, hw, h⟩ => ⟨γ, rfl, w, hw, h⟩⟩
end CentrelessPartitionOfUnity
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormComplexRepresentation
open FormTranslation
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem form_zero : Form S ⊥ L (0 : Frm G Gf ι) :=
  ⟨⟨fun k _ x => by simp, fun γ _ x => rfl, fun u x => by simp⟩, fun y => smooth_const_lieGroup _⟩
theorem form_add {c c' : Frm G Gf ι} (h : Form S ⊥ L c) (h' : Form S ⊥ L c') : Form S ⊥ L (c + c') := by
  obtain ⟨⟨hK, -, hL⟩, hs⟩ := h
  obtain ⟨⟨hK', -, hL'⟩, hs'⟩ := h'
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], fun u x => ?_⟩, fun y => (hs y).add (hs' y)⟩
  · simp only [Pi.add_apply, Matrix.mulVec_add, hK k hk x, hK' k hk x]
  · simp only [Pi.add_apply, hL u x, hL' u x, smul_add]
theorem form_smul (s : ℂ) {c : Frm G Gf ι} (h : Form S ⊥ L c) : Form S ⊥ L (s • c) := by
  obtain ⟨⟨hK, -, hL⟩, hs⟩ := h
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], fun u x => ?_⟩,
    fun y => (hs y).comp (contDiff_const_smul s)⟩
  · simp only [Pi.smul_apply, Matrix.mulVec_smul, hK k hk x]
  · simp only [Pi.smul_apply, hL u x, smul_comm s]
def sp (k : ℕ) : Submodule ℂ (Frm G Gf ι) where
  carrier := {c | Form S ⊥ L c ∧ HasDegree₂ k c}
  add_mem' := fun {c c'} h h' => ⟨form_add S L h.1 h'.1, fun x P hP => by simp [h.2 x P hP, h'.2 x P hP]⟩
  zero_mem' := ⟨form_zero S L, fun x P _ => rfl⟩
  smul_mem' := fun s c h => ⟨form_smul S L s h.1, fun x P hP => by simp [h.2 x P hP]⟩
def translL (γ : G × Gf) : Frm G Gf ι →ₗ[ℂ] Frm G Gf ι where
  toFun := transl γ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable (Γ : Subgroup (G × Gf))
def rho (k : ℕ) : Representation ℂ Γ (sp S L (ι := ι) k) where
  toFun γ := (translL (γ : G × Gf)).restrict fun c hc => ⟨form_transl S L _ hc.1, phiModuleDegree_transl _ hc.2⟩
  map_one' := by ext c : 1; apply Subtype.ext; exact transl_one _
  map_mul' γ γ' := by ext c : 1; apply Subtype.ext; exact transl_mul _ _ _
theorem rho_apply (k : ℕ) (γ : Γ) (c : sp S L (ι := ι) k) : (rho S L Γ k γ c).1 = transl (γ : G × Gf) c.1 := rfl
structure ExteriorDerivativeProperties : Prop where
  lin : ∀ (c c' : Frm G Gf ι) (s : ℂ), Form S ⊥ L c → Form S ⊥ L c' → dExt S (s • c + c') = s • dExt S c + dExt S c'
  frm : ∀ c : Frm G Gf ι, Form S ⊥ L c → Form S ⊥ L (dExt S c)
  deg : ∀ (c : Frm G Gf ι) k, Form S ⊥ L c → HasDegree₂ k c → HasDegree₂ (k + 1) (dExt S c)
  sq : ∀ c : Frm G Gf ι, Form S ⊥ L c → dExt S (dExt S c) = 0
theorem dExt_zero : dExt S (0 : Frm G Gf ι) = 0 := by funext x; simp [dExt, dRight]
variable {S L}
def dmap (h : ExteriorDerivativeProperties (ι := ι) S L) (k : ℕ) : sp S L (ι := ι) k →ₗ[ℂ] sp S L (k + 1) where
  toFun c := ⟨dExt S c.1, h.frm _ c.2.1, h.deg _ _ c.2.1 c.2.2⟩
  map_add' c c' := Subtype.ext (by simpa using h.lin c.1 c'.1 1 c.2.1 c'.2.1)
  map_smul' s c := Subtype.ext (by simpa [dExt_zero] using h.lin c.1 0 s c.2.1 (form_zero S L))
theorem exteriorDerivativeMap_apply (h : ExteriorDerivativeProperties (ι := ι) S L) (k : ℕ) (c) : (dmap h k c).1 = dExt S c.1 := rfl
def cx (h : ExteriorDerivativeProperties (ι := ι) S L) : RepComplex ℂ Γ where
  X k := Rep.of (rho S L Γ k)
  d k := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (rho S L Γ k) (rho S L Γ (k + 1)) (dmap h k)
    fun γ c => Subtype.ext (dExt_transl S (γ : G × Gf) c.1))
  sq k v := Subtype.ext (h.sq _ v.2.1)
theorem deRhamComplex_d (h : ExteriorDerivativeProperties (ι := ι) S L) (k) (v : sp S L (ι := ι) k) : ((cx Γ h).d k).hom v = dmap h k v := rfl
theorem deRhamComplex_rho (h : ExteriorDerivativeProperties (ι := ι) S L) (k γ) (v : sp S L (ι := ι) k) : (((cx Γ h).X k).ρ γ v : sp S L k).1 = transl (γ : G × Gf) (v : Frm G Gf ι) := rfl
end FormComplexRepresentation
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DualityExactnessStatements
theorem dh (hC : Calc) {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (hl : HasCompactOpenSubgroupBasis Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) :
    FormComplexRepresentation.ExteriorDerivativeProperties (ι := ι) S L := by
  obtain ⟨hlin, hc, -⟩ := hC G A ι κ Gf S hl ⊥ L
  exact ⟨fun c c' s h h' => (hlin c c' s h h').2.1, fun c h => (hc c h).1,
    fun c k h hk => ((hc c h).2.2.2.2.2.1 k hk).1, fun c h => (hc c h).2.2.1⟩
def ExR : Prop := Calc → PoincareLemmaSymmetricSpace → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι) k, Form S ⊥ L c → HasDegree₂ (k + 1) c → dExt S c = 0 →
    ∃ β, Form S ⊥ L β ∧ HasDegree₂ k β ∧ dExt S β = c
def ClosedFunctionsConstant : Prop := Calc → PoincareLemmaSymmetricSpace → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι), Form S ⊥ L c → HasDegree₂ 0 c → dExt S c = 0 → ∀ x x' y, c (x, y) = c (x', y)
def AcR : Prop := Calc → RetractAcyclic → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf),
  OpenLev L → IsCompact (L.K : Set Gf) → ∀ (h : FormComplexRepresentation.ExteriorDerivativeProperties (ι := ι) S L) k, Acyc ((FormComplexRepresentation.cx (latticeImage g) h).X k)
end DualityExactnessStatements
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CompactSupportCodifferential
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)
def groupCodifferential (φ : G → Finset ι → ℂ) : G → Finset ι → ℂ :=
  fun x => -∑ i, (eps ℂ i)ᵀ *ᵥ deriv (fun t => φ (x * S.ex (S.Y i) t)) 0
def TestFormsOfDegree (k : ℕ) : Submodule ℂ (G → Finset ι → ℂ) where
  carrier := {φ | UnitaryBaseChange.IsLocallySmoothRestriction S.toLG φ ∧ (∀ m ∈ S.K, ∀ x, complexify₂ (Lam (S.adp m)) *ᵥ φ (x * m) = φ x) ∧ HasCompactSupport φ ∧
    ∀ x P, P.card ≠ k → φ x P = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun m hm x => by simp [Matrix.mulVec_add, ha.2.1 m hm x, hb.2.1 m hm x],
    ha.2.2.1.add hb.2.2.1, fun x P hP => by simp [ha.2.2.2 x P hP, hb.2.2.2 x P hP]⟩
  zero_mem' := ⟨smooth_const_lieGroup _, fun m _ x => by simp, HasCompactSupport.zero, fun x P _ => rfl⟩
  smul_mem' := fun s a ha => ⟨ha.1.comp (contDiff_const_smul s), fun m hm x => by simp [Matrix.mulVec_smul, ha.2.1 m hm x],
    ha.2.2.1.comp_left (g := fun v : Finset ι → ℂ => s • v) (smul_zero s), fun x P hP => by simp [ha.2.2.2 x P hP]⟩
def leftTranslate₂ (g : G) : (G → Finset ι → ℂ) →ₗ[ℂ] (G → Finset ι → ℂ) where
  toFun φ x := φ (g * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem leftTranslate_mem_Ck (g : G) {k : ℕ} {φ : G → Finset ι → ℂ} (h : φ ∈ TestFormsOfDegree S k) : leftTranslate₂ g φ ∈ TestFormsOfDegree S k :=
  ⟨h.1.shL g, fun m hm x => by simpa [leftTranslate₂, mul_assoc] using h.2.1 m hm (g * x),
    h.2.2.1.comp_homeomorph (Homeomorph.mulLeft g), fun x P hP => h.2.2.2 _ P hP⟩
def sp' (k : ℕ) : Submodule ℂ (Gf → Module.Dual ℂ (TestFormsOfDegree S (ι := ι) k)) where
  carrier := {F | ∀ (u : L.K) y, F (y * u) = (L.χ u : ℂ) • F y}
  add_mem' := fun {a b} ha hb u y => by simp [ha u y, hb u y, smul_add]
  zero_mem' := fun u y => by simp
  smul_mem' := fun s a ha u y => by simp [ha u y, smul_comm s]
variable (Γ : Subgroup (G × Gf))
def actF (γ : G × Gf) (k : ℕ) (F : Gf → Module.Dual ℂ (TestFormsOfDegree S (ι := ι) k)) : Gf → Module.Dual ℂ (TestFormsOfDegree S (ι := ι) k) :=
  fun y => (F (γ.2⁻¹ * y)).comp ((leftTranslate₂ γ.1).restrict fun φ h => leftTranslate_mem_Ck S γ.1 h)
theorem actF_apply (γ : G × Gf) (k : ℕ) (F : Gf → Module.Dual ℂ (TestFormsOfDegree S (ι := ι) k)) (y φ) :
    actF S γ k F y φ = F (γ.2⁻¹ * y) ⟨leftTranslate₂ γ.1 φ.1, leftTranslate_mem_Ck S γ.1 φ.2⟩ := rfl
end CompactSupportCodifferential
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DualFormComplex
open CompactSupportCodifferential FormComplexRepresentation FormTranslation
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem actF_mem (γ : G × Gf) (k : ℕ) {F} (h : F ∈ sp' S L (ι := ι) k) : actF S γ k F ∈ sp' S L k := by
  intro u y; ext φ; simp only [actF_apply, ← mul_assoc, h u, LinearMap.smul_apply]
variable (Γ : Subgroup (G × Gf))
def rho' (k : ℕ) : Representation ℂ Γ (sp' S L (ι := ι) k) where
  toFun γ := { toFun := fun F => ⟨actF S (γ : G × Gf) k F.1, actF_mem S L _ k F.2⟩
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := by ext F y φ; simp [actF_apply, leftTranslate₂]
  map_mul' γ γ' := by
    ext F y φ
    change F.1 _ _ = F.1 _ _
    congr 1
    · simp [mul_assoc]
    · apply Subtype.ext; funext x; simp [leftTranslate₂, mul_assoc]
theorem rho'_apply (k : ℕ) (γ : Γ) (F : sp' S L (ι := ι) k) (y φ) :
    (rho' S L Γ k γ F).1 y φ = F.1 ((γ : G × Gf).2⁻¹ * y) ⟨leftTranslate₂ (γ : G × Gf).1 φ.1, leftTranslate_mem_Ck S _ φ.2⟩ := rfl
structure TestFormCodifferentialProperties : Prop where
  mem : ∀ k (φ : G → Finset ι → ℂ), φ ∈ TestFormsOfDegree S (k + 1) → groupCodifferential S φ ∈ TestFormsOfDegree S k
  lin : ∀ k (φ ψ : G → Finset ι → ℂ) (s : ℂ), φ ∈ TestFormsOfDegree S (k + 1) → ψ ∈ TestFormsOfDegree S (k + 1) →
    groupCodifferential S (s • φ + ψ) = s • groupCodifferential S φ + groupCodifferential S ψ
  sq : ∀ k (φ : G → Finset ι → ℂ), φ ∈ TestFormsOfDegree S (k + 2) → groupCodifferential S (groupCodifferential S φ) = 0
theorem groupCodifferential_zero : groupCodifferential S (0 : G → Finset ι → ℂ) = 0 := by funext x; simp [groupCodifferential]
theorem groupCodifferential_leftTranslate (g : G) (φ : G → Finset ι → ℂ) : groupCodifferential S (leftTranslate₂ g φ) = leftTranslate₂ g (groupCodifferential S φ) := by
  funext x; simp [groupCodifferential, leftTranslate₂, mul_assoc]
variable {S L}
def dC (h : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) : TestFormsOfDegree S (ι := ι) (k + 1) →ₗ[ℂ] TestFormsOfDegree S k where
  toFun φ := ⟨groupCodifferential S φ.1, h.mem k _ φ.2⟩
  map_add' φ ψ := Subtype.ext (by simpa using h.lin k φ.1 ψ.1 1 φ.2 ψ.2)
  map_smul' s φ := Subtype.ext (by simpa [groupCodifferential_zero] using h.lin k φ.1 0 s φ.2 (Submodule.zero_mem _))
def dualDifferential (h : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) : sp' S L (ι := ι) k →ₗ[ℂ] sp' S L (k + 1) where
  toFun F := ⟨fun y => (F.1 y).comp (dC h k), fun u y => by ext φ; simp [F.2 u y]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem dmap'_apply (h : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) (F : sp' S L (ι := ι) k) (y φ) :
    (dualDifferential h k F).1 y φ = F.1 y (dC h k φ) := rfl
def cx' (h : TestFormCodifferentialProperties (ι := ι) S) : RepComplex ℂ Γ where
  X k := Rep.of (rho' S L Γ k)
  d k := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (rho' S L Γ k) (rho' S L Γ (k + 1)) (dualDifferential h k)
    fun γ F => by
      apply Subtype.ext; funext y; ext φ
      change F.1 _ _ = F.1 _ _
      congr 1; apply Subtype.ext; exact (groupCodifferential_leftTranslate S _ _).symm)
  sq k F := by
    apply Subtype.ext; funext y; ext φ
    change F.1 y (dC h k (dC h (k + 1) φ)) = 0
    have : dC h k (dC h (k + 1) φ) = 0 := Subtype.ext (h.sq k φ.1 φ.2)
    rw [this, map_zero]
end DualFormComplex
end LocallySymmetricDeRham
end
end
section
open scoped Matrix
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormPairingChainMap
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (L : ArithmeticGroupCohomology.Level ℂ Gf)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
def pair (a φ : G → Finset ι → ℂ) : ℂ := ∫ x, ∑ P, a x P * φ x P ∂μ
theorem integrable_pair {a φ : G → Finset ι → ℂ} (ha : Continuous a) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => ∑ P, a x P * φ x P) μ := by
  refine Continuous.integrable_of_hasCompactSupport
    (continuous_finset_sum _ fun P _ => ((continuous_apply P).comp ha).mul ((continuous_apply P).comp hφ)) ?_
  exact hc.mono (Function.support_subset_iff'.2 fun x hx => by simp [Function.notMem_support.1 hx])
theorem pair_add_right {a φ ψ : G → Finset ι → ℂ} (ha : Continuous a) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hd : HasCompactSupport ψ) : pair μ a (φ + ψ) = pair μ a φ + pair μ a ψ := by
  rw [pair, pair, pair, ← integral_add (integrable_pair μ ha hφ hc) (integrable_pair μ ha hψ hd)]
  congr 1; funext x; simp [mul_add, Finset.sum_add_distrib]
theorem pair_smul_right (s : ℂ) (a φ : G → Finset ι → ℂ) : pair μ a (s • φ) = s • pair μ a φ := by
  rw [pair, pair, smul_eq_mul, ← integral_const_mul]; congr 1; funext x
  simp [Finset.mul_sum, mul_left_comm]
theorem pair_add_left {a b φ : G → Finset ι → ℂ} (ha : Continuous a) (hb : Continuous b) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : pair μ (a + b) φ = pair μ a φ + pair μ b φ := by
  rw [pair, pair, pair, ← integral_add (integrable_pair μ ha hφ hc) (integrable_pair μ hb hφ hc)]
  congr 1; funext x; simp [add_mul, Finset.sum_add_distrib]
theorem pair_smul_left (s : ℂ) (a φ : G → Finset ι → ℂ) : pair μ (s • a) φ = s • pair μ a φ := by
  rw [pair, pair, smul_eq_mul, ← integral_const_mul]; congr 1; funext x
  simp [Finset.mul_sum, mul_assoc]
def formPairingFunctional (k : ℕ) (a : G → Finset ι → ℂ) (ha : Continuous a) : Module.Dual ℂ (TestFormsOfDegree S (ι := ι) k) where
  toFun φ := pair μ a φ.1
  map_add' φ ψ := pair_add_right μ ha φ.2.1.cont φ.2.2.2.1 ψ.2.1.cont ψ.2.2.2.1
  map_smul' s φ := pair_smul_right μ s a φ.1
variable {S L}
def formToDualFunctional (k : ℕ) (c : sp S L (ι := ι) k) : sp' S L (ι := ι) k :=
  ⟨fun y => formPairingFunctional S μ k (fun x => c.1 (x, y)) (c.2.1.2 y).cont, fun u y => by
    ext φ
    change pair μ _ _ = (L.χ u : ℂ) • pair μ _ _
    rw [← pair_smul_left]; congr 1; funext x; exact c.2.1.1.lev u (x, y)⟩
def fmap (k : ℕ) : sp S L (ι := ι) k →ₗ[ℂ] sp' S L (ι := ι) k where
  toFun := formToDualFunctional μ k
  map_add' c c' := by
    apply Subtype.ext; funext y; ext φ
    exact pair_add_left μ (c.2.1.2 y).cont (c'.2.1.2 y).cont φ.2.1.cont φ.2.2.2.1
  map_smul' s c := by
    apply Subtype.ext; funext y; ext φ
    exact pair_smul_left μ s _ _
theorem fmap_apply (k : ℕ) (c : sp S L (ι := ι) k) (y φ) : (fmap μ k c).1 y φ = pair μ (fun x => c.1 (x, y)) φ.1 := rfl
variable (Γ : Subgroup (G × Gf))
theorem fmap_transl [μ.IsMulLeftInvariant] (k : ℕ) (γ : Γ) (c : sp S L (ι := ι) k) :
    fmap μ k (rho S L Γ k γ c) = rho' S L Γ k γ (fmap μ k c) := by
  apply Subtype.ext; funext y; ext φ
  rw [rho'_apply, fmap_apply, fmap_apply, rho_apply]
  simp only [pair, transl, leftTranslate₂, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← integral_mul_left_eq_self _ (γ : G × Gf).1]
  simp
def IntegrationByParts : Prop := ∀ (c : Frm G Gf ι) y k (φ : G → Finset ι → ℂ), Form S ⊥ L c → φ ∈ TestFormsOfDegree S (k + 1) →
  pair μ (fun x => dExt S c (x, y)) φ = pair μ (fun x => c (x, y)) (groupCodifferential S φ)
def fm [μ.IsMulLeftInvariant] (h : ExteriorDerivativeProperties (ι := ι) S L) (h' : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) : (cx Γ h).X k ⟶ (cx' (L := L) Γ h').X k :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap (rho S L Γ k) (rho' S L Γ k) (fmap μ k) (fmap_transl μ Γ k))
theorem formFunctional_apply [μ.IsMulLeftInvariant] (h : ExteriorDerivativeProperties (ι := ι) S L) (h' : TestFormCodifferentialProperties (ι := ι) S) (k : ℕ) (v : sp S L (ι := ι) k) :
    (fm μ Γ h h' k).hom v = fmap μ k v := rfl
theorem formFunctional_chain [μ.IsMulLeftInvariant] (h : ExteriorDerivativeProperties (ι := ι) S L) (h' : TestFormCodifferentialProperties (ι := ι) S) (hI : IntegrationByParts (ι := ι) (S := S) (L := L) μ) (k : ℕ)
    (v : sp S L (ι := ι) k) : (fm μ Γ h h' (k + 1)).hom (((cx Γ h).d k).hom v) = ((cx' Γ h').d k).hom ((fm μ Γ h h' k).hom v) := by
  apply Subtype.ext; funext y; ext φ
  exact hI v.1 y k φ.1 v.2.1 φ.2
end FormPairingChainMap
end LocallySymmetricDeRham
end
end
section
open scoped Matrix ComplexConjugate
open MeasureTheory LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnfoldingIntegrationByParts
open CompactSupportCodifferential FormComplexRepresentation FormTranslation DualFormComplex FormPairingChainMap
def CHs : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => TestFormCodifferentialProperties (ι := ι) S
def IntegrationByPartsTestForms : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S =>
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (μ : Measure G) [IsTwoSidedHaarMeasure μ], IntegrationByParts (ι := ι) (S := S) (L := L) μ
def DualResolutionExact : Prop := Calc → PoincareLemmaSymmetricSpace → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (h : TestFormCodifferentialProperties (ι := ι) S) k (F : sp' S L (ι := ι) (k + 1)), dualDifferential h (k + 1) F = 0 → ∃ F', dualDifferential h k F' = F
def DualResolutionAcyclic₂ : Prop := Calc → RetractAcyclic → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf),
  OpenLev L → IsCompact (L.K : Set Gf) → ∀ (h : TestFormCodifferentialProperties (ι := ι) S) k, Acyc ((cx' (L := L) (latticeImage g) h).X k)
def Deg0 : Prop := Calc → PoincareLemmaSymmetricSpace → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => IsStarShapedChart S →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (h : ExteriorDerivativeProperties (ι := ι) S L) (h' : TestFormCodifferentialProperties (ι := ι) S),
    (∀ c, dmap h 0 c = 0 → fmap μ 0 c = 0 → c = 0) ∧
    ∀ F, dualDifferential (L := L) h' 0 F = 0 → ∃ c, dmap h 0 c = 0 ∧ fmap μ 0 c = F
def Unfolding₃ : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf),
  OpenLev L → IsCompact (L.K : Set Gf) → ∃ (Av : ∀ k, Gf → TestFormsOfDegree S (ι := ι) k → Frm G Gf ι) (C : ℝ), C ≠ 0 ∧
    (∀ k y φ, Form S (latticeImage g) L (Av k y φ) ∧ HasDegree₂ k (Av k y φ) ∧ HasCompactSupportMod (latticeImage g) (Av k y φ)) ∧
    (∀ k y φ ψ (s : ℂ), Av k y (s • φ + ψ) = conj s • Av k y φ + Av k y ψ) ∧
    (∀ k y (φ : TestFormsOfDegree S (k + 1)) (hd : groupCodifferential S φ.1 ∈ TestFormsOfDegree S k), Av k y ⟨groupCodifferential S φ.1, hd⟩ = dCod S (Av (k + 1) y φ)) ∧
    (∀ γ ∈ latticeImage g, ∀ k y (φ : TestFormsOfDegree S k), Av k (γ.2⁻¹ * y) ⟨leftTranslate₂ γ.1 φ.1, leftTranslate_mem_Ck S γ.1 φ.2⟩ = Av k y φ) ∧
    (∀ (u : L.K) k y φ, Av k (y * u) φ = conj (L.χ u : ℂ) • Av k y φ) ∧
    ∀ c, Form S (latticeImage g) L c → ∀ k y (φ : TestFormsOfDegree S k), formInnerProduct₂ g c (Av k y φ) = C * pair g.μG (fun x => c (x, y)) φ.1
def InL : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf),
  OpenLev L → IsCompact (L.K : Set Gf) → ∀ (c Φ Ψ : Frm G Gf ι) (s : ℂ), Form S (latticeImage g) L c → Form S (latticeImage g) L Φ →
    Form S (latticeImage g) L Ψ → HasCompactSupportMod (latticeImage g) Φ → HasCompactSupportMod (latticeImage g) Ψ → formInnerProduct₂ g c (s • Φ + Ψ) = conj s * formInnerProduct₂ g c Φ + formInnerProduct₂ g c Ψ
end UnfoldingIntegrationByParts
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ComplexConjugate ContDiff
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConjugateExtensionCodifferential
open FormTranslation FormComplexRepresentation CompactSupportCodifferential DualFormComplex FormPairingChainMap UnfoldingIntegrationByParts
open scoped Classical
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  (L : ArithmeticGroupCohomology.Level ℂ Gf)
def cjL : (Finset ι → ℂ) →L[ℝ] (Finset ι → ℂ) :=
  ContinuousLinearMap.pi fun P => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj P)
theorem conjLinear_apply (v : Finset ι → ℂ) (P) : cjL v P = conj (v P) := rfl
theorem mulVec_conj_of_real (M : Matrix (Finset ι) (Finset ι) ℂ) (hM : ∀ P Q, conj (M P Q) = M P Q) (v : Finset ι → ℂ) :
    M *ᵥ cjL v = cjL (M *ᵥ v) := by
  funext P
  simp [Matrix.mulVec, dotProduct, conjLinear_apply, map_sum, hM]
theorem conj_complexify (M : Matrix (Finset ι) (Finset ι) ℝ) (P Q) : conj (complexify₂ M P Q) = complexify₂ M P Q := by
  simp [complexify₂, Matrix.map_apply]
theorem conj_eps (i : ι) (P Q) : conj ((eps ℂ i)ᵀ P Q) = (eps ℂ i)ᵀ P Q := by
  simp only [Matrix.transpose_apply, eps, Matrix.of_apply]
  split_ifs <;> simp
def chE (w : Gf) : ℂ := if h : w ∈ L.K then (L.χ ⟨w, h⟩ : ℂ) else 0
theorem characterExtension_coe (u : L.K) : chE L (u : Gf) = L.χ u := by simp [chE]
theorem characterExtension_of_notMem {w : Gf} (h : w ∉ L.K) : chE L w = 0 := by simp [chE, h]
theorem characterExtension_mul_right (w : Gf) (u : L.K) : chE L (w * u) = chE L w * (L.χ u : ℂ) := by
  by_cases h : w ∈ L.K
  · have := characterExtension_coe L (⟨w, h⟩ * u)
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul] at this
    rw [this]; congr 1; exact (characterExtension_coe L ⟨w, h⟩).symm
  · rw [characterExtension_of_notMem L h, characterExtension_of_notMem L fun h' => h (by simpa using L.K.mul_mem h' (L.K.inv_mem u.2)), zero_mul]
theorem characterExtension_mul_left (u : L.K) (w : Gf) : chE L (u * w) = (L.χ u : ℂ) * chE L w := by
  by_cases h : w ∈ L.K
  · have := characterExtension_coe L (u * ⟨w, h⟩)
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul] at this
    rw [this]; congr 1; exact (characterExtension_coe L ⟨w, h⟩).symm
  · rw [characterExtension_of_notMem L h, characterExtension_of_notMem L fun h' => h (by simpa using L.K.mul_mem (L.K.inv_mem u.2) h'), mul_zero]
def ext (y : Gf) (φ : G → Finset ι → ℂ) : Frm G Gf ι := fun z => chE L (y⁻¹ * z.2) • cjL (φ z.1)
theorem ext_form {k : ℕ} (y : Gf) {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S k) : Form S ⊥ L (ext L y φ) := by
  refine ⟨⟨fun m hm z => ?_, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], fun u z => ?_⟩, fun y' => ?_⟩
  · simp only [ext, Matrix.mulVec_smul, mulVec_conj_of_real _ (conj_complexify _), hφ.2.1 m hm z.1]
  · simp only [ext, ← mul_assoc, characterExtension_mul_right, smul_smul]
    rw [mul_comm]
  · exact hφ.1.comp ((contDiff_const_smul (chE L (y⁻¹ * y'))).comp cjL.contDiff)
theorem ext_phiModuleDegree {k : ℕ} (y : Gf) {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S k) : HasDegree₂ k (ext L y φ) := fun z P hP => by
  simp [ext, conjLinear_apply, hφ.2.2.2 z.1 P hP]
theorem ext_supp (y : Gf) (φ : G → Finset ι → ℂ) (z : G × Gf) (h : ext L y φ z ≠ 0) :
    z ∈ tsupport φ ×ˢ ((fun u => y * u) '' (L.K : Set Gf)) := by
  refine ⟨?_, y⁻¹ * z.2, ?_, by simp⟩
  · by_contra hz
    apply h
    simp [ext, image_eq_zero_of_notMem_tsupport hz]
  · by_contra hz
    apply h
    simp [ext, characterExtension_of_notMem L (show y⁻¹ * z.2 ∉ L.K from hz)]
theorem ext_transl (γ : G × Gf) (y : Gf) (φ : G → Finset ι → ℂ) (z : G × Gf) :
    ext L (γ.2⁻¹ * y) (leftTranslate₂ γ.1 φ) z = ext L y φ (γ * z) := by
  simp [ext, leftTranslate₂, mul_assoc]
theorem ext_right (hn : ∀ u, ‖(L.χ u : ℂ)‖ = 1) (y : Gf) (u : L.K) (φ : G → Finset ι → ℂ) :
    ext L (y * u) φ = conj (L.χ u : ℂ) • ext L y φ := by
  funext z
  have e : (y * u)⁻¹ * z.2 = ((u⁻¹ : L.K) : Gf) * (y⁻¹ * z.2) := by simp [mul_assoc]
  simp only [ext, Pi.smul_apply, e, characterExtension_mul_left, smul_smul, map_inv, Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hn u)]
theorem ext_lin (y : Gf) (s : ℂ) (φ ψ : G → Finset ι → ℂ) :
    ext L y (s • φ + ψ) = conj s • ext L y φ + ext L y ψ := by
  funext z; funext P
  simp only [ext, Pi.add_apply, Pi.smul_apply, conjLinear_apply, smul_eq_mul, map_add, map_mul]
  ring
theorem dRight_ext {φ : G → Finset ι → ℂ} (hφ : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG φ) (y : Gf) (Z : S.g) (z : G × Gf) :
    dRight S Z (ext L y φ) z = chE L (y⁻¹ * z.2) • cjL (UnitaryBaseChange.rightLieDerivative₂ S.toLG Z φ z.1) :=
  ((cjL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hφ.hR Z z.1)).const_smul (chE L (y⁻¹ * z.2))).deriv
theorem ext_dCod {φ : G → Finset ι → ℂ} (hφ : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG φ) (y : Gf) :
    dCod S (ext L y φ) = ext L y (groupCodifferential S φ) := by
  funext z
  simp only [dCod, dRight_ext L hφ, Matrix.mulVec_smul, ext, groupCodifferential, map_neg, map_sum, mulVec_conj_of_real _ (conj_eps _), smul_neg,
    Finset.smul_sum]
  rfl
end ConjugateExtensionCodifferential
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise Classical
open Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace AveragingCodifferential
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {Γ : Subgroup (G × Gf)} {e e' : Frm G Gf ι}
variable (Γ) in
def av (e : Frm G Gf ι) : Frm G Gf ι := fun z => ∑ᶠ γ : Γ, e ((γ : G × Gf)⁻¹ * z)
variable (Γ) in
def LF (e : Frm G Gf ι) : Prop :=
  ∀ z : G × Gf, ∃ W ∈ 𝓝 z.1, {γ : Γ | ∃ w ∈ W, e ((γ : G × Gf)⁻¹ * (w, z.2)) ≠ 0}.Finite
theorem locallyFinite_of_compact_support₂ (hd : Disc Γ) {Q : Set (G × Gf)} (hQ : IsCompact Q) (he : ∀ z, e z ≠ 0 → z ∈ Q) : LF Γ e := by
  intro z
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds z.1
  refine ⟨W, hW, ?_⟩
  have hc : IsCompact ((W ×ˢ {z.2}) * Q⁻¹) := (hWc.prod isCompact_singleton).mul hQ.inv
  refine ((hd _ hc).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨w, hw, h⟩
  refine ⟨?_, γ.2⟩
  have : (γ : G × Gf) = (w, z.2) * ((γ : G × Gf)⁻¹ * (w, z.2))⁻¹ := by group
  rw [this]
  exact Set.mul_mem_mul (Set.mk_mem_prod hw (Set.mem_singleton _)) (Set.inv_mem_inv.2 (he _ h))
theorem fin_at (h : LF Γ e) (z : G × Gf) : {γ : Γ | e ((γ : G × Gf)⁻¹ * z) ≠ 0}.Finite := by
  obtain ⟨W, hW, hf⟩ := h z
  exact hf.subset fun γ hγ => ⟨z.1, mem_of_mem_nhds hW, hγ⟩
theorem mem_at (h : LF Γ e) (z : G × Gf) (γ : Γ) (hγ : e ((γ : G × Gf)⁻¹ * z) ≠ 0) : γ ∈ (fin_at h z).toFinset :=
  (fin_at h z).mem_toFinset.2 hγ
theorem average_eq_finset_sum {T : Finset Γ} {z : G × Gf} (hT : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ T) :
    av Γ e z = ∑ γ ∈ T, e ((γ : G × Gf)⁻¹ * z) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hT γ hγ
theorem mv_sum {I : Type} (M : Matrix (Finset ι) (Finset ι) ℂ) (T : Finset I) (v : I → Finset ι → ℂ) :
    M *ᵥ ∑ γ ∈ T, v γ = ∑ γ ∈ T, M *ᵥ v γ := map_sum (Matrix.mulVecLin M) v T
theorem e_K (he : Form S ⊥ L e) {k : G} (hk : k ∈ S.K) {w : G × Gf} (h : e w = 0) : e (w.1 * k, w.2) = 0 := by
  have := he.1.eqK k⁻¹ (S.K.inv_mem hk) (w.1 * k, w.2)
  simp only [mul_inv_cancel_right] at this
  have e0 : (w.1, w.2) = w := rfl
  rw [e0, h, Matrix.mulVec_zero] at this
  exact this.symm
theorem average_left_invariant₂ (γ : Γ) (x : G × Gf) : av Γ e ((γ : G × Gf) * x) = av Γ e x := by
  unfold av
  rw [← finsum_comp_equiv (Equiv.mulLeft γ)]
  refine finsum_congr fun δ => ?_
  simp [mul_assoc]
theorem isSmoothForm_average (hL : LF Γ e) (hs : IsSmoothForm₂ S e) : IsSmoothForm₂ S (av Γ e) := fun y x₀ => by
  obtain ⟨W, hW, hfin⟩ := hL (x₀, y)
  have hsm : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun w => ∑ γ ∈ hfin.toFinset, e ((γ : G × Gf)⁻¹ * (w, y)) :=
    IsLocallySmoothRestriction.sum _ fun γ => (hs (((γ : G × Gf)⁻¹).2 * y)).shL ((γ : G × Gf)⁻¹).1
  obtain ⟨Fn, hFn, hev⟩ := hsm x₀
  refine ⟨Fn, hFn, (hev.and hW).mono fun w hw => ?_⟩
  rw [← hw.1]
  exact average_eq_finset_sum (fun γ hγ => hfin.mem_toFinset.2 ⟨w, hw.2, hγ⟩)
theorem form_average (hL : LF Γ e) (he : Form S ⊥ L e) : Form S Γ L (av Γ e) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => average_left_invariant₂ ⟨γ, hγ⟩ x, fun u x => ?_⟩, isSmoothForm_average hL he.2⟩
  · have e1 : ∀ γ : G × Gf, γ * (x.1 * k, x.2) = ((γ * x).1 * k, (γ * x).2) := fun γ =>
      Prod.ext (by simp [mul_assoc]) rfl
    have hT : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * (x.1 * k, x.2)) ≠ 0 → γ ∈ (fin_at hL x).toFinset := fun γ hγ =>
      mem_at hL x γ fun h0 => hγ (by rw [e1]; exact e_K he hk h0)
    rw [average_eq_finset_sum hT, average_eq_finset_sum (mem_at hL x), mv_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [e1]; exact he.1.eqK k hk _
  · have e1 : ∀ γ : G × Gf, γ * (x.1, x.2 * u) = ((γ * x).1, (γ * x).2 * u) := fun γ =>
      Prod.ext rfl (by simp [mul_assoc])
    have hT : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * (x.1, x.2 * u)) ≠ 0 → γ ∈ (fin_at hL x).toFinset := fun γ hγ =>
      mem_at hL x γ fun h0 => hγ (by rw [e1, he.1.lev u, h0, smul_zero])
    rw [average_eq_finset_sum hT, average_eq_finset_sum (mem_at hL x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [e1]; exact he.1.lev u _
theorem av_phiModuleDegree {k : ℕ} (hL : LF Γ e) (hd : HasDegree₂ k e) : HasDegree₂ k (av Γ e) := fun x P hP => by
  rw [average_eq_finset_sum (mem_at hL x), Finset.sum_apply]
  exact Finset.sum_eq_zero fun γ _ => hd _ P hP
theorem hasCompactSupportMod_average {Q : Set (G × Gf)} (hQ : IsCompact Q) (he : ∀ z, e z ≠ 0 → z ∈ Q) : HasCompactSupportMod Γ (av Γ e) := by
  refine ⟨Q, hQ, fun x hx => ?_⟩
  by_contra hn
  apply hx
  refine finsum_eq_zero_of_forall_eq_zero fun γ => ?_
  by_contra h0
  exact hn ⟨γ, γ.2, _, he _ h0, by simp⟩
theorem average_smul_add (hL : LF Γ e) (hL' : LF Γ e') (s : ℂ) : av Γ (s • e + e') = s • av Γ e + av Γ e' := by
  funext z
  have h1 : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset ∪ (fin_at hL' z).toFinset :=
    fun γ h => Finset.mem_union_left _ (mem_at hL z γ h)
  have h2 : ∀ γ : Γ, e' ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset ∪ (fin_at hL' z).toFinset :=
    fun γ h => Finset.mem_union_right _ (mem_at hL' z γ h)
  have h3 : ∀ γ : Γ, (s • e + e') ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset ∪ (fin_at hL' z).toFinset := by
    intro γ h
    by_contra hn
    have a := fun hh => hn (h1 γ hh)
    have b := fun hh => hn (h2 γ hh)
    apply h
    simp [not_not.1 a, not_not.1 b]
  rw [average_eq_finset_sum h3, Pi.add_apply, Pi.smul_apply, average_eq_finset_sum h1, average_eq_finset_sum h2, Finset.smul_sum, ← Finset.sum_add_distrib]
  rfl
theorem average_smul₂ (hL : LF Γ e) (s : ℂ) : av Γ (s • e) = s • av Γ e := by
  funext z
  have h3 : ∀ γ : Γ, (s • e) ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset := by
    intro γ h
    refine mem_at hL z γ fun h0 => h ?_
    simp [h0]
  rw [average_eq_finset_sum h3, Pi.smul_apply, average_eq_finset_sum (mem_at hL z), Finset.smul_sum]
  rfl
theorem average_translate (γ : Γ) : av Γ (fun z => e ((γ : G × Gf) * z)) = av Γ e := by
  funext z
  unfold av
  rw [← finsum_comp_equiv (Equiv.mulRight γ)]
  simp [mul_assoc]
theorem exists_finset_dRight_average (hL : LF Γ e) (hs : IsSmoothForm₂ S e) (z : G × Gf) : ∃ T : Finset Γ,
    (∀ Z, dRight S Z (av Γ e) z = ∑ γ ∈ T, dRight S Z e ((γ : G × Gf)⁻¹ * z)) ∧
    ∀ Z, ∀ γ : Γ, γ ∉ T → dRight S Z e ((γ : G × Gf)⁻¹ * z) = 0 := by
  obtain ⟨W, hW, hfin⟩ := hL z
  have ev : ∀ Z : S.g, ∀ᶠ t in 𝓝 (0 : ℝ), z.1 * S.ex Z t ∈ W := fun Z => by
    have c : ContinuousAt (fun t => z.1 * S.ex Z t) 0 :=
      S.toLG.emb.isInducing.continuousAt_iff.2 (cR (L := S.toLG) Z z.1).continuousAt
    apply c.eventually
    simpa [S.ex_zero] using hW
  have e1 : ∀ (γ : G × Gf) (Z : S.g) (t : ℝ), ((γ⁻¹ * z).1 * S.ex Z t, (γ⁻¹ * z).2) = γ⁻¹ * (z.1 * S.ex Z t, z.2) :=
    fun γ Z t => Prod.ext (by simp [mul_assoc]) rfl
  refine ⟨hfin.toFinset, fun Z => ?_, fun Z γ hγ => ?_⟩
  · have h1 : (fun t => av Γ e (z.1 * S.ex Z t, z.2)) =ᶠ[𝓝 0]
        fun t => ∑ γ ∈ hfin.toFinset, e ((γ : G × Gf)⁻¹ * (z.1 * S.ex Z t, z.2)) :=
      (ev Z).mono fun t ht => average_eq_finset_sum fun γ hγ => hfin.mem_toFinset.2 ⟨_, ht, hγ⟩
    have h2 : HasDerivAt (fun t => ∑ γ ∈ hfin.toFinset, e ((γ : G × Gf)⁻¹ * (z.1 * S.ex Z t, z.2)))
        (∑ γ ∈ hfin.toFinset, dRight S Z e ((γ : G × Gf)⁻¹ * z)) 0 := by
      refine HasDerivAt.fun_sum fun γ _ => ?_
      have := (hs ((γ : G × Gf)⁻¹ * z).2).hR Z ((γ : G × Gf)⁻¹ * z).1
      simp only [e1] at this
      have e2 : dRight S Z e ((γ : G × Gf)⁻¹ * z) = UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun x => e (x, ((γ : G × Gf)⁻¹ * z).2)) ((γ : G × Gf)⁻¹ * z).1 := rfl
      rw [e2]; exact this
    exact h1.deriv_eq.trans h2.deriv
  · have h1 : (fun t => e (((γ : G × Gf)⁻¹ * z).1 * S.ex Z t, ((γ : G × Gf)⁻¹ * z).2)) =ᶠ[𝓝 0] fun _ => 0 :=
      (ev Z).mono fun t ht => by
        change e (((γ : G × Gf)⁻¹ * z).1 * S.ex Z t, ((γ : G × Gf)⁻¹ * z).2) = 0
        rw [e1]
        by_contra h0
        exact hγ (hfin.mem_toFinset.2 ⟨_, ht, h0⟩)
    exact h1.deriv_eq.trans (by simp)
theorem codifferential_average (hL : LF Γ e) (hs : IsSmoothForm₂ S e) : dCod S (av Γ e) = av Γ (dCod S e) := by
  funext z
  obtain ⟨T, h1, h2⟩ := exists_finset_dRight_average hL hs z
  have hT : ∀ γ : Γ, dCod S e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ T := by
    intro γ h
    by_contra hn
    apply h
    simp [dCod, h2 _ γ hn]
  rw [average_eq_finset_sum hT]
  simp only [dCod, h1, mv_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
end AveragingCodifferential
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ComplexConjugate
open MeasureTheory Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnfoldingIntegral
open CompactSupportCodifferential ConjugateExtensionCodifferential AveragingCodifferential FormPairingChainMap
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem unfold_int (h : G × Gf → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) :
    ∫ x in g.D, ∑' γ : g.Γ, h (g.e (γ⁻¹ • x)) ∂g.μ = ∫ x, h (g.e x) ∂g.μ := by
  have hf : Integrable (fun x => h (g.e x)) g.μ :=
    (hc.comp g.e.continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph g.e.toHomeomorph)
  rw [g.hD.integral_eq_tsum' _ hf]
  refine integral_tsum (fun γ => ?_) ?_
  · exact ((hc.comp g.e.continuous).comp (continuous_const_smul _)).aestronglyMeasurable
  · have := g.hD.lintegral_eq_tsum' (fun x => ‖h (g.e x)‖ₑ)
    rw [← this]; exact hf.2.ne
theorem int_prod (h : G × Gf → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) :
    ∫ x, h (g.e x) ∂g.μ = ∫ y', ∫ x, h (x, y') ∂g.μG ∂g.μf := by
  haveI := g.hG; haveI := g.hf
  have e1 : ∫ x, h (g.e x) ∂g.μ = ∫ z, h z ∂(g.μ.map g.e) :=
    (g.e.toHomeomorph.measurableEmbedding.integral_map h).symm
  rw [e1, g.prod]
  exact integral_prod_symm h (hc.integrable_of_hasCompactSupport hs)
theorem sum_pt {e c : Frm G Gf ι} (hL : LF (latticeImage g) e) (hc : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (x : g.H) :
    ∑' γ : g.Γ, ∑ P, c (g.e (γ⁻¹ • x)) P * conj (e (g.e (γ⁻¹ • x)) P) =
      ∑ P, c (g.e x) P * conj (av (latticeImage g) e (g.e x) P) := by
  let E : g.Γ ≃ latticeImage g := (g.Γ.equivMapOfInjective g.e.toMulEquiv.toMonoidHom g.e.injective).toEquiv
  have hE : ∀ γ : g.Γ, g.e (γ⁻¹ • x) = ((E γ : latticeImage g) : G × Gf)⁻¹ * g.e x := by
    intro γ
    have e1 : ((E γ : latticeImage g) : G × Gf) = g.e γ := rfl
    have e2 : γ⁻¹ • x = (γ : g.H)⁻¹ * x := rfl
    rw [e1, e2, map_mul, map_inv]
  let F : latticeImage g → ℂ := fun δ => ∑ P, c (g.e x) P * conj (e ((δ : G × Gf)⁻¹ * g.e x) P)
  have h1 : ∀ γ : g.Γ, ∑ P, c (g.e (γ⁻¹ • x)) P * conj (e (g.e (γ⁻¹ • x)) P) = F (E γ) := by
    intro γ
    simp only [F, hE, hc _ ((latticeImage g).inv_mem (E γ).2)]
  simp only [h1]
  rw [E.tsum_eq F, tsum_eq_sum (s := (fin_at hL (g.e x)).toFinset) fun δ hδ => ?_, average_eq_finset_sum (mem_at hL (g.e x))]
  · simp only [F, Finset.sum_apply, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : e ((δ : G × Gf)⁻¹ * g.e x) = 0 := by
      by_contra h0
      exact hδ (mem_at hL _ δ h0)
    simp [F, this]
theorem slice_pos (hn : ∀ u, ‖(L.χ u : ℂ)‖ = 1) {c : Frm G Gf ι} (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x)
    (y y' : Gf) (x : G) (φ : G → Finset ι → ℂ) (h : y⁻¹ * y' ∈ L.K) :
    ∑ P, c (x, y') P * conj (ext L y φ (x, y') P) = ∑ P, c (x, y) P * φ x P := by
  let u : L.K := ⟨y⁻¹ * y', h⟩
  have e0 : y' = y * u := by simp [u]
  have hu : (L.χ u : ℂ) * conj (L.χ u : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  refine Finset.sum_congr rfl fun P _ => ?_
  have e1 : chE L (y⁻¹ * y') = L.χ u := characterExtension_coe L u
  have e2 : c (x, y') P = (L.χ u : ℂ) * c (x, y) P := by
    rw [e0]; exact congrFun (hl u (x, y)) P
  simp only [ext, e1, Pi.smul_apply, smul_eq_mul, conjLinear_apply, map_mul, Complex.conj_conj, e2]
  linear_combination (c (x, y) P * φ x P) * hu
theorem slice_neg {c : Frm G Gf ι} (y y' : Gf) (x : G) (φ : G → Finset ι → ℂ) (h : y⁻¹ * y' ∉ L.K) :
    ∑ P, c (x, y') P * conj (ext L y φ (x, y') P) = 0 := by
  simp [ext, characterExtension_of_notMem L h]
theorem supp_cpt (hK : IsCompact (L.K : Set Gf)) {φ : G → Finset ι → ℂ} (hc : HasCompactSupport φ) (y : Gf) :
    IsCompact (tsupport φ ×ˢ ((fun u => y * u) '' (L.K : Set Gf))) :=
  hc.isCompact.prod (hK.image (continuous_const.mul continuous_id))
theorem formInnerProduct_average_unfolding (hn : ∀ u, ‖(L.χ u : ℂ)‖ = 1) (hK : IsCompact (L.K : Set Gf)) {c : Frm G Gf ι} (hc : Continuous c)
    (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x)
    (y : Gf) {φ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ) (he : Continuous (ext L y φ))
    (hL : LF (latticeImage g) (ext L y φ)) :
    formInnerProduct₂ g c (av (latticeImage g) (ext L y φ)) = (g.μf.real (L.K : Set Gf) : ℂ) * pair g.μG (fun x => c (x, y)) φ := by
  haveI := g.hf
  let h : G × Gf → ℂ := fun z => ∑ P, c z P * conj (ext L y φ z P)
  have hcont : Continuous h := continuous_finset_sum _ fun P _ =>
    ((continuous_apply P).comp hc).mul (Complex.continuous_conj.comp ((continuous_apply P).comp he))
  have hsupp : HasCompactSupport h := HasCompactSupport.intro (supp_cpt L hK hφ y) fun z hz => by
    have : ext L y φ z = 0 := by
      by_contra h0
      exact hz (ext_supp L y φ z h0)
    simp [h, this]
  have pt : (fun x => ∑ P, c (g.e x) P * conj (av (latticeImage g) (ext L y φ) (g.e x) P)) =
      fun x => ∑' γ : g.Γ, h (g.e (γ⁻¹ • x)) := funext fun x => (sum_pt g hL hi x).symm
  let s : Set Gf := (fun y' => y⁻¹ * y') ⁻¹' (L.K : Set Gf)
  have hms : MeasurableSet s := (hK.isClosed.preimage (continuous_const.mul continuous_id)).measurableSet
  have inner : ∀ y', ∫ x, h (x, y') ∂g.μG = s.indicator (fun _ => pair g.μG (fun x => c (x, y)) φ) y' := by
    intro y'
    by_cases hy : y' ∈ s
    · rw [Set.indicator_of_mem hy]
      exact integral_congr_ae (.of_forall fun x => slice_pos L hn hl y y' x φ hy)
    · rw [Set.indicator_of_notMem hy]
      simp only [h, slice_neg L y y' _ φ hy, integral_zero]
  unfold formInnerProduct₂
  rw [pt, unfold_int g h hcont hsupp, int_prod g h hcont hsupp]
  simp only [inner]
  rw [integral_indicator_const _ hms]
  have e3 : g.μf.real s = g.μf.real (L.K : Set Gf) := by
    simp only [Measure.real, s, measure_preimage_mul]
  rw [e3, Complex.real_smul]
theorem real_ne (hO : OpenLev L) (hK : IsCompact (L.K : Set Gf)) : g.μf.real (L.K : Set Gf) ≠ 0 := by
  haveI := g.hf
  obtain ⟨-, J, hJo, -, hle, -⟩ := hO
  have h1 : 0 < g.μf (J : Set Gf) := hJo.measure_pos _ ⟨1, J.one_mem⟩
  exact ENNReal.toReal_ne_zero.2 ⟨(h1.trans_le (measure_mono hle)).ne', hK.measure_lt_top.ne⟩
end UnfoldingIntegral
end LocallySymmetricDeRham
end
end
section
open SimpleTraceFormula LocalHarmonicAnalysis
namespace LocallySymmetricDeRham
namespace FormExtensionLevel
instance lg_punit : LG PUnit :=
  { toIsTopologicalGroup := { continuous_mul := continuous_of_const fun _ _ => rfl, continuous_inv := continuous_of_const fun _ _ => rfl }
    toLocallyCompactSpace := inferInstance
    toT2Space := inferInstance
    toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
    toBorelSpace := inferInstance }
theorem lGrp_punit : HasCompactOpenSubgroupBasis PUnit := fun U hU => ⟨⊤, isOpen_univ, isCompact_univ, fun x _ => by
  rw [Subsingleton.elim x 1]; exact mem_of_mem_nhds hU⟩
end FormExtensionLevel
end LocallySymmetricDeRham
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothRepresentativeWeakClosed
section defs
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ) (g : Glob G Gf)
def opI (a : G → ℂ) (v : g.π.E) : g.π.E := ∫ z, a z • g.π1.ρ z v ∂g.μG
def frameRightDeriv (i : ι) (a : G → ℂ) : G → ℂ := fun z => deriv (fun t => a (z * S.ex (S.Y i) t)) 0
def opC (a : G → ℂ) (u : Finset ι → g.π.E) : Finset ι → g.π.E := fun P => opI g a (u P)
def dW (a : G → ℂ) (u : Finset ι → g.π.E) : Finset ι → g.π.E := fun P =>
  -∑ i, ∑ Q, eps ℂ i P Q • opI g (frameRightDeriv S i a) (u Q)
end defs
def WeakCl : Prop := EulerPoincareProperties → Calc → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i =>
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) c k (v : Finset ι → g.π.E), Form S (latticeImage g) L c → HasDegree₂ (k + 1) c → IsBoundedForm₂ c → dExt S c = 0 →
    (∀ P, Repr g (v P) fun x => c x P) → ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a v = 0
def PrimL2 : Prop := EulerPoincareProperties → Calc → SmoothingOperatorProperties → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i =>
  ∀ h, HarmonicRepresentative (S := S) g i h → ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → ∀ c k (v : Finset ι → g.π.E),
    Form S (latticeImage g) L c → HasDegree₂ (k + 1) c → IsBoundedForm₂ c → (∀ P, Repr g (v P) fun x => c x P) →
    (∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a v = 0) → (∀ y, formInnerProduct₂ g c (h y) = 0) →
    ∃ u : Finset ι → g.π.E, (∀ P, P.card ≠ k → u P = 0) ∧ (∀ (t : L.K) P, g.π.ρ (g.j2 t) (u P) = (L.χ t : ℂ) • u P) ∧
      (∀ k' ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k'))) (g.π1.ρ k').toLinearEquiv.toLinearMap u = u) ∧
      ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a u = opC g a v
def SmoothDecayingRepresentative : Prop := EulerPoincareProperties → Calc → SmoothingOperatorProperties → AllHarm fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S g M i =>
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormDecay g C → OpenLev L → ∀ Φ, EulerPoincareKernel S g.μG Φ →
    ∀ c k (v u : Finset ι → g.π.E), Form S (latticeImage g) L c → HasDegree₂ (k + 1) c → IsBoundedForm₂ c → dExt S c = 0 →
    (∀ P, Repr g (v P) fun x => c x P) → (∀ P, P.card ≠ k → u P = 0) →
    (∀ (t : L.K) P, g.π.ρ (g.j2 t) (u P) = (L.χ t : ℂ) • u P) →
    (∀ k' ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k'))) (g.π1.ρ k').toLinearEquiv.toLinearMap u = u) →
    (∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → dW S g a u = opC g a v) →
    ∃ β, Form S (latticeImage g) L β ∧ HasDegree₂ k β ∧ C.Dec β ∧ dExt S β = smoothingOperator g.μG Φ c
end SmoothRepresentativeWeakClosed
end LocallySymmetricDeRham
end
end
section
set_option linter.unusedVariables false
namespace LocallySymmetricDeRham
namespace SmoothRepresentativeWeakClosed
theorem hodge_of_parts (hW : WeakCl) (hP : PrimL2) (hR : SmoothDecayingRepresentative) : Hodge := by
  intro hE hCa hSm G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG δ _ _ _ w g s₀ M i I hw hSmt hH h hh L Kf m C hDec
    hOL Φ hΦ c k hc hk hB hd hrep horth
  choose v hv using hrep
  have hwk := hW hE hCa G A ι κ Gf S hLG δ w g s₀ M i I hw hSmt hH L c k v hc hk hB hd hv
  obtain ⟨u, h1, h2, h3, h4⟩ := hP hE hCa hSm G A ι κ Gf S hLG δ w g s₀ M i I hw hSmt hH h hh L hOL c k v hc hk hB hv hwk horth
  exact hR hE hCa hSm G A ι κ Gf S hLG δ w g s₀ M i I hw hSmt hH L Kf m C hDec hOL Φ hΦ c k v u hc hk hB hd hv h1 h2 h3 h4
end SmoothRepresentativeWeakClosed
end LocallySymmetricDeRham
end
