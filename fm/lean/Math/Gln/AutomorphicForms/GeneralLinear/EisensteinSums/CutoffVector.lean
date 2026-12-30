import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
structure ArchimedeanKernelData (c : k) (r : ℕ) (ε : ℝ) (ν : Measure (GL (Fin (m + 1)) (EE k))) (β : GL (Fin (m + 1)) (EE k) → ℝ) (κ : GL (Fin (m + 1)) (EE k) → ℂ) (a : GL (Fin m) (EE k) → ℂ) : Prop where
  mb : Measurable β
  pos : ∀ x, 0 ≤ β x
  sup : ∀ x, β x ≠ 0 → ‖x.val - 1‖ ≤ ε
  int : ∫ x, β x ∂ν = 1
  kernelData₂ : KDf r ν κ
  ca : Continuous a
  a1 : a 1 = 1
  eqv : ∀ u h, Uni u → a (u * h) = psi (algebraMap k _ c * infiniteInclusion (SymmetricFunctions.sup 0 u)) * a h
  loc : ∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t
  key : ∀ (W : GL (Fin (m + 1)) (EE k) → ℂ) (C : ℝ), Continuous W → (∀ x, ‖W x‖ ≤ C * nm x ^ r) → (∀ u x, Uni u → W (u * x) = psi (algebraMap k _ c * infiniteInclusion (SymmetricFunctions.sup 0 u)) * W x) →
    ∀ h, ∫ x, W (up m.le_succ h * x) * κ x ∂ν = a h * ∫ x, W x * β x ∂ν
def MirabolicOnPlacesLocus (S : Finset (Pl k)) : Set (G k (m + 1)) := {g | ∃ s x, IsTrivialOffPlaces S s ∧ IsUnipotentFromRow m s ∧ Ofs S x ∧ g = s * x}
structure IsFactoredAutomorphicOfLevel [AdeleTopologyProperties k] (c : k) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (r : ℕ) (C : ℝ) (sh : G k (m + 1) → ℂ) (F : G k (m + 1) → ℂ) : Prop where
  cont : Continuous F
  le : ∀ g, ‖F g‖ ≤ C * hh g ^ r
  inv : IsInvariantRationalUnipotentFromRow (m + 1) F
  lev : Lev Set.univ M₀ F
  fac : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → co c 0 F (y * x) = co c 0 F y * sh x
def eA (c : k) (S : Finset (Pl k)) (a : GL (Fin m) (EE k) → ℂ) (U : Set (G k (m + 1))) (h : G k m) : ℂ := a (glInfiniteComponent h) * aS c U (cS S h)
end

def CutoffVectorWhittakerFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S : Finset (Pl k)) (r : ℕ) (ε : ℝ) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] β κ a M₀ μ M U C sh (F : G k (m + 1) → ℂ),
  c ≠ 0 → ArchimedeanKernelData c r ε ν β κ a → UnipotentCutoffData c S M₀ 0 m μ M U → IsFactoredAutomorphicOfLevel c S M₀ r C sh F → ∀ (h : G k m) x, IsTrivialAtInfinityAndOn S x →
  co c 0 (act μ (cvE ν κ F)) (up m.le_succ h * x) = eA c S a U h * sh (up m.le_succ (cO S h) * x) * ∫ t, co c 0 F (jE t) * β t ∂ν
def CutoffVectorZeroCoefficientsVanish : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (c : k) (S : Finset (Pl k)) (r : ℕ) (ν : Measure (GL (Fin (m + 1)) (EE k))) [ν.IsHaarMeasure] κ M₀ μ M U C sh (F : G k (m + 1) → ℂ),
  c ≠ 0 → KDf r ν κ → UnipotentCutoffData c S M₀ 0 m μ M U → IsFactoredAutomorphicOfLevel c S M₀ r C sh F → ColumnMeansVanishOn c (MirabolicOnPlacesLocus S) (act μ (cvE ν κ F))
def St_dens : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (S : Finset (Pl k)), Dense {g : G k n | ∃ γ x, IsTrivialAtInfinityAndOn S x ∧ g = rat γ * x}
def DetTwistSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (u : Pl k) (F : G k n → ℂ) (A : Multiset ℂ) (z : ℂ), Sat u F A → Sat u (fun g => exp (-z * lnd g) * F g) (A.map (· * (q u : ℂ) ^ z))

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}
structure TwoLineAutomorphicFamily (c : k) (S : Finset (Pl k)) (a b : Sys k) (R : ℝ) (Gl : ℂ → G k n → ℂ) (F : G k n → ℂ → ℂ) (W : ℂ → ℂ) (D : Set (G k n)) : Prop where
  dense : Dense D
  ent : ∀ g ∈ D, Differentiable ℂ (F g) ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖F g z‖ ≤ B) ∧ ∀ z : ℂ, |z.re| = R → F g z = Gl z g
  mg : ∃ (C : ℝ) (r : ℕ), ∀ z : ℂ, |z.re| = R → ∀ g, ‖Gl z g‖ ≤ C * hh g ^ r
  eqc : ∀ g₀, ∀ ε > 0, ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, ∀ z : ℂ, |z.re| = R → ‖Gl z g - Gl z g₀‖ ≤ ε
  inv : ∀ z : ℂ, |z.re| = R → IsInvariantRationalUnipotentFromRow n (Gl z)
  lev : ∃ M, IsModulus₂ S M ∧ ∀ z : ℂ, |z.re| = R → Lev Set.univ M (Gl z)
  sat : ∀ z : ℂ, |z.re| = R → ∀ u ∉ S, Sat u (Gl z) (aZ a b z u)
  cen : ∀ t : (Ad k)ˣ, ∃ (w : ℂ) (e : ℝ), ∀ z : ℂ, |z.re| = R → ∀ g, Gl z (blockScalarDiagonal n t * g) = w * exp (-z * e) * Gl z g
  one : Differentiable ℂ W ∧ (∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖W z‖ ≤ B) ∧ W 0 ≠ 0 ∧ ∀ z : ℂ, |z.re| = R → co c 0 (Gl z) 1 = W z
structure VerticalLineFamilyData (c : k) (S : Finset (Pl k)) (a b : Sys k) (l : ℕ) (ω ω' : (Ad k)ˣ → ℂ) (M : (Ad k)ˣ) (ε₀ : ℝ) (Wf : ℂ → GL (Fin n) (EE k) → ℂ) (R C : ℝ) (r : ℕ) (E : ℂ → G k n → ℂ) (cc : ℂ → ℂ) : Prop where
  cont : ∀ z : ℂ, z.re = R → Continuous (E z)
  le : ∀ z : ℂ, z.re = R → ∀ g, ‖E z g‖ ≤ C * hh g ^ r
  inv : ∀ z : ℂ, z.re = R → IsInvariantRationalUnipotentFromRow n (E z)
  lev : ∀ z : ℂ, z.re = R → Lev Set.univ M (E z)
  sat : ∀ z : ℂ, z.re = R → ∀ u ∉ S, Sat u (E z) (aZ a b z u)
  cen : ∀ z : ℂ, z.re = R → ∀ t g, E z (blockScalarDiagonal n t * g) = ω t * ω' t * exp (-z * l * ln t) * E z g
  cge : ∀ z : ℂ, z.re = R → 1 / 2 ≤ ‖cc z‖
  wh : ∀ z : ℂ, z.re = R → ∀ t : GL (Fin n) (EE k), ‖t.val - 1‖ ≤ ε₀ → co c 0 (E z) (jE t) = cc z * Wf z t
structure WhittakerFamilyData (ε₀ : ℝ) (Wf : ℂ → GL (Fin n) (EE k) → ℂ) : Prop where
  pos : 0 < ε₀
  ent : ∀ t : GL (Fin n) (EE k), ‖t.val - 1‖ ≤ ε₀ → Differentiable ℂ fun z => Wf z t
  bd : ∀ R : ℝ, ∃ B, ∀ (z : ℂ) (t : GL (Fin n) (EE k)), |z.re| ≤ R → ‖t.val - 1‖ ≤ ε₀ → ‖Wf z t‖ ≤ B
  cont : ∀ z, ContinuousOn (Wf z) {t | ‖t.val - 1‖ ≤ ε₀}
  ne : Wf 0 1 ≠ 0
end

def AutomorphicOfThreeLinesData : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) (R : ℝ) Gl F W (D : Set (G k n)), 0 < R → (∀ u ∉ S, (0 : ℂ) ∉ a u ∧ (0 : ℂ) ∉ b u) → TwoLineAutomorphicFamily c S a b R Gl F W D →
  ∃ Θ : G k n → ℂ, AA c S (a + b) Θ
def AutomorphicOfTwoVerticalLines : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (m l : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) ω ω' (M : (Ad k)ˣ) ε₀ Wf Wf' (R : ℕ) C r E E' cc cc', S.Nonempty → IsUnramifiedCharacterOff c S → 0 < R → IsModulus₂ S M →
  (∀ u ∉ S, (a u + b u).card = m + 1 ∧ (0 : ℂ) ∉ a u ∧ (0 : ℂ) ∉ b u) → WhittakerFamilyData ε₀ Wf → WhittakerFamilyData ε₀ Wf' → VerticalLineFamilyData (n := m + 1) c S a b l ω ω' M ε₀ Wf R C r E cc → VerticalLineFamilyData (n := m + 1) c S a b l ω ω' M ε₀ Wf' (-R) C r E' cc' →
  ∃ Gl F W D, TwoLineAutomorphicFamily (n := m + 1) c S a b R Gl F W D

end GeneralLinearForms.EisensteinSums
