import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.RayProperty

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalRayVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem act_single (y : G k n) (φ : G k n → ℂ) : act (Finsupp.single y 1) φ = fun g => φ (g * y) := by
  funext g
  simp [act, Finsupp.sum_single_index]

theorem supp_single {y z : G k n} (h : z ∈ (Finsupp.single y (1 : ℂ)).support) : z = y := by
  simpa using Finsupp.support_single_subset h

theorem lev_sub {M : (Ad k)ˣ} {φ : G k n → ℂ} (S : Set (Pl k)) (h : Lev Set.univ M φ) : Lev S M φ :=
  fun y g hy => h y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩

theorem rationalInvariant_mono {i j : ℕ} (h : i ≤ j) {F : G k n → ℂ} (hF : IsInvariantRationalUnipotentFromRow j F) : IsInvariantRationalUnipotentFromRow i F :=
  fun γ g hγ => hF γ g fun a b ha hab => hγ a b (h.trans ha) hab

theorem zp_dia_unit {R : Type} [CommRing R] (i : ℕ) (z : Rˣ) : HasLastRowZeroOffDiagonal (blockScalarDiagonal i z : GL (Fin (m + 1)) R) := by
  intro b hb
  show (diagonal fun a : Fin (m + 1) => if a.val < i then (z : R) else 1) (Fin.last m) b = 0
  rw [Matrix.diagonal_apply_ne]
  intro e; rw [← e] at hb; simp at hb

theorem uniformiserPower_zero (hm : St_mat) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) : (pw v ϖ (0 : Fin m → ℤ) : G k (m + 1)) = 1 := by
  have h : (dg fun _ : Fin m => (1 : (v.adicCompletion k)ˣ)) = 1 := by
    have := (hm (v.adicCompletion k) m).dg.1 (fun _ => 1) (fun _ => 1)
    have e : ((fun _ => 1 : Fin m → (v.adicCompletion k)ˣ) * fun _ => 1) = fun _ => 1 := by funext i; simp
    rw [e] at this
    exact (mul_eq_left.1 this.symm)
  unfold pw
  simp only [Pi.zero_apply, zpow_zero]
  rw [h, map_one, map_one]

theorem localCentreEigen_of_eqOn (hc : AdelicGLComponentProperties k (m + 1)) (descentField1 : SeriesCentralEigenfunction) (X : EigenvectorFromZeros.Dat k m) (hX : X.Bas) {Φ' : G k (m + 1) → ℂ}
    (hA : ∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g) : IsLocalCentreEigenOnMirabolicSet X.S X.v Φ' := by
  intro z
  obtain ⟨w, hw⟩ := descentField1 k m X hX z
  refine ⟨w, fun g hg => ?_⟩
  rw [hA _ (mul_mem_centreMirabolicSet_of_supported hg (supportedOn_localEmbed hc X.v _) (by rw [(hc.jF X.v _).2.1]; exact zp_dia_unit _ z)), hw, hA g hg]

theorem co_zero [AdeleTopologyProperties k] (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (c : k) (p : ℕ) (g : G k n) : co c p (0 : G k n → ℂ) g = 0 := by
  have h := hL k n c p 0 (fun _ => 0) continuous_const
  have e : ∀ φ : G k n → ℂ, act (0 : G k n →₀ ℂ) φ = 0 := fun φ => by funext g; simp [act]
  rw [e, e] at h
  rw [h]; rfl

end GeneralLinearForms.Proofs₂.LocalRayVector
