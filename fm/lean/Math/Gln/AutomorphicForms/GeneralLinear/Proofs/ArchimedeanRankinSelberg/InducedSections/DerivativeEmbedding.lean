import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.BoundedFunctionals
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem nr (L : List CharacterEntry) : IsNearExponentList n L 0 L := fun i _ => ⟨rfl, by simp⟩
theorem uk1 : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by simp [IsUnitaryGL]
theorem entryBound_mono_of_le {C C' : ℝ} (h : C ≤ C') {g : GL (Fin n) 𝕜} (hg : HasEntriesBoundedBy C g) : HasEntriesBoundedBy C' g := fun a b => ⟨(hg a b).1.trans h, (hg a b).2.trans h⟩
theorem entryBound_size (g : GL (Fin n) 𝕜) : HasEntriesBoundedBy (sz g) g := by
  intro a b
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)
  have := norm_nonneg (g.val a b); have := norm_nonneg (g.inv a b)
  unfold sz
  constructor <;> linarith
theorem one_sz (g : GL (Fin n) 𝕜) : 1 ≤ sz g := by
  unfold sz
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by positivity
  linarith

theorem exB (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (N : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) : ∃ B, PBk N f B := by
  obtain ⟨A, r, H⟩ := k3 𝕜 n L 0 N
  exact (H L (nr L) f hf).1

theorem pt (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) : ∃ (A : ℝ) (r : ℕ), ∀ h ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ B, PBk 0 h B → ∀ C, 1 ≤ C → ∀ g, HasEntriesBoundedBy C g → ‖h g‖ ≤ A * C ^ r * B := by
  obtain ⟨A, r, H⟩ := k3 𝕜 n L 0 0
  refine ⟨A, r, fun h hh B hB C hC g hg => ?_⟩
  have := (H L (nr L) h hh).2 B g C hC hg hB [] (by simp) 1 uk1
  simpa [wordDerivative] using this

theorem bdC (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (h : GL (Fin n) 𝕜 → ℂ) (hh : h ∈ NormalisedPrincipalSeries L) (C : ℝ) : ∃ M, ∀ g, HasEntriesBoundedBy C g → ‖h g‖ ≤ M := by
  obtain ⟨A, r, H⟩ := pt (𝕜 := 𝕜) (n := n) k3 L
  obtain ⟨B, hB⟩ := exB k3 L 0 h hh
  exact ⟨_, fun g hg => H h hh B hB (max C 1) (le_max_right _ _) g (entryBound_mono_of_le (le_max_left _ _) hg)⟩

theorem wdk_add_of_mem_II (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (f f' : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (hf' : f' ∈ NormalisedPrincipalSeries L) (w) :
    wordDerivative w (f + f') = wordDerivative w f + wordDerivative w f' := by
  have H := auxiliary_property_holds 𝕜 n Bool (Measure.dirac true + Measure.dirac false) (fun b => if b then f else f') (fun b => by cases b; exacts [hf'.1, hf.1])
    (fun w g => (Measurable.of_discrete).aestronglyMeasurable) (fun w C => by
      obtain ⟨M, hM⟩ := bdC k3 L _ ((k1d 𝕜 n L f f hf hf).2.2.2.1 w) C
      obtain ⟨M', hM'⟩ := bdC k3 L _ ((k1d 𝕜 n L f' f' hf' hf').2.2.2.1 w) C
      refine ⟨fun _ => max M M', integrable_const _, fun b g hg => ?_⟩
      cases b
      · exact (hM' g hg).trans (le_max_right _ _)
      · exact (hM g hg).trans (le_max_left _ _))
  funext g
  have := H.2 w g
  simp only [int_bool] at this
  exact this

theorem zero_mem (L : List CharacterEntry) : (0 : GL (Fin n) 𝕜 → ℂ) ∈ NormalisedPrincipalSeries L :=
  ⟨fun g => ⟨fun _ => 0, contDiffOn_const, fun h => rfl⟩, fun y t g _ => by simp⟩

def InducedSectionSubmodule (k1d : InducedSpaceStability) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := NormalisedPrincipalSeries L
  add_mem' := fun {a b} ha hb => by have := (k1d 𝕜 n L a b ha hb).1 1; simpa using this
  zero_mem' := zero_mem L
  smul_mem' := fun c x hx => by
    have := (k1d 𝕜 n L x 0 hx (zero_mem L)).1 c; simpa using this

def WordUnitaryIndex (𝕜 : Type) [RCLike 𝕜] (n N : ℕ) : Type := {p : List (Fin n × Fin n × Bool) × GL (Fin n) 𝕜 // p.1.length ≤ N ∧ IsUnitaryGL p.2}
instance (N : ℕ) : TopologicalSpace (WordUnitaryIndex 𝕜 n N) := ⊥
instance (N : ℕ) : DiscreteTopology (WordUnitaryIndex 𝕜 n N) := ⟨rfl⟩

def io (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (N : ℕ) : InducedSectionSubmodule k1d 𝕜 n L →ₗ[ℂ] (WordUnitaryIndex 𝕜 n N →ᵇ ℂ) where
  toFun := fun v => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun p : WordUnitaryIndex 𝕜 n N => wordDerivative p.1.1 v.1 p.1.2) (Classical.choose (exB k3 L N v.1 v.2))
    (fun p => Classical.choose_spec (exB k3 L N v.1 v.2) p.1.1 p.2.1 p.1.2 p.2.2)
  map_add' := fun u v => by
    ext p
    show wordDerivative p.1.1 (u.1 + v.1) p.1.2 = wordDerivative p.1.1 u.1 p.1.2 + wordDerivative p.1.1 v.1 p.1.2
    rw [wdk_add_of_mem_II k1d k3 auxiliary_property_holds L _ _ u.2 v.2]; rfl
  map_smul' := fun c v => by
    ext p
    show wordDerivative p.1.1 (c • v.1) p.1.2 = c • wordDerivative p.1.1 v.1 p.1.2
    rw [JacquetTaylorDividedDifference.wordDeriv_smul]; rfl

theorem derivativeEmbedding_apply (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (N : ℕ) (v : InducedSectionSubmodule k1d 𝕜 n L) (p : WordUnitaryIndex 𝕜 n N) :
    io k1d k3 auxiliary_property_holds L N v p = wordDerivative p.1.1 v.1 p.1.2 := rfl

theorem norm_io_le (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (N : ℕ) (v : InducedSectionSubmodule k1d 𝕜 n L) (B : ℝ) (h0 : 0 ≤ B) (h : PBk N v.1 B) :
    ‖io k1d k3 auxiliary_property_holds L N v‖ ≤ B := (BoundedContinuousFunction.norm_le h0).2 fun p => h p.1.1 p.2.1 p.1.2 p.2.2

theorem seminormBound_norm_io (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (auxiliary_property_holds : LieDerivativeUnderIntegral) (L : List CharacterEntry) (N : ℕ) (v : InducedSectionSubmodule k1d 𝕜 n L) : PBk N v.1 ‖io k1d k3 auxiliary_property_holds L N v‖ :=
  fun w hw x hx => (io k1d k3 auxiliary_property_holds L N v).norm_coe_le_norm (⟨(w, x), hw, hx⟩ : WordUnitaryIndex 𝕜 n N)

end GeneralLinearForms.Proofs₂.InducedSectionFunctionalIntegral
