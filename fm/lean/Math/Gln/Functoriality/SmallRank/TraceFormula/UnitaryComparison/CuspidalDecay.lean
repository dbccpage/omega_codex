import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Red WhittakerFunctionals LocalHarmonicAnalysis.FlathNumberField LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [LinearOrder κ]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j0 : H →* GL κ (R × B)}
  {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [LocallyCompactSpace H'] [T2Space H']
  [SecondCountableTopology H'] [MeasurableSpace H'] [BorelSpace H'] {j : H' →* GL ι (R × B)} {Γ : Subgroup H'}
theorem decay (X : IsNormOneEmbedding D j Γ) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {a : H → ℝ}
    (ka : Ker (κ → κ → R) (pF.comp j0).ker (fun g => FlathNumberField.dL (j0 g)) (fun g => (a g : ℂ)))
    (aw : ∀ᶠ w in 𝓝 (1 : GL κ (R × B)), FlathNumberField.pI w = 1 → ∀ y z, j0 y = w → a (y⁻¹ * z) = a z)
    (i : H' →* H) (hi : Continuous i) (L : GL ι (R × B) →* GL κ (R × B)) (Lc : Continuous L)
    (Li : ∀ g, j0 (i g) = L (j g)) (Ld : ∀ g, FlathNumberField.d1 (L g) ≤ FlathNumberField.d1 g) (LF : ∀ g, pF g = 1 → pF (L g) = 1)
    (LI : ∀ g, FlathNumberField.pI g = 1 → FlathNumberField.pI (L g) = 1) {ω Ω : Set (GL ι (R × B))} (hω : IsCompact ω) (hΩ : IsCompact Ω)
    (hU : ∀ u ∈ ω, Red.IsUpperUnitriangularGL u) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ J : ℕ, ∃ b : ℝ, 0 ≤ b ∧ ∀ φ : H → ℂ, Continuous φ →
      (∀ γ ∈ Γ, ∀ x, φ (i γ * x) = φ x) →
      (∀ c : ι, (∃ b, c < b) → ∀ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E → ∀ x, ∫ u in E, φ (i u.1 * x) ∂ν = 0) →
      ∀ g : H', ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * FlathNumberField.aT τ * k → 0 ≤ s →
      (s = 0 ∨ ∃ c0 : ι, (∃ b, c0 < b) ∧ ∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) → ∀ A : ℝ, 0 ≤ A →
      ∫⁻ x in K2, ‖φ (i g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A →
      ‖cv μ (fun x => (a x : ℂ)) φ (i g)‖ ≤ b * Real.exp (-s) ^ J * A := by
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) ka i hi
  refine ⟨K2, hK2, fun J => ?_⟩
  obtain ⟨b, b0, Hc⟩ := Hc J
  have aw' : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), FlathNumberField.pI w = 1 → ∀ y z, j y = w → a ((i y)⁻¹ * z) = a z := by
    filter_upwards [(Lc.tendsto' 1 1 (map_one _)).eventually aw] with w hw h1 y z e
    exact hw (LI _ h1) _ z (by rw [Li, e])
  set n := Fintype.card ι
  have key : ∀ c0 : ι, ∃ c3 : ℝ, 0 ≤ c3 ∧ ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ x, φ (i γ * x) = φ x) →
      (∀ ν E, IsQ Γ (ComapUnipotentRadical j c0) ν E → ∀ x, ∫ u in E, φ (i u.1 * x) ∂ν = 0) →
      ∀ g : H', ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * FlathNumberField.aT τ * k →
      (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) → ∀ A : ℝ, 0 ≤ A →
      ∫⁻ x in K2, ‖φ (i g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A →
      ‖cv μ (fun x => (a x : ℂ)) φ (i g)‖ ≤ b * (c3 / Real.exp s) ^ (J + 1) * A := fun c0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup X.isClosed_comap_radical
    obtain ⟨ν, E', q⟩ := X.isQ (c := c0)
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := FlathNumberField.reduce D c0 (hK.image (X.emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw'))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => FlathNumberField.matL (p.1⁻¹ * p.2 * p.1)) (FlathNumberField.continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn FlathNumberField.continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨c3, by positivity, fun φ hφ hΓ h0 g υ hυ k hk τ s eg hs A A0 hA =>
      (Hc φ hφ g A A0 hA).2 _ _ ν E' {Y | j Y.1 ∈ T} _ q
        (by positivity) hΓ (h0 ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_⟩
    · show pF (j0 (i (g⁻¹ * Y.1 * g))) = 1
      rw [Li]; apply LF
      simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → FlathNumberField.d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (FlathNumberField.contract (FlathNumberField.conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ FlathNumberField.d1 ((FlathNumberField.aT τ)⁻¹ * (υ⁻¹ * Z * υ) * FlathNumberField.aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((FlathNumberField.aT τ)⁻¹ * (υ⁻¹ * Z * υ) * FlathNumberField.aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := FlathNumberField.d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      show FlathNumberField.dL (j0 (i _)⁻¹) ≤ _
      rw [← map_inv, Li, FlathNumberField.dL, ← map_inv L]
      refine max_le ((Ld _).trans ?_) ((Ld _).trans ?_)
      · simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
      · simpa [mul_assoc] using k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2)
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      refine ⟨X.mkN _ h1, (X.gam _).2 ⟨η, (X.embedding_mk_radical _ _).symm⟩, X.mkN Y (hTN Y h2).1, by
        rwa [mem_ofPred_eq, X.embedding_mk_radical], X.mkN w h4, fun Y' hY' => Subtype.ext (X.emb.injective ?_), fun z => ?_,
        Subtype.ext (X.emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact FlathNumberField.fin_comm (hTN _ hY').2 h5
      · have h7 : FlathNumberField.pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine congrArg _ (h3 υ hυ k hk (by simp [h5]) _ z ?_)
        simp only [map_inv, map_mul, X.embedding_mk_radical]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((FlathNumberField.aT τ)⁻¹ * ((υ⁻¹ * w * υ) * FlathNumberField.aT τ)) * k by rw [eg]; group,
          FlathNumberField.fin_comm (FlathNumberField.aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, X.embedding_mk_radical]; exact h6
  choose c3 c0' h3 using key
  have S0 : 0 ≤ ∑ c, c3 c ^ (J + 1) := Finset.sum_nonneg fun c _ => pow_nonneg (c0' c) _
  refine ⟨b * (1 + ∑ c, c3 c ^ (J + 1)), by positivity, fun φ hφ hΓ h0 g υ hυ k hk τ s eg s0 hs A A0 hA => ?_⟩
  rcases hs with rfl | ⟨c, hc, hs⟩
  · refine (Hc φ hφ g A A0 hA).1.trans (mul_le_mul_of_nonneg_right ?_ A0)
    simp only [neg_zero, Real.exp_zero, one_pow, mul_one]; nlinarith
  · refine (h3 c φ hφ hΓ (h0 c hc) g υ hυ k hk τ s eg hs A A0 hA).trans (mul_le_mul_of_nonneg_right ?_ A0)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ b0
    have e1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e0 := (Real.exp_pos (-s)).le
    have := Finset.single_le_sum (f := fun c => c3 c ^ (J + 1)) (fun c _ => pow_nonneg (c0' c) _) (Finset.mem_univ c)
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_of_le_one e0 e1 (Nat.le_succ _)) (by positivity) (by positivity)
theorem siegel_decomposition_block_gap (X : IsNormOneEmbedding D j Γ) (P : KD D ι) [Nonempty ι] : ∃ (ω Ω : Set (GL ι (R × B))) (d : ℝ), IsCompact ω ∧
    IsCompact Ω ∧ (∀ u ∈ ω, Red.IsUpperUnitriangularGL u) ∧ ∀ g : H', ∃ γ ∈ Γ, ∃ υ ∈ ω, ∃ k ∈ Ω, ∃ τ s, j (γ * g) = υ * FlathNumberField.aT τ * k ∧ 0 ≤ s ∧
      (s = 0 ∨ ∃ c0 : ι, (∃ b, c0 < b) ∧ ∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) ∧
      ∀ a, |τ a| ≤ d + Fintype.card ι * s := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := X.sieg P
  refine ⟨ω, _, |r| + Fintype.card ι * (2 * Fintype.card ι * |c|), hω, (hE.image continuous_dU).mul P.cpt, hU, fun g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  refine ⟨γ, hγ, υ, hυ, _, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, τ, ?_⟩
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact ⟨0, e1, le_rfl, .inl rfl, by simpa using h⟩
  · exact ⟨s, e1, s0, .inr ⟨c0, hc0, h4⟩, h3⟩
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
variable {n : ℕ}
abbrev mB (β : Blocks n) (j : Fin β.r) : ℕ := Fintype.card (β.B j)
def eB (β : Blocks n) (j : Fin β.r) : β.B j ≃o Fin (mB β j) := (monoEquivOfFin (β.B j) rfl).symm
def rx {A ι ι' : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    GL ι A →* GL ι' A := Units.map (Matrix.reindexAlgEquiv A A e).toMulEquiv.toMonoidHom
def leviBlockDiagonal (β : Blocks n) (A : Type) [CommRing A] : (∀ j, GL (Fin (mB β j)) A) →* GL (Fin n) A :=
  β.levi.comp (MonoidHom.pi fun j => (rx (eB β j).toEquiv.symm).comp (Pi.evalMonoidHom _ j))
variable {K : Type} [Field K] [NumberField K]
def adelicPointsHom {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) →* GA K ι :=
  MonoidHom.mk' LocalHarmonicAnalysis.FlathNumberField.tG fun a b => LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
abbrev AdelicLeviGroup (K : Type) [Field K] [NumberField K] {r : ℕ} (m : Fin r → ℕ) := ∀ j, GA K (Fin (m j))
def adelicLeviBlockDiagonal (β : Blocks n) : AdelicLeviGroup K (mB β) →* GA K (Fin n) :=
  adelicPointsHom.comp ((leviBlockDiagonal β _).comp (MonoidHom.pi fun j => LocalHarmonicAnalysis.FlathNumberField.jG.comp (Pi.evalMonoidHom _ j)))
theorem jG_levA_eq_levR (β : Blocks n) (x : AdelicLeviGroup K (mB β)) :
    LocalHarmonicAnalysis.FlathNumberField.jG (adelicLeviBlockDiagonal β x) = leviBlockDiagonal β _ fun j => LocalHarmonicAnalysis.FlathNumberField.jG (x j) := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
def aA (τ : Fin n → ℝ) : GA K (Fin n) := adelicPointsHom (LocalHarmonicAnalysis.FlathNumberField.aT τ)
structure Inv (β : Blocks n) (Φ : GA K (Fin n) → ℂ) : Prop where
  cont : Continuous Φ
  rad : ∀ u ∈ adelicUnipotentRadical K (Fin n) β.wt, ∀ g, Φ (u * g) = Φ g
  rat : ∀ (l : ∀ j, GL (Fin (mB β j)) K) g, Φ (adelicLeviBlockDiagonal β (fun j => rationalToAdelicGL₄ K _ (l j)) * g) = Φ g
def HasModerateGrowth₄ (μ : Measure (G1 K (Fin n))) (Φ : GA K (Fin n) → ℂ) : Prop :=
  ∀ (Ω : Set (G1 K (Fin n))) (ω Y : Set (GA K (Fin n))), IsCompact Ω → IsCompact ω → IsCompact Y →
    ∃ (C : ℝ) (p : ℕ), ∀ υ ∈ ω, ∀ k ∈ Y, ∀ (τ : Fin n → ℝ) (h : ℝ), 0 ≤ h → (∀ i, |τ i| ≤ h) →
      ∫⁻ x in Ω, ‖Φ (υ * aA τ * k * x.1)‖ₑ ∂μ ≤ ENNReal.ofReal (C * Real.exp h ^ p)
def IsCuspidalAlongLevi (β : Blocks n) (Φ : GA K (Fin n) → ℂ) : Prop := ∀ j g, SymplecticTransfer.Cuspidal (Γ1 K (Fin (mB β j))) (𝒩 K _)
  fun y => Φ (adelicLeviBlockDiagonal β (Pi.mulSingle j y.1) * g)
def rightConvolutionG1 (μ : Measure (G1 K (Fin n))) (α : G1 K (Fin n) → ℝ) (Φ : GA K (Fin n) → ℂ) (g : GA K (Fin n)) : ℂ :=
  ∫ x, (α x : ℂ) * Φ (g * x.1) ∂μ
def Fix (v : Pl K) (φ : GA K (Fin n) → ℂ) : Prop := ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ
def IsSphericalHeckeEigenvector₂ {v : Pl K} (σ : Rp (GLv (Fin n) v)) (y : σ.Y) (t : GLv (Fin n) v → ℂ) : Prop := y ≠ 0 ∧
  (∀ k ∈ IntegralGLSubgroup v (Fin n), σ.π k y = y) ∧ ∀ g, av (IntegralGLSubgroup v (Fin n)) g (fun x => σ.π x y) = t g • y
structure IsBoundedLeviCuspForm {r : ℕ} {m : Fin r → ℕ} (F : AdelicLeviGroup K m → ℂ) : Prop where
  cont : Continuous F
  rat : ∀ (l : ∀ j, GL (Fin (m j)) K) x, F ((fun j => rationalToAdelicGL₄ K _ (l j)) * x) = F x
  cusp : ∀ j x, SymplecticTransfer.Cuspidal (Γ1 K (Fin (m j))) (𝒩 K _) fun y => F ((Pi.mulSingle j y.1 : AdelicLeviGroup K m) * x)
  bdd : ∀ R : ℝ, ∃ C, ∀ x, (∀ j, |AutomorphicRepresentationsGL.tG (x j)| ≤ R) → ‖F x‖ ≤ C
def zc (v : Pl K) (c : Fin n) : GLv (Fin n) v := SymplecticTransfer.tμ n v fun a => if a ≤ c then 1 else 0

def MinimalNonzeroConstantTerm : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V : Submodule ℂ (GA K (Fin n) → ℂ)) (s : ℂ)
  (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))), 0 < n → s.re = 0 → Cen V s → μ.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ → SymplecticTransfer.CuspRep (Γ1 K (Fin n)) ∅ μ D (V.map res1) → ¬ AutomorphicRepresentationsGL.IsCusp V →
  ∃ (β : Blocks n) (T : V →ₗ[ℂ] (GA K (Fin n) → ℂ)), 1 < β.r ∧ (∃ φ, T φ 1 ≠ 0) ∧
    (∀ φ, Inv β (T φ) ∧ HasModerateGrowth₄ μ (T φ) ∧ IsCuspidalAlongLevi β (T φ)) ∧ (∀ g (φ ψ : V), ψ.1 = rt g φ.1 → T ψ = rt g (T φ)) ∧
    ∀ α, Continuous α → HasCompactSupport α → ∀ φ ψ : V, ψ.1 = rightConvolutionG1 μ α φ.1 → T ψ = rightConvolutionG1 μ α (T φ)
def SmoothedCuspidalBounded : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (β : Blocks n) (μ : Measure (G1 K (Fin n))),
  0 < n → μ.IsHaarMeasure → ∀ U ∈ 𝓝 (1 : G1 K (Fin n)), ∃ α : G1 K (Fin n) → ℝ, Continuous α ∧
    HasCompactSupport α ∧ (∀ x, 0 ≤ α x) ∧ α 1 ≠ 0 ∧ (∀ x, α x ≠ 0 → x ∈ U) ∧
    (∀ᶠ v in cofinite, ∀ Φ, Fix v (rightConvolutionG1 μ α Φ)) ∧ ∀ Φ, Inv β Φ → HasModerateGrowth₄ μ Φ → IsCuspidalAlongLevi β Φ → ∀ R : ℝ, ∃ C,
      ∀ x : AdelicLeviGroup K (mB β), (∀ j, |AutomorphicRepresentationsGL.tG (x j)| ≤ R) → ‖rightConvolutionG1 μ α Φ (adelicLeviBlockDiagonal β x)‖ ≤ C
def SphericalHeckeActsByScalars₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V : Submodule ℂ (GA K (Fin n) → ℂ)) (s : ℂ)
  (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) (𝒰 : Set (Subgroup (G1 K (Fin n)))), 0 < n → s.re = 0 →
  Cen V s → μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ → SymplecticTransfer.CuspRep (Γ1 K (Fin n)) 𝒰 μ D (V.map res1) →
  SymplecticTransfer.IsRightInvariantSpace V ∧ (∀ φ ∈ V, Continuous φ) ∧
  (∀ α, Continuous α → HasCompactSupport α → ∀ φ ∈ V, rightConvolutionG1 μ α φ ∈ V) ∧
  ∀ v : Pl K, (∃ φ ∈ V, φ ≠ 0 ∧ Fix v φ) → ∃ t : GLv (Fin n) v → ℂ,
    (∀ φ ∈ V, Fix v φ → ∀ g, av (IntegralGLSubgroup v (Fin n)) g (fun x => rt (finitePlaceEmbeddingGL v x) φ) = t g • φ) ∧
    (∀ σ, IsLocalComponentGL V v σ → ∃ y, IsSphericalHeckeEigenvector₂ σ y t) ∧
    ∀ φ ∈ V, φ ≠ 0 → Fix v φ → ∃ (σ : Rp (GLv (Fin n) v)) (j : σ.Y →ₗ[ℂ] (GA K (Fin n) → ℂ)) (y : σ.Y),
      σ.Good ∧ (∀ y, j y ∈ V) ∧ (∀ g y, j (σ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ IsSphericalHeckeEigenvector₂ σ y t ∧ j y = φ
def LeviCuspFormProjection : Prop := SphericalHeckeActsByScalars₂ → ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (F : AdelicLeviGroup K m → ℂ),
  (∀ j, 0 < m j) → IsBoundedLeviCuspForm F → F ≠ 0 →
  (∀ᶠ v in cofinite, ∀ k : ∀ j, GLv (Fin (m j)) v, (∀ j, k j ∈ IntegralGLSubgroup v _) → ∀ x, F (x * fun j => finitePlaceEmbeddingGL v (k j)) = F x) →
  ∃ (ρ : ∀ j, AutomorphicRepresentationsGL.Cusp K (Fin (m j))) (h : (Fin r → ℝ) → ℂ), (∀ j, Cen (ρ j).1 0) ∧ Continuous h ∧ h ≠ 0 ∧
    ∀ᶠ v in cofinite, ∃ (y : ∀ j, ((ρ j).loc v).Y) (c : ∀ j, GLv (Fin (m j)) v → ℂ),
      (∀ j, ((ρ j).loc v).Good ∧ IsSphericalHeckeEigenvector₂ _ (y j) (c j)) ∧
      ∀ (I : Type) (S : Finset I) (w : I → ℂ) (l : I → ∀ j, GLv (Fin (m j)) v) (t : ℂ),
        (∀ x, ∑ i ∈ S, w i * F (x * fun j => finitePlaceEmbeddingGL v (l i j)) = t * F x) →
        ∀ a, ∑ i ∈ S, (w i * ∏ j, c j (l i j)) * h (a + fun j => AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v (l i j))) = t * h a
def LatticeFiniteExponential : Prop := ∀ (r : ℕ) (h : (Fin r → ℝ) → ℂ) (b : Fin r → Fin r → ℝ), Continuous h → h ≠ 0 →
  Submodule.span ℝ (Set.range b) = ⊤ →
  (∀ j, ∃ (S : Finset ℕ) (w : ℕ → ℂ), (∃ k ∈ S, w k ≠ 0) ∧ ∀ a, ∑ k ∈ S, w k * h (a + (k : ℝ) • b j) = 0) →
  ∃ s : Fin r → ℂ, ∀ (I : Type) (S : Finset I) (w : I → ℂ) (x : I → Fin r → ℝ) (t : ℂ),
    (∀ a, ∑ i ∈ S, w i * h (a + x i) = t * h a) → ∑ i ∈ S, w i * Complex.exp (∑ j, s j * x i j) = t
def JacquetSphericalCentreFinite : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (σ : Rp (GLv (Fin n) v)) (y : σ.Y)
  (c : Fin n), σ.Good → (∀ k ∈ IntegralGLSubgroup v (Fin n), σ.π k y = y) → ∃ (S : Finset ℕ) (w : ℕ → ℂ), (∃ k ∈ S, w k ≠ 0) ∧
    ∀ Λ : σ.Y →ₗ[ℂ] ℂ, (∀ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (AdelicSymplecticBasics.Fv K v), ∀ x, Λ (σ.π u x) = Λ x) →
      ∑ k ∈ S, w k * Λ (σ.π (zc v c ^ k) y) = 0
def SphericalSubquotientOfInduced : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (β : Blocks n),
  ∃ l : GLv (Fin n) v → ∀ j, GLv (Fin (mB β j)) v,
    (∀ g, ∃ u ∈ SymplecticTransfer.unipotentRadicalGL β.wt (AdelicSymplecticBasics.Fv K v), ∃ k ∈ IntegralGLSubgroup v (Fin n), g = u * leviBlockDiagonal β _ (l g) * k) ∧
    ∀ (σ : Rp (GLv (Fin n) v)) (y₀ : σ.Y) (t : _ → ℂ) (ρ : ∀ j, Rp (GLv (Fin (mB β j)) v)) (y : ∀ j, (ρ j).Y)
      (c : ∀ j, _ → ℂ) (z : Fin β.r → ℂ), σ.Good → IsSphericalHeckeEigenvector₂ σ y₀ t → (∀ j, (ρ j).Good ∧ IsSphericalHeckeEigenvector₂ _ (y j) (c j)) →
      (∀ g, av (IntegralGLSubgroup v (Fin n)) g (fun x => ∏ j, c j (l x j) * (‖(l x j).val.det‖ : ℂ) ^ (z j + β.rho j)) = t g) →
      AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β (fun j => AutomorphicRepresentationsGL.reidx (eB β j).toEquiv (ρ j)) z) σ
def TAsm : Prop := MinimalNonzeroConstantTerm → SmoothedCuspidalBounded → SphericalHeckeActsByScalars₂ → LeviCuspFormProjection → LatticeFiniteExponential → JacquetSphericalCentreFinite → SphericalSubquotientOfInduced → LanglandsResidualConstantTerm
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen abI adelicDet)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
variable {n : ℕ} {β : Blocks n}
section ring
variable {A A' : Type} [CommRing A] [CommRing A']
theorem leviBlockDiagonal_val (l : ∀ j, GL (Fin (mB β j)) A) (a b) : (leviBlockDiagonal β A l).val a b =
    if h : β.blk b = β.blk a then (l (β.blk a)).val (eB β _ ⟨a, rfl⟩) (eB β _ ⟨b, h⟩) else 0 := rfl
theorem leviBlockDiagonal_map (f : A →+* A') (l : ∀ j, GL (Fin (mB β j)) A) :
    GeneralLinearGroup.map f (leviBlockDiagonal β A l) = leviBlockDiagonal β A' fun j => GeneralLinearGroup.map f (l j) :=
  Units.ext (Matrix.ext fun a b => by
    show f ((leviBlockDiagonal β A l).val a b) = _
    rw [leviBlockDiagonal_val, leviBlockDiagonal_val]; split_ifs
    · rfl
    · exact map_zero f)
theorem leviBlockDiagonal_det (l : ∀ j, GL (Fin (mB β j)) A) : (leviBlockDiagonal β A l).val.det = ∏ j, (l j).val.det :=
  (β.hasLeviComponent_levi _).det.trans (Finset.prod_congr rfl fun j _ => Matrix.det_submatrix_equiv_self (eB β j).toEquiv _)
theorem leviBlockDiagonal_diagonalUnits (t : ∀ j, Fin (mB β j) → Aˣ) : leviBlockDiagonal β A (fun j => LocalHarmonicAnalysis.Red.dU (t j)) =
    LocalHarmonicAnalysis.Red.dU fun a => t (β.blk a) (eB β _ ⟨a, rfl⟩) := Units.ext (Matrix.ext fun a b => by
  rw [leviBlockDiagonal_val]
  simp only [LocalHarmonicAnalysis.Red.dU, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (by rw [h2]) h1
  · rfl)
theorem leviBlockDiagonal_continuous [TopologicalSpace A] [IsTopologicalRing A] : Continuous (leviBlockDiagonal β A) :=
  ConstantTermBlocks.SymplecticTransfer.levi_cont.comp (continuous_pi fun j => (Units.continuous_map (continuous_id.matrix_reindex _ _)).comp
    (continuous_apply j))
theorem single_map {I : Type} [DecidableEq I] {G G' : I → Type} [∀ i, Group (G i)] [∀ i, Group (G' i)]
    (f : ∀ i, G i →* G' i) (j : I) (g : G j) : (fun i => f i (Pi.mulSingle j g i)) = Pi.mulSingle j (f j g) :=
  funext fun i => Pi.apply_mulSingle (fun i => f i) (fun i => map_one _) j g i
end ring
variable {K : Type} [Field K] [NumberField K]
theorem jG_adelicPointsHom {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AdeleRingProduct K)) : jG (adelicPointsHom g) = g := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g
theorem adelicPointsHom_continuous {ι : Type} [Fintype ι] [DecidableEq ι] : Continuous (adelicPointsHom : GL ι (AdeleRingProduct K) → _) :=
  isClosedEmbedding_jG.isInducing.continuous_iff.2 (continuous_id.congr fun g => (jG_adelicPointsHom g).symm)
theorem adelicLeviBlockDiagonal_continuous : Continuous (adelicLeviBlockDiagonal β : AdelicLeviGroup K _ → _) := adelicPointsHom_continuous.comp (leviBlockDiagonal_continuous.comp
  (continuous_pi fun j => isClosedEmbedding_jG.continuous.comp (continuous_apply j)))
theorem det_adelicLeviBlockDiagonal (x : AdelicLeviGroup K (mB β)) : adelicDet (adelicLeviBlockDiagonal β x) = ∏ j, adelicDet (x j) := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
  rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, jG_levA_eq_levR, leviBlockDiagonal_det, map_prod]; simp only [LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA])
theorem adelicLeviBlockDiagonal_finite_part (x : ∀ j, GL (Fin (mB β j)) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    adelicLeviBlockDiagonal β (fun j => (1, x j)) = (1, leviBlockDiagonal β _ x) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · exact (leviBlockDiagonal_map (LocalHarmonicAnalysis.FlathNumberField.eR w) _).trans ((congrArg _ (funext fun j => rfl)).trans (map_one (leviBlockDiagonal β ℝ)))
  · exact (leviBlockDiagonal_map (LocalHarmonicAnalysis.FlathNumberField.eC w) _).trans ((congrArg _ (funext fun j => rfl)).trans (map_one (leviBlockDiagonal β ℂ)))
  · exact leviBlockDiagonal_map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) _
theorem adelicLeviBlockDiagonal_localEmbedding (v : Pl K) (l : ∀ j, GLv (Fin (mB β j)) v) :
    adelicLeviBlockDiagonal β (fun j => finitePlaceEmbeddingGL v (l j)) = finitePlaceEmbeddingGL v (leviBlockDiagonal β _ l) := by
  refine (adelicLeviBlockDiagonal_finite_part fun j => (finitePlaceEmbeddingGL v (l j)).2).trans (Prod.ext rfl (Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => ?_)))
  have e : ∀ x : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), AutomorphicRepresentationsGL.ev w (x.val a b) = (AutomorphicRepresentationsGL.Loc.cp w x).val a b := fun _ => rfl
  rw [e, e]
  refine congrArg (fun x : GL (Fin n) _ => x.val a b) ?_
  refine (leviBlockDiagonal_map (AutomorphicRepresentationsGL.ev w) _).trans ?_
  by_cases h : w = v
  · subst h
    exact (congrArg _ (funext fun j => AutomorphicRepresentationsGL.Loc.cp_jF_snd _ _)).trans (AutomorphicRepresentationsGL.Loc.cp_jF_snd _ _).symm
  · exact ((congrArg _ (funext fun j => AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h _)).trans (map_one (leviBlockDiagonal β _))).trans
      (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h _).symm
theorem embedding_real_scalar_eq_torus_const {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (t : ℝ) :
    jG (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : GA K ι) = LocalHarmonicAnalysis.FlathNumberField.aT fun _ => t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((fun w => diagonal (fun _ => ((AutomorphicRepresentationsGL.aI t : AutomorphicRepresentationsGL.IdeleGroup₃ K).1.1 w).val) a b,
    fun w => diagonal (fun _ => ((AutomorphicRepresentationsGL.aI t : AutomorphicRepresentationsGL.IdeleGroup₃ K).1.2 w).val) a b),
    diagonal (fun _ => ((AutomorphicRepresentationsGL.aI t : AutomorphicRepresentationsGL.IdeleGroup₃ K).2).val) a b) = diagonal (fun _ => (LocalHarmonicAnalysis.FlathNumberField.eA t : AdeleRingProduct K)) a b
  rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]
  simp only [diagonal_apply]
  split_ifs
  · exact LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun _ => rfl) (fun _ => rfl) rfl
  · exact Prod.mk_zero_zero
theorem pI_fin {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    LocalHarmonicAnalysis.FlathNumberField.pI (R := LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG ((1, g) : GA K ι)) = 1 := Units.ext (Matrix.ext fun a b => by
  show (fun _ => (1 : Matrix ι ι ℝ) a b, fun _ => (1 : Matrix ι ι ℂ) a b) = (1 : Matrix ι ι (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K)) a b
  simp only [one_apply]
  split_ifs <;> rfl)
def leviBlockEmbeddingNormOne (β : Blocks n) (j : Fin β.r) : G1 K (Fin (mB β j)) →* G1 K (Fin n) :=
  ((adelicLeviBlockDiagonal β).comp ((MonoidHom.mulSingle _ j).comp (G1 K _).subtype)).codRestrict _ fun y => AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by
    show abI (adelicDet (adelicLeviBlockDiagonal β (Pi.mulSingle j y.1))) = 1
    rw [det_adelicLeviBlockDiagonal, Finset.prod_eq_single j (fun i _ h => by rw [Pi.mulSingle_eq_of_ne h, AutomorphicRepresentationsGL.adelicDet_one]) (by simp),
      Pi.mulSingle_eq_same]
    exact AutomorphicRepresentationsGL.mem_normOneSubgroup.1 y.2)
theorem leviBlockEmbeddingNormOne_val (j : Fin β.r) (y : G1 K (Fin (mB β j))) : (leviBlockEmbeddingNormOne β j y).1 = adelicLeviBlockDiagonal β (Pi.mulSingle j y.1) := rfl
theorem leviBlockEmbeddingNormOne_continuous (j : Fin β.r) : Continuous (leviBlockEmbeddingNormOne (K := K) β j) :=
  (adelicLeviBlockDiagonal_continuous.comp ((continuous_mulSingle j).comp continuous_subtype_val)).subtype_mk _
theorem blockSize_pos (j : Fin β.r) : 0 < mB β j := by
  obtain ⟨a, ha⟩ := β.surj j
  exact Fintype.card_pos_iff.2 ⟨⟨a, ha⟩⟩
theorem logDet_localEmbedding {m : ℕ} (v : Pl K) (g : GLv (Fin m) v) :
    AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v g) = Real.log ‖g.val.det‖ / (m * AutomorphicRepresentationsGL.dK K) := by
  rw [AutomorphicRepresentationsGL.tG, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, Fintype.card_fin]; rfl
theorem jF_mem_G1_of_norm_det_eq_one {m : ℕ} {v : Pl K} {k : GLv (Fin m) v} (h : ‖k.val.det‖ = 1) : finitePlaceEmbeddingGL v k ∈ G1 K (Fin m) :=
  AutomorphicRepresentationsGL.mem_normOneSubgroup.2 (by rw [AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]; exact h)
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen)
open SymplecticTransfer (rt Blocks IsQ Rad)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct φK)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis.C
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Base (μ : Measure (G1 K (Fin n))) (V : Submodule ℂ (GA K (Fin n) → ℂ))
    (T : V →ₗ[ℂ] (GA K (Fin n) → ℂ)) : Prop where
  cont : ∀ φ, Continuous (T φ)
  gr : ∀ φ, HasModerateGrowth₄ μ (T φ)
  eqv : ∀ g (φ ψ : V), ψ.1 = rt g φ.1 → T ψ = rt g (T φ)
  cv : ∀ α, Continuous α → HasCompactSupport α → ∀ φ ψ : V, ψ.1 = rightConvolutionG1 μ α φ.1 → T ψ = rightConvolutionG1 μ α (T φ)
structure IsParabolicInvariant (β : Blocks n) (Φ : GA K (Fin n) → ℂ) : Prop where
  V : ∀ u, Rad β.wt (jG u).val → ∀ g, Φ (u * g) = Φ g
  Q : ∀ γ l g, β.HasLeviComponent l γ → Φ (rationalToAdelicGL₄ K _ γ * g) = Φ g
variable {μ : Measure (G1 K (Fin n))} {V : Submodule ℂ (GA K (Fin n) → ℂ)} {T : V →ₗ[ℂ] (GA K (Fin n) → ℂ)}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H}
  [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U}
theorem gr_avg [μ.IsHaarMeasure] (q : IsQ Γ U ν E) {j : H →* GA K (Fin n)} (hj : Continuous j)
    {Φ : GA K (Fin n) → ℂ} (hc : Continuous Φ) (h : HasModerateGrowth₄ μ Φ) : HasModerateGrowth₄ μ fun g => ∫ u in E, Φ (j u.1 * g) ∂ν := by
  intro Ω ω Y h1 h2 h3
  obtain ⟨L, hL, e⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae q
  have := ConstantTermBlocks.SymplecticTransfer.IsQ.fin q
  obtain ⟨C, p, b⟩ := h Ω _ Y h1 ((hL.prod h2).image (f := fun z : U × _ => j z.1.1 * z.2) (by fun_prop)) h3
  refine ⟨C, p, fun υ hυ k hk τ h h0 hτ => ?_⟩
  calc _ ≤ ∫⁻ x in Ω, ∫⁻ u in E, ‖Φ (j u.1 * (υ * aA τ * k * x.1))‖ₑ ∂ν ∂μ :=
        lintegral_mono fun x => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ u in E, ∫⁻ x in Ω, ‖Φ (j u.1 * (υ * aA τ * k * x.1))‖ₑ ∂μ ∂ν :=
        lintegral_lintegral_swap (Continuous.measurable (by fun_prop)).aemeasurable
    _ ≤ ∫⁻ u in E, ENNReal.ofReal (C * Real.exp h ^ p) ∂ν := lintegral_mono_ae (e.mono fun u hu => by
        simpa only [mul_assoc] using b _ ⟨(u, υ), ⟨hu, hυ⟩, rfl⟩ k hk τ h h0 hτ)
    _ = _ := by rw [setLIntegral_const, q.2.2.1, mul_one]
theorem Base.avg [μ.IsHaarMeasure] (B : Base μ V T) (q : IsQ Γ U ν E) {j : H →* GA K (Fin n)} (hj : Continuous j) :
    ∃ T' : V →ₗ[ℂ] (GA K (Fin n) → ℂ), Base μ V T' ∧ ∀ φ, T' φ = fun g => ∫ u in E, T φ (j u.1 * g) ∂ν := by
  have hi : ∀ φ g, Integrable (fun u : U => T φ (j u.1 * g)) (ν.restrict E) := fun φ g =>
    ConstantTermBlocks.SymplecticTransfer.IsQ.integrable q ((B.cont φ).comp ((hj.comp continuous_subtype_val).mul continuous_const))
  refine ⟨⟨⟨fun φ g => ∫ u in E, T φ (j u.1 * g) ∂ν, fun φ ψ => funext fun g => ?_⟩, fun c φ => funext fun g => ?_⟩,
    ⟨fun φ => ?_, fun φ => gr_avg q hj (B.cont φ) (B.gr φ), fun g φ ψ e => funext fun x => ?_,
      fun α a1 a2 φ ψ e => funext fun g => ?_⟩, fun _ => rfl⟩
  · simp only [map_add, Pi.add_apply]
    exact integral_add (hi φ g) (hi ψ g)
  · simp only [map_smul, Pi.smul_apply, integral_smul, RingHom.id_apply]
  · exact ConstantTermBlocks.SymplecticTransfer.IsQ.cont q (f := fun g u => T φ (j u.1 * g)) ((B.cont φ).comp
      ((hj.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst))
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, B.eqv g φ ψ e, rt, mul_assoc]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, B.cv α a1 a2 φ ψ e, rightConvolutionG1, mul_assoc, mul_comm (α _ : ℂ)]
    exact ConstantTermBlocks.SymplecticTransfer.IsQ.swap q μ (f := fun u x => T φ (j u.1 * (g * x.1))) ((B.cont φ).comp
      ((hj.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      (Complex.continuous_ofReal.comp a1) (a2.comp_left Complex.ofReal_zero)
theorem isParabolicInvariant_setIntegral {β' : Blocks n} {Φ : GA K (Fin n) → ℂ} (q : IsQ Γ U ν E) (j : H →* GA K (Fin n))
    (hΓ : ∀ γ ∈ Γ, ∀ g, Φ (j γ * g) = Φ g)
    (hV : ∀ v, Rad β'.wt (jG v).val → ∃ u0 ∈ U, ∀ u ∈ U, ∀ g, Φ (j u * (v * g)) = Φ (j (u * u0) * g))
    (hQ : ∀ γ l, β'.HasLeviComponent l γ → ∃ x ∈ Γ, (∀ u ∈ U, x⁻¹ * u * x ∈ U) ∧ (∀ u ∈ U, x * u * x⁻¹ ∈ U) ∧
      ∀ u ∈ U, ∀ g, Φ (j u * (rationalToAdelicGL₄ K _ γ * g)) = Φ (j (x⁻¹ * u * x) * g)) :
    IsParabolicInvariant β' fun g => ∫ u in E, Φ (j u.1 * g) ∂ν := by
  have hinv : ∀ g, ∀ γ ∈ Γ, γ ∈ U → ∀ u, Φ (j (γ * u) * g) = Φ (j u * g) :=
    fun g γ h1 h2 u => by rw [map_mul, mul_assoc, hΓ γ h1]
  refine ⟨fun v hv g => ?_, fun γ l g h => ?_⟩
  · obtain ⟨u0, h0, e⟩ := hV v hv
    rw [← ConstantTermBlocks.SymplecticTransfer.IsQ.right q (f := fun u => Φ (j u * g)) (hinv g) h0]
    exact integral_congr_ae (.of_forall fun u => e u u.2 g)
  · obtain ⟨x, hx, h1, h2, e⟩ := hQ γ l h
    rw [← ConstantTermBlocks.SymplecticTransfer.IsQ.conj q (f := fun u => Φ (j u * g)) (hinv g) hx h1 h2]
    exact integral_congr_ae (.of_forall fun u => e u u.2 g)
theorem Base.ne (B : Base μ V T) (hV : SymplecticTransfer.IsRightInvariantSpace V) {φ g} (h : T φ g ≠ 0) : ∃ φ, T φ 1 ≠ 0 :=
  ⟨⟨_, hV g _ φ.2⟩, by rw [B.eqv g φ _ rfl]; simpa [rt] using h⟩
theorem mem_adelicRadical_iff {ι : Type} [Fintype ι] [DecidableEq ι] {wt : ι → ℤ} {u : GA K ι} :
    u ∈ adelicUnipotentRadical K ι wt ↔ Rad wt (jG u).val := by
  rw [AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h a b hab => ?_, fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w),
    h.map (RingHom.snd _ _)⟩⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem locallyCompact_adelicRadical {ι : Type} [Fintype ι] [DecidableEq ι] (wt : ι → ℤ) :
    LocallyCompactSpace ((adelicUnipotentRadical K ι wt).subgroupOf (G1 K ι)) := SymplecticTransfer.locallyCompactSpace_closed_subgroup (by
  convert (SymplecticTransfer.isClosed_unipotentRadicalGL (A := AdeleRingProduct K) wt).preimage (LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous.comp continuous_subtype_val) using 1
  ext u
  exact mem_adelicRadical_iff.trans SymplecticTransfer.mem_unipotentRadicalGL.symm)
theorem rad_conj {ι : Type} [Fintype ι] [DecidableEq ι] {wt : ι → ℤ} {x : GL ι K}
    (hx : ∀ a b, wt a < wt b → x.val a b = 0) (hx' : ∀ a b, wt a < wt b → (x⁻¹).val a b = 0)
    {u : GA K ι} (hu : u ∈ adelicUnipotentRadical K ι wt) : (rationalToAdelicGL₄ K ι x)⁻¹ * u * rationalToAdelicGL₄ K ι x ∈ adelicUnipotentRadical K ι wt := by
  rw [← map_inv, mem_adelicRadical_iff, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  refine ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_adelicRadical_iff.1 hu) (fun a b e => ?_) (fun a b e => ?_) ?_
  · exact (congrArg (φK K) (hx a b e)).trans (map_zero _)
  · exact (congrArg (φK K) (hx' a b e)).trans (map_zero _)
  · exact (Matrix.GeneralLinearGroup.map (φK K) x).inv_mul
end UnitaryTraceComparison.ConstantTermAnalysis.C
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen)
open SymplecticTransfer (rt Blocks IsQ Rad)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct φK)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis.C
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem embedding_real_scalar_fin_eq_torus_const (t : ℝ) : jG (scA (aI t) : GA K (Fin n)) = LocalHarmonicAnalysis.FlathNumberField.aT fun _ => t :=
  Units.ext (Matrix.ext fun a b => by
    show _ = Matrix.diagonal (fun _ => (LocalHarmonicAnalysis.FlathNumberField.eA t : AdeleRingProduct K)) a b
    rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_
    · show Matrix.diagonal _ a b = _
      simp only [Matrix.diagonal_apply]; split_ifs <;> rfl
    · show Matrix.diagonal _ a b = _
      simp only [Matrix.diagonal_apply]; split_ifs <;> rfl
    · show Matrix.diagonal _ a b = _
      simp only [Matrix.diagonal_apply]; split_ifs <;> rfl)
theorem abs_tG_aA_le (hn : 0 < n) {τ : Fin n → ℝ} {h : ℝ} (hτ : ∀ i, |τ i| ≤ h) : |tG (aA τ : GA K _)| ≤ h := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  have e : Real.log (abI (adelicDet (aA τ : GA K _))) = dK K * ∑ i, τ i := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    exact (LocalHarmonicAnalysis.FlathNumberField.adK χ).Ld_aT_eq_mul_sum τ
  have d : (0 : ℝ) < dK K := by exact_mod_cast dK_pos (K := K)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tG, e, Fintype.card_fin, mul_comm (n : ℝ), mul_div_mul_left _ _ d.ne', abs_div, abs_of_pos n0, div_le_iff₀ n0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hτ i).trans ?_)
  simp [mul_comm]
theorem jG_pj_aA_eq_aT (τ : Fin n → ℝ) :
    jG (pj (aA τ : GA K _)).1 = LocalHarmonicAnalysis.FlathNumberField.aT ((fun _ => -tG (aA τ : GA K _)) + τ) := by
  rw [LocalHarmonicAnalysis.FlathNumberField.aT_add, ← embedding_real_scalar_fin_eq_torus_const]
  exact (map_mul jG _ _).trans (congrArg _ (LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _))
theorem hd (χ) : LocalHarmonicAnalysis.FlathNumberField.IsNormOneEmbedding (LocalHarmonicAnalysis.FlathNumberField.adK χ) (jG.comp (G1 K (Fin n)).subtype) (Γ1 K (Fin n)) := by
  have ld : ∀ g : GA K (Fin n), (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ G1 K (Fin n) := fun g => by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, mem_normOneSubgroup]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0 ↔ _
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  exact ⟨LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.comp isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
      fun h => ⟨⟨LocalHarmonicAnalysis.FlathNumberField.tG g, (ld _).1 (by rwa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])⟩, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g⟩⟩,
      fun h => mem_Γ1.trans (exists_congr fun γ => LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective.eq_iff.symm)⟩
variable {μ : Measure (G1 K (Fin n))} {V : Submodule ℂ (GA K (Fin n) → ℂ)} {s : ℂ} {D : Set (G1 K (Fin n))}
  {𝒰 : Set (Subgroup (G1 K (Fin n)))}
theorem gr0 [μ.IsHaarMeasure] (hn : 0 < n) (s0 : s.re = 0) (hs : Cen V s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ)
    (h : SymplecticTransfer.ClosedInv (Γ1 K (Fin n)) 𝒰 μ D (V.map res1)) {φ} (hφ : φ ∈ V) : HasModerateGrowth₄ μ φ := by
  intro Ω ω Y h1 h2 h3
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  have c : Continuous fun g : GA K (Fin n) => jG (pj g).1 :=
    LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous.comp (continuous_subtype_val.comp continuous_normOneProj)
  obtain ⟨N, b, p, b0, N1, cnt, bd⟩ := (hd χ).count h1 (h2.image c) (h3.image c)
  obtain ⟨m1, m2, m3, -⟩ := h.1 ⟨φ, hφ, rfl⟩
  obtain ⟨C, r, e⟩ := LocalHarmonicAnalysis.CuspFormDecay.lintegral_local_le_height_pow_of_memL2 hD m1 m2 m3 N1 h1 cnt
  refine ⟨|C| * b ^ ⌈|r|⌉₊, 2 * p * ⌈|r|⌉₊, fun υ hυ k hk τ h h0 hτ => ?_⟩
  have t := abs_le.1 (abs_tG_aA_le (K := K) hn hτ)
  have := bd (pj (υ * aA τ * k)) _ ⟨υ, hυ, rfl⟩ _ ⟨k, hk, rfl⟩ ((fun _ => -tG (aA τ : GA K _)) + τ) (2 * h)
    (by positivity) (fun i => by
      have := abs_le.1 (hτ i)
      simp only [Pi.add_apply]
      exact abs_le.2 ⟨by linarith, by linarith⟩) (by
      rw [normOneProj_mul, normOneProj_mul, map_mul, map_mul, ← jG_pj_aA_eq_aT]
      rfl)
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
    ((e (pj (υ * aA τ * k))).trans ((LocalHarmonicAnalysis.CuspFormDecay.ofReal_mono (N1 _)).trans (ENNReal.ofReal_le_ofReal ?_)))
  · rw [hs.eq hφ, normOneProj_mul _ x.1, normOneProj_coe, enorm_mul, ← ofReal_norm (Complex.exp _), Complex.norm_exp]
    simp [s0, res1]
  · rw [mul_assoc |C|]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (N1 _) (Nat.le_ceil _)).trans ?_) (abs_nonneg _)
    rw [Real.rpow_natCast, pow_mul, ← mul_pow, pow_mul, ← Real.exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans (N1 _)) this _
theorem cont0 (hs : Cen V s) (h : SymplecticTransfer.ClosedInv (Γ1 K (Fin n)) 𝒰 μ D (V.map res1)) {φ} (hφ : φ ∈ V) :
    Continuous φ := by
  rw [funext (hs.eq hφ)]
  exact (by have := continuous_logNormDet (K := K) (ι := Fin n); fun_prop : Continuous fun g => Complex.exp (s * tG g)).mul
    ((h.1 ⟨φ, hφ, rfl⟩).1.comp continuous_normOneProj)
theorem rightInvariant_of_closedInvariant (hs : Cen V s) (h : SymplecticTransfer.ClosedInv (Γ1 K (Fin n)) 𝒰 μ D (V.map res1)) : SymplecticTransfer.IsRightInvariantSpace V := fun g φ hφ => by
  obtain ⟨ψ, hψ, e⟩ := h.2.1 (pj g) _ ⟨φ, hφ, rfl⟩
  convert V.smul_mem (Complex.exp (s * tG g)) hψ using 1
  funext x
  rw [SymplecticTransfer.rt, hs.eq hφ, Pi.smul_apply, hs.eq hψ, logNormDet_mul, normOneProj_mul, show ψ (pj x).1 = _ from congrFun e (pj x)]
  push_cast
  rw [mul_add, Complex.exp_add, smul_eq_mul, mul_left_comm, mul_assoc]; rfl
theorem rational_invariant_of_closedInv (hs : Cen V s) (h : SymplecticTransfer.ClosedInv (Γ1 K (Fin n)) 𝒰 μ D (V.map res1)) {φ} (hφ : φ ∈ V)
    (γ) (hγ : γ ∈ Γ1 K (Fin n)) (g) : φ (γ.1 * g) = φ g := by
  rw [hs.eq hφ, hs.eq hφ g, logNormDet_mul, normOneProj_mul, tG_eq_zero_of_mem_G1, normOneProj_coe, zero_add]
  exact congrArg _ ((h.1 ⟨φ, hφ, rfl⟩).2.1 γ hγ (pj g))
theorem cusp_of {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ : Subgroup H} {𝒩 μ D}
    {σ : Submodule ℂ (H → ℂ)} (h : SymplecticTransfer.CuspRep Γ ∅ μ D σ) (c : ∀ φ ∈ σ, SymplecticTransfer.Cuspidal Γ 𝒩 φ) :
    SymplecticTransfer.CuspRep Γ 𝒩 μ D σ := by
  have w : ∀ φ ∈ SymplecticTransfer.C2 Γ 𝒩 μ D, φ ∈ SymplecticTransfer.C2 Γ ∅ μ D := fun φ a => ⟨a.1, a.2.1, a.2.2.1, fun _ x => x.elim⟩
  have w' : ∀ φ ∈ σ, φ ∈ SymplecticTransfer.C2 Γ 𝒩 μ D := fun φ a => ⟨(h.1.1 a).1, (h.1.1 a).2.1, (h.1.1 a).2.2.1, c φ a⟩
  refine ⟨⟨w', h.1.2.1, fun φ a => h.1.2.2 φ (w φ a)⟩, h.2.1, fun σ' l a => h.2.2 σ' l
    ⟨fun φ x => w φ (a.1 x), a.2.1, fun φ x y => a.2.2 φ (w' φ (h.1.2.2 φ x fun ε e => ?_)) y⟩⟩
  obtain ⟨ψ, p, q⟩ := y ε e
  exact ⟨ψ, l p, q⟩
theorem two (hn : 0 < n) (c : Fin n) (hc : ∃ b, c < b) : ∃ β : Blocks n, 1 < β.r ∧
    ∀ a, β.wt a = (if a ≤ c then 1 else 0) - 1 := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨ConstantTermBlocks.SymplecticTransfer.Blocks.cut (ConstantTermBlocks.SymplecticTransfer.Blocks.triv hn) (i := ⟨0, Nat.one_pos⟩) ⟨c, rfl⟩ ⟨⟨b, rfl⟩, hb⟩,
    Nat.lt_succ_self 1, fun a => ?_⟩
  exact (ConstantTermBlocks.SymplecticTransfer.cut_wt (β := ConstantTermBlocks.SymplecticTransfer.Blocks.triv hn) (i := ⟨0, Nat.one_pos⟩) ⟨a, rfl⟩).trans (sub_zero _)
theorem first [μ.IsHaarMeasure] (hn : 0 < n) (s0 : s.re = 0) (hs : Cen V s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ)
    (h : SymplecticTransfer.CuspRep (Γ1 K (Fin n)) ∅ μ D (V.map res1)) (nc : ¬ IsCusp V) :
    ∃ (β : Blocks n) (T : V →ₗ[ℂ] (GA K (Fin n) → ℂ)), 1 < β.r ∧ (∃ φ, T φ 1 ≠ 0) ∧ Base μ V T ∧ ∀ φ, IsParabolicInvariant β (T φ) := by
  have B : Base μ V V.subtype := ⟨fun φ => cont0 hs h.1 φ.2, fun φ => gr0 hn s0 hs hD h.1 φ.2,
    fun _ _ _ e => e, fun _ _ _ _ _ e => e⟩
  have : ¬ ∀ φ ∈ V.map res1, SymplecticTransfer.Cuspidal (Γ1 K (Fin n)) (𝒩 K (Fin n)) φ := fun c =>
    nc ⟨⟨s, hs⟩, μ, D, inferInstance, hD, cusp_of h c⟩
  simp only [SymplecticTransfer.Cuspidal, not_forall] at this
  obtain ⟨_, ⟨φ, hφ, rfl⟩, _, ⟨c, hc, rfl⟩, ν, E, q, g, ne⟩ := this
  obtain ⟨β, r1, hw⟩ := two hn c hc
  have := locallyCompact_adelicRadical (K := K) fun a => if a ≤ c then (1 : ℤ) else 0
  obtain ⟨T, BT, e⟩ := B.avg q (j := (G1 K (Fin n)).subtype) continuous_subtype_val
  refine ⟨β, T, r1, BT.ne (rightInvariant_of_closedInvariant hs h.1) (φ := ⟨φ, hφ⟩) (g := g.1) (by rw [e]; exact ne), BT, fun ψ => ?_⟩
  rw [e]
  have par : ∀ {γ : GL (Fin n) K} {l}, β.HasLeviComponent l γ → ∀ a b, (if a ≤ c then (1 : ℤ) else 0) < (if b ≤ c then 1 else 0) →
      γ.val a b = 0 := fun hq a b e => hq.1 a b (by
    have h1 := hw a
    have h2 := hw b
    simp only [SymplecticTransfer.Blocks.wt] at h1 h2
    rw [Fin.lt_def]; omega)
  refine isParabolicInvariant_setIntegral q _ (rational_invariant_of_closedInv hs h.1 ψ.2) (fun v hv => ?_) fun γ l hq => ?_
  · have m : v ∈ adelicUnipotentRadical K (Fin n) fun a => if a ≤ c then 1 else 0 :=
      mem_adelicRadical_iff.2 fun a b e => hv a b (by rw [hw, hw]; exact sub_le_sub_right e 1)
    exact ⟨⟨v, mem_normOneSubgroup.2 (by rw [adelicDet_eq_one_of_mem_unipotentRadical m, ideleNorm_one₂])⟩, m, fun u _ g => by simp [mul_assoc]⟩
  · refine ⟨⟨_, rat_mem γ⟩, ⟨γ, rfl⟩, fun u hu => rad_conj (par hq) (par hq.inv) hu, fun u hu => ?_, fun u hu g => ?_⟩
    · have := rad_conj (x := γ⁻¹) (par hq.inv) (par hq) hu
      rwa [map_inv, inv_inv] at this
    · refine (rational_invariant_of_closedInv hs h.1 ψ.2 ⟨_, rat_mem γ⟩⁻¹ (inv_mem ⟨γ, rfl⟩) _).symm.trans ?_
      simp [mul_assoc]
end UnitaryTraceComparison.ConstantTermAnalysis.C
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
open LocalHarmonicAnalysis.Jac
theorem J_rel {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) [FiniteDimensional ℂ W] (y : ℕ → V)
    (h : ∀ k, y k ∈ W) : ∃ (S : Finset ℕ) (w : ℕ → ℂ), (∃ k ∈ S, w k ≠ 0) ∧ ∑ k ∈ S, w k • y k = 0 := by
  have : ¬ LinearIndependent ℂ fun k => (⟨y k, h k⟩ : W) := fun l => by
    have := l.finite
    exact not_finite ℕ
  obtain ⟨S, w, a, b⟩ := not_linearIndependent_iff.1 this
  exact ⟨S, w, b, by simpa using congrArg Subtype.val a⟩
theorem tJ1 : JacquetSphericalCentreFinite := by
  intro K _ _ n v σ y c hσ hy
  set μ : Fin n → ℤ := fun a => if a ≤ c then 1 else 0
  have hz : zc v c = tG v μ := Units.ext rfl
  have hc := SymplecticTransfer.principalCongruenceSubgroupGL_compact (v := v) (ι := Fin n) 1
  obtain ⟨W, _, hW⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v σ.π hσ.1 hσ.2).2 _ (SymplecticTransfer.principalCongruenceSubgroupGL_open 1)
  obtain ⟨S, w, a, b⟩ := J_rel W (fun k => ej hσ.1 hc (σ.π (zc v c ^ k) y)) fun k => hW _ (ej_mem_fx _ _ _)
  refine ⟨S, w, a, fun Λ hΛ => ?_⟩
  have key : ∀ k : ℕ, ∀ p ∈ weightParabolicGL v (-μ), p ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) 1 →
      σ.π p (σ.π (zc v c ^ k) y) = σ.π (zc v c ^ k) y := fun k => by
    induction k with
    | zero => intro p _ hp; simpa using hy p (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 hp)
    | succ k ih =>
      intro p h1 h2
      have t : tG v (-μ) ∈ weightParabolicGL v (-μ) := (tG_mem_levGL (ν := -μ)).1
      have := ih (tG v (-μ) * p * (tG v (-μ))⁻¹) (mul_mem (mul_mem t h1) (inv_mem t))
        ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos).2 (by rw [uniformizerTorus_conj_val]; exact SymplecticTransfer.LB.cong_torusConj_of_eq_zero h2.1 h1))
      rw [pow_succ', map_mul, Module.End.mul_apply]
      conv_rhs => rw [← this]
      simp only [← Module.End.mul_apply, ← map_mul, tG_map_neg, hz]
      congr 2; group
  have e : ∀ k : ℕ, Λ (ej hσ.1 hc (σ.π (zc v c ^ k) y)) = Λ (σ.π (zc v c ^ k) y) := fun k => by
    rw [← sub_eq_zero, ← map_sub]
    refine SymplecticTransfer.LB.coinvariantsKer_le₂ (S := LinearMap.ker Λ) (A := SymplecticTransfer.unipotentRadicalGL μ _ ⊓ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) 1) (fun a ha ξ => ?_)
      (ej_sub_mem_cv_of_orbit_subset hσ.1 hc inf_le_right _ fun j hj => ?_)
    · rw [LinearMap.mem_ker, map_sub, hΛ a ha.1, sub_self]
    · obtain ⟨u, h1, h2, h3⟩ := iwahori one_pos μ hj
      refine ⟨u⁻¹, Subgroup.mem_inf.2 ⟨inv_mem h1, inv_mem h2⟩, ?_⟩
      conv_rhs => rw [← key k _ h3 (mul_mem h2 hj)]
      rw [map_mul, Module.End.mul_apply, pi_inv]
  simpa only [map_sum, map_smul, e, smul_eq_mul, map_zero] using congrArg Λ b
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
open LocalHarmonicAnalysis.Jac Gl
theorem J_factor {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C]
    [Module ℂ C] (T : A →ₗ[ℂ] B) (T' : A →ₗ[ℂ] C) (h : LinearMap.ker T ≤ LinearMap.ker T') :
    ∃ Φ : B →ₗ[ℂ] C, ∀ a, Φ (T a) = T' a := by
  obtain ⟨Φ, e⟩ := LinearMap.exists_extend (((LinearMap.ker T).liftQ T' h).comp T.quotKerEquivRange.symm.toLinearMap)
  refine ⟨Φ, fun a => ?_⟩
  have := LinearMap.congr_fun e (T.quotKerEquivRange (Submodule.Quotient.mk a))
  simpa using this
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} [AddCommGroup X]
  [Module ℂ X]
theorem subquotient_of_average_eigenvector (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {P : Submodule ℂ (G → X)} (hP : SymplecticTransfer.IsRightInvariantSpace P)
    (sP : ∀ f ∈ P, SymplecticTransfer.FSmooth f) {f} (hf : f ∈ P) (fK : ∀ k ∈ K, rt k f = f) (L : X →ₗ[ℂ] ℂ) {t : G → ℂ}
    (ht : ∀ g, av K g (fun x => L (f x)) = t g) {σ : Rp G} (h' : σ.Good) {y'} (y0' : y' ≠ 0)
    (hy' : ∀ u ∈ K, σ.π u y' = y') (ht' : ∀ g, av K g (fun x => σ.π x y') = t g • y') : AutomorphicComparison.IsSubquotientRep P σ := by
  let π := sub (AutomorphicComparison.rtR G X) P hP
  have hs : SymplecticTransfer.Smooth π := fun x => by
    rw [show {h | π h x = x} = {h | rt h x.1 = x.1} from Set.ext fun g => Subtype.ext_iff]
    exact sP x.1 x.2
  let y : P := ⟨f, hf⟩
  have hy : ∀ u ∈ K, π u y = y := fun u hu => Subtype.ext (fK u hu)
  let L' : P →ₗ[ℂ] ℂ := L ∘ₗ LinearMap.proj 1 ∘ₗ P.subtype
  let T := Finsupp.linearCombination ℂ fun g => π g y
  let T' := Finsupp.linearCombination ℂ fun g => σ.π g y'
  have eq : ∀ (σ : Rp G) (z : σ.Y) g c, Finsupp.linearCombination ℂ (fun g => σ.π g z) (c.mapDomain (g * ·)) =
      σ.π g (Finsupp.linearCombination ℂ (fun g => σ.π g z) c) := fun σ z g c => by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    congr 2; ext x; simp
  have e1 : ∀ g c, T (c.mapDomain (g * ·)) = π g (T c) := eq ⟨P, π⟩ y
  have e2 : ∀ g c, T' (c.mapDomain (g * ·)) = σ.π g (T' c) := eq σ y'
  have a1 : ∀ g, L' (ej hs hc (π g y)) = t g := fun g => by
    rw [← invariant_map_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g) _ (fun u hu x => ej_apply_translate hs hc hu x) hy,
      ej_eq_self_of_mem_fx hs hc fun u hu => doubleCosetAverage_fixed (finite_doubleCoset_of_compact_open ho hc g) hy hu, linearMap_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g), ← ht]
    congr 1; ext x; exact congrArg (fun z => L (f z)) (one_mul x)
  have a2 : ∀ g, ej h'.1 hc (σ.π g y') = t g • y' := fun g => by
    rw [← invariant_map_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g) _ (fun u hu x => ej_apply_translate h'.1 hc hu x) hy', ht', map_smul, ej_eq_self_of_mem_fx h'.1 hc hy']
  have b1 : ∀ c, L' (ej hs hc (T c)) = Finsupp.linearCombination ℂ t c := fun c => by
    simp [T, Finsupp.linearCombination_apply, Finsupp.sum, a1]
  have b2 : ∀ c, ej h'.1 hc (T' c) = Finsupp.linearCombination ℂ t c • y' := fun c => by
    simp [T', Finsupp.linearCombination_apply, Finsupp.sum, a2, Finset.sum_smul, smul_smul]
  have ker : LinearMap.ker (P.subtype ∘ₗ T) ≤ LinearMap.ker T' := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ P.ker_subtype]
    rcases h'.2.2 ((LinearMap.ker T).map T') (by
      rintro g _ ⟨c, hc, rfl⟩
      exact ⟨c.mapDomain (g * ·), by
        change T _ = 0
        rw [e1]; exact (congrArg _ hc).trans (map_zero _), e2 g c⟩) with z | z
    · exact fun c hc0 => (Submodule.eq_bot_iff _).1 z _ ⟨c, hc0, rfl⟩
    · obtain ⟨d, d0, d1⟩ : y' ∈ (LinearMap.ker T).map T' := z ▸ trivial
      have a := b1 d
      have b := b2 d
      rw [show T d = 0 from d0, map_zero, map_zero] at a
      rw [d1, ej_eq_self_of_mem_fx h'.1 hc hy', ← a, zero_smul] at b
      exact absurd b y0'
  obtain ⟨Φ, hΦ⟩ := J_factor _ _ ker
  refine ⟨LinearMap.range (P.subtype ∘ₗ T), ?_, ?_, Φ, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; exact (T c).2
  · rintro g _ ⟨c, rfl⟩; exact ⟨_, congrArg Subtype.val (e1 g c)⟩
  · refine (h'.2.2 _ ?_).resolve_left fun z => y0' ((Submodule.eq_bot_iff _).1 z _ ?_)
    · rintro g _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨_, ⟨c.mapDomain (g * ·), rfl⟩, by rw [hΦ, hΦ, e2]⟩
    · exact ⟨_, ⟨Finsupp.single 1 1, rfl⟩, by rw [hΦ]; simp [T']⟩
  · rintro g _ ⟨c, rfl⟩
    rw [hΦ, ← e2, ← hΦ]
    exact congrArg Φ (congrArg Subtype.val (e1 g c)).symm
theorem J_fun (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {σ : Rp G} (h' : σ.Good) {y} (y0 : y ≠ 0)
    (hy : ∀ u ∈ K, σ.π u y = y) {t : G → ℂ} (ht : ∀ g, av K g (fun x => σ.π x y) = t g • y) :
    ∃ L : σ.Y →ₗ[ℂ] ℂ, ∀ g, L (σ.π g y) = t g := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ y0
  refine ⟨l ∘ₗ ej h'.1 hc, fun g => ?_⟩
  rw [LinearMap.comp_apply, ← invariant_map_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g) _ (fun u hu x => ej_apply_translate h'.1 hc hu x) hy, ht, map_smul,
    ej_eq_self_of_mem_fx h'.1 hc hy, map_smul, hl, smul_eq_mul, mul_one]
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
open SymplecticTransfer (mem_integralGLSubgroup)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {β : Blocks n}
theorem exists_block_iwasawa_decomposition (β : Blocks n) (g : GLv (Fin n) v) : ∃ l p, β.HasLeviComponent l p ∧ ∃ k ∈ IntegralGLSubgroup v (Fin n), g = p * k := by
  obtain ⟨p, k, a, b, c⟩ := LocalHarmonicAnalysis.Jac.iwasawa_parabolicGL β.wt g
  obtain ⟨l, h⟩ := Blocks.exists_hasLeviComponent (β := β) (p := p) fun i j h => a i j (by
    rw [Fin.lt_def] at h; simp only [Blocks.wt]; omega)
  exact ⟨l, p, h, k, b, c⟩
theorem J_lev {l p} (h : β.HasLeviComponent l p) (hp : p ∈ IntegralGLSubgroup v (Fin n)) (i) : l i ∈ IntegralGLSubgroup v (β.B i) :=
  mem_integralGLSubgroup.2 ⟨fun a b => h.2 i a b ▸ (mem_integralGLSubgroup.1 hp).1 _ _, fun a b => by
    have := (mem_integralGLSubgroup.1 hp).2 a.1 b.1
    rwa [h.inv.2 i a b] at this⟩
theorem reindex_mem_integralGL {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') {k : GLv ι v}
    (h : k ∈ IntegralGLSubgroup v ι) : rx e k ∈ IntegralGLSubgroup v ι' :=
  mem_integralGLSubgroup.2 ⟨fun _ _ => (mem_integralGLSubgroup.1 h).1 _ _, fun _ _ => (mem_integralGLSubgroup.1 h).2 _ _⟩
theorem det_reindex_gl {A ι ι' : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (k : GL ι A) : (rx e k).val.det = k.val.det := Matrix.det_reindex_self e k.val
theorem reindex_symm_reindex_gl {A ι ι' : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (k : GL ι A) : rx e.symm (rx e k) = k := Units.ext (Matrix.ext fun a b => by
  change k.val (e.symm (e a)) (e.symm (e b)) = _
  simp)
theorem J_sph (π : ∀ i, Rp (GLv (β.B i) v)) (y : ∀ i, (π i).Y) (hy : ∀ i, ∀ k ∈ IntegralGLSubgroup v _, (π i).π k (y i) = y i)
    (z : Fin β.r → ℂ) : ∃ f ∈ SymplecticTransfer.Ind β (fun x : AdelicSymplecticBasics.Fv K v => ‖x‖)
      (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f = f) ∧
      ∀ l p, β.HasLeviComponent l p → ∀ k ∈ IntegralGLSubgroup v (Fin n), f (p * k) =
        (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + β.rho i)) • ⨂ₜ[ℂ] i, (π i).π (l i) (y i) := by
  choose L p h k hk e using exists_block_iwasawa_decomposition (v := v) β
  let Φ : (∀ i, GLv (β.B i) v) → ⨂[ℂ] i, (π i).Y := fun l =>
    (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + β.rho i)) • ⨂ₜ[ℂ] i, (π i).π (l i) (y i)
  have mul : ∀ l l', Φ (l * l') = (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + β.rho i)) •
      PiTensorProduct.map (fun i => (π i).π (l i)) (Φ l') := fun l l' => by
    simp only [Φ, map_smul, PiTensorProduct.map_tprod, Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul, map_mul,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), smul_smul,
      Finset.prod_mul_distrib, Module.End.mul_apply]
  have key : ∀ l q, β.HasLeviComponent l q → ∀ κ ∈ IntegralGLSubgroup v (Fin n), Φ (L (q * κ)) = Φ l := fun l q hq κ hκ => by
    have m : q⁻¹ * p (q * κ) ∈ IntegralGLSubgroup v (Fin n) := by
      have : q⁻¹ * p (q * κ) = κ * (k (q * κ))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, ← e]
      rw [this]; exact mul_mem hκ (inv_mem (hk _))
    have m' := J_lev (hq.inv.mul (h _)) m
    have : Φ (l⁻¹ * L (q * κ)) = Φ 1 := by
      simp only [Φ, fun i => hy i _ (m' i), fun i => SymplecticTransfer.norm_det_integralGLSubgroup (m' i)]
      simp
    rw [← mul_inv_cancel_left l (L (q * κ)), mul, this, ← mul, mul_one]
  have fK : ∀ κ ∈ IntegralGLSubgroup v (Fin n), rt κ (fun g => Φ (L g)) = fun g => Φ (L g) := fun κ hκ => funext fun g => by
    change Φ (L (g * κ)) = _
    rw [← key _ _ (h g) _ (mul_mem (hk g) hκ), ← mul_assoc, ← e]
  refine ⟨fun g => Φ (L g), ⟨SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨_, SymplecticTransfer.integralGLSubgroup_open, fK⟩, fun l q g hq => ?_⟩, fK, key⟩
  change Φ (L (q * g)) = _
  rw [← mul, ← key _ _ (hq.mul (h g)) _ (hk g), mul_assoc, ← e]
end
theorem tJ2 : SphericalSubquotientOfInduced := by
  intro K _ _ n v β
  choose L p h k hk e using exists_block_iwasawa_decomposition (v := v) β
  refine ⟨fun g j => rx (eB β j).toEquiv (L g j), fun g => ⟨_, Blocks.hasLeviComponent_iff_mul_inv_mem.1 (h g), _, hk g, ?_⟩, ?_⟩
  · have : leviBlockDiagonal β _ (fun j => rx (eB β j).toEquiv (L g j)) = β.levi (L g) :=
      congrArg β.levi (funext fun j => reindex_symm_reindex_gl _ _)
    rw [this, inv_mul_cancel_right, ← e]
  intro σ y₀ t ρ y c z hσ h0 hρ ht
  obtain ⟨f, f1, f2, f3⟩ := J_sph (fun j => AutomorphicRepresentationsGL.reidx (eB β j).toEquiv (ρ j)) y
    (fun j κ hκ => (hρ j).2.2.1 _ (reindex_mem_integralGL _ hκ)) z
  choose Λ hΛ using fun j => J_fun SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (hρ j).1 (hρ j).2.1 (hρ j).2.2.1 (hρ j).2.2.2
  refine subquotient_of_average_eigenvector SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact (fun g φ hφ => SymplecticTransfer.mem_span_Ind.2 (SymplecticTransfer.Ind.rt (SymplecticTransfer.mem_span_Ind.1 hφ) g))
    (fun φ hφ => (SymplecticTransfer.mem_span_Ind.1 hφ).1) (SymplecticTransfer.mem_span_Ind.2 f1) f2
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap Λ)) (fun g => ?_) hσ h0.1 h0.2.1 h0.2.2
  rw [← ht]
  congr 1; ext x
  conv_lhs => rw [e x, f3 _ _ (h x) _ (hk x), map_smul, PiTensorProduct.lift.tprod]
  simp only [det_reindex_gl, Finset.prod_mul_distrib, ← hΛ, smul_eq_mul]
  rw [mul_comm]; rfl
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section
open scoped Topology Classical InnerProductSpace ComplexConjugate
open MeasureTheory Filter
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CuspidalHeckePairing
theorem inner_apply_eq_heckeEigenvalue_mul {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E ≃ₗᵢ[ℂ] E)) {U : Subgroup G} (hf : ∀ g, (dc U g).Finite) {ψ : E} (h0 : ψ ≠ 0)
    (hψ : ∀ u ∈ U, ρ u ψ = ψ) {t : G → ℂ} (ht : ∀ g, av U g (fun x => ρ x ψ) = t g • ψ) {a : E}
    (ha : ∀ u ∈ U, ρ u a = a) (g : G) : ⟪ψ, ρ g a⟫_ℂ = t g * ⟪ψ, a⟫_ℂ := by
  have adj : ∀ g x y, ⟪x, ρ g y⟫_ℂ = ⟪ρ g⁻¹ x, y⟫_ℂ := fun g x y => by
    rw [← (ρ g).inner_map_map (ρ g⁻¹ x), show ρ g (ρ g⁻¹ x) = ρ (g * g⁻¹) x by rw [map_mul]; rfl]; simp
  let R : Representation ℂ G E := ⟨⟨fun g => (ρ g).toLinearEquiv.toLinearMap, by rw [map_one]; rfl⟩, fun a b => by
    simp only [map_mul]; rfl⟩
  have k : ∀ a, (∀ u ∈ U, ρ u a = a) → ∀ g, ⟪a, ρ g ψ⟫_ℂ = t g * ⟪a, ψ⟫_ℂ := fun a ha g => by
    have := Gl.invariant_map_doubleCosetAverage (ρ := R) (hf g) (innerₛₗ ℂ a) (fun u hu x => by
      show ⟪a, ρ u x⟫_ℂ = ⟪a, x⟫_ℂ
      rw [adj, ha _ (inv_mem hu)]) hψ
    refine this.symm.trans ?_
    show ⟪a, av U g (fun x => ρ x ψ)⟫_ℂ = _
    rw [ht, inner_smul_right]
  have e : conj (t g⁻¹) = t g := by
    have h1 := k ψ hψ g
    rw [adj, ← inner_conj_symm, k ψ hψ, map_mul, inner_conj_symm] at h1
    exact mul_right_cancel₀ (inner_self_ne_zero.2 h0) h1
  rw [adj, ← inner_conj_symm, k a ha, map_mul, inner_conj_symm, e]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)}
def ip (μ : Measure H) (D : Set H) (A ψ : H → ℂ) : ℂ := ∫ y in D, A y * conj (ψ y) ∂μ
variable (hD : IsFundamentalDomain Γ D μ)
include hD
theorem innerProduct_eq_inner_completion (A ψ : C2S Γ μ D 𝒩) :
    ip μ D A.1 ψ.1 = ⟪jH (cuspidalL2Space_closed_invariant hD) ψ, jH (cuspidalL2Space_closed_invariant hD) A⟫_ℂ := by
  rw [inner_hilbertEmbedding]
  exact integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ψ).mono fun y hy => by simp only [hy])
theorem hecke {G : Type} [Group G] (p : G →* H) {U : Subgroup G} (hf : ∀ g, (dc U g).Finite) {ψ : H → ℂ}
    (c : ψ ∈ C2 Γ 𝒩 μ D) (h0 : ψ ≠ 0) (hψ : ∀ u ∈ U, rt (p u) ψ = ψ) {t : G → ℂ}
    (ht : ∀ g, av U g (fun x => rt (p x) ψ) = t g • ψ) {A : H → ℂ} (cA : A ∈ C2 Γ 𝒩 μ D)
    (ha : ∀ u ∈ U, rt (p u) A = A) (g : G) : ip μ D (rt (p g) A) ψ = t g * ip μ D A ψ := by
  have hW := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have fx : ∀ (φ : C2S Γ μ D 𝒩), (∀ u ∈ U, rt (p u) φ.1 = φ.1) → ∀ u ∈ U,
      ((hsρ hW hD).comp p) u (jH hW φ) = jH hW φ := fun φ h u hu =>
    (π0_j hW hD _ φ).trans (congrArg _ (Subtype.ext (h u hu)))
  have := inner_apply_eq_heckeEigenvalue_mul ((hsρ hW hD).comp p) hf (ψ := jH hW ⟨ψ, c⟩) (t := t)
    (fun e => h0 (congrArg Subtype.val (hilbertEmbedding_injective hW hD (e.trans (map_zero _).symm)))) (fx _ hψ) (fun g => by
      have e : av U g (fun x => rtL hW (p x) ⟨ψ, c⟩) = t g • ⟨ψ, c⟩ :=
        Subtype.ext ((Gl.linearMap_doubleCosetAverage (hf g) (C2S Γ μ D 𝒩).subtype fun x => rtL hW (p x) ⟨ψ, c⟩).trans (ht g))
      rw [← map_smul, ← e, Gl.linearMap_doubleCosetAverage (hf g)]
      exact congrArg _ (funext fun x => π0_j hW hD _ _)) (fx ⟨A, cA⟩ ha) g
  rw [← innerProduct_eq_inner_completion hD] at this
  refine .trans ?_ this
  exact (innerProduct_eq_inner_completion hD (rtL hW (p g) ⟨A, cA⟩) ⟨ψ, c⟩).trans (congrArg _ (π0_j hW hD _ _).symm)
theorem ex_fix (sp : SpecAbs Γ 𝒩 μ D) {A : H → ℂ} (cA : A ∈ C2 Γ 𝒩 μ D) (h0 : A ≠ 0) (J : Subgroup H)
    (hJ : IsCompact (J : Set H)) (ha : ∀ u ∈ J, rt u A = A) :
    ∃ σ, CuspRep Γ 𝒩 μ D σ ∧ ∃ ψ ∈ σ, ip μ D A ψ ≠ 0 ∧ ∀ u ∈ J, rt u ψ = ψ := by
  have hW := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have := mt (sp A cA) h0
  push Not at this
  obtain ⟨σ, hσ, φ, hφ, ne⟩ := this
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let ν : Measure J := Measure.haarMeasure ⊤
  have p1 : IsProbabilityMeasure ν := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts J))⟩
  obtain ⟨m, -⟩ := integral_smul_rep_jH_eq_jH_conv hσ.1 hD ν (j := Subtype.val) (α := fun _ => 1) continuous_subtype_val continuous_const
    (.of_compactSpace _) ⟨φ, hφ⟩
  obtain ⟨m', e⟩ := integral_smul_rep_jH_eq_jH_conv hW hD ν (j := Subtype.val) (α := fun _ => 1) continuous_subtype_val continuous_const
    (.of_compactSpace _) ⟨φ, hσ.1.1 hφ⟩
  refine ⟨σ, hσ, _, m, ?_, fun u hu => funext fun g => ?_⟩
  · have k : ∀ x : J, ⟪jH hW ⟨A, cA⟩, (1 : ℂ) • π0 hW x.1 (jH hW ⟨φ, hσ.1.1 hφ⟩)⟫_ℂ =
        ⟪jH hW ⟨A, cA⟩, jH hW ⟨φ, hσ.1.1 hφ⟩⟫_ℂ := fun x => by
      rw [one_smul, ← (hsρ hW hD x.1).inner_map_map (jH hW ⟨A, cA⟩) (jH hW ⟨φ, hσ.1.1 hφ⟩)]
      congr 1
      exact ((π0_j hW hD x.1 ⟨A, cA⟩).trans (congrArg (jH hW) (Subtype.ext (a2 := ⟨A, cA⟩) (ha _ x.2)))).symm
    rw [innerProduct_eq_inner_completion hD ⟨A, cA⟩ ⟨_, m'⟩, ← e, ← inner_conj_symm, ← integral_inner (integrable_smul_rep_apply hW hD ν continuous_subtype_val
      continuous_const (.of_compactSpace _) _)]
    simp only [k]
    rw [integral_const, probReal_univ, one_smul, inner_conj_symm, ← innerProduct_eq_inner_completion hD]
    exact ne
  · simp only [rt, WhittakerL2Bounds.conv, mul_assoc]
    exact integral_mul_left_eq_self (μ := ν) (fun x : J => 1 * φ (g * x.1)) ⟨u, hu⟩
end UnitaryTraceComparison.CuspidalHeckePairing
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen abI adelicDet)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG IsNormOneEmbedding KD adK ArchimedeanCompletionProduct pF ComapUnipotentRadical)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
variable {n : ℕ} {β : Blocks n} {K : Type} [Field K] [NumberField K]
abbrev j1 (K : Type) [Field K] [NumberField K] (n : ℕ) : G1 K (Fin n) →* GL (Fin n) (AdeleRingProduct K) :=
  jG.comp (G1 K (Fin n)).subtype
theorem hd (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) (n : ℕ) : IsNormOneEmbedding (adK χ) (j1 K n) (Γ1 K (Fin n)) := by
  have ld : ∀ g : GA K (Fin n), (adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ G1 K (Fin n) := fun g => by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, AutomorphicRepresentationsGL.mem_normOneSubgroup]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0 ↔ _
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (AutomorphicRepresentationsGL.ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  exact ⟨isClosedEmbedding_jG.comp AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
      fun h => ⟨⟨LocalHarmonicAnalysis.FlathNumberField.tG g, (ld _).1 (by rwa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])⟩, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g⟩⟩, fun h => AutomorphicRepresentationsGL.mem_Γ1.trans
      (exists_congr fun γ => isClosedEmbedding_jG.injective.eq_iff.symm)⟩
theorem maximalUnipotentRadical_mem (c : Fin n) (hc : ∃ b, c < b) : ComapUnipotentRadical (j1 K n) c ∈ 𝒩 K (Fin n) := by
  refine ⟨c, hc, Subgroup.ext fun u => ?_⟩
  rw [Subgroup.mem_comap, SymplecticTransfer.mem_unipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩,
    fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem siegel_decomposition_fin_block_gap (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m) :
    ∃ (ω Ω : Set (GL (Fin m) (AdeleRingProduct K))) (d : ℝ), IsCompact ω ∧
    IsCompact Ω ∧ (∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) ∧ ∀ g : G1 K (Fin m), ∃ γ ∈ Γ1 K (Fin m), ∃ υ ∈ ω, ∃ k ∈ Ω, ∃ τ s,
      j1 K m (γ * g) = υ * LocalHarmonicAnalysis.FlathNumberField.aT τ * k ∧ 0 ≤ s ∧
      (s = 0 ∨ ∃ c0 : Fin m, (∃ b, c0 < b) ∧ ∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) ∧ ∀ a, |τ a| ≤ d + m * s := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [Fintype.card_fin] using siegel_decomposition_block_gap (hd χ m) ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
theorem near_K {W : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))} (hW : W ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, ∀ k ∈ IntegralGLSubgroup v (Fin n), (finitePlaceEmbeddingGL v k).2 ∈ W := by
  obtain ⟨T, hT⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact
    (V := fun T : Finset (Pl K) => {g | g ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) ∧ ∀ v ∈ T, AutomorphicRepresentationsGL.Loc.cp v g = 1})
    (directed_of_isDirected_le fun p q (h : p ≤ q) x hx => ⟨hx.1, fun v hv => hx.2 v (h hv)⟩)
    (fun T => AutomorphicRepresentationsGL.Loc.Kf_compact.inter_right (by
      show IsClosed {g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) | ∀ v ∈ T, AutomorphicRepresentationsGL.Loc.cp v g = 1}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v) continuous_const))
    (U := W) fun x hx => by
      obtain rfl : x = 1 := AutomorphicRepresentationsGL.Loc.gl_ext fun v => by
        rw [map_one]; exact (Set.mem_iInter.1 hx {v}).2 v (Finset.mem_singleton_self v)
      exact hW
  filter_upwards [T.finite_toSet.eventually_cofinite_notMem] with v hv k hk
  refine hT ⟨AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => ?_, fun w hw => AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ (by rintro rfl; exact hv hw) _⟩
  by_cases e : w = v
  · subst e; rwa [AutomorphicRepresentationsGL.Loc.cp_jF_snd]
  · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _
def L1 (β : Blocks n) (A : Type) [CommRing A] (j : Fin β.r) : GL (Fin (mB β j)) A →* GL (Fin n) A :=
  (leviBlockDiagonal β A).comp (MonoidHom.mulSingle (fun i => GL (Fin (mB β i)) A) j)
theorem L1_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (j : Fin β.r) (g : GL (Fin (mB β j)) A) :
    GeneralLinearGroup.map f (L1 β A j g) = L1 β A' j (GeneralLinearGroup.map f g) :=
  (leviBlockDiagonal_map f _).trans (congrArg _ (single_map (fun i => GeneralLinearGroup.map (n := Fin (mB β i)) f) j g))
section
variable {R B : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R] [FiniteDimensional ℝ R] [Nontrivial R]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
theorem leviBlockDiagonal_torus (τ : ∀ j, Fin (mB β j) → ℝ) : leviBlockDiagonal β (R × B) (fun j => LocalHarmonicAnalysis.FlathNumberField.aT (τ j)) =
    LocalHarmonicAnalysis.FlathNumberField.aT fun a => τ (β.blk a) (eB β _ ⟨a, rfl⟩) := by
  unfold LocalHarmonicAnalysis.FlathNumberField.aT
  exact leviBlockDiagonal_diagonalUnits (A := R × B) (β := β) fun i c => LocalHarmonicAnalysis.FlathNumberField.eU (R := R) (B := B) (τ i c)
theorem d1_ent {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (R × B)) (a b : ι) :
    ‖(g.val a b).1 - ((1 : GL ι (R × B)).val a b).1‖ ≤ LocalHarmonicAnalysis.FlathNumberField.d1 g := by
  have h : ∀ M N : ι → ι → R, ‖M a b - N a b‖ ≤ ‖M - N‖ := fun M N =>
    (norm_le_pi_norm ((M - N) a) b).trans (norm_le_pi_norm (M - N) a)
  exact h (LocalHarmonicAnalysis.FlathNumberField.matL g) (LocalHarmonicAnalysis.FlathNumberField.matL (1 : GL ι (R × B)))
theorem d1_le {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι (R × B)} {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ a b, ‖(g.val a b).1 - ((1 : GL ι (R × B)).val a b).1‖ ≤ c) : LocalHarmonicAnalysis.FlathNumberField.d1 g ≤ c :=
  (pi_norm_le_iff_of_nonneg c0).2 fun a => (pi_norm_le_iff_of_nonneg c0).2 (h a)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem L1_d1 (j : Fin β.r) (g : GL (Fin (mB β j)) (R × B)) : LocalHarmonicAnalysis.FlathNumberField.d1 (L1 β _ j g) ≤ LocalHarmonicAnalysis.FlathNumberField.d1 g := by
  have c0 : 0 ≤ LocalHarmonicAnalysis.FlathNumberField.d1 g := norm_nonneg _
  refine d1_le c0 fun a b => ?_
  rw [← map_one (leviBlockDiagonal β (R × B)), L1, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, leviBlockDiagonal_val, leviBlockDiagonal_val]
  split_ifs with h
  · by_cases e : β.blk a = j
    · subst e
      rw [Pi.mulSingle_eq_same, Pi.one_apply]
      exact d1_ent g _ _
    · rw [Pi.mulSingle_eq_of_ne e, Pi.one_apply, sub_self, norm_zero]; exact c0
  · rw [sub_self, norm_zero]; exact c0
end
theorem lev_sieg {x : AdelicLeviGroup K (mB β)} {y : ∀ j, G1 K (Fin (mB β j))} {t : Fin β.r → ℝ} 
    {υ k : ∀ j, GL (Fin (mB β j)) (AdeleRingProduct K)} {τ : ∀ j, Fin (mB β j) → ℝ}
    (ex : ∀ i, x i = (y i).1 * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (t i))) (e : ∀ i, j1 K _ (y i) = υ i * LocalHarmonicAnalysis.FlathNumberField.aT (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (τ i) * k i) :
    adelicLeviBlockDiagonal β x = adelicPointsHom (leviBlockDiagonal β (AdeleRingProduct K) υ) * aA (fun a => τ (β.blk a) (eB β _ ⟨a, rfl⟩) + t (β.blk a)) * adelicPointsHom (leviBlockDiagonal β (AdeleRingProduct K) k) := by
  apply isClosedEmbedding_jG.injective
  rw [jG_levA_eq_levR, map_mul, map_mul, aA, jG_adelicPointsHom, jG_adelicPointsHom, jG_adelicPointsHom]
  rw [← leviBlockDiagonal_torus (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (β := β) fun i c => τ i c + t i, ← map_mul, ← map_mul]
  refine congrArg _ (funext fun i => ?_)
  have c : ∀ g : GL (Fin (mB β i)) (AdeleRingProduct K), g * (LocalHarmonicAnalysis.FlathNumberField.aT (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) fun _ => t i) =
      (LocalHarmonicAnalysis.FlathNumberField.aT (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) fun _ => t i) * g := fun g => by
    rw [← embedding_real_scalar_eq_torus_const, ← jG_adelicPointsHom g, ← map_mul, ← map_mul, AutomorphicRepresentationsGL.adelicScalar_comm]
  have a := LocalHarmonicAnalysis.FlathNumberField.aT_add (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (τ i) fun _ => t i
  rw [ex, map_mul, embedding_real_scalar_eq_torus_const, show jG (y i).1 = _ from e i, mul_assoc, c, ← mul_assoc, mul_assoc (υ i), ← a]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem tB : SmoothedCuspidalBounded := fun K _ _ n β μ hn _ U hU => by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨a, ka, ac, as, a0, a1, aU, aw⟩ := (hd χ n).bump hU
  refine ⟨a, ac, as, a0, a1, aU, ?_, fun Φ hI hG hC R => ?_⟩
  · have c : Continuous fun g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => jG ((1, g) : GA K (Fin n)) :=
      isClosedEmbedding_jG.continuous.comp (by fun_prop)
    filter_upwards [near_K ((c.tendsto' 1 1 (map_one jG)).eventually aw)] with v hv Φ k hk
    funext g
    let y : G1 K (Fin n) := ⟨finitePlaceEmbeddingGL v k, jF_mem_G1_of_norm_det_eq_one (SymplecticTransfer.norm_det_integralGLSubgroup hk)⟩
    have h1 := hv k hk (pI_fin _) y
    show ∫ x, (a x : ℂ) * Φ (g * y.1 * x.1) ∂μ = ∫ x, (a x : ℂ) * Φ (g * x.1) ∂μ
    rw [← integral_mul_left_eq_self _ y⁻¹]
    simp only [h1 _ rfl, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
  choose ω Ω d hω hΩ hU' hS using fun j => siegel_decomposition_fin_block_gap K (blockSize_pos (β := β) j)
  choose K2 hK2 hdec using fun j => decay (hd χ (mB β j)) μ ka aw (leviBlockEmbeddingNormOne β j) (leviBlockEmbeddingNormOne_continuous j) (L1 β (AdeleRingProduct K) j)
    (leviBlockDiagonal_continuous.comp (continuous_mulSingle (A := fun i => GL (Fin (mB β i)) (AdeleRingProduct K)) j))
    (fun g => (jG_levA_eq_levR β _).trans (congrArg _ (single_map (fun i => jG (ι := Fin (mB β i))) j g.1))) (L1_d1 j)
    (fun g h => (L1_map _ j g).trans (by rw [show GeneralLinearGroup.map _ g = 1 from h, map_one]))
    (fun g h => (L1_map _ j g).trans (by rw [show GeneralLinearGroup.map _ g = 1 from h, map_one]))
    (hω j) (hΩ j) (hU' j)
  have cc := (adelicPointsHom_continuous (K := K)).comp (leviBlockDiagonal_continuous (β := β))
  obtain ⟨C, p, hC'⟩ := hG _ _ _ (isCompact_iUnion hK2) ((isCompact_univ_pi hω).image cc)
    ((isCompact_univ_pi hΩ).image cc)
  choose b b0 hb using fun j => hdec j (n * p)
  obtain ⟨d0, hd0⟩ := (Set.finite_range d).bddAbove
  obtain ⟨b1, hb1⟩ := (Set.finite_range b).bddAbove
  refine ⟨|b1| * (|C| * Real.exp (|d0| + |R|) ^ p), fun x hx => ?_⟩
  choose γ hγ υ hυ k hk τ s e s0 gap bd using fun j => hS j (AutomorphicRepresentationsGL.pj (x j))
  choose l hl using fun j => AutomorphicRepresentationsGL.mem_Γ1.1 (hγ j)
  have : Nonempty (Fin β.r) := ⟨β.blk ⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max s
  set x' : AdelicLeviGroup K (mB β) := (fun j => rationalToAdelicGL₄ K _ (l j)) * x with hx'
  have ex : ∀ i, x' i = (γ i * AutomorphicRepresentationsGL.pj (x i)).1 * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (AutomorphicRepresentationsGL.tG (x i))) := fun i => by
    rw [Subgroup.coe_mul, mul_assoc, ← AutomorphicRepresentationsGL.adelicScalar_comm, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj, ← hl]; rfl
  set w : AdelicLeviGroup K (mB β) := Function.update x' j (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (AutomorphicRepresentationsGL.tG (x j)))) with hw
  have wc : ∀ y, w * Pi.mulSingle j y = Pi.mulSingle j y * w := fun y => funext fun i => by
    by_cases h : i = j
    · subst h; simp [hw, AutomorphicRepresentationsGL.adelicScalar_comm]
    · simp [h]
  have we : w * Pi.mulSingle j (γ j * AutomorphicRepresentationsGL.pj (x j)).1 = x' := funext fun i => by
    by_cases h : i = j
    · subst h; rw [ex, ← AutomorphicRepresentationsGL.adelicScalar_comm]; simp [hw]
    · simp [h, hw]
  have e1 : ∀ y : G1 K _, adelicLeviBlockDiagonal β w * ((leviBlockEmbeddingNormOne β j (γ j * AutomorphicRepresentationsGL.pj (x j)) * y : G1 K _) : GA K _) = adelicLeviBlockDiagonal β x' * y.1 :=
    fun y => by rw [Subgroup.coe_mul, leviBlockEmbeddingNormOne_val, ← mul_assoc, ← map_mul, we]
  have e2 : ∀ (u : G1 K _) (y : G1 K _), adelicLeviBlockDiagonal β w * ((leviBlockEmbeddingNormOne β j u * y : G1 K _) : GA K _) =
      adelicLeviBlockDiagonal β (Pi.mulSingle j u.1) * (adelicLeviBlockDiagonal β w * y.1) := fun u y => by
    rw [Subgroup.coe_mul, leviBlockEmbeddingNormOne_val, ← mul_assoc, ← map_mul, wc, map_mul, mul_assoc]
  have e3 := lev_sieg ex e
  have sj := s0 j
  have H := hb j (fun y => Φ (adelicLeviBlockDiagonal β w * y.1)) (hI.cont.comp (by fun_prop)) (fun g hg y => by
      obtain ⟨η, hη⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hg
      rw [e2, ← hη, ← single_map (fun i => rationalToAdelicGL₄ K (Fin (mB β i))) j η, hI.rat])
    (fun c hc ν E q y => by
      simp only [e2]
      simpa using hC j (adelicLeviBlockDiagonal β w * y.1) _ (maximalUnipotentRadical_mem c hc) ν E q 1)
    _ _ (hυ j) _ (hk j) _ _ (e j) (s0 j) (gap j) (|C| * Real.exp (|d0| + |R| + n * s j) ^ p) (by positivity) (by
      simp only [e1, e3]
      refine (lintegral_mono_set (Set.subset_iUnion K2 j)).trans ((hC' _ ⟨υ, fun i _ => hυ i, rfl⟩ _
        ⟨k, fun i _ => hk i, rfl⟩ _ (|d0| + |R| + n * s j) (by positivity) fun c => ?_).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))))
      have h1 := bd (β.blk c) (eB β _ ⟨c, rfl⟩)
      have h2 : (mB β (β.blk c) : ℝ) ≤ n := by exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
      have h3 := mul_le_mul h2 (hj (β.blk c)) (s0 _) (by positivity)
      have h4 := (hd0 ⟨β.blk c, rfl⟩).trans (le_abs_self d0)
      have h5 := (hx (β.blk c)).trans (le_abs_self R)
      exact (abs_add_le _ _).trans (by linarith))
  have e4 : rightConvolutionG1 μ a Φ (adelicLeviBlockDiagonal β x) = LocalHarmonicAnalysis.CuspFormDecay.cv μ (fun x => (a x : ℂ)) (fun y => Φ (adelicLeviBlockDiagonal β w * y.1))
      (leviBlockEmbeddingNormOne β j (γ j * AutomorphicRepresentationsGL.pj (x j))) := by
    have : adelicLeviBlockDiagonal β x' = _ * adelicLeviBlockDiagonal β x := map_mul _ _ _
    simp only [rightConvolutionG1, LocalHarmonicAnalysis.CuspFormDecay.cv, e1, this, mul_assoc, hI.rat]
  rw [e4]
  refine H.trans ?_
  have e5 : Real.exp (-s j) ^ (n * p) * Real.exp (n * s j) ^ p = 1 := by
    rw [pow_mul, ← mul_pow, ← Real.exp_nat_mul, ← Real.exp_add]; simp
  rw [Real.exp_add _ (n * s j), mul_pow]
  calc _ = b j * (|C| * Real.exp (|d0| + |R|) ^ p) * (Real.exp (-s j) ^ (n * p) * Real.exp (n * s j) ^ p) := by ring
    _ ≤ _ := by
      rw [e5, mul_one]
      exact mul_le_mul_of_nonneg_right ((hb1 ⟨j, rfl⟩).trans (le_abs_self _)) (by positivity)
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
