import Gln.Functoriality.Statements.Statements.LocalLanglands.FactorsOfPairs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.GelfandKazhdanDual
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HenniartConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open NumberField IsDedekindDomain Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCorrespondence.RankinSelbergIntegralStep
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalHarmonicAnalysis.RankinSelbergGammaFactors
section gen
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j j' : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
def pa (ψ : AddChar (Fv F v) Circle) (j : ℕ) (ρ : Representation ℂ (GG n v) V) (Λ : V →ₗ[ℂ] ℂ) (hm : m ≤ n) (y : V)
    (g : GG m v) : ℂ := ((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ) * LowerUnipotentIntegral j ρ Λ hm y g
def pb (ψ : AddChar (Fv F v) Circle) (j : ℕ) (ρ : Representation ℂ (GG n v) V) (Λ : V →ₗ[ℂ] ℂ) (hm : m ≤ n) (y : V)
    (g : GG m v) : ℂ := ((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ) * LowerUnipotentIntegral j (tρ ρ) (tΛ ρ Λ) hm (tρ ρ (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m v) y) g
theorem IJ_smul₂ (hm : m ≤ n) (c : ℂ) (y : V) (g : GG m v) : LowerUnipotentIntegral j ρ Λ hm (c • y) g = c * LowerUnipotentIntegral j ρ Λ hm y g := by
  rw [LowerUnipotentIntegral, LowerUnipotentIntegral, ← integral_const_mul]
  congr 1; funext x
  simp [Wf]
theorem IJ_eq_leftIntegral (hm : m ≤ n) (y : V) (g : GG m v) : LowerUnipotentIntegral j ρ Λ hm y g = LeftSideUnipotentIntegral j (Wf ρ Λ y) g := by
  rw [LeftSideUnipotentIntegral, LowerUnipotentIntegral]
  simp only [emb_eq_eb_zero, lw_eq_uu]
theorem IJ_transposeInverse_eq_rightIntegral (hm : m ≤ n) (hj : m + j ≤ n) (y : V) (g : GG m v) :
    LowerUnipotentIntegral j (tρ ρ) (tΛ ρ Λ) hm (tρ ρ (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m v) y) g = PartialUnipotentIntegral j (Wf ρ Λ y) (Jn m _ * invTranspose g) := by
  rw [X.RJ_eq_integral_tilde hm hj, tilde_Wf, X.involution_involution₅, LowerUnipotentIntegral]
  simp only [Wf, pi_mul]
theorem step (S : WhittakerFunctionalData ρ ψ Λ) (hm : m ≤ n) (hn : m + j + j' + 2 = n) (y : V) :
    ∃ z, pa ψ (j + 1) ρ Λ hm y = pa ψ j ρ Λ hm z ∧ pb ψ j' ρ Λ hm y = pb ψ (j' + 1) ρ Λ hm z := by
  obtain ⟨c, h⟩ := exists_conductor ψ S.c S.c1
  obtain ⟨z, hz⟩ := heis S.c S.c1 S.s S.w hn h y
  have s : ((selfDualVolume₂ ψ : ℂ) ^ 2 * (qv v : ℂ) ^ c) ^ m = 1 := by
    have : (selfDualVolume₂ ψ ^ 2 * qv v ^ c) ^ m = 1 := by rw [selfDualVolume_sq_mul_zpow h, one_pow]
    exact_mod_cast this
  refine ⟨((selfDualVolume₂ ψ ^ m : ℝ) : ℂ) • z, funext fun g => ?_, funext fun g => ?_⟩
  · simp only [pa]
    rw [IJ_smul₂, IJ_eq_leftIntegral, IJ_eq_leftIntegral, (hz g).1]
    push_cast
    ring
  · simp only [pb]
    rw [map_smul, IJ_smul₂, IJ_transposeInverse_eq_rightIntegral hm (by omega), IJ_transposeInverse_eq_rightIntegral hm (by omega), add_comm j' 1, (hz _).2]
    push_cast
    rw [mul_comm (m : ℤ), _root_.zpow_mul, zpow_natCast]
    linear_combination (-(selfDualVolume₂ ψ : ℂ) ^ (j' * m) * PartialUnipotentIntegral j' (Wf ρ Λ y) (Jn m _ * invTranspose g)) * s
variable (ψ) in
def ZetaIntegralPairs (ρ : AutomorphicComparison.Rp (GG n v)) (ρ' : AutomorphicComparison.Rp (GG m v)) (j j' : ℕ) : Set ((ℂ → ℂ) × (ℂ → ℂ)) :=
  {Ψ | ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, ∃ W' ∈ AutomorphicRepresentationsGL.Wh ρ' ψ⁻¹,
    Ψ = (AutomorphicRepresentationsGL.PsiJ ψ j W W', AutomorphicRepresentationsGL.PsiJ ψ j' (rt (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m v) (AutomorphicRepresentationsGL.tilde W)) (AutomorphicRepresentationsGL.tilde W'))}
theorem psi_a (hm : m ≤ n) (y : V) (W' : GG m v → ℂ) : AutomorphicRepresentationsGL.PsiJ ψ j (Wf ρ Λ y) W' =
    QuotientZetaIntegral (((n : ℂ) - m) / 2) fun g => pa ψ j ρ Λ hm y g * W' g := LocalHarmonicAnalysis.MirabolicRankinSelberg.psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm y W'
theorem psi_b (hm : m ≤ n) (y : V) (W' : GG m v → ℂ) :
    AutomorphicRepresentationsGL.PsiJ ψ j (rt (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m v) (AutomorphicRepresentationsGL.tilde (Wf ρ Λ y))) W' =
      QuotientZetaIntegral (((n : ℂ) - m) / 2) fun g => pb ψ j ρ Λ hm y g * W' g := by
  rw [tilde_Wf, rt_Wf_eq_Wf_apply]
  exact LocalHarmonicAnalysis.MirabolicRankinSelberg.psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm _ W'
variable {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} {L : ρ.Y →ₗ[ℂ] ℂ} {k : ℕ}
theorem zetaIntegralPairs_succ_subset (S : WhittakerFunctionalData ρ.π ψ L) (hm : m ≤ n) (hn : m + j + j' + 2 = n) :
    ZetaIntegralPairs ψ ρ ρ' (j + 1) j' ⊆ ZetaIntegralPairs ψ ρ ρ' j (j' + 1) := by
  rintro _ ⟨W, hW, W', hW', rfl⟩
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  obtain ⟨z, a, b⟩ := step S hm hn y
  refine ⟨_, S.wh.2 ⟨z, rfl⟩, W', hW', ?_⟩
  rw [psi_a hm, psi_a (j := j) hm, psi_b hm, psi_b (j := j' + 1) hm, a, b]
theorem zetaIntegralPairs_subset_zero (S : WhittakerFunctionalData ρ.π ψ L) (hm : m ≤ n) (j : ℕ) : ∀ j', m + j + j' + 1 = n →
    ZetaIntegralPairs ψ ρ ρ' j j' ⊆ ZetaIntegralPairs ψ ρ ρ' 0 (n - m - 1) := by
  induction j with
  | zero =>
    intro j' e
    rw [show j' = n - m - 1 by omega]
  | succ j ih =>
    intro j' e
    exact (zetaIntegralPairs_succ_subset S hm (by omega)).trans (ih (j' + 1) (by omega))
theorem zetaIntegralPairs_fst_subset (S : WhittakerFunctionalData ρ.π ψ L) (hm : m ≤ n) (hj : m + j < n) (k k' : ℕ) :
    Prod.fst '' ZetaIntegralPairs ψ ρ ρ' 0 k ⊆ Prod.fst '' ZetaIntegralPairs ψ ρ ρ' j k' := by
  rintro _ ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  have c0 := selfDualVolume_pow_ne_zero S.c S.c1 (j * m)
  obtain ⟨z, hz⟩ := exists_IJ_eq_Wf_emb S hm hj ((((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ))⁻¹ • y)
  refine ⟨_, ⟨_, S.wh.2 ⟨z, rfl⟩, W', hW', rfl⟩, ?_⟩
  show AutomorphicRepresentationsGL.PsiJ ψ j _ W' = AutomorphicRepresentationsGL.PsiJ ψ 0 _ W'
  rw [psi_a hm, psi_a hm]
  congr 1; funext g
  congr 1
  simp only [pa, hz, IJ_zero_eq_Wf, Wf, map_smul, smul_eq_mul]
  rw [mul_inv_cancel_left₀ c0]
  simp
theorem zetaIntegralPairs_snd_subset (S : WhittakerFunctionalData ρ.π ψ L) (hm : m ≤ n) (hk : m + k < n) (hj : m + j < n) (i i' : ℕ) :
    Prod.snd '' ZetaIntegralPairs ψ ρ ρ' i k ⊆ Prod.snd '' ZetaIntegralPairs ψ ρ ρ' i' j := by
  rintro _ ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  have c0 := selfDualVolume_pow_ne_zero S.c S.c1 (j * m)
  obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S.tilde_whittakerData hm hk (tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m v) y)).1
  obtain ⟨u, hu⟩ := exists_IJ_eq_Wf_emb S.tilde_whittakerData hm hj (((((selfDualVolume₂ ψ ^ (j * m) : ℝ) : ℂ))⁻¹ * ((selfDualVolume₂ ψ ^ (k * m) : ℝ) : ℂ)) • z)
  refine ⟨_, ⟨_, S.wh.2 ⟨tρ ρ.π (AutomorphicRepresentationsGL.partialLongWeylElement₂ n m v)⁻¹ u, rfl⟩, W', hW', rfl⟩, ?_⟩
  show AutomorphicRepresentationsGL.PsiJ ψ j _ _ = AutomorphicRepresentationsGL.PsiJ ψ k _ _
  rw [psi_b hm, psi_b hm]
  congr 1; funext g
  congr 1
  simp only [pb, LocalHarmonicAnalysis.Jac.pi_inv', hz, hu, Wf, map_smul, smul_eq_mul]
  rw [mul_assoc (_⁻¹), mul_inv_cancel_left₀ c0]
end gen
variable {x : LF}
theorem functionalEquation_of_subset {𝓘 𝓙 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ} (h : LocalCorrespondence.HasLocalFactors x 𝓘 P Pd ε) (s : 𝓙 ⊆ 𝓘)
    (a : Prod.fst '' 𝓘 ⊆ Prod.fst '' 𝓙) (b : Prod.snd '' 𝓘 ⊆ Prod.snd '' 𝓙) : LocalCorrespondence.HasLocalFactors x 𝓙 P Pd ε := by
  obtain ⟨⟨Ψ, p, q⟩, ⟨Ψ', p', q'⟩, r⟩ := h
  exact ⟨⟨Ψ, Submodule.span_mono a p, q⟩, ⟨Ψ', Submodule.span_mono b p', q'⟩, fun Ψ m => r Ψ (s m)⟩
theorem zetaIntegrals_eq_image_zetaIntegralPairs (I : GenericInducedData) (h2 : JPm) (D : Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) {c : ℂ}
    (hc : ∀ f : x.G m → ℂ, iwasawaIntegral₂ D f = c * AutomorphicRepresentationsGL.intN f) (hm : m < n) (a b : ℕ) :
    {Ψ | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹, Ψ = (LocalCorrespondence.RankinSelbergIntegralLowerRank D a W W', LocalCorrespondence.RankinSelbergIntegralLowerRank D b (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde W)) (LocalCorrespondence.tilde W'))} =
      LocalFunctionalEquation.sc c '' ZetaIntegralPairs D.ψ σ.rp τ.rp a b := by
  ext Ψ
  simp only [ZetaIntegralPairs, Set.mem_ofPred_eq, Set.mem_image, I.wh]
  constructor
  · rintro ⟨W, hW, W', hW', rfl⟩
    refine ⟨_, ⟨W, hW, W', hW', rfl⟩, ?_⟩
    rw [LocalFunctionalEquation.sc, LocalFunctionalEquation.rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, LocalFunctionalEquation.rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, LocalFunctionalEquation.tilde_eq, LocalFunctionalEquation.tilde_eq, LocalFunctionalEquation.partialLongWeylTranslate_eq_rt hm]
  · rintro ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
    refine ⟨W, hW, W', hW', ?_⟩
    rw [LocalFunctionalEquation.sc, LocalFunctionalEquation.rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, LocalFunctionalEquation.rankinSelbergIntegralLowerRank_eq_smul h2 D hc hm, LocalFunctionalEquation.tilde_eq, LocalFunctionalEquation.tilde_eq, LocalFunctionalEquation.partialLongWeylTranslate_eq_rt hm]
theorem psi_zero (D : Ms x) {n m : ℕ} (j : ℕ) (W' : x.G m → ℂ) : LocalCorrespondence.RankinSelbergIntegralLowerRank D j (0 : x.G n → ℂ) W' = 0 := by
  funext s
  simp [LocalCorrespondence.RankinSelbergIntegralLowerRank, iwasawaIntegral₂, ev]
end LocalCorrespondence.RankinSelbergIntegralStep
namespace LocalCorrespondence
open RankinSelbergIntegralStep in
theorem functionalEquationAllIndices_of_genericInducedData (I : GenericInducedData) (h1 : JPi) (h2 : JPm) : FunctionalEquationAllIndices := by
  intro x D n m j j' σ τ ω P Pd ε hn hτ L
  have hm : m < n := by omega
  have F0 := (L ω hτ).1 hm
  by_cases G : AutomorphicRepresentationsGL.Generic σ.rp D.ψ
  · obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic D.cont D.ne (I.good x n σ) G
    obtain ⟨c, c0, hc⟩ := h1 x D m
    rw [zetaIntegrals_eq_image_zetaIntegralPairs I h2 D σ τ hc hm] at F0 ⊢
    refine (LocalFunctionalEquation.functionalEquation_scale_iff c0 rfl _ _ _).2 (functionalEquation_of_subset ((LocalFunctionalEquation.functionalEquation_scale_iff c0 rfl _ _ _).1 F0) (zetaIntegralPairs_subset_zero S hm.le j j' hn) ?_ ?_)
    · exact zetaIntegralPairs_fst_subset S hm.le (by omega) _ _
    · exact zetaIntegralPairs_snd_subset S hm.le (by omega) (by omega) _ _
  · exfalso
    have z : ∀ W ∈ σ.Wh D.ψ, W = 0 := fun W hW => by
      rw [I.wh] at hW
      by_contra c
      exact G ⟨W, hW, c⟩
    obtain ⟨⟨Ψ, p, -, r, q⟩, -⟩ := F0
    have e : Ψ = 0 := by
      have : Submodule.span ℂ (Prod.fst '' {Ψ : (ℂ → ℂ) × (ℂ → ℂ) | ∃ W ∈ σ.Wh D.ψ, ∃ W' ∈ τ.Wh D.ψ⁻¹,
          Ψ = (RankinSelbergIntegralLowerRank D 0 W W', RankinSelbergIntegralLowerRank D (n - m - 1) (partialLongWeylTranslate m (tilde W)) (tilde W'))}) ≤ ⊥ := Submodule.span_le.2 (by
        rintro _ ⟨_, ⟨W, hW, W', hW', rfl⟩, rfl⟩
        rw [z W hW]
        exact psi_zero D 0 W')
      exact (Submodule.mem_bot ℂ).1 (this p)
    subst e
    have := q ((r + 1 : ℝ) : ℂ) (by simp)
    simp at this
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace SegmentClassification
variable {x : LF} {k : ℕ}
def part (d : Fin k → ℕ) (m : ℕ) : ℕ := ∑ l ∈ Finset.range m, if h : l < k then d ⟨l, h⟩ else 0
theorem part_eq (d : Fin k → ℕ) (i : Fin k) : ∑ j : Fin i.1, d (Fin.castLE i.2.le j) = part d i.1 := by
  rw [part, ← Fin.sum_univ_eq_sum_range (fun l => if h : l < k then d ⟨l, h⟩ else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos (j.2.trans i.2)]
  rfl
theorem part_succ (d : Fin k → ℕ) (i : Fin k) : part d (i.1 + 1) = part d i.1 + d i := by
  rw [part, Finset.sum_range_succ, dif_pos i.2]
  rfl
theorem part_mono (d : Fin k → ℕ) : Monotone (part d) :=
  monotone_nat_of_le_succ fun m => by simp only [part, Finset.sum_range_succ]; exact Nat.le_add_right _ _
theorem sig_lt (d : Fin k → ℕ) {i j : Fin k} (h : i < j) (a : Fin (d i)) (b : Fin (d j)) :
    finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (d i)) < finSigmaFinEquiv (⟨j, b⟩ : Σ i, Fin (d i)) := by
  have e1 : ((finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (d i)) : Fin _) : ℕ) = part d i.1 + a.1 := by
    rw [finSigmaFinEquiv_apply]; exact congrArg (· + a.1) (part_eq d i)
  have e2 : ((finSigmaFinEquiv (⟨j, b⟩ : Σ i, Fin (d i)) : Fin _) : ℕ) = part d j.1 + b.1 := by
    rw [finSigmaFinEquiv_apply]; exact congrArg (· + b.1) (part_eq d j)
  rw [Fin.lt_def, e1, e2]
  have h1 := part_succ d i
  have h2 : part d (i.1 + 1) ≤ part d j.1 := part_mono d (Nat.succ_le_of_lt h)
  have := a.2
  omega
def blk (d : Fin k → ℕ) (a : Fin (∑ i, d i)) : Fin k := (finSigmaFinEquiv.symm a).1
theorem blk_mono (d : Fin k → ℕ) : Monotone (blk d) := fun a b h => by
  by_contra c
  have c' := not_le.1 c
  have : finSigmaFinEquiv (finSigmaFinEquiv.symm b) < finSigmaFinEquiv (finSigmaFinEquiv.symm a) :=
    sig_lt d c' (finSigmaFinEquiv.symm b).2 (finSigmaFinEquiv.symm a).2
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact absurd h (not_le.2 this)
theorem blk_surj (d : Fin k → ℕ) (h : ∀ i, 0 < d i) : Function.Surjective (blk d) := fun i =>
  ⟨finSigmaFinEquiv ⟨i, ⟨0, h i⟩⟩, by simp [blk]⟩
def bl (d : Fin k → ℕ) (h : ∀ i, 0 < d i) : SymplecticTransfer.Blocks (∑ i, d i) := ⟨k, blk d, blk_mono d, blk_surj d h⟩
def blE (d : Fin k → ℕ) (h : ∀ i, 0 < d i) (i : Fin k) : (bl d h).B i ≃ Fin (d i) :=
  (finSigmaFinEquiv.symm.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i)
theorem ex_q (I : GenericInducedData) (h2 : BlocksToQuotient) (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) (z : Fin k → ℂ) (h : ∀ i, 0 < d i) :
    ∃ π : Irr x (∑ i, d i), IsQuotientOfInduced σ z π := by
  obtain ⟨ρ, g, q⟩ := AutomorphicRepresentationsGL.Ld.ex_quo (β := bl d h) (π := fun i => AutomorphicRepresentationsGL.reidx (blE d h i) (σ i).rp) (z := z)
    fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (I.good x _ (σ i))
  obtain ⟨π, rfl⟩ := I.ex x _ ρ g
  exact ⟨π, h2 x _ (bl d h) d σ (blE d h) z π q⟩
theorem unl {pt : WeilDeligneTheory.Pt} (A : WeilDeligneTheory.IrrF pt × ℝ) : Unlinked (l := WeilDeligneTheory.locOf pt) {A} := fun b hb c hc ⟨_, m, m1, _, e, _⟩ => by
  rw [Multiset.mem_singleton] at hb hc
  subst hb hc
  have : (m : ℝ) = 0 := by linarith
  have : m = 0 := by exact_mod_cast this
  omega
end SegmentClassification
open SegmentClassification LanglandsQuotientUniqueness in
theorem classes (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (I : GenericInducedData) (hM : MOD) (h0 : ModelNonempty) (h1 : PSp) (h2 : BlocksToQuotient) :
    ∀ a ε r, IsLocalLanglandsData a ε r → Classes r := fun a ε r L x => by
  obtain ⟨M⟩ := h0 x
  have hR := (hM a ε r L x M).2.2
  refine ⟨fun k d σ z h => ex_q I h2 d σ z h, fun n π => ?_, fun n σ t e => ?_⟩
  · have R : IsWeakReciprocity M.pt fun n => AutomorphicRepresentationsGL.rec' M.pt (Fin n) := (henniart_first_aux_statement M.pt).2 _ ((LocalCoefficients.recs S).1 M.pt)
    have H := WeilDeligneTheory.laws_fin WeilDeligneTheory.weil M.pt (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
    obtain ⟨β, d, p, f, A, -, hp, anti, q⟩ := SupercuspidalReciprocityUniqueness.std R H (M.tp.good (I.good x n π))
    choose σ hσ using fun i => I.exM x M _ (p i) (hp i).1
    obtain rfl : p = fun i => AutomorphicRepresentationsGL.Ld.pull M.c (σ i).rp := funext fun i => (hσ i).symm
    refine ⟨β.r, d, σ, ⟨fun i => (A i).2, anti, fun i => ((h1 x M).2.2 _ _ _).2 ⟨(A i).1, ?_⟩⟩, ?_⟩
    · rw [hR]; exact (hp i).2
    · have q' := M.tp.symm.quo q
      rw [pull_pull] at q'
      exact h2 x n β d σ f 0 π (quo_congr (funext fun i => pull_symm_reindex_pull M _ _) q')
  · obtain ⟨A, hA⟩ := ((h1 x M).2.2 _ _ _).1 e
    rw [hR] at hA
    have gp : WeilDeligneTheory.GoodPsi M.pt (WeilDeligneTheory.psi M.pt) := (WeilDeligneTheory.psi'.std M.pt).2
    refine (I.genM x M n σ _ gp).2 (((LocalCoefficients.Det.locP S).z97 M.pt n _ _ (M.tp.good (I.good x n σ)) gp).2 ?_)
    rw [hA]
    exact unl _
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace PairEpsilonFactors
variable {x : LF} {n m : ℕ}
theorem laws (pt : WeilDeligneTheory.Pt) : (WeilDeligneTheory.locOf pt).Laws :=
  WeilDeligneTheory.laws_fin WeilDeligneTheory.weil pt (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
theorem euler (K : EpsilonFactorProperties) (h4 : ParameterLFactorCompat) (M : LocalFieldModel x) (V : WD x n) (Φ : x.W) (hΦ : deg Φ = -1) : Euler x (V.WeilDeligneLFactorInv Φ) := by
  obtain ⟨Q, h0, h⟩ := K.linM x M (M.par V)
  refine ⟨Q, h0, fun s => ?_⟩
  rw [h4 x M n V Φ s hΦ, ← h s]
  rfl
theorem exists_polynomial_of_euler {P : ℂ → ℂ} (h : Euler x P) : ∃ p : Polynomial ℂ, p.eval 0 = 1 ∧ P = AutomorphicRepresentationsGL.evq x.v p := by
  obtain ⟨p, p0, e⟩ := h
  exact ⟨p, p0, funext fun s => e s⟩
theorem same {l l' : ℕ} (K : EpsilonFactorProperties) (h4 : ParameterLFactorCompat) {ε : EpsilonFactorFunction} (M : LocalFieldModel x) (hE : AgE ε M) (D : Ms x) (V : WD x l) (V' : WD x l')
    (Φ : x.W) (hΦ : deg Φ = -1) (h : M.par V = M.par V') : V.WeilDeligneLFactorInv Φ = V'.WeilDeligneLFactorInv Φ ∧ V.eps ε Φ D.ψ = V'.eps ε Φ D.ψ := by
  refine ⟨funext fun s => ?_, funext fun s => ?_⟩
  · rw [h4 x M l V Φ s hΦ, h4 x M l' V' Φ s hΦ, h]
  · rw [K.eps x M ε D l V Φ s hE hΦ, K.eps x M ε D l' V' Φ s hE hΦ, h]
theorem fac_ex {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (K : EpsilonFactorProperties) (hM : MOD) (h2 : ParameterTensorCompat) (h3 : WeilDeligneParameterDual) (h4 : ParameterLFactorCompat) (hL : IsLocalLanglandsData a ε r)
    (M : LocalFieldModel x) (D : Ms x) (σ : Irr x n) (τ : Irr x m) (n0 : 0 < n) (m0 : 0 < m) (gs : σ.Generic) (gt : τ.Generic)
    (U U' : WD x (n * m)) (Φ : x.W) (ht : (r x n σ).IsTensorProductWD (r x m τ) U) (hd : U.IsDual U') (hΦ : deg Φ = -1) :
    GenericPairFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) := by
  have hE : AgE ε M := (hM a ε r hL x M).2.1
  refine ⟨euler K h4 M U Φ hΦ, euler K h4 M U' Φ hΦ, hL.2.2.pair x D n m σ τ U U' Φ m0 gs gt ht hd hΦ, ?_⟩
  obtain ⟨U₂, t2⟩ := K.ten x m n (r x m τ) (r x n σ)
  obtain ⟨U₂', d2⟩ := K.dual x _ U₂
  have L := hL.2.2.pair x D m n τ σ U₂ U₂' Φ n0 gt gs t2 d2 hΦ
  have e1 : M.par U₂ = M.par U := by
    rw [(h2 x M m n _ _ _ U₂).1 t2, (h2 x M n m _ _ _ U).1 ht]
    exact (laws M.pt).tensorComm₂ _ _
  have e2 : M.par U₂' = M.par U' := by
    rw [(h3 x M _ U₂ U₂').1 d2, (h3 x M _ U U').1 hd, e1]
  rw [(same K h4 M hE D U₂ U Φ hΦ e1).1, (same K h4 M hE D U₂' U' Φ hΦ e2).1, (same K h4 M hE D U₂ U Φ hΦ e1).2] at L
  exact L
theorem epsilon_ne_zero_of_functionalEquation {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
    (h : HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε) (p0 : Pd.eval 0 = 1) (s : ℂ) : ε s ≠ 0 := by
  have G : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v (Prod.snd '' 𝓘) Pd :=
    ⟨p0, by
      rintro _ ⟨Ψ, m, rfl⟩
      obtain ⟨e, e', -, a, -⟩ := h.2.2 Ψ m
      exact ⟨e', PairFunctionalEquation.quot_eq.1 a⟩, let ⟨Ψ, a, b⟩ := h.2.1; ⟨Ψ, a, PairFunctionalEquation.quot_eq.1 b⟩⟩
  obtain ⟨f, hf⟩ := LocalHarmonicAnalysis.Ja.span_quot G
    { carrier := {e' | ∃ f : ℂ → ℂ, ∀ s, e' (1 - s) = ε s * f s}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a + c, fun s => by simp [b, d, mul_add]⟩
      smul_mem' := fun c e ⟨a, b⟩ => ⟨c • a, fun s => by simp [b, mul_left_comm]⟩ } (by
      rintro _ ⟨Ψ, m, rfl⟩ e q
      obtain ⟨e₁, e₂, -, a, b⟩ := h.2.2 Ψ m
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_uniq q (PairFunctionalEquation.quot_eq.1 a)]
      exact ⟨e₁, b⟩)
  intro z
  have := hf s
  simp [z] at this
theorem epsilon_ne_zero_of_localFactors (I : GenericInducedData) {ψ : AddChar x.K Circle} {σ : Irr x n} {τ : Irr x m} {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
    (le : m ≤ n) (m0 : 0 < m) (L : LEo ψ σ τ (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε) (p0 : Pd.eval 0 = 1) (s : ℂ) : ε s ≠ 0 := by
  obtain ⟨ω, -, hω⟩ := I.auxiliary_fact₂ x m τ
  intro z
  rcases lt_or_eq_of_le le with hm | rfl
  · exact epsilon_ne_zero_of_functionalEquation ((L ω hω).1 hm) p0 s (by simp [z])
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
    exact epsilon_ne_zero_of_functionalEquation ((L ω hω).2 k rfl rfl) p0 s (by simp [z])
theorem core (I : GenericInducedData) (h5 : JPt) (h6 : FEu) (D : Ms x) {σ : Irr x n} {τ : Irr x m} {P Pd e Q Qd f : ℂ → ℂ}
    (le : m ≤ n) (m0 : 0 < m) (a1 : Euler x P) (a2 : Euler x Pd) (b1 : Euler x Q) (b2 : Euler x Qd)
    (L : HasLocalLAndEpsilonFactors D σ τ P Pd e) (L' : HasLocalLAndEpsilonFactors D σ τ Q Qd f) : P = Q ∧ Pd = Qd ∧ e = f := by
  obtain ⟨p, p0, rfl⟩ := exists_polynomial_of_euler a1
  obtain ⟨pd, pd0, rfl⟩ := exists_polynomial_of_euler a2
  obtain ⟨q, q0, rfl⟩ := exists_polynomial_of_euler b1
  obtain ⟨qd, qd0, rfl⟩ := exists_polynomial_of_euler b2
  have A := (h5 x D n m σ τ _ _ _).1 L
  have B := (h5 x D n m σ τ _ _ _).1 L'
  obtain ⟨c1, c2, c3⟩ := h6 x D.ψ n m σ τ p pd q qd e f m0 le A B p0 pd0 q0 qd0 (epsilon_ne_zero_of_localFactors I le m0 A pd0) (epsilon_ne_zero_of_localFactors I le m0 B qd0)
  exact ⟨by rw [c1], by rw [c2], c3⟩
theorem fac_uniq (I : GenericInducedData) (h5 : JPt) (h6 : FEu) (D : Ms x) {σ : Irr x n} {τ : Irr x m} {P Pd e Q Qd f : ℂ → ℂ}
    (n0 : 0 < n) (m0 : 0 < m) (A : GenericPairFactors D σ τ P Pd e) (B : GenericPairFactors D σ τ Q Qd f) : P = Q ∧ Pd = Qd ∧ e = f := by
  rcases le_total m n with le | le
  · exact core I h5 h6 D le m0 A.1 A.2.1 B.1 B.2.1 A.2.2.1 B.2.2.1
  · exact core I h5 h6 D le n0 A.1 A.2.1 B.1 B.2.1 A.2.2.2 B.2.2.2
theorem ess_pos {V : WD x n} {t : ℝ} (h : V.IsEssentiallyDiscreteParameter t) : 0 < n := by
  obtain ⟨⟨m, k, W, hW, hs⟩, -⟩ := h
  rw [hs.1]
  exact Nat.mul_pos k.succ_pos hW.1
theorem par_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (h1 : PSum) (hL : IsLocalLanglandsData a ε r) (M : LocalFieldModel x) {k : ℕ} {d : Fin k → ℕ}
    {σ : ∀ i, Irr x (d i)} {π : Irr x n} (h : IsLanglandsQuotientOnParameters r σ π) : M.par (r x n π) = ∑ i, M.par (r x _ (σ i)) := by
  obtain ⟨⟨t, o, e⟩, q⟩ := h
  have S := hL.2.2.lang x n k d σ t π o e q
  have := (h1 x M (Fin k) d (fun i => r x _ (σ i)) (fun _ => 0) n (r x n π)).1 (by
    show WD.IsSum _ (fun _ => ((0 : ℝ) : ℂ)) _
    rw [Complex.ofReal_zero]
    exact S)
  simpa using this
theorem tensorParameter_sum_sum {pt : WeilDeligneTheory.Pt} {k l : ℕ} (f : Fin k → WeilDeligneTheory.Par pt) (g : Fin l → WeilDeligneTheory.Par pt) :
    tenP (∑ i, f i) (∑ j, g j) = ∑ i, ∑ j, tenP (f i) (g j) := by
  rw [AutomorphicRepresentationsGL.Ld.tenP_sum_left₂]
  exact Finset.sum_congr rfl fun i _ => tensorParameter_sum _ _ _
theorem L_sum {pt : WeilDeligneTheory.Pt} {α : Type} (S : Finset α) (f : α → WeilDeligneTheory.Par pt) (s : ℂ) :
    ParameterLFactorInv (∑ a ∈ S, f a) s = ∏ a ∈ S, ParameterLFactorInv (f a) s := by
  classical induction S using Finset.induction_on with
  | empty => simp [ParameterLFactorInv]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, parameterLFactorInv_add, ih]
theorem dual_sum {pt : WeilDeligneTheory.Pt} {α : Type} (S : Finset α) (f : α → WeilDeligneTheory.Par pt) :
    dualP (∑ a ∈ S, f a) = ∑ a ∈ S, dualP (f a) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert a S h ih => rw [Finset.sum_insert h, Finset.sum_insert h, dualParameter_add₂, ih]
theorem parameterLFactorInv_sum_sum {pt : WeilDeligneTheory.Pt} {k l : ℕ} (f : Fin k → Fin l → WeilDeligneTheory.Par pt) (s : ℂ) :
    ParameterLFactorInv (∑ i, ∑ j, f i j) s = ∏ i, ∏ j, ParameterLFactorInv (f i j) s := by
  rw [L_sum]
  exact Finset.prod_congr rfl fun i _ => L_sum _ _ _
theorem dualParameter_sum_sum {pt : WeilDeligneTheory.Pt} {k l : ℕ} (f : Fin k → Fin l → WeilDeligneTheory.Par pt) :
    dualP (∑ i, ∑ j, f i j) = ∑ i, ∑ j, dualP (f i j) := by
  rw [dual_sum]
  exact Finset.sum_congr rfl fun i _ => dual_sum _ _
theorem epsPsi_sum_sum {pt : WeilDeligneTheory.Pt} {k l : ℕ} (ψ) (f : Fin k → Fin l → WeilDeligneTheory.Par pt) (s : ℂ) :
    WeilDeligneTheory.epsPsi pt ψ (∑ i, ∑ j, f i j) s = ∏ i, ∏ j, WeilDeligneTheory.epsPsi pt ψ (f i j) s := by
  rw [AutomorphicRepresentationsGL.Ld.eps_sum]
  exact Finset.prod_congr rfl fun i _ => AutomorphicRepresentationsGL.Ld.eps_sum _ _ _
end PairEpsilonFactors
open PairEpsilonFactors in
theorem pairs (I : GenericInducedData) (K : EpsilonFactorProperties) (hM : MOD) (h0 : ModelNonempty) (h1 : PSum) (h2 : ParameterTensorCompat) (h3 : WeilDeligneParameterDual) (h4 : ParameterLFactorCompat) (h5 : JPt)
    (h6 : FEu) (h7 : ∀ a ε r, IsLocalLanglandsData a ε r → Classes r) : ∀ a ε r, IsLocalLanglandsData a ε r → Pairs ε r := by
  intro a ε r hL x D
  obtain ⟨M⟩ := h0 x
  obtain ⟨Φ, hΦ⟩ := K.phi x
  have hE : AgE ε M := (hM a ε r hL x M).2.1
  refine ⟨fun n m σ τ n0 m0 gs gt => ?_, ?_⟩
  · obtain ⟨U, ht⟩ := K.ten x n m (r x n σ) (r x m τ)
    obtain ⟨U', hd⟩ := K.dual x _ U
    have A := fac_ex K hM h2 h3 h4 hL M D σ τ n0 m0 gs gt U U' Φ ht hd hΦ
    refine ⟨(_, _, _), A, ?_⟩
    rintro ⟨P, Pd, e⟩ B
    obtain ⟨c1, c2, c3⟩ := fac_uniq I h5 h6 D n0 m0 B A
    exact Prod.ext c1 (Prod.ext c2 c3)
  · intro n m k l d d' σ τ π π' P Pd e U U' Φ' dσ dτ hF ht hd hΦ'
    have G : ∀ {k} {d : Fin k → ℕ} {σ : ∀ i, Irr x (d i)} {n} {π : Irr x n}, IsLanglandsQuotientOnParameters r σ π → ∀ i, 0 < d i ∧ (σ i).Generic := by
      rintro k d σ n π ⟨⟨t, -, e⟩, -⟩ i
      exact ⟨ess_pos (e i), ((h7 a ε r hL) x).2.2 _ _ _ (e i)⟩
    choose T hT using fun i j => K.ten x (d i) (d' j) (r x _ (σ i)) (r x _ (τ j))
    choose T' hT' using fun i j => K.dual x _ (T i j)
    have F : ∀ i j, P i j = (T i j).WeilDeligneLFactorInv Φ' ∧ Pd i j = (T' i j).WeilDeligneLFactorInv Φ' ∧ e i j = (T i j).eps ε Φ' D.ψ := fun i j =>
      fac_uniq I h5 h6 D (G dσ i).1 (G dτ j).1 (hF i j)
        (fac_ex K hM h2 h3 h4 hL M D (σ i) (τ j) (G dσ i).1 (G dτ j).1 (G dσ i).2 (G dτ j).2 _ _ Φ' (hT i j) (hT' i j) hΦ')
    have pT : ∀ i j, M.par (T i j) = tenP (M.par (r x _ (σ i))) (M.par (r x _ (τ j))) := fun i j =>
      (h2 x M _ _ _ _ _ _).1 (hT i j)
    have pU : M.par U = ∑ i, ∑ j, M.par (T i j) := by
      rw [(h2 x M _ _ _ _ _ _).1 ht, par_sum h1 hL M dσ, par_sum h1 hL M dτ, tensorParameter_sum_sum]
      simp only [pT]
    have pU' : M.par U' = ∑ i, ∑ j, M.par (T' i j) := by
      rw [(h3 x M _ _ _).1 hd, pU, dualParameter_sum_sum]
      simp only [fun i j => (h3 x M _ _ _).1 (hT' i j)]
    refine ⟨funext fun s => ?_, funext fun s => ?_, funext fun s => ?_⟩
    · simp only [Finset.prod_apply, F, h4 x M _ _ _ s hΦ', pU, parameterLFactorInv_sum_sum]
    · simp only [Finset.prod_apply, F, h4 x M _ _ _ s hΦ', pU', parameterLFactorInv_sum_sum]
    · simp only [Finset.prod_apply, F, K.eps x M ε D _ _ _ s hE hΦ', pU, epsPsi_sum_sum]
end LocalCorrespondence
end
end
section
namespace LocalCorrespondence
theorem furtherS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Further :=
  have c := classes S generic_induced_data_holds (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.sp blocksToQuotient_holds
  ⟨functionalEquationAllIndices_of_genericInducedData generic_induced_data_holds jacquet_piatetski_shapiro_shalika_first_property jacquet_piatetskiShapiro_first_statement, fun a ε r h => ⟨c a ε r h, pairs generic_induced_data_holds (Fin1.parameterFacts_holds dic) (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.sum dic.ten dic.dual dic.le
    Fin1.aux_term_four Fin1.functional_equation_property c a ε r h⟩⟩
end LocalCorrespondence
end
