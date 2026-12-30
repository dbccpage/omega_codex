import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.TrivialRepresentation
import Gln.ArtinConjecture.GaloisFields.LFunctions.TensorConductor.RamificationFiniteness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.EpsilonFromTrace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.EpsilonExponent
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.condResUp2
open ArtinGaloisProofs.TensorProductConductor (fixP ActsThroughRamificationGroup RamFin)

variable {x : LF}

lemma invN_eq_inv_of_monodromy_eq_zero {n : ℕ} (V : WD x n) (hN : V.N = 0) : V.inertiaInvariantsKerMonodromy = V.inv := by
  simp [WD.inertiaInvariantsKerMonodromy, hN]

lemma conductor_tensor_le_of_no_monodromy {a : ArtinMapFamily} (ha : IsArt a) (Φ : x.W) (hΦ : deg Φ = -1) {n k l : ℕ} {V : WD x n}
    {W : WD x k} {T : WD x l} (h : V.IsTensorProductWD W T) (hV : V.N = 0) (hW : W.N = 0) {fV fW fT : ℕ}
    (cV : WeilDeligneDictionary.IsCond V fV) (cW : WeilDeligneDictionary.IsCond W fW) (cT : WeilDeligneDictionary.IsCond T fT) :
    (fT : ℚ) ≤ k * fV + n * fW := by
  obtain ⟨LV, hLV⟩ := cV.1
  obtain ⟨LW, hLW⟩ := cW.1
  obtain ⟨hV', hW'⟩ := ArtinGaloisProofs.TensorProductConductor.through_sup hLV hLW
  have : FiniteDimensional x.K ↥(LV ⊔ LW) := hV'.1
  obtain ⟨N, hN⟩ := ArtinGaloisProofs.TensorProductConductor.ramFin_ex ha Φ hΦ (LV ⊔ LW)
  have hT' := ArtinGaloisProofs.TensorProductConductor.through_tensor h hV' hW'
  rw [← cV.2 _ hV', ← cW.2 _ hW', ← cT.2 _ hT']
  rw [ArtinGaloisProofs.TensorProductConductor.artin_eq, ArtinGaloisProofs.TensorProductConductor.artin_eq, ArtinGaloisProofs.TensorProductConductor.artin_eq,
    invN_eq_inv_of_monodromy_eq_zero V hV, invN_eq_inv_of_monodromy_eq_zero W hW, invN_eq_inv_of_monodromy_eq_zero T (tensor_monodromy_eq_zero h hV hW)]
  simp only [sub_self, add_zero]
  rw [ArtinGaloisProofs.TensorProductConductor.wild_eq_sum hV' hN, ArtinGaloisProofs.TensorProductConductor.wild_eq_sum hW' hN,
    ArtinGaloisProofs.TensorProductConductor.wild_eq_sum hT' hN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold ArtinGaloisProofs.TensorProductConductor.term
  have hc := codim_fixed_tensor_le (ActsThroughRamificationGroup (LV ⊔ LW) i) h
  rw [← ArtinGaloisProofs.TensorProductConductor.ramFix_eq, ← ArtinGaloisProofs.TensorProductConductor.ramFix_eq, ← ArtinGaloisProofs.TensorProductConductor.ramFix_eq] at hc
  have hg : (0:ℚ) ≤ (Nat.card (WeilDeligneDictionary.ramGroup (LV ⊔ LW) i) : ℚ) / Nat.card (WeilDeligneDictionary.ramGroup (LV ⊔ LW) 0) := by
    positivity
  have h2 := mul_le_mul_of_nonneg_left hc hg
  nlinarith [h2]

lemma great_zero (D : Ms x) (hD : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) :
    IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} 0 :=
  ⟨(hD 0).2 le_rfl, fun d hd => (hD d).1 hd⟩

lemma lev_zero (D : Ms x) (hD : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) :
    ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0 := by
  have hq : (1 : ℝ) ≤ x.q := by exact_mod_cast (ArtinGaloisProofs.BoundedConductorFiniteness₂.q_gt_one x).le
  intro m
  constructor
  · intro h
    by_contra hm
    push Not at hm
    obtain ⟨b, hb, hb1⟩ := hD.2
    apply hb1
    apply h
    calc ‖b‖ ≤ (x.q : ℝ) := hb
      _ = (x.q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ (x.q : ℝ) ^ m := zpow_le_zpow_right₀ hq (by omega)
  · intro hm y hy
    apply hD.1
    calc ‖y‖ ≤ (x.q : ℝ) ^ m := hy
      _ ≤ (x.q : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hq hm
      _ = 1 := zpow_zero _

lemma epsilonExponent_eq_artinConductor {ε : EpsilonFactorFunction} (hC : WeilDeligneDictionary.Conductor ε) {n : ℕ} {V : WD x n} {f : ℕ} (hf : WeilDeligneDictionary.IsCond V f) {c : ℕ}
    (hc : c ∈ {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))}) : c = f := by
  obtain ⟨D, Φ, b, hΦ, hD, hb⟩ := hc
  obtain ⟨f', c', hf', hc', e'⟩ := hC x D n V Φ 0 hΦ (great_zero D hD)
  have key := ArtinGaloisProofs.BoundedConductorFiniteness₂.E_uniq x hc' (K' := b) (g := f') (g' := c) fun s => by
    have h1 := e' s
    have h2 := hb s
    simp only [ArtinGaloisProofs.BoundedConductorFiniteness₂.E]
    push_cast
    rw [← h2, h1]
    simp
  have h3 := ArtinGaloisProofs.BoundedConductorFiniteness₂.isCond_unique hf' hf
  have h4 := key.2
  omega

lemma conductorExponent_le_of_isCond {ε : EpsilonFactorFunction} (hC : WeilDeligneDictionary.Conductor ε) {n : ℕ} {V : WD x n} {f : ℕ} (hf : WeilDeligneDictionary.IsCond V f) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V ≤ f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  rcases Set.eq_empty_or_nonempty {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))} with h | ⟨c, hc⟩
  · rw [h, Nat.sInf_empty]; exact Nat.zero_le _
  · exact (Nat.sInf_le hc).trans (epsilonExponent_eq_artinConductor hC hf hc).le

lemma conductorExponent_eq_of_isCond {ε : EpsilonFactorFunction} (hC : WeilDeligneDictionary.Conductor ε) (hS : LocalCorrespondence.LocalDataNonempty) {n : ℕ} {V : WD x n} {f : ℕ}
    (hf : WeilDeligneDictionary.IsCond V f) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = f := by
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS x
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  have hD0 := lev_zero D hD
  obtain ⟨f', c', hf', hc', e'⟩ := hC x D n V Φ 0 hΦ (great_zero D hD0)
  have h3 := ArtinGaloisProofs.BoundedConductorFiniteness₂.isCond_unique hf' hf
  subst h3
  have hmem : f' ∈ {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))} :=
    ⟨D, Φ, c', hΦ, hD0, fun s => by rw [e' s]; simp⟩
  exact le_antisymm (conductorExponent_le_of_isCond hC hf) (by
    unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
    exact le_of_eq (epsilonExponent_eq_artinConductor hC hf (Nat.sInf_mem ⟨_, hmem⟩)).symm)

lemma epsilon_trace_of_monodromy_eq_zero {ε : EpsilonFactorFunction} (hC : WeilDeligneDictionary.Conductor ε) (hS : LocalCorrespondence.LocalDataNonempty) (D : Ms x) {d : ℤ}
    (hd : IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} d) {n : ℕ} (V : WD x n)
    (hN : V.N = 0) {f : ℕ} (hf : WeilDeligneDictionary.IsCond V f) : ArtinGaloisProofs.BoundedConductorFiniteness₂.HasEpsilonExponent₃ ε x D V.tr (f + n * d) := by
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  obtain ⟨f', c', hf', hc', e'⟩ := hC x D n V Φ d hΦ hd
  have h3 := ArtinGaloisProofs.BoundedConductorFiniteness₂.isCond_unique hf' hf
  subst h3
  refine ⟨c', hc', fun s => ?_⟩
  have h1 := e' s
  rw [ArtinGaloisProofs.WeilDeligneLocalComparison.eps_N0 ε V hN] at h1
  rw [h1]
  simp [ArtinGaloisProofs.BoundedConductorFiniteness₂.E]

lemma cond_ex {ε : EpsilonFactorFunction} (hC : WeilDeligneDictionary.Conductor ε) (hS : LocalCorrespondence.LocalDataNonempty) (hLev : WeilDeligneDictionary.LevelEx) {n : ℕ} (V : WD x n) :
    ∃ f, WeilDeligneDictionary.IsCond V f := by
  obtain ⟨D, -⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS x
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  obtain ⟨d, hd⟩ := hLev x D
  obtain ⟨f, -, hf, -⟩ := hC x D n V Φ d hΦ hd
  exact ⟨f, hf⟩

end ArtinGaloisProofs.condResUp2
