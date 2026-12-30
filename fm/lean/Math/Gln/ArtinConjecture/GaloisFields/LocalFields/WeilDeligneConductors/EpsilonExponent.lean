import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.Exponents
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepConductor
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinGaloisProofs.indB
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.ConductorExponentInduction
open scoped Classical

variable {x y : LF} {n m : ℕ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

theorem unr_iff {D : Ms x} (h : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) :
    ∀ k : ℤ, (∀ b : x.K, ‖b‖ ≤ (x.q : ℝ) ^ k → D.ψ b = 1) ↔ k ≤ 0 := by
  have hq : (1 : ℝ) ≤ x.q := (ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x).le
  intro k
  constructor
  · intro hk
    by_contra hlt
    obtain ⟨b, hb, hne⟩ := h.2
    apply hne
    apply hk
    calc ‖b‖ ≤ (x.q : ℝ) := hb
      _ = (x.q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ (x.q : ℝ) ^ k := zpow_le_zpow_right₀ hq (by omega)
  · intro hk b hb
    exact h.1 b (hb.trans (zpow_le_one_of_nonpos₀ hq hk))

theorem great0 {D : Ms x} (h : ∀ k : ℤ, (∀ b : x.K, ‖b‖ ≤ (x.q : ℝ) ^ k → D.ψ b = 1) ↔ k ≤ 0) :
    IsGreatest {d : ℤ | ∀ b : x.K, ‖b‖ ≤ (x.q : ℝ) ^ d → D.ψ b = 1} 0 :=
  ⟨(h 0).2 le_rfl, fun d hd => (h d).1 hd⟩

theorem cond_unique {V : WD x n} {f g : ℕ} (hf : WeilDeligneDictionary.IsCond V f) (hg : WeilDeligneDictionary.IsCond V g) : f = g := by
  obtain ⟨⟨L, hL⟩, h1⟩ := hf
  have e1 := h1 L hL
  have e2 := hg.2 L hL
  exact_mod_cast e1.symm.trans e2

theorem expo_of_eq_const_mul_cpow {G : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (E : ℝ)
    (h : ∀ s, G s = c * (x.q : ℂ) ^ (-((E : ℂ) * s))) : IsExponentialMonomial G (E * lq x) :=
  ⟨c, hc, fun s => by rw [h, q_cpow]; congr 2; push_cast; ring⟩

theorem ranks (V : WD x n) : Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ V.inv ∧ Module.finrank ℂ V.inv ≤ n := by
  refine ⟨Submodule.finrank_mono inf_le_left, (Submodule.finrank_le _).trans (by simp)⟩

theorem expo_epsilon_twist_conductor (hC : WeilDeligneDictionary.Conductors) (hL : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) {Φ : x.W} (hΦ : deg Φ = -1)
    (d : ℤ) (hd : IsGreatest {d : ℤ | ∀ b : x.K, ‖b‖ ≤ (x.q : ℝ) ^ d → D.ψ b = 1} d) :
    ∃ f : ℕ, WeilDeligneDictionary.IsCond V f ∧ IsExponentialMonomial (fun s => ε x D.ψ (V.tr * nrm s))
      (((f : ℝ) + n * d) * lq x - (Module.finrank ℂ V.inv * lq x - Module.finrank ℂ V.inertiaInvariantsKerMonodromy * lq x)) := by
  obtain ⟨f, c, hf, hc, he⟩ := (hC.2.2 a ε r hL).1 x D n V Φ d hΦ hd
  refine ⟨f, hf, ?_⟩
  have h1 := expo_detOn_finrank_mul_lq V Φ V.inv (inv_stable V Φ)
  have h2 := expo_detOn_finrank_mul_lq V Φ V.inertiaInvariantsKerMonodromy (invN_stable V Φ)
  have h3 := expo_div_sub h1 h2
  have h4 : IsExponentialMonomial (fun s => V.eps ε Φ D.ψ s) (((f : ℝ) + n * d) * lq x) :=
    expo_of_eq_const_mul_cpow hc _ (fun s => by rw [he]; push_cast; ring_nf)
  have h5 := expo_div_sub h4 h3
  convert h5 using 1
  funext s
  obtain ⟨c', hc', e'⟩ := h3
  simp only at e'
  rw [WD.eps, mul_div_assoc, div_self]
  · rw [mul_one]
  · rw [e']; exact mul_ne_zero hc' (Complex.exp_ne_zero _)

theorem isCond_aW (hS : LocalDataNonempty) (hC : WeilDeligneDictionary.Conductors) (hL : IsLocalLanglandsData a ε r) (V : WD x n) :
    WeilDeligneDictionary.IsCond V (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V) := by
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr hS x
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  have hu := unr_iff hD
  obtain ⟨f, c, -, hc, he⟩ := (hC.2.2 a ε r hL).1 x D n V Φ 0 hΦ (great0 hu)
  have hne : Set.Nonempty {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ),
      LocalCorrespondence.LF.deg Φ = -1 ∧ (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))} :=
    ⟨f, D, Φ, c, hΦ, hu, fun s => by rw [he]; simp⟩
  obtain ⟨D1, Φ1, b, hΦ1, hu1, hb⟩ := Nat.sInf_mem hne
  obtain ⟨f1, c1, hf1, hc1, he1⟩ := (hC.2.2 a ε r hL).1 x D1 n V Φ1 0 hΦ1 (great0 hu1)
  have hb0 : b ≠ 0 := by
    intro h0
    have k1 := he1 0
    rw [hb, h0, zero_mul] at k1
    simp at k1
    exact hc1 k1.symm
  have E1 : IsExponentialMonomial (fun s => V.eps ε Φ1 D1.ψ s) ((sInf _ : ℕ) * lq x) :=
    expo_of_eq_const_mul_cpow hb0 _ (fun s => by rw [hb]; push_cast; ring_nf)
  have E2 : IsExponentialMonomial (fun s => V.eps ε Φ1 D1.ψ s) ((f1 : ℝ) * lq x) :=
    expo_of_eq_const_mul_cpow hc1 _ (fun s => by rw [he1]; push_cast; ring_nf)
  have k := exponent_unique_of_expo E1 E2
  have k2 := mul_right_cancel₀ (lq_pos x).ne' k
  have k3 : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = f1 := by unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor; exact_mod_cast k2
  rw [k3]
  exact hf1

end ArtinGaloisProofs.indB
