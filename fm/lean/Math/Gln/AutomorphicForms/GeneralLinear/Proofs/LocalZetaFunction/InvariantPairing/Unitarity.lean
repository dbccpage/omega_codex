import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InvariantPairing.HeckeAdjointEigenvalues
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.ElementarySymmetricInverse
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LaurentSeries.SymmetricFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.MeanIdempotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantPairingUnitarity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def AutomorphicSubspace (ω : (Ad k)ˣ → ℂ) : Submodule ℂ (G k n → ℂ) where
  carrier := {a | Au ω a}
  zero_mem' := ⟨⟨continuous_const, 0, fun g => by simp⟩, fun γ g _ => rfl, fun z g => by simp⟩
  add_mem' := by
    rintro a b ⟨⟨ca, Ca, ha⟩, ia, za⟩ ⟨⟨cb, Cb, hb⟩, ib, zb⟩
    refine ⟨⟨ca.add cb, Ca + Cb, fun g => (norm_add_le _ _).trans (add_le_add (ha g) (hb g))⟩, fun γ g h => ?_, fun z g => ?_⟩
    · simp only [Pi.add_apply, ia γ g h, ib γ g h]
    · simp only [Pi.add_apply, za z g, zb z g]; ring
  smul_mem' := by
    rintro c a ⟨⟨ca, Ca, ha⟩, ia, za⟩
    refine ⟨⟨ca.const_smul c, ‖c‖ * Ca, fun g => ?_⟩, fun γ g h => ?_, fun z g => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (ha g) (norm_nonneg _)
    · simp only [Pi.smul_apply, ia γ g h]
    · simp only [Pi.smul_apply, smul_eq_mul, za z g]; ring

theorem hecke_eq_esymm_smul_of_satake (hq : NumberFieldPlaces.St_q1) {u : Pl k} {φ : G k n → ℂ} {a : Multiset ℂ} (h : Sat u φ a) {ϖ} (hϖ : Unif u ϖ) (g : G k n) (j : ℕ) (hj : j ≤ n) :
    NormalisedHeckeOperator₂ u ϖ j (fun x => φ (g * finitePlaceEmbedding u x)) = a.esymm j • fun x => φ (g * finitePlaceEmbedding u x) := by
  funext x
  have h1 := h.2.2 ϖ hϖ j hj (g * finitePlaceEmbedding u x)
  have hq0 : (√(q u) : ℂ) ≠ 0 := by
    have : 0 < q u := lt_of_lt_of_le two_pos ((hq k).1 u)
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  unfold hecke at h1
  unfold NormalisedHeckeOperator₂
  simp only [map_mul, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
  rw [h1]; field_simp

theorem key [AdeleTopologyProperties k] (hpi : St_pi) (hn : 0 < n) {ω : (Ad k)ˣ → ℂ} (hω : ∀ z, ‖ω z‖ = 1) {φ : G k n → ℂ} (hA : Au ω φ) (h0 : φ ≠ 0)
    {H : Type} [Group H] (ι : H →* G k n) (w : H →₀ ℂ) (c d : ℂ) (h1 : ∀ g, (w.sum fun y r => r * φ (g * ι y)) = c * φ g)
    (h2 : ∀ g, (w.sum fun y r => conj r * φ (g * ι y⁻¹)) = d * φ g) : conj c = d := by
  have hW : ∀ a ∈ AutomorphicSubspace (n := n) ω, Au ω a := fun a h => h
  have tr : ∀ y, (fun g => φ (g * y)) ∈ AutomorphicSubspace (n := n) ω := fun y => GeneralLinearForms.Proofs₂.LevelMeanIdempotent.automorphic_translate hA y
  have P := hpi k n ω φ φ φ hn hω hA hA hA
  have hP0 : TranslatedInnerProduct φ φ 1 ≠ 0 := fun h => h0 (P.2.2.2.2.1 h)
  have hPc : conj (TranslatedInnerProduct φ φ 1) = TranslatedInnerProduct φ φ 1 := by simpa using P.2.2.1 1
  have sc : ∀ r : ℂ, TranslatedInnerProduct (r • φ) φ 1 = r * TranslatedInnerProduct φ φ 1 := by
    intro r
    have := GeneralLinearForms.Proofs₂.PoleOrderIdentity.piSum hpi hn ω hω (AutomorphicSubspace ω) hW φ hA ({()} : Finset Unit) (fun _ => r) (fun _ => φ) (fun _ => hA)
    simpa using this
  have sw : ∀ y : G k n, TranslatedInnerProduct (fun g => φ (g * y)) φ 1 = conj (TranslatedInnerProduct (fun g => φ (g * y⁻¹)) φ 1) := by
    intro y
    have a1 := (hpi k n ω (fun g => φ (g * y)) φ φ hn hω (tr y) hA hA).2.2.2.2.2 y⁻¹ 1
    have a2 := (hpi k n ω (fun g => φ (g * y⁻¹)) φ φ hn hω (tr y⁻¹) hA hA).2.2.1 1
    simp only [inv_mul_cancel_right, mul_one, inv_inv, inv_mul_cancel, inv_one] at a1 a2
    rw [a2, ← a1]
  have e1 : c • φ = ∑ y ∈ w.support, w y • fun g => φ (g * ι y) := by
    funext g; simp only [Pi.smul_apply, smul_eq_mul, ← h1 g, Finsupp.sum, Finset.sum_apply]
  have e2 : d • φ = ∑ y ∈ w.support, conj (w y) • fun g => φ (g * ι y⁻¹) := by
    funext g; simp only [Pi.smul_apply, smul_eq_mul, ← h2 g, Finsupp.sum, Finset.sum_apply]
  have f1 := sc c
  have f2 := sc d
  rw [e1, GeneralLinearForms.Proofs₂.PoleOrderIdentity.piSum hpi hn ω hω (AutomorphicSubspace ω) hW φ hA _ _ _ (fun y => tr _)] at f1
  rw [e2, GeneralLinearForms.Proofs₂.PoleOrderIdentity.piSum hpi hn ω hω (AutomorphicSubspace ω) hW φ hA _ _ _ (fun y => tr _)] at f2
  have f3 := congrArg conj f1
  simp only [map_sum, map_mul, sw (ι _), Complex.conj_conj, hPc, map_inv] at f3 f2
  exact mul_right_cancel₀ hP0 (f3.symm.trans f2)

theorem main : AdelicAnalysis.St_bas → St_pi → ExistsHeckeRealisation → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → St_unit := by
  intro _ hpi hhk _ hq _ _ _ _ _ _ _ k _ _ _ n S M g φ hn hV u hu
  obtain ⟨hS, hp, -⟩ := hV.loc u hu
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif u
  obtain ⟨𝔥, hk⟩ := hhk k u n ϖ hϖ
  choose ω hω using hV.cen
  have hA : Au ω φ := ⟨hV.bc, hV.inv, fun z g => (hω z).2 g⟩
  have h0 : (0 : ℂ) ∉ g u := fun h => hp (Multiset.prod_eq_zero h)
  have hc := hS.1
  have htop : (g u).esymm n = (g u).prod := by rw [← hc]; exact GeneralLinearForms.Proofs₂.ElementarySymmetricInverse.esymmTop _
  refine GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.multiset_eq_of_esymm_eq₁₃ _ _ (by simp) fun j hj => ?_
  rw [Multiset.card_map, hc] at hj
  have L := fun x => loc hk (θ := fun y => φ (x * finitePlaceEmbedding u y)) (fun κ hκ y => by simp only [map_mul, ← mul_assoc, hS.2.1 κ hκ]) (fun j => (g u).esymm j)
    (fun j hj => hecke_eq_esymm_smul_of_satake hq hS hϖ x j hj) (by rw [htop]; exact hp) j hj 1
  have K := key hpi hn (fun z => (hω z).1) hA hV.ne (finitePlaceEmbedding u) (𝔥 (MvPolynomial.X j)) _ _ (fun x => by simpa using (L x).1) (fun x => by simpa using (L x).2)
  rw [GeneralLinearForms.Proofs₂.MatrixCoefficientConjugation.esymm_map_conj₂, K, htop, ← hc, ← GeneralLinearForms.Proofs₂.ElementarySymmetricInverse.esymmInv _ h0 j (hc ▸ hj)]
  field_simp

end GeneralLinearForms.Proofs₂.InvariantPairingUnitarity
