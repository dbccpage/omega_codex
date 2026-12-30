import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TwistedGaloisAction.Negation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Evenness

namespace PadicSections.G.ActionOrbit

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Multiplier₂ PadicSections.G.QuotientAction₃ PadicSections.G.EigenvectorActionTransitive PadicSections.G.Lemmas₅

theorem orb (hC0 : C0) (hS1 : S1) (hS4 : S4) (hC2 : PadicSections.G.Statements₈.C2)
    {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {l m : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m)
    (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f) (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) (σ : Ω ≃ₐ[K] Ω) :
    ∃ t, 2 • t ∈ W ∧ t ∈ T.TorsionPreimageSubgroup (l * l ^ (2 * m)) ∧
      Sim (act hT (l ^ (2 * m)) σ f) (fun X => f (X + t)) := by
  have hSy0 := hSy
  obtain ⟨hFx, hTn, hSec, hne, hEig, hSym⟩ := hSy
  have hν := two_le_pow hl hm
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  obtain ⟨Q, hQd, hQϑ, hsec⟩ := hS4 p K k Ω hp hU h T hT σ
  have hQ := eq_thetaGaloisMultiplier hp hT σ hQd hQϑ
  subst hQ
  have hlm : 2 ≤ l ^ m := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  obtain ⟨f', hf'sec, hsim⟩ := hsec (l ^ (2 * m)) (l ^ (2 * m) • β) f hν
    (galoisFixed_nsmul₂ _ hFx _)
    ⟨l ^ m, l ^ m • β, hlm, not_dvd_pow hp hl hlp m, by ring,
      galoisFixed_nsmul₂ _ hFx _, by rw [smul_smul, ← pow_add, two_mul]⟩ hSec
  have hA : Sim (act hT (l ^ (2 * m)) σ f) f' := by
    have h2 : Sim (act hT (l ^ (2 * m)) σ f) (fun Y => f' (σ • σ⁻¹ • Y)) :=
      sim_comp hsim (DistribSMul.toAddMonoidHom T.M σ⁻¹)
    simp only [smul_inv_smul] at h2
    exact h2
  have hFx' : T.IsFixedOverSubfield (k0 K k Ω) (σ • β) := PadicSections.G.GaloisMultiplierEven.galoisFixed_smul_algEquiv hU.2.1 T σ hFx
  have hTn' : σ • β ∈ T.TorsionPreimageSubgroup (l * l ^ (2 * m)) := by
    show (l * l ^ (2 * m)) • (σ • β) ∈ T.Λ
    rw [smul_comm]
    exact (hT.o4 σ).1 _ hTn
  have hsec' : f' ∈ T.Sec (k0 K k Ω) (l ^ (2 * m)) (l ^ (2 * m) • σ • β) := by
    rw [smul_comm]; exact hf'sec
  have hne' : f' ≠ 0 := by
    intro h0
    obtain ⟨X, hX⟩ : ∃ X, f X ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc)
    obtain ⟨a, η, hη⟩ := hA
    have e := hη (σ • X)
    rw [h0, act_at] at e
    simp [hX] at e
  have hEig' : ∀ w ∈ W, ∃ a : Ω, T.Tr (l ^ (2 * m)) w f' = a • f' := by
    intro w hw
    have hw' : σ⁻¹ • w ∈ W := hMi.2 σ⁻¹ w hw
    obtain ⟨a, ha⟩ := hEig _ hw'
    have hwΛ : l ^ (2 * m) • (σ⁻¹ • w) ∈ T.Λ := ((hMi.1 _).1 hw').1
    have s1 := sim_of_eig hne hwΛ ha
    have s2 := act_trans hT (l ^ (2 * m)) σ s1
    simp only [smul_inv_smul] at s2
    have s3 : Sim f' (fun Y => f' (Y + w)) := sim_trans (sim_symm hA) (sim_trans s2 (sim_add hA w))
    exact eig_of_sim hS1 hp hU hT hCl hν (galoisFixed_nsmul₂ _ hFx' _) hsec' hne' s3
  have hSym' : Sim f' (fun X => f' (-X)) :=
    sim_trans (sim_symm hA) (sim_trans (act_neg hp hT (l ^ (2 * m)) σ hSym) (sim_neg hA))
  obtain ⟨t, h2t, htn, hst⟩ := hC2 p K k Ω hp hU h T hT l m W β f hl hlp hm hSy0 hMi (σ • β) f'
    ⟨hFx', hTn', hsec', hne', hEig', hSym'⟩
  exact ⟨t, h2t, htn, sim_trans hA (sim_symm hst)⟩

end PadicSections.G.ActionOrbit
