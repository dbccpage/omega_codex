import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.ConjugationSign
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPrimesFrobenius

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem cl4 (d11 : ReflectionTowerDatum d10) {g : AbsGaloisRat} (hg : g ∈ d11.gs) :
    ∀ c, d9.IsAdaptedConjugation c → ∃ n0, ∀ n ≥ n0, ∀ σ ∈ Gal d9.F, ∀ f, IsFrob d9.K (σ • d11.q g n) f → Good (p := p) d9.K c f := by
  intro c hc
  have hq1 : 0 < d2.q1 := d2.prime.1.pos
  have ha : (-(d2.q1 : ℚ)) < 0 := by
    have : (0 : ℚ) < d2.q1 := by exact_mod_cast hq1
    linarith
  have hns : ¬ ∃ b : ℚ, b ^ 2 = -(d2.q1 : ℚ) := by
    rintro ⟨b, hb⟩
    nlinarith [sq_nonneg b]
  obtain ⟨L, hadd, hcont, hne0, hinv⟩ := exists_anticyclotomic_padicInt_hom (p := p) ha hns
  have hE : d2.E = sqrtF (-(d2.q1 : ℚ)) := rfl
  have hEK : sqrtF (-(d2.q1 : ℚ)) ≤ d9.K := hE ▸ E_le_k.trans k_le_K
  have hGK : Gal d9.K ≤ Gal (sqrtF (-(d2.q1 : ℚ))) := ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti hEK
  obtain ⟨c', hc', hcc'⟩ := hc.2.2.1
  have hsqE : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.k ⊔ cyc p :=
    (le_sup_left : d2.k ≤ d2.k ⊔ cyc p) (E_le_k (hE ▸ sq_mem _))
  have hcneg : c (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = -ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
    rw [hcc' _ hsqE]; exact cc_neg ha hc'
  have hLg : L g ≠ 0 := (d11.refl g hg).2 L hadd hcont hinv hne0
  obtain ⟨n0, hn0⟩ := small_eventually d11 hEK hcont (L_one hadd) (norm_pos_iff.2 hLg)
  refine ⟨n0, fun n hn σ hσ f hf => ?_⟩
  refine ⟨hf.1, L, fun x hx y hy => hadd x (hGK hx) y (hGK hy), hcont.mono (fun x hx => hGK hx),
    fun h hh => L_conj_neg hadd hinv ha hc' hcneg (hGK hh), ?_⟩
  have hmax := (d11.frob g hg n).1
  obtain ⟨φ, hφ⟩ := exists_frob d11 hg n
  have hφK : φ ∈ Gal d9.K := ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.2 fun x hx =>
    frob_fix d11 hg n hφ (K_Fn d11 n hx) (g_K d11 hg ((le_sup_left : d9.K ≤ d9.K ⊔ d10.Ω) hx))
  have hres := absNorm_eq_of_frobenius_fixes F_le_K (ArtinGaloisProofs.FixedInfinitePlace.K_stab d9) hφ hφK hσ (residueCard_pos₉ d11 hg n)
  have hfF : f ∈ Gal d9.F := ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti F_le_K hf.1
  set f' := σ⁻¹ * f * σ with hf'def
  have hf'F : f' ∈ Gal d9.F := mul_mem (mul_mem (inv_mem hσ) hfF) hσ
  have hf'fr : IsFrob d9.F (d11.q g n) f' := by
    refine ⟨hf'F, fun x => ?_⟩
    have h1 := hf.2 (σ • x)
    rw [hres, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', inv_smul_smul] at h1
    rw [hf'def, mul_smul, mul_smul]
    exact h1
  have hu : g * f' ∈ Gal (d11.Fn n) := ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.2 fun x hx => by
    have hy : f' x ∈ d11.Fn n := (d11.fin n).2.2 f' hf'F x hx
    rw [AlgEquiv.mul_apply, ← frob_inv d11 hg n hf'fr hy, inv_app]
  have hgE : g ∈ Gal (sqrtF (-(d2.q1 : ℚ))) :=
    hGK (ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti (le_sup_left : d9.K ≤ d9.K ⊔ d10.Ω) (d11.refl g hg).1.2.1)
  have huE : g * f' ∈ Gal (sqrtF (-(d2.q1 : ℚ))) := hGK (ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti (K_Fn d11 n) hu)
  have hf'E : f' ∈ Gal (sqrtF (-(d2.q1 : ℚ))) := by
    have : f' = g⁻¹ * (g * f') := by group
    rw [this]; exact mul_mem (inv_mem hgE) huE
  have hLf' : L f' = -L g + L (g * f') := by
    have : f' = g⁻¹ * (g * f') := by group
    rw [this, hadd _ (inv_mem hgE) _ huE, L_inv hadd hgE, ← this]
  have hsmall := hn0 n hn _ hu
  have hf'0 : L f' ≠ 0 := by
    intro h0
    rw [hLf', neg_add_eq_zero] at h0
    rw [← h0] at hsmall
    exact lt_irrefl _ hsmall
  have e : f = σ * f' * σ⁻¹ := by rw [hf'def]; group
  rw [e]
  rcases apply_conj_eq_or_eq_neg hadd hinv ha hc' σ hf'E with h1 | h1
  · rw [h1]; exact hf'0
  · rw [h1]; exact neg_ne_zero.2 hf'0

end ArtinGaloisProofs.AuxiliaryPrimesFrobenius
