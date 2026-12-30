import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.FiniteImage
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

theorem uniformizerPowerTorus_val {x : LocalCorrespondence.LF} {n : ℕ} (μ : Fin n → ℤ) :
    (SymplecticTransfer.tμ n x.v μ).val = diagonal (fun i => (((SymplecticTransfer.unif x.v ^ μ i : x.Kˣ)) : x.K)) := rfl

theorem uni_conj {x : LocalCorrespondence.LF} {n : ℕ} (t : Fin n → x.Kˣ) (Dg : x.G n) (hD : Dg.val = diagonal (fun i => (t i : x.K)))
    (g : x.G n) (hg : g ∈ IntegralUnitriangularSet x n) :
    (Dg * g * Dg⁻¹).val.BlockTriangular id ∧ ∀ i, (Dg * g * Dg⁻¹).val i i = 1 := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [u_entry t Dg g hD, hg.1 hij]; simp
  · rw [u_entry t Dg g hD, hg.2.1 i, mul_one, mul_inv_cancel₀ (t i).ne_zero]

theorem main : DaM := by
  unfold DaM
  intro hSC hE1b _hE1c
  unfold MackeyDiagonalEigenvector
  intro x D n e ϖ ψ₀ β L hn he hϖ hψ₀ hβ hHas hψ
  obtain ⟨hψ1, a1, ha1, ha1'⟩ := hψ
  obtain ⟨σ, hσSC, T, hTi, hTr, hTe⟩ := hE1b x n e ϖ ψ₀ β L hn he hϖ hψ₀ hβ hHas
  obtain ⟨a0, ha0, hθ⟩ := hHas
  obtain ⟨W, hW, hW0⟩ := hSC x n σ hn hσSC D.ψ D.cont D.ne
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have hΛne : Λ ≠ 0 := by intro h; apply hW0; funext g; simp [h]
  have hΛ' : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = genericCharacter₂ D.ψ u * Λ b := fun u h1 h2 b => hΛ u h1 h2 b
  obtain ⟨μ, hφ⟩ := diag_exists hTi hTr hTe D.ψ Λ hΛ' hΛne
  set Dg := SymplecticTransfer.tμ n x.v μ
  set t : Fin n → x.Kˣ := fun i => SymplecticTransfer.unif x.v ^ μ i
  have hD : Dg.val = diagonal (fun i => (t i : x.K)) := uniformizerPowerTorus_val μ
  set φ := phi hTi hTr Λ Dg⁻¹
  have hφeig : ∀ u g : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → g ∈ CenterMulIntegralPoints x n →
      g = Dg⁻¹ * u * Dg → ∀ v, φ (L.ρ g v) = genericCharacter₂ D.ψ u * φ v :=
    fun u g h1 h2 hg hgu v => eigen hTi hTr hTe D.ψ Λ hΛ' Dg u g h1 h2 hg hgu v
  obtain ⟨g0, hg0, hne0⟩ := exists_g0 L a0 ha0 φ hφ
  have hkey := key L he hϖ ψ₀ β a0 hθ t Dg hD D.ψ φ hφeig g0 hg0 hne0
  have hb := bounds he hϖ ψ₀ hψ₀ β hβ D.ψ hψ1 a1 ha1 ha1' t hkey
  obtain ⟨w0, hw0⟩ : ∃ w0, φ w0 ≠ 0 := by
    by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  have hinv : ∀ g ∈ IntegralUnitriangularSet x n, Function.Injective (L.ρ g) := fun g hg => by
    have hgZ := mem_centreCompact_of_mem_integralLinearSubgroup (mem_integralLinearSubgroup_of_integralUnitriangular hg)
    have e : ∀ v, L.ρ g⁻¹ (L.ρ g v) = v := fun v => by
      rw [← LinearMap.comp_apply, ← L.mul _ (inv_mem_centreCompact hgZ) _ hgZ, inv_mul_cancel, L.one]; rfl
    exact Function.LeftInverse.injective e
  obtain ⟨a, ha, hav⟩ := avg (IntegralUnitriangularSet x n) one_mem_integralUnitriangularSet L.ρ (fun g => genericCharacter₂ D.ψ (Dg * g * Dg⁻¹))
    (fun g hg h hh => mul_mem_integralUnitriangularSet hg hh)
    (fun g hg h hh => L.mul g (mem_centreCompact_of_mem_integralLinearSubgroup (mem_integralLinearSubgroup_of_integralUnitriangular hg)) h (mem_centreCompact_of_mem_integralLinearSubgroup (mem_integralLinearSubgroup_of_integralUnitriangular hh)))
    hinv (fin_img L) φ w0 hw0
    (fun g hg v => hφeig (Dg * g * Dg⁻¹) g (uni_conj t Dg hD g hg).1 (uni_conj t Dg hD g hg).2
      (mem_centreCompact_of_mem_integralLinearSubgroup (mem_integralLinearSubgroup_of_integralUnitriangular hg)) (by group) v)
    (fun g _ => by unfold genericCharacter₂; exact Circle.coe_ne_zero _)
  refine ⟨t, a, ha, hb, fun u hu hint g hgv => ?_⟩
  have hge : ∀ i j, g.val i j = ((t i : x.K))⁻¹ * u.val i j * (t j : x.K) := fun i j => by
    rw [hgv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hgU : g ∈ IntegralUnitriangularSet x n := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j => ?_⟩
    · rw [hge, hu.1 hij]; simp
    · rw [hge, hu.2 i, mul_one, inv_mul_cancel₀ (t i).ne_zero]
    · rw [hgv]; exact hint i j
  have hu' : Dg * g * Dg⁻¹ = u := by
    ext i j
    rw [u_entry t Dg g hD, hge]
    field_simp [(t i).ne_zero, (t j).ne_zero]
  rw [hav g hgU, hu']
  rfl

end ArtinGaloisProofs.TorusConjugationUnipotent

theorem ArtinGalois.EllipticWhittakerLocal.daM_holds : ArtinGalois.EllipticWhittakerLocal.DaM := ArtinGaloisProofs.TorusConjugationUnipotent.main
