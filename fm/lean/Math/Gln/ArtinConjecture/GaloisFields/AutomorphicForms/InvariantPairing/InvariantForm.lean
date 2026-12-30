import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
set_option autoImplicit false
open NumberField
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InvariantPairingHecke

theorem exB {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : RamanujanSelberg.GK K n → ℂ} {π : AutomorphicRepresentationsGL.Cusp K (Fin n)}
    {μ : MeasureTheory.Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} {D : Set (AutomorphicRepresentationsGL.G1 K (Fin n))} (c : RamanujanSelberg.Cb φ) (p : RamanujanSelberg.PairsWithCuspidal φ π μ D) :
    ∃ B : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ) →ₗ⋆[ℂ] ℂ, SymplecticTransfer.IsRightInvariantSpace (RamanujanSelberg.TranslateSpanSup φ π) ∧
      (∀ x, ∀ a ∈ RamanujanSelberg.TranslateSpanSup φ π, ∀ b ∈ π.1, B (SymplecticTransfer.rt x a) (SymplecticTransfer.rt x b) = B a b) ∧
      (∀ b ∈ π.1, b ≠ 0 → 0 < (B b b).re) ∧ ∀ a ∈ RamanujanSelberg.TranslateSpanSup φ π, ∀ b ∈ RamanujanSelberg.TranslateSpanSup φ π, B a b = RamanujanSelberg.ipK μ D a b := by
  obtain ⟨s, h⟩ := RamanujanSelberg.SquareIntegrableTranslateSpan.exists_isSquareIntegrableAutomorphicSpace_translateSpanSup c p
  obtain ⟨hμ, hD, -⟩ := p
  obtain ⟨τ, hτ⟩ := h.ex_tau
  have l : π.1 ≤ RamanujanSelberg.TranslateSpanSup φ π := le_sup_right
  refine ⟨RamanujanSelberg.SquareIntegrableTranslateSpan.PullbackSesquilinearForm₂ τ, h.rin, fun x a ha b hb => h.iv hD hτ x (l hb) ha, fun b hb b0 => h.pos hD hτ (l hb) b0,
    fun a ha b hb => ?_⟩
  have := hτ.inner ha hb
  rw [RamanujanSelberg.SquareIntegrableTranslateSpan.int_nu] at this
  exact this

theorem hecke_K {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F) (t : GL (Fin n) (v.adicCompletion F))
    (h : RamanujanSelberg.G F n → ℂ) (hK : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v k) = h g) :
    ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, RamanujanSelberg.hecke v t h (g * RamanujanSelberg.finitePlaceEmbedding v k) = RamanujanSelberg.hecke v t h g := by
  intro k hk g
  let k' : RamanujanSelberg.KO v n := ⟨k, hk⟩
  simp only [RamanujanSelberg.hecke]
  refine finsum_mem_eq_of_bijOn (fun c => k' • c) ⟨?_, ?_, ?_⟩ ?_
  · rintro c ⟨m, rfl⟩
    exact ⟨k' * m, mul_smul _ _ _⟩
  · intro a _ b _ e
    exact smul_left_cancel k' e
  · rintro d ⟨m, rfl⟩
    exact ⟨k'⁻¹ • (m • ((t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n)), ⟨k'⁻¹ * m, mul_smul _ _ _⟩,
      smul_inv_smul _ _⟩
  · intro c _
    have e1 : (k' • c : _ ⧸ RamanujanSelberg.KO v n) = ((k * c.out : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hu : (k * c.out)⁻¹ * (k' • c).out ∈ RamanujanSelberg.KO v n := by
      refine QuotientGroup.eq.1 ?_
      rw [QuotientGroup.out_eq', e1]
    have e2 : (k' • c).out = k * c.out * ((k * c.out)⁻¹ * (k' • c).out) := by group
    show h (g * RamanujanSelberg.finitePlaceEmbedding v k * RamanujanSelberg.finitePlaceEmbedding v c.out) = h (g * RamanujanSelberg.finitePlaceEmbedding v (k' • c).out)
    rw [e2, map_mul, ← mul_assoc, hK _ hu, map_mul, mul_assoc]

theorem hecke_K' {F : Type} [Field F] [NumberField F] {n : ℕ} {u v : RamanujanSelberg.Pl F} (huv : u ≠ v)
    (t : GL (Fin n) (v.adicCompletion F)) (h : RamanujanSelberg.G F n → ℂ) (hK : ∀ k ∈ RamanujanSelberg.KO u n, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding u k) = h g) :
    ∀ k ∈ RamanujanSelberg.KO u n, ∀ g, RamanujanSelberg.hecke v t h (g * RamanujanSelberg.finitePlaceEmbedding u k) = RamanujanSelberg.hecke v t h g := by
  intro k hk g
  simp only [RamanujanSelberg.hecke]
  refine finsum_mem_congr rfl fun c _ => ?_
  rw [mul_assoc, RamanujanSelberg.GlobalConverseIntegrability.finiteInclusion_mul_comm huv, ← mul_assoc, hK _ hk]

theorem rightTranslate_jF_transport {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (w : RamanujanSelberg.Pl K) (k : GL (Fin n) (w.adicCompletion K)) (h : RamanujanSelberg.G K n → ℂ) :
    SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w k) (fun x => h (e.symm x)) = fun x => h (e.symm x * RamanujanSelberg.finitePlaceEmbedding w k) := by
  funext x
  have := (RamanujanSelberg.isoB K n e he).2.1 w k
  simp only [SymplecticTransfer.rt]
  rw [← this, map_mul, e.symm_apply_apply]

theorem tr_hecke {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e)
    (w : RamanujanSelberg.Pl K) (t : GL (Fin n) (w.adicCompletion K)) (h : RamanujanSelberg.G K n → ℂ)
    (hfin : (MulAction.orbit (RamanujanSelberg.KO w n) (t : _ ⧸ RamanujanSelberg.KO w n)).Finite) :
    (fun x => RamanujanSelberg.hecke w t h (e.symm x)) = ∑ c ∈ hfin.toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w c.out) (fun x => h (e.symm x)) := by
  funext x
  rw [Finset.sum_apply]
  simp only [RamanujanSelberg.hecke, rightTranslate_jF_transport e he]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]

end ArtinGaloisProofs.InvariantPairingHecke
