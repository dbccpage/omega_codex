import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.Superdiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormFinite
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.HaarModulus.MixedSpaceVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem maxInv_eq_inv_mul_max_sq {x : ℝ} (hx : 0 < x) : mx x = x⁻¹ * max x 1 ^ 2 := by
  unfold mx
  rcases le_total x 1 with h | h
  · rw [max_eq_right (h.trans ((one_le_inv₀ hx).2 h)), max_eq_right h]; ring
  · rw [max_eq_left (((inv_le_one₀ hx).2 h).trans h), max_eq_left h]; field_simp

theorem one_le_maxInv {x : ℝ} (hx : 0 < x) : 1 ≤ mx x := by
  unfold mx
  rcases le_total x 1 with h | h
  · exact le_max_of_le_right ((one_le_inv₀ hx).2 h)
  · exact le_max_of_le_left h

theorem mx_pow_le_pow_of_le {x : ℝ} (hx : 0 < x) {r R : ℕ} (h : r ≤ R) : mx x ^ r ≤ mx x ^ R :=
  pow_le_pow_right₀ (one_le_maxInv hx) h

theorem maxInv_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ mx x := zero_le_one.trans (one_le_maxInv hx)

section
variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

theorem prod_tau (F : {w : InfinitePlace k // w.IsReal} → ℝ) :
    ∏ w, F w = ∏ τ : k →+* ℂ, F ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by
  symm
  refine Fintype.prod_bijective
    (fun τ : k →+* ℂ => (⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ : {w : InfinitePlace k // w.IsReal}))
    ⟨fun τ τ' h => ?_, fun w => ⟨w.1.embedding, Subtype.ext (InfinitePlace.mk_embedding _)⟩⟩ _ _ fun _ => rfl
  rcases InfinitePlace.mk_eq_iff.1 (congrArg Subtype.val h) with h' | h'
  · exact h'
  · rw [← h', ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)]

theorem norm_E (x : EE k) : mixedEmbedding.norm x = ∏ τ : k →+* ℂ, ‖x.1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩‖ := by
  have : IsEmpty {w : InfinitePlace k // w.IsComplex} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  rw [GeneralLinearForms.Proofs₂.AdelicHaarModulus.norm_split]
  simp only [Fintype.prod_empty, mul_one]
  rw [prod_tau]
  rfl

theorem adeleRealComponent_apply (τ : k →+* ℂ) (x : Ad k) : grA τ x = (pinf x).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := rfl

theorem exp_ideleLogNorm_eq_prod (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) :
    Real.exp (ln a) = (∏ τ : k →+* ℂ, ‖grA τ a.val‖) * ∏ᶠ v : Pl k, ‖pv v a.val‖ := by
  unfold ln
  rw [Real.exp_log (mul_pos (GeneralLinearForms.Proofs₂.IdeleLogNorm.nrm_pos a) (GeneralLinearForms.Proofs₂.IdeleLogNorm.fp_pos hb a)), norm_E]
  rfl

theorem one_add_le (x : Ad k) : 1 + ‖pinf x‖ ≤ ∏ τ : k →+* ℂ, (1 + ‖grA τ x‖) := by
  have h1 : ∀ τ : k →+* ℂ, 1 ≤ 1 + ‖grA τ x‖ := fun τ => by linarith [norm_nonneg (grA τ x)]
  have hs : ∀ τ : k →+* ℂ, 1 + ‖grA τ x‖ ≤ ∏ σ : k →+* ℂ, (1 + ‖grA σ x‖) := fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
    exact le_mul_of_one_le_right (by linarith [h1 τ]) (Finset.one_le_prod₀ fun σ _ => h1 σ)
  have hP : 1 ≤ ∏ σ : k →+* ℂ, (1 + ‖grA σ x‖) := (h1 _).trans (hs (Classical.arbitrary _))
  have : ‖pinf x‖ ≤ ∏ σ : k →+* ℂ, (1 + ‖grA σ x‖) - 1 := by
    have C0 : 0 ≤ ∏ σ : k →+* ℂ, (1 + ‖grA σ x‖) - 1 := by linarith
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg C0).2 fun w => ?_, (pi_norm_le_iff_of_nonneg C0).2 fun w => ?_⟩
    · have hw : w = ⟨InfinitePlace.mk w.1.embedding, IsTotallyReal.isReal _⟩ := Subtype.ext (InfinitePlace.mk_embedding _).symm
      rw [hw]
      have := hs w.1.embedding
      rw [adeleRealComponent_apply] at this
      linarith
    · exact ((InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)).elim
  linarith
end

end GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms
