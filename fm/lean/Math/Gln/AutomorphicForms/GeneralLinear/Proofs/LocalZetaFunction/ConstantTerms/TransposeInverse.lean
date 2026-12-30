import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ConstantTerms.LocalToGlobal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.Unimodularity
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.InverseTranspose

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.Proofs₂.LongWeylElement
variable {k : Type} [Field k] [NumberField k]

theorem perp [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hl : AllBlockMatrixIdentities) (hm : St_mat) (hc : St_cmp) (polarization_condition : GodementJacquet.St_pol) (hkil : HeckeKillsConstantTerm) (u : Pl k) (m : ℕ) (ϖ : (u.adicCompletion k)ˣ)
    (𝔥 : MvPolynomial ℕ ℂ → GL (Fin m) (u.adicCompletion k) →₀ ℂ) (a : Multiset ℂ) (hϖ : Unif u ϖ) (h𝔥 : IsHeckeRealisation₂ (n := m) u ϖ 𝔥) (p : ℕ) (hp : p ≤ m) :
    ∃ (F : MvPolynomial ℕ ℂ) (P : ℂ[X]) (c₀ : ℂ), P ≠ 0 ∧ c₀ ≠ 0 ∧ (∀ j ∈ F.vars, j ≤ m) ∧
      (∀ β : Multiset ℂ, β.card = m → MvPolynomial.eval (fun j => β.esymm j) F = ((β.powersetCard p).map fun I => P.eval (c₀ * I.prod)).prod) ∧
      ∀ Φ : G k (m + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → Sat u Φ a → ∀ g, IsUnipotentFromRow m (gv u g) →
        ∃ (θ : GL (Fin m) (u.adicCompletion k) → ℂ) (h₀ : GL (Fin m) (u.adicCompletion k)), IsRightSpherical u θ ∧ act (𝔥 F) θ = 0 ∧
          ∀ y, ct p Φ (g * up m.le_succ (finitePlaceEmbedding u y)) = θ (h₀ * y) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨P, hP0, hP⟩ := polarization_condition k u p (l + 1) ϖ a hϖ
  obtain ⟨F, c₀, hc0, hv, he, hk⟩ := hkil k u p l ϖ 𝔥 P hϖ h𝔥
  refine ⟨F, P, c₀, hP0, hc0, hv, he, fun Φ hΦ hq hs g hg => ?_⟩
  obtain ⟨θ, h₀, h1, h2, h3, h4⟩ := glob hb hl hm hc u p l ϖ a P hP Φ hΦ hq hs g hg
  exact ⟨θ, h₀, h2, hk θ h1 h2 h3, h4⟩

theorem constantTerm_finsupp_sum [AdeleTopologyProperties k] (A : St_avg) {n p : ℕ} {H : Type} (Φ : G k n → ℂ) (hΦ : Continuous Φ) (μ : H →₀ ℂ) (f : H → G k n) (g : G k n) :
    ct p (fun g => μ.sum fun y c => c * Φ (g * f y)) g = μ.sum fun y c => c * ct p Φ (g * f y) := by
  simp only [ct, avg, Finsupp.sum]
  rw [integral_finsetSum _ fun y _ => ((A k (Blk n p)).int _ (GeneralLinearForms.GodementJacquet.ConstantTermProperties.cF hΦ (g * f y))).const_mul (μ y) |>.congr (by simp only [mul_assoc]; rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  simp only [mul_assoc]

theorem act_zero {H : Type} [Group H] (μ : H →₀ ℂ) : act μ (0 : H → ℂ) = 0 := by
  funext g; simp [act]

section
variable {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {𝔥 : MvPolynomial ℕ ℂ → GL (Fin n) (v.adicCompletion k) →₀ ℂ}

theorem kill (h : IsHeckeRealisation₂ v ϖ 𝔥) (θ) (hθ : IsRightSpherical v θ) (F₀ F : MvPolynomial ℕ ℂ) (hd : F₀ ∣ F) (h0 : act (𝔥 F₀) θ = 0) : act (𝔥 F) θ = 0 := by
  obtain ⟨E, rfl⟩ := hd
  rw [mul_comm, h.mul _ _ _ hθ, h0, act_zero]

theorem RK_tinv_of_RK (hc : St_cmp) (θ) (hθ : IsRightSpherical v θ) : IsRightSpherical (n := n) v (θ ∘ transposeInverse₃) := by
  intro x hx g
  show θ (transposeInverse₃ (g * x)) = θ (transposeInverse₃ g)
  rw [invTranspose_mul₁₁, hθ _ (GeneralLinearForms.Proofs₂.PeriodInverseTranspose.inverseTranspose_mem_integralGL₃ hc v x hx)]

theorem dd (hc : St_cmp) (h : IsHeckeRealisation₂ v ϖ 𝔥) (θ) (hθ : IsRightSpherical v θ) (F : MvPolynomial ℕ ℂ) : act (𝔥 (dl n (dl n F))) θ = act (𝔥 F) θ := by
  rw [← h.dual _ θ hθ, ← h.dual _ _ (RK_tinv_of_RK hc θ hθ)]
  funext g
  have : (θ ∘ transposeInverse₃) ∘ transposeInverse₃ = θ := by funext x; simp [invTranspose_invTranspose₉]
  simp only [this, invTranspose_invTranspose₉]
end

theorem continuous_heckeAction (u : Pl k) {m : ℕ} (μ : GL (Fin m) (u.adicCompletion k) →₀ ℂ) (Φ : G k (m + 1) → ℂ) (hΦ : Continuous Φ) : Continuous (hkH u μ Φ) := by
  unfold hkH
  simp only [Finsupp.sum]
  exact continuous_finset_sum _ fun y _ => continuous_const.mul (hΦ.comp (continuous_id.mul continuous_const))

theorem heckeAction_rational_invariant (u : Pl k) {m : ℕ} (μ : GL (Fin m) (u.adicCompletion k) →₀ ℂ) (Φ : G k (m + 1) → ℂ) (hq : IsInvariantRationalUnipotentFromRow (m + 1) Φ) : IsInvariantRationalUnipotentFromRow (m + 1) (hkH u μ Φ) := by
  intro γ g hγ
  unfold hkH
  simp only [mul_assoc, hq γ _ hγ]

theorem rational_invariant_comp_transposeInverse {n : ℕ} (Φ : G k n → ℂ) (hq : IsInvariantRationalUnipotentFromRow n Φ) : IsInvariantRationalUnipotentFromRow n (Φ ∘ transposeInverse₃) := by
  intro γ g _
  show Φ (transposeInverse₃ (rat γ * g)) = Φ (transposeInverse₃ g)
  rw [invTranspose_mul₁₁]
  have : transposeInverse₃ (rat γ : G k n) = rat (transposeInverse₃ γ) := (map_invTranspose₄ _ γ).symm
  rw [this]
  exact hq _ _ (GeneralLinearForms.GodementJacquet.ConstantTermProperties.mem_fullRank_subgroup _)

theorem hkH_comp_tinv (u : Pl k) {m : ℕ} (μ : GL (Fin m) (u.adicCompletion k) →₀ ℂ) (Φ : G k (m + 1) → ℂ) :
    hkH u μ Φ ∘ transposeInverse₃ = fun g => μ.sum fun y c => c * (Φ ∘ transposeInverse₃) (g * up m.le_succ (finitePlaceEmbedding u (transposeInverse₃ y))) := by
  funext g
  show (μ.sum fun y c => c * Φ (transposeInverse₃ g * up m.le_succ (finitePlaceEmbedding u y))) = _
  congr 1
  funext y c
  show _ = c * Φ (transposeInverse₃ (g * up m.le_succ (finitePlaceEmbedding u (transposeInverse₃ y))))
  rw [invTranspose_mul₁₁, invTranspose_blockEmbed, GeneralLinearForms.Proofs₂.PeriodInverseTranspose.tinv_jFin_eq_jFin_tinv, invTranspose_invTranspose₉]

end GeneralLinearForms.Proofs₂.ConstantTermHeckeRecurrence₂
