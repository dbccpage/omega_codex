import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.HermitianAction
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StokesLabels
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

section
variable {I A : Type} [AddCommGroup A]

theorem cob_ofFn : ∀ (m : ℕ) (G : List I → A) (σ : Fin (m + 1) → I),
    ArtinSoluble.Z.K.cob G (List.ofFn σ) = ∑ k : Fin (m + 1), ((-1 : ℤ) ^ k.val) • G (List.ofFn fun a => σ (k.succAbove a))
  | 0, G, σ => by
    rw [List.ofFn_succ]
    simp [ArtinSoluble.Z.K.cob]
  | m + 1, G, σ => by
    rw [List.ofFn_succ, ArtinSoluble.Z.K.cob, cob_ofFn m]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.ofFn_succ (f := fun a => σ ((Fin.succ j).succAbove a))]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

theorem cob_face {α : Type} (n : ℕ) (e : n = n - 1 + 1) (G : List α → A) (σ : Fin n → α) :
    ∑ k : Fin (n - 1 + 1), ((-1 : ℤ) ^ k.val) • G (List.ofFn fun a => σ (e ▸ k.succAbove a)) =
      ArtinSoluble.Z.K.cob G (List.ofFn σ) := by
  cases n with
  | zero => exact absurd e (by omega)
  | succ m => rw [cob_ofFn m]; rfl
end

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem integ_translate_labelSimplexChain {A : Type} [AddCommGroup A] (X : Setup K N) (L : X.Z → GL (Fin N) K) {d : ℕ}
    (ch : (Fin d → X.Z) →₀ ℤ) (h : FiniteAdelicGeneralLinear₂ K N) (G : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    ArtinSoluble.L.Op.integ (translateChain₂ h (labelSimplexChain X L ch)) G =
      ∑ σ ∈ ch.support, ch σ • G (List.ofFn fun i => L (σ i)) ((X.tag σ).out * h) := by
  unfold ArtinSoluble.L.Op.integ translateChain₂ labelSimplexChain
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intros; simp [add_smul])]
  rw [Finsupp.sum_sum_index (by intros; simp) (by intros; simp [add_smul])]
  simp only [Finsupp.sum_single_index, zero_smul]
  rfl

theorem vertexAction_one₂ (X : Setup K N) (z : X.Z) : X.vertexAction₂ 1 z = z := by
  refine Prod.ext ?_ ?_
  · funext σ
    show ArtinGaloisProofs.z6quo.hermitianCongruence ((1 : GL (Fin N) K).val.map σ.1) (z.1 σ) = z.1 σ
    rw [Units.val_one, Matrix.map_one _ (map_zero σ.1) (map_one σ.1), ArtinGaloisProofs.z6quo.hermitianCongruence_one]
  · show iK K N 1 • z.2 = z.2
    rw [map_one, one_smul]

theorem vertexAction_vertexAction (X : Setup K N) (g g' : GL (Fin N) K) (z : X.Z) : X.vertexAction₂ g (X.vertexAction₂ g' z) = X.vertexAction₂ (g * g') z := by
  refine Prod.ext ?_ ?_
  · funext σ
    show ArtinGaloisProofs.z6quo.hermitianCongruence (g.val.map σ.1) (ArtinGaloisProofs.z6quo.hermitianCongruence (g'.val.map σ.1) (z.1 σ)) =
      ArtinGaloisProofs.z6quo.hermitianCongruence ((g * g').val.map σ.1) (z.1 σ)
    rw [Units.val_mul, Matrix.map_mul, ArtinGaloisProofs.z6quo.hermitianCongruence_mul]
  · show iK K N g • iK K N g' • z.2 = iK K N (g * g') • z.2
    rw [map_mul, mul_smul]

end ArtinGaloisProofs.StokesLabels
