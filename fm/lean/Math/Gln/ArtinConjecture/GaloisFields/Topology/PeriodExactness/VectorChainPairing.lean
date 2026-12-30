import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.Nondegeneracy
import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.FiniteDimensionality
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CohomologicalEigenvalue.HeckeTerms
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodExactness
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev W : Type := List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N →₀ (X.δ → ℂ)

def dotProductPairing₂ (u : X.δ → ℂ) : (X.δ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := u ⬝ᵥ v
  map_add' v w := dotProduct_add _ _ _
  map_smul' c v := by simp [dotProduct_smul]

def pr (θ : ArtinGalois.DeRhamListComparison.Coc X) : W X →ₗ[ℂ] ℂ := Finsupp.lsum ℂ fun x => dotProductPairing₂ X (θ x.1 x.2)

def bd : W X →ₗ[ℂ] W X :=
  Finsupp.lsum ℂ fun x => ∑ k ∈ Finset.range x.1.length, ((-1 : ℂ) ^ k) • Finsupp.lsingle (x.1.eraseIdx k, x.2)

def R : Submodule ℂ (W X) := Submodule.span ℂ
  ({w | ∃ (γ : GL (Fin N) K) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ),
      w = Finsupp.single (s.map (γ * ·), iK K N γ * a) v - Finsupp.single (s, a) ((X.ρ false γ)ᵀ *ᵥ v)} ∪
   {w | ∃ u ∈ X.U, ∃ (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ),
      w = Finsupp.single (s, a * u) v - Finsupp.single (s, a) v} ∪
   {w | ∃ (a : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ), w = Finsupp.single ([], a) v})

theorem vectorChainPairing_single (θ : ArtinGalois.DeRhamListComparison.Coc X) (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    pr X θ (Finsupp.single x v) = θ x.1 x.2 ⬝ᵥ v := by
  simp [pr]; rfl

theorem bd_single (x : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    bd X (Finsupp.single x v) = ∑ k ∈ Finset.range x.1.length, ((-1 : ℂ) ^ k) • Finsupp.single (x.1.eraseIdx k, x.2) v := by
  simp [bd]
end

theorem exists_linear_comp_eq_and_vanish {V : Type} [AddCommGroup V] [Module ℂ V] (b : V →ₗ[ℂ] V) (S : Submodule ℂ V) (p : V →ₗ[ℂ] ℂ)
    (h : ∀ w, b w ∈ S → p w = 0) : ∃ g : V →ₗ[ℂ] ℂ, (∀ w, g (b w) = p w) ∧ ∀ r ∈ S, g r = 0 := by
  let L : (V × S) →ₗ[ℂ] V := b ∘ₗ LinearMap.fst ℂ _ _ + S.subtype ∘ₗ LinearMap.snd ℂ _ _
  let m : (V × S) →ₗ[ℂ] ℂ := p ∘ₗ LinearMap.fst ℂ _ _
  have hker : LinearMap.ker L ≤ LinearMap.ker m := by
    intro q hq
    rw [LinearMap.mem_ker] at hq ⊢
    have hq' : b q.1 + (q.2 : V) = 0 := hq
    apply h
    show b q.1 ∈ S
    rw [eq_neg_of_add_eq_zero_left hq']
    exact S.neg_mem q.2.2
  let m' := (LinearMap.ker L).liftQ m hker
  let f : LinearMap.range L →ₗ[ℂ] ℂ := m' ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have hgL : ∀ q, g (L q) = m q := by
    intro q
    have := LinearMap.congr_fun hg ⟨L q, LinearMap.mem_range_self L q⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]
    simp only [f, m', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image,
      Submodule.mkQ_apply, Submodule.liftQ_apply]
  refine ⟨g, fun w => ?_, fun r hr => ?_⟩
  · have := hgL (w, 0)
    simpa [L, m] using this
  · have := hgL (0, ⟨r, hr⟩)
    simpa [L, m] using this

theorem cob_eq {I A : Type} [AddCommGroup A] (c : List I → A) (s : List I) :
    cob c s = ∑ k ∈ Finset.range s.length, ((-1 : ℤ) ^ k) • c (s.eraseIdx k) := by
  induction s generalizing c with
  | nil => simp [cob]
  | cons x s ih =>
    rw [cob, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, pow_zero, one_smul, pow_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib]
    abel

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem dot_sum {ι : Type} (S : Finset ι) (g : ι → X.δ → ℂ) (v : X.δ → ℂ) :
    (∑ k ∈ S, g k) ⬝ᵥ v = ∑ k ∈ S, g k ⬝ᵥ v := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem vectorChainPairing_boundary (f : ArtinGalois.DeRhamListComparison.Coc X) (w : W X) : pr X f (bd X w) = pr X (cob f) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single x v =>
    rw [bd_single, map_sum, vectorChainPairing_single, cob_eq, Finset.sum_apply, dot_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, vectorChainPairing_single, Pi.smul_apply, smul_dotProduct, zsmul_eq_mul, smul_eq_mul]
    push_cast
    rfl

def ofF (Ψ : W X →ₗ[ℂ] ℂ) : ArtinGalois.DeRhamListComparison.Coc X := fun s a j => Ψ (Finsupp.single (s, a) (Pi.single j 1))

theorem cochainOfFunctional_dotProduct (Ψ : W X →ₗ[ℂ] ℂ) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) (v : X.δ → ℂ) :
    ofF X Ψ s a ⬝ᵥ v = Ψ (Finsupp.single (s, a) v) := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : X.δ → ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, Finsupp.single_finsetSum, map_sum]
  simp only [← Finsupp.smul_single, map_smul, smul_eq_mul, dotProduct, ofF]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem pairing_ofF_eq_self (Ψ : W X →ₗ[ℂ] ℂ) : pr X (ofF X Ψ) = Ψ := by
  apply Finsupp.lhom_ext
  intro x v
  rw [vectorChainPairing_single, cochainOfFunctional_dotProduct]

theorem invariant_cochainOfFunctional (Ψ : W X →ₗ[ℂ] ℂ) (hΨ : ∀ r ∈ R X, Ψ r = 0) : ArtinGalois.DeRhamListComparison.IsInvariantCochain X (ofF X Ψ) where
  nil := by
    funext a j
    exact hΨ _ (Submodule.subset_span (Or.inr ⟨a, _, rfl⟩))
  left γ s a := by
    funext j
    have h0 := hΨ _ (Submodule.subset_span (Or.inl (Or.inl ⟨γ, s, a, (Pi.single j 1 : X.δ → ℂ), rfl⟩)))
    rw [map_sub, sub_eq_zero] at h0
    change Ψ _ = _
    rw [h0, ← cochainOfFunctional_dotProduct]
    simp only [mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  right u hu s a := by
    funext j
    have h0 := hΨ _ (Submodule.subset_span (Or.inl (Or.inr ⟨u, hu, s, a, (Pi.single j 1 : X.δ → ℂ), rfl⟩)))
    rw [map_sub, sub_eq_zero] at h0
    exact h0

theorem cob_of_per (θ : ArtinGalois.DeRhamListComparison.Coc X) (h : ∀ w, bd X w ∈ R X → pr X θ w = 0) :
    ∃ ψ, ArtinGalois.DeRhamListComparison.IsInvariantCochain X ψ ∧ θ = cob ψ := by
  obtain ⟨g, hgb, hgR⟩ := exists_linear_comp_eq_and_vanish (bd X) (R X) (pr X θ) h
  refine ⟨ofF X g, invariant_cochainOfFunctional X g hgR, ?_⟩
  funext s a
  funext j
  have h2 := vectorChainPairing_boundary X (ofF X g) (Finsupp.single (s, a) (Pi.single j 1))
  rw [pairing_ofF_eq_self, hgb, vectorChainPairing_single, vectorChainPairing_single, dotProduct_single, dotProduct_single, mul_one, mul_one] at h2
  exact h2
end
end ArtinGaloisProofs.PeriodExactness
