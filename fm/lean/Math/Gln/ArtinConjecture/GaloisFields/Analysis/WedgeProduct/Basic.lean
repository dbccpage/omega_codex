import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WedgeAndStokes
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Alternating.DomCoprod
set_option autoImplicit false
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.WedgeExtDeriv

open Equiv Fin

variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Alt {ι : Type} [Fintype ι] [DecidableEq ι] (G : (ι → E) → F) (w : ι → E) : F :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) • G (fun i => w (σ i))

theorem alt_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (G : (ι → E) → F) (w : κ → E) :
    Alt G (fun i => w (e i)) = Alt (fun u => G (fun i => u (e i))) w := by
  refine Fintype.sum_equiv e.permCongr _ _ (fun σ => ?_)
  simp [Equiv.Perm.sign_permCongr]

theorem alt_perm {ι : Type} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) (G : (ι → E) → F) (w : ι → E) :
    Alt (fun u => G (fun i => u (π i))) w = ((Equiv.Perm.sign π : ℤ) : ℝ) • Alt G w := by
  simp only [Alt, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun σ => ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem alt_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (c : κ → ℝ) (G : κ → (ι → E) → F)
    (w : ι → E) : Alt (fun u => ∑ k, c k • G k u) w = ∑ k, c k • Alt (G k) w := by
  simp only [Alt, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun σ _ => smul_comm _ _ _))

theorem alt_succ {n : ℕ} (G : (Fin (n + 1) → E) → F) (w : Fin (n + 1) → E) :
    Alt G w = ∑ i : Fin (n + 1), ((-1 : ℝ) ^ i.val) •
      Alt (fun u => G (Fin.cons (w i) u)) (Fin.removeNth i w) := by
  let f : Fin (n + 1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun ie =>
    (Fin.cycleRange ie.1).symm * Equiv.Perm.decomposeFin.symm (0, ie.2)
  have h0 : ∀ i e, f (i, e) 0 = i := fun i e => by simp [f]
  have hs : ∀ i e j, f (i, e) j.succ = i.succAbove (e j) := fun i e j => by simp [f]
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, e⟩ ⟨i', e'⟩ h
      have : i = i' := by rw [← h0 i e, h, h0]
      subst this
      congr 1
      ext j : 1
      exact Fin.succAbove_right_injective (p := i) (by rw [← hs, h, hs])
    · simp [Fintype.card_perm, Nat.factorial_succ]
  simp only [Alt, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.ofBijective f hb) _ _ ?_).symm
  rintro ⟨i, e⟩
  have hc : (Fin.cons (w i) (fun k => Fin.removeNth i w (e k)) : Fin (n + 1) → E) = fun k => w (f (i, e) k) := by
    funext k
    induction k using Fin.cases with
    | zero => simp [h0]
    | succ k => simp [hs, Fin.removeNth_apply]
  simp only [Equiv.ofBijective_apply, smul_smul, hc]
  simp [f, Fin.sign_cycleRange]

variable (B : V →L[ℝ] W →L[ℝ] F)

theorem wedge_eq_smul_alternatization {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c w = ((p.factorial * r.factorial : ℕ) : ℝ)⁻¹ •
      Alt (fun u => B (a fun i => u (Fin.castAdd r i)) (c fun i => u (Fin.natAdd p i))) w := by
  have h := alt_equiv (finSumFinEquiv (m := p) (n := r))
    (fun u : Fin p ⊕ Fin r → E => B (a fun i => u (.inl i)) (c fun i => u (.inr i))) w
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h
  rw [← h]
  rfl

def base {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W) :
    MultilinearMap ℝ (fun _ : Fin p ⊕ Fin r => E) F :=
  (TensorProduct.lift B.toLinearMap₁₂).compMultilinearMap
    (MultilinearMap.domCoprod a.toAlternatingMap.toMultilinearMap c.toAlternatingMap.toMultilinearMap)

def am {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W) : E [⋀^Fin (p + r)]→ₗ[ℝ] F :=
  ((p.factorial * r.factorial : ℕ) : ℝ)⁻¹ •
    (MultilinearMap.alternatization (base B a c)).domDomCongr finSumFinEquiv

theorem am_apply {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    am B a c w = ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c w := by
  simp only [am, ArtinGalois.StokesWedgeAlexanderWhitney.gw, AlternatingMap.smul_apply, AlternatingMap.domDomCongr_apply,
    MultilinearMap.alternatization_apply, base]
  congr 1
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

theorem norm_wedge_le₂ {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    ‖ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c w‖ ≤ (((p.factorial * r.factorial : ℕ) : ℝ)⁻¹ *
      Fintype.card (Equiv.Perm (Fin p ⊕ Fin r)) * ‖B‖) * ‖a‖ * ‖c‖ * ∏ i, ‖w i‖ := by
  rw [ArtinGalois.StokesWedgeAlexanderWhitney.gw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  have := fun τ : Equiv.Perm (Fin p ⊕ Fin r) => show ‖((Equiv.Perm.sign τ : ℤ) : ℝ) •
      B (a fun i => w (finSumFinEquiv (τ (.inl i)))) (c fun i => w (finSumFinEquiv (τ (.inr i))))‖ ≤
        ‖B‖ * (‖a‖ * (‖c‖ * ∏ i, ‖w i‖)) from by
    have hs : ‖((Equiv.Perm.sign τ : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [norm_smul, hs, one_mul, ← Equiv.prod_comp (τ.trans finSumFinEquiv), Fintype.prod_sum_type]
    refine (B.le_opNorm₂ _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (a.le_opNorm _) (norm_nonneg B)) (c.le_opNorm _)
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    simp only [Equiv.trans_apply]
    ring
  refine (Finset.sum_le_sum (fun τ _ => this τ)).trans (le_of_eq ?_)
  simp

def wedge (p r : ℕ) :
    (E [⋀^Fin p]→L[ℝ] V) →L[ℝ] (E [⋀^Fin r]→L[ℝ] W) →L[ℝ] (E [⋀^Fin (p + r)]→L[ℝ] F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a c => (am B a c).mkContinuous
      (((p.factorial * r.factorial : ℕ) : ℝ)⁻¹ * Fintype.card (Equiv.Perm (Fin p ⊕ Fin r)) * ‖B‖ * ‖a‖ * ‖c‖)
      (fun w => by rw [am_apply]; exact norm_wedge_le₂ B a c w))
      (fun a a' c => by ext w; simp [am_apply, ArtinGalois.StokesWedgeAlexanderWhitney.gw, smul_add, Finset.sum_add_distrib])
      (fun k a c => by ext w; simp [am_apply, ArtinGalois.StokesWedgeAlexanderWhitney.gw, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm])
      (fun a c c' => by ext w; simp [am_apply, ArtinGalois.StokesWedgeAlexanderWhitney.gw, smul_add, Finset.sum_add_distrib])
      (fun k a c => by ext w; simp [am_apply, ArtinGalois.StokesWedgeAlexanderWhitney.gw, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm]))
    (((p.factorial * r.factorial : ℕ) : ℝ)⁻¹ * Fintype.card (Equiv.Perm (Fin p ⊕ Fin r)) * ‖B‖)
    (fun a c => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ ?_ ?_
      · positivity
      intro w
      simp only [LinearMap.mk₂_apply, AlternatingMap.coe_mkContinuous, am_apply]
      exact norm_wedge_le₂ B a c w)

theorem wedge_apply {p r : ℕ} (a : E [⋀^Fin p]→L[ℝ] V) (c : E [⋀^Fin r]→L[ℝ] W) (w : Fin (p + r) → E) :
    wedge B p r a c w = ArtinGalois.StokesWedgeAlexanderWhitney.gw B a c w := am_apply B a c w

end ArtinGaloisProofs.WedgeExtDeriv
