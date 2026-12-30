import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.CharacterTwist
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence
open scoped Matrix

variable {x : LF}

lemma inverse_lFactor_cast {m n : ℕ} (h : m = n) (V : WD x m) (Φ : x.W) (s : ℂ) : (h ▸ V : WD x n).WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s := by
  subst h; rfl
lemma cast_eps {m n : ℕ} (h : m = n) (V : WD x m) (ε : EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    (h ▸ V : WD x n).eps ε Φ ψ s = V.eps ε Φ ψ s := by
  subst h; rfl

lemma nrm_inv (z : ℂ) (w : x.W) : (LF.nrm (-z) w)⁻¹ = LF.nrm z w := by
  unfold LF.nrm
  rw [← Complex.cpow_neg]; ring_nf

lemma nrm_ne' (z : ℂ) (w : x.W) : LF.nrm z w ≠ 0 :=
  (Complex.cpow_eq_zero_iff _ _).not.2 fun h => q_ne_zero x h.1

lemma twistIso_of_twist_by {n : ℕ} {V A U : WD x n} (μ g : x.W → ℂ) (hA : ∀ w, A.ρ w = μ w • V.ρ w) (hAN : A.N = V.N)
    (h : TwIso V U (fun w => μ w * g w)) : TwIso A U g := by
  obtain ⟨X, hN, hρ⟩ := h
  refine ⟨X, by rw [hN, hAN], fun w => ?_⟩
  rw [hρ w, hA w, smul_smul, mul_comm]

lemma twisted_place {n k n1 n2 nA nA' : ℕ} (ε : EpsilonFactorFunction) (V : WD x n) (W : WD x k) (V1 : WD x n1) (V2 : WD x n2)
    (A : WD x nA) (A' : WD x nA') (μ : x.W → ℂ) (z : ℂ) (hk : k = 1)
    (hW : ∀ w, W.ρ w = (μ w * LF.nrm (-z) w) • (1 : Mat k)) (hT : V.IsTensorProductWD W V1)
    (h2 : n1 = n2) (hd : (h2 ▸ V1 : WD x n2).IsDual V2) (hA : nA = n)
    (hAρ : ∀ w, (hA ▸ A : WD x n).ρ w = μ w • V.ρ w) (hAN : (hA ▸ A : WD x n).N = V.N) (hA2 : nA = nA') (hAd : (hA2 ▸ A : WD x nA').IsDual A')
    (Φ : x.W) (hΦ : LF.deg Φ = -1) (ψ : AddChar x.K Circle) (s : ℂ) :
    V1.eps ε Φ ψ s = A.eps ε Φ ψ (s - z) ∧ V1.WeilDeligneLFactorInv Φ s = A.WeilDeligneLFactorInv Φ (s - z) ∧ V2.WeilDeligneLFactorInv Φ s = A'.WeilDeligneLFactorInv Φ (s + z) := by
  subst hk
  have hl : n1 = n := by rw [hT.1, Nat.mul_one]
  subst hl h2 hA hA2
  have hW' : ∀ w, W.ρ w = (μ w * LF.nrm (-z) w) • 1 := hW
  have t1 : TwIso V V1 (fun w => μ w * LF.nrm (-z) w) := twistIso_of_tensor_character V W V1 _ hW' hT rfl
  have t2 : TwIso A V1 (LF.nrm (-z)) := twistIso_of_twist_by μ _ hAρ hAN t1
  have t3 : TwIso A' V2 (fun w => (LF.nrm (-z) w)⁻¹) := twistIso_dual _ (fun w => nrm_ne' _ w) t2 hAd hd
  have t3' : TwIso A' V2 (LF.nrm (-(-z))) := by
    have e : (fun w : x.W => (LF.nrm (-z) w)⁻¹) = LF.nrm (-(-z)) := funext fun w => by rw [nrm_inv, neg_neg]
    rwa [e] at t3
  refine ⟨epsilon_of_twistIso_norm ε A V1 z t2 Φ hΦ ψ s, ?_, ?_⟩
  · rw [inverse_lFactor_shift_of_unramified_twist A V1 z t2 Φ s, hΦ]; ring_nf
  · rw [inverse_lFactor_shift_of_unramified_twist A' V2 (-z) t3' Φ s, hΦ]; ring_nf

lemma one_dim (M : Mat 1) : M = (M 0 0) • (1 : Mat 1) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

lemma good_place {n m k n1 m1 n2 m2 : ℕ} (ε : EpsilonFactorFunction)
    (hWD : ∀ (n m : ℕ) (V : WD x n) (U : WD x m), V.tr = U.tr →
      ∃ h : m = n, ∃ g : GL (Fin n) ℂ, ∀ w, V.ρ w * g.val = g.val * (h ▸ U : WD x n).ρ w)
    (V : WD x n) (U : WD x m) (W : WD x k) (V1 : WD x n1) (U1 : WD x m1) (V2 : WD x n2) (U2 : WD x m2)
    (hk : k = 1) (htr : V.tr = U.tr) (hVN : V.N = 0) (hUN : U.N = 0) (hT : V.IsTensorProductWD W V1) (hT' : U.IsTensorProductWD W U1)
    (h2 : n1 = n2) (hd : (h2 ▸ V1 : WD x n2).IsDual V2) (h2' : m1 = m2) (hd' : (h2' ▸ U1 : WD x m2).IsDual U2)
    (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V1.eps ε Φ ψ s = U1.eps ε Φ ψ s ∧ V1.WeilDeligneLFactorInv Φ s = U1.WeilDeligneLFactorInv Φ s ∧ V2.WeilDeligneLFactorInv Φ s = U2.WeilDeligneLFactorInv Φ s := by
  subst hk
  obtain ⟨hmn, g, hg⟩ := hWD n m V U htr
  subst hmn
  have hl : n1 = m := by rw [hT.1, Nat.mul_one]
  have hl' : m1 = m := by rw [hT'.1, Nat.mul_one]
  subst hl hl' h2 h2'
  have hW : ∀ w, W.ρ w = (W.ρ w 0 0) • (1 : Mat 1) := fun w => one_dim _
  have t1 : TwIso V V1 (fun w => W.ρ w 0 0) := twistIso_of_tensor_character V W V1 _ hW hT rfl
  have t2 : TwIso U U1 (fun w => W.ρ w 0 0) := twistIso_of_tensor_character U W U1 _ hW hT' rfl
  have i0 : U.Iso V := ⟨g, by rw [hVN, hUN, Matrix.zero_mul, Matrix.mul_zero], fun w => hg w⟩
  have i1 : V1.Iso U1 := iso_of_twistIso_of_twistIso _ (twistIso_of_iso_of_twistIso _ i0 t1) t2
  have i2 : V2.Iso U2 := dual_iso i1 hd hd'
  exact ⟨(iso_eps i1 ε Φ ψ s).symm, (inverse_lFactor_eq_of_iso i1 Φ s).symm, (inverse_lFactor_eq_of_iso i2 Φ s).symm⟩

end ArtinGaloisProofs.LocalFactorComparisonTwist
