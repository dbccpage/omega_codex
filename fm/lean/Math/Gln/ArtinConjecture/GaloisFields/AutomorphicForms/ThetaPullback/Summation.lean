import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.ThetaSummand
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

theorem norm_det_le {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) (c : ℝ)
    (hc : ∀ i j, ‖A i j‖ ≤ c) : ‖A.det‖ ≤ (Fintype.card J).factorial * c ^ Fintype.card J := by
  have c0 : ∀ i j, 0 ≤ c := fun i j => (norm_nonneg _).trans (hc i j)
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm J, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm J, c ^ Fintype.card J := Finset.sum_le_sum fun σ _ => by
        have e : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [e, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hc _ _)
    _ = (Fintype.card J).factorial * c ^ Fintype.card J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem hasSum_main (hT : T1a) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ)
    (hG : Good (X.frac P φ a a' v' v)) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone)
    (w : X.ι → X.H × X.H) :
    HasSum (fun l : GL (Fin N) K => φ (a⁻¹ * iK K N l * a').val *
      cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v))
    ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)) * theta (X.frac P φ a a' v' v) (X.form x x')
      fun i => X.formDerivative x x' (w i)) := by
  obtain ⟨σ₀, hσ₀⟩ := phi_ne X
  have : Nonempty X.ι := ⟨(⟨σ₀, hσ₀⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩
  have hC : ({X.form x x'} : Set (X.ι → X.ι → ℂ)) ⊆ Dom X.ι :=
    Set.singleton_subset_iff.mpr (form_dom X x x' hx hx')
  obtain ⟨b, hb, hbd⟩ := ((hT X.ι (X.frac P φ a a' v' v) hG).2 _ hC isCompact_singleton).1
  set n := Fintype.card X.ι
  set A : X.ι → X.ι → X.ι → ℂ := fun i => X.formDerivative x x' (w i)
  set C0 : ℝ := ∑ i, ∑ j, ∑ m, ‖A i j m‖
  have hsum : Summable (ThetaSummandAt X P φ a a' v' v x x' w) := by
    refine Summable.of_norm_bounded (g := fun l => (n.factorial * C0 ^ n : ℝ) * b l) (hb.mul_left _) fun l => ?_
    have hent : ∀ i j, ‖(Matrix.of fun i => Matrix.of (A i) *ᵥ star l) i j‖ ≤ C0 * (1 + ‖l‖) := by
      intro i j
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ m, ‖A i j m * star l m‖ ≤ ‖A i j m‖ * (1 + ‖l‖) := fun m => by
        rw [norm_mul, Pi.star_apply, norm_star]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm l m).trans (le_add_of_nonneg_left zero_le_one))
          (norm_nonneg _)
      refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ∑ m, ‖A i j m‖ ≤ ∑ j', ∑ m, ‖A i j' m‖ :=
            Finset.single_le_sum (f := fun j' => ∑ m, ‖A i j' m‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
        _ ≤ C0 := Finset.single_le_sum (f := fun i' => ∑ j', ∑ m, ‖A i' j' m‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.mem_univ i)
    have hd := norm_det_le _ _ hent
    have hb1 := hbd (X.form x x') rfl l
    have hC0 : 0 ≤ C0 := by positivity
    unfold ThetaSummandAt
    rw [norm_mul]
    calc ‖X.frac P φ a a' v' v l (Matrix.of (X.form x x') *ᵥ star l) *
          cexp (-ArtinSoluble.Z.K.herm (Matrix.of (X.form x x')) l l)‖ *
          ‖(Matrix.of fun i => Matrix.of (X.formDerivative x x' (w i)) *ᵥ star l).det‖
        ≤ ‖X.frac P φ a a' v' v l (Matrix.of (X.form x x') *ᵥ star l) *
          cexp (-ArtinSoluble.Z.K.herm (Matrix.of (X.form x x')) l l)‖ * (n.factorial * (C0 * (1 + ‖l‖)) ^ n) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = (n.factorial * C0 ^ n) * (‖X.frac P φ a a' v' v l (Matrix.of (X.form x x') *ᵥ star l) *
          cexp (-ArtinSoluble.Z.K.herm (Matrix.of (X.form x x')) l l)‖ * (1 + ‖l‖) ^ n) := by rw [mul_pow]; ring
      _ ≤ (n.factorial * C0 ^ n) * b l := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have h1 : HasSum (ThetaSummandAt X P φ a a' v' v x x' w) (theta (X.frac P φ a a' v' v) (X.form x x') A) := by
    rw [theta_eq]; exact hsum.hasSum
  have h2 : HasSum (ThetaSummandAt X P φ a a' v' v x x' w ∘ emb X) (theta (X.frac P φ a a' v' v) (X.form x x') A) := by
    refine ((emb_inj X).hasSum_iff fun l hl => ?_).mpr h1
    simp only [ThetaSummandAt, frac_off X P φ a a' v' v l _ hl, zero_mul]
  have h3 : HasSum ((ThetaSummandAt X P φ a a' v' v x x' w ∘ emb X) ∘ (Units.val : GL (Fin N) K → Matrix (Fin N) (Fin N) K))
      (theta (X.frac P φ a a' v' v) (X.form x x') A) := by
    refine (Units.val_injective.hasSum_iff fun k hk => ?_).mpr h2
    have hdet : k.det = 0 := by
      by_contra hne
      exact hk ⟨(Matrix.isUnit_iff_isUnit_det k).mpr (isUnit_iff_ne_zero.mpr hne) |>.unit, rfl⟩
    simp only [Function.comp, ThetaSummandAt, sing_det X x x' hx hx' k hdet w, mul_zero]
  have h4 := h3.mul_left ((-1) ^ (X.Φ.card * (N * (N - 1) / 2)))
  exact (congrArg (fun f => HasSum f _) (funext fun l => term_eq X P hP φ a a' v' v x x' hx hx' w l)).mpr h4

end ArtinGaloisProofs.z6pull
