import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.UnitaryWeightModel
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.LaurentDensity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter MvPolynomial
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.CoefficientsAtInfinityIso
open AutomorphicCohomology.TensorUniformDenominator

section rat
variable {T : Type} [Fintype T] {n : ℕ}

theorem rat_congr {f g : (T → GL (Fin n) ℂ) → ℂ} (hg : Rat g) (e : ∀ x, f x = g x) : Rat f := by
  obtain rfl : f = g := funext e
  exact hg

theorem rat_const (c : ℂ) : Rat (fun _ => c : (T → GL (Fin n) ℂ) → ℂ) := ⟨0, C c, fun x => by simp⟩

theorem rat_add {f g : (T → GL (Fin n) ℂ) → ℂ} (hf : Rat f) (hg : Rat g) : Rat fun x => f x + g x := by
  obtain ⟨m, P, e⟩ := hf
  obtain ⟨k, Q, e'⟩ := hg
  refine ⟨m + k, P * (∏ τ, DeterminantPolynomialAt τ) ^ k + Q * (∏ τ, DeterminantPolynomialAt τ) ^ m, fun x => ?_⟩
  simp only [map_add, map_mul, map_pow, map_prod, ev_DP, ← e x, ← e' x, pow_add]
  ring

theorem rat_sum {J : Type} (s : Finset J) {f : J → (T → GL (Fin n) ℂ) → ℂ} (h : ∀ j ∈ s, Rat (f j)) :
    Rat fun x => ∑ j ∈ s, f j x := by
  induction s using Finset.induction with
  | empty => exact rat_congr (rat_const 0) fun x => by simp
  | insert a s ha ih =>
    exact rat_congr (rat_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
      fun x => Finset.sum_insert ha

theorem rat_eval {Q : Type} (F : MvPolynomial Q ℂ) {g : Q → (T → GL (Fin n) ℂ) → ℂ} (hg : ∀ q, Rat (g q)) :
    Rat fun x => eval (fun q => g q x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => exact rat_congr (rat_const a) fun x => eval_C a
  | add p q hp hq => exact rat_congr (rat_add hp hq) fun x => map_add _ p q
  | mul_X p q hp => exact rat_congr (hp.mul (hg q)) fun x => by simp

theorem rat_entry (τ : T) (a b : Fin n) : Rat fun x : T → GL (Fin n) ℂ => (x τ).val a b :=
  ⟨0, X (τ, a, b), fun x => by simp [en]⟩

theorem rat_det (τ : T) : Rat fun x : T → GL (Fin n) ℂ => (x τ).val.det :=
  ⟨0, DeterminantPolynomialAt τ, fun x => by simp [ev_DP]⟩

theorem det_ne (g : GL (Fin n) ℂ) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem rat_inv_det (τ : T) : Rat fun x : T → GL (Fin n) ℂ => ((x τ).val.det)⁻¹ := by
  refine ⟨1, ∏ t ∈ Finset.univ.erase τ, DeterminantPolynomialAt t, fun x => ?_⟩
  rw [pow_one, map_prod, ← Finset.mul_prod_erase _ (fun t => (x t).val.det) (Finset.mem_univ τ), ← mul_assoc,
    inv_mul_cancel₀ (det_ne _), one_mul]
  exact Finset.prod_congr rfl fun t _ => (ev_DP t x).symm

theorem rat_inv_entry (τ : T) (a b : Fin n) : Rat fun x : T → GL (Fin n) ℂ => ((x τ)⁻¹).val a b := by
  have hadj : Rat fun x : T → GL (Fin n) ℂ => (x τ).val.adjugate a b := by
    refine ⟨0, (Matrix.of fun i k => (X (τ, i, k) : MvPolynomial (T × Fin n × Fin n) ℂ)).adjugate a b, fun x => ?_⟩
    rw [pow_zero, mul_one]
    have h := (MvPolynomial.eval (en x)).map_adjugate
      (Matrix.of fun i k => (X (τ, i, k) : MvPolynomial (T × Fin n × Fin n) ℂ))
    have h2 : (MvPolynomial.eval (en x)).mapMatrix
        (Matrix.of fun i k => (X (τ, i, k) : MvPolynomial (T × Fin n × Fin n) ℂ)) = (x τ).val := by
      ext i k; simp [en]
    rw [h2] at h
    exact (congrFun (congrFun h a) b).symm
  refine rat_congr ((rat_inv_det τ).mul hadj) fun x => ?_
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem rat_dens {K : Type} [Field K] [NumberField K] {f : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ} (hf : Rat f)
    (h0 : ∀ γ : GL (Fin n) K, f (fun τ => Matrix.GeneralLinearGroup.map τ γ) = 0) (x : (K →+* ℂ) → GL (Fin n) ℂ) :
    f x = 0 := by
  obtain ⟨m, P, e⟩ := hf
  have key := ArtinGaloisProofs.TorusLaurentCharacters.dens (τ := Fin n × Fin n) (P * ∏ τ, DeterminantPolynomialAt τ) (fun A => by
    let Mx : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => A (a, b)
    have hdet : ∀ τ : K →+* ℂ,
        eval (fun p : (K →+* ℂ) × Fin n × Fin n => p.1 (A p.2)) (DeterminantPolynomialAt τ) = τ Mx.det := fun τ => by
      rw [DeterminantPolynomialAt, RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      simp [Mx]
    rw [map_mul, map_prod]
    by_cases hd : Mx.det = 0
    · have ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (by rw [hdet, hd, map_zero]), mul_zero]
    · have he := e (fun τ => Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.mkOfDetNeZero Mx hd))
      rw [h0, zero_mul] at he
      refine mul_eq_zero_of_left ?_ _
      exact he.symm) (en x)
  rw [map_mul, map_prod, ← e x] at key
  have hne : (∏ τ : K →+* ℂ, eval (en x) (DeterminantPolynomialAt τ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => by
    rw [ev_DP]; exact det_ne _
  rcases mul_eq_zero.1 key with h | h
  · exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun τ _ => det_ne _))
  · exact absurd h hne

end rat

section repr
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def twT (x : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ :=
  fun ι => if Phi D j ι then x ι else inverseTransposeHom₄ (x ι)

theorem rat_twT_entry (ι : D.K →+* ℂ) (a b : Fin D.N) : Rat fun x => (twT D j x ι).val a b := by
  by_cases h : Phi D j ι
  · exact rat_congr (rat_entry ι a b) fun x => by rw [twT, if_pos h]
  · refine rat_congr (rat_inv_entry ι b a) fun x => ?_
    rw [twT, if_neg h]; rfl

theorem rat_twT_inv_det (ι : D.K →+* ℂ) : Rat fun x => ((twT D j x ι).val.det)⁻¹ := by
  by_cases h : Phi D j ι
  · exact rat_congr (rat_inv_det ι) fun x => by rw [twT, if_pos h]
  · refine rat_congr (rat_det ι) fun x => ?_
    rw [twT, if_neg h]
    show ((((x ι)⁻¹).val)ᵀ.det)⁻¹ = _
    rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]

theorem rho_twT_eq_Rl_mulVec {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (hE : IsArchimedeanExtension D j σ ρi) (l : ArtinGalois.RCt.WeightWithModels D.K D.N)
    (e : V ≃ₗ[ℂ] (l.δ → ℂ))
    (he : ∀ γ v p, e (σ γ v) p = ∑ q, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * e v q)
    (x : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (v : V) :
    e (ρi (twT D j x) v) = ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l x *ᵥ e v := by
  obtain ⟨hc, hp⟩ := hE
  funext p
  refine sub_eq_zero.1 (rat_dens (f := fun x => e (ρi (twT D j x) v) p - (ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l x *ᵥ e v) p) ?_ ?_ x)
  · obtain ⟨Q, m, hQ⟩ := hp v ((LinearMap.proj p).comp e.toLinearMap)
    have h1 : Rat fun x => e (ρi (twT D j x) v) p := by
      refine rat_congr ((rat_eval Q (g := fun q x => (twT D j x q.1).val q.2.1 q.2.2)
        fun q => rat_twT_entry D j q.1 q.2.1 q.2.2).mul (Rat.prod Finset.univ (f := fun ι x => ∏ _k : Fin m, ((twT D j x ι).val.det)⁻¹)
          fun ι _ => Rat.prod _ fun _ _ => rat_twT_inv_det D j ι)) fun x => ?_
      have h := hQ (twT D j x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply] at h
      rw [h, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      exact Finset.prod_congr rfl fun ι _ => by simp
    refine rat_congr (rat_add h1 ((rat_const (-1)).mul (rat_sum Finset.univ
      (f := fun q x => ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l x p q * e v q) fun q _ => (ArtinGaloisProofs.TotallyComplexHighestWeight.rat_embeddingProductRepresentation l p q).mul (rat_const _)))) fun x => ?_
    simp only [Matrix.mulVec, dotProduct]; ring
  · intro γ
    have hσ : ρi (twT D j fun τ => Matrix.GeneralLinearGroup.map τ γ) = σ γ := (hc γ).symm
    rw [hσ, he, sub_eq_zero]
    have hR : ArtinGaloisProofs.TotallyComplexHighestWeight.EmbeddingProductRepresentation l (fun τ => Matrix.GeneralLinearGroup.map τ γ) =
        Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
      rw [ArtinGaloisProofs.TotallyComplexHighestWeight.weightEntries_eq_tensor_kronecker]
      show tn _ = tn _
      congr 1
    rw [hR]; rfl

end repr
end ArtinGaloisProofs.CoefficientsAtInfinityIso
