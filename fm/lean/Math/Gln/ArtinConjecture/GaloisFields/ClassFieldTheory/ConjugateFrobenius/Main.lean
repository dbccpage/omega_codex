import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.GaloisConjugates
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.Reciprocity
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.RankOneReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep Ql)

lemma gl_one_eq_one_of_apply_eq_one {p : ℕ} [Fact p.Prime] (x : GL (Fin 1) (Ql p))
    (h : (x : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0 = 1) : x = 1 := by
  ext a b
  fin_cases a; fin_cases b
  simpa using h

lemma gl_one_det_eq_apply {p : ℕ} [Fact p.Prime] (x : GL (Fin 1) (Ql p)) :
    ((Matrix.GeneralLinearGroup.det x : (Ql p)ˣ) : Ql p) = (x : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]

lemma two_norm {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) : ‖(2 : Ql p)‖ = 1 := by
  have e : (2 : Ql p) = algebraMap ℚ_[p] (Ql p) ((2 : ℕ) : ℚ_[p]) := by
    rw [Nat.cast_ofNat, map_ofNat]
  rw [e, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes (Fact.out) Nat.prime_two).2 (by omega)

lemma sq_one {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (y : Ql p) (h2 : y * y = 1) (hn : ‖y - 1‖ < 1) : y = 1 := by
  rcases mul_self_eq_one_iff.1 h2 with h | h
  · exact h
  · exfalso
    rw [h, show (-1 : Ql p) - 1 = -2 by ring, norm_neg, two_norm hp] at hn
    exact lt_irrefl _ hn

theorem r11_1_of (hR : N_Recip) (hPr : N_Primes) : ArtinGalois.ReciprocityTheoremAssembly.ConjugateFrobeniusLemma := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.ConjugateFrobeniusLemma
  intro h10 B D A L hL hKL P f hP hp hf i j hij
  have hfK : f ∈ Gal A.TildeCompositumField := gal_anti hKL hf.1
  have gi : (A.t i)⁻¹ * f * A.t i ∈ Gal (D.kF ⊔ A.M) := gal_Kt_le_gal_sup A (conjugate_mem_gal_of_mem A hfK i)
  have gj : (A.t j)⁻¹ * f * A.t j ∈ Gal (D.kF ⊔ A.M) := gal_Kt_le_gal_sup A (conjugate_mem_gal_of_mem A hfK j)
  have hFM : Gal (D.kF ⊔ A.M) ≤ Gal D.F :=
    gal_anti ((le_sup_right : D.F ≤ B.E ⊔ D.F).trans (le_sup_left : D.kF ≤ D.kF ⊔ A.M))
  have hEM : Gal (D.kF ⊔ A.M) ≤ Gal B.E :=
    gal_anti ((le_sup_left : B.E ≤ B.E ⊔ D.F).trans (le_sup_left : D.kF ≤ D.kF ⊔ A.M))
  have hKE : Gal D.K ≤ Gal B.E := gal_anti D.hEK
  have eKt : Gal A.TildeCompositumField = Gal D.K ⊓ Gal A.Mt := gal_sup _ _
  refine ⟨fun he => ?_, fun hs he => ?_⟩
  · have key := hR h10 B D A L hL hKL P f hP hp hf i j hij he A.c0 A.hc0 A.ψ A.rep
      (fun Q hQ hpQ g hg => A.unrψ Q hQ hpQ g hg)
    rw [A.anti A.c0 A.hc0 _ gi, A.anti A.c0 A.hc0 _ gj] at key
    set u := A.ψ ((A.t i)⁻¹ * f * A.t i) with hu
    set v := A.ψ ((A.t j)⁻¹ * f * A.t j) with hv
    set r := A.ψ ((A.t i)⁻¹ * f * A.t i * ((A.t j)⁻¹ * f * A.t j)⁻¹) with hr
    have hrv : r * v = u := by
      rw [hr, hv, ← A.rep.1 _ (mul_mem gi (inv_mem gj)) _ gj, inv_mul_cancel_right]
    have kd := congrArg Matrix.GeneralLinearGroup.det key
    have rd := congrArg Matrix.GeneralLinearGroup.det hrv
    simp only [map_mul, map_inv] at kd rd
    rw [← rd, mul_inv_cancel_right, mul_inv, inv_inv, inv_mul_cancel_right] at kd
    have h2 : ((Matrix.GeneralLinearGroup.det r : (Ql B.p)ˣ) : Ql B.p) *
        ((Matrix.GeneralLinearGroup.det r : (Ql B.p)ˣ) : Ql B.p) = 1 := by
      rw [← Units.val_mul]
      conv_lhs => arg 1; arg 2; rw [kd]
      rw [mul_inv_cancel, Units.val_one]
    rw [gl_one_det_eq_apply] at h2
    have hn := A.prop _ (mul_mem gi (inv_mem gj))
    have r1 : r = 1 := gl_one_eq_one_of_apply_eq_one r (sq_one B.h7 _ h2 hn)
    rw [← hrv, r1, one_mul]
  · exfalso
    rcases hPr h10 B D A L hL hKL P f hP hp hf i j hij he A.c0 A.hc0 with ⟨σ, hσ, hd⟩ | ⟨σ, hσ, hd⟩
    · have ti := t_mem A i
      have tj := t_mem A j
      have hF : A.t i * σ * (A.t j)⁻¹ ∈ Gal D.F :=
        mul_mem (mul_mem (K_le_F ti) (hFM hσ)) (inv_mem (K_le_F tj))
      have hK : A.t i * σ * (A.t j)⁻¹ ∈ Gal A.TildeCompositumField := hs ⟨hd, hF⟩
      have hK' := hK
      rw [eKt, Subgroup.mem_inf] at hK'
      have sK : σ ∈ Gal D.K := by
        have := mul_mem (mul_mem (inv_mem ti) hK'.1) tj
        simpa [mul_assoc] using this
      have sM : σ ∈ Gal A.M := gal_anti (le_sup_right : A.M ≤ D.kF ⊔ A.M) hσ
      have k1 := conjugate_mem_gal_of_mem A (inv_mem hK) j
      rw [eKt, Subgroup.mem_inf] at k1
      have hmem : σ * ((A.t j)⁻¹ * (A.t i * σ * (A.t j)⁻¹)⁻¹ * A.t j) ∈ Gal (D.K ⊔ A.M) := by
        rw [gal_sup, Subgroup.mem_inf]
        exact ⟨mul_mem sK k1.1, mul_mem sM (gal_Mt_le_gal_M A k1.2)⟩
      have e : σ * ((A.t j)⁻¹ * (A.t i * σ * (A.t j)⁻¹)⁻¹ * A.t j) = (A.t i)⁻¹ * A.t j := by group
      rw [e] at hmem
      exact hij (A.cos.2.1 i j hmem)
    · have ti := t_mem A i
      have hF : A.t i * σ * A.c0 * (A.t i)⁻¹ ∈ Gal D.F :=
        mul_mem (mul_mem (mul_mem (K_le_F ti) (hFM hσ)) (c0_F A)) (inv_mem (K_le_F ti))
      have hK : A.t i * σ * A.c0 * (A.t i)⁻¹ ∈ Gal A.TildeCompositumField := hs ⟨hd, hF⟩
      rw [eKt, Subgroup.mem_inf] at hK
      have h1 : σ * A.c0 ∈ Gal D.K := by
        have := mul_mem (mul_mem (inv_mem ti) hK.1) ti
        have e : (A.t i)⁻¹ * (A.t i * σ * A.c0 * (A.t i)⁻¹) * A.t i = σ * A.c0 := by group
        rwa [e] at this
      have h2 : A.c0 ∈ Gal B.E := by
        have := mul_mem (inv_mem (hEM hσ)) (hKE h1)
        simpa using this
      exact c_not_E A.hc0 h2

end ArtinGaloisProofs.RankOneReciprocity

theorem ArtinGalois.ReciprocityTheoremAssembly.r11_1_holds : ArtinGalois.ReciprocityTheoremAssembly.ConjugateFrobeniusLemma :=
  ArtinGaloisProofs.RankOneReciprocity.r11_1_of ArtinGaloisProofs.RankOneReciprocity.n_Recip_holds ArtinGaloisProofs.RankOneReciprocity.n_Primes_holds
