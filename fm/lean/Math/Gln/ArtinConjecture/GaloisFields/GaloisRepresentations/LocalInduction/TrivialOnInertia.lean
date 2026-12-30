import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.InducedMatrix
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam

theorem conj_mem_inertia_smul₁₄ {P : Ideal Zb} {g : AbsGaloisRat} (hg : g ∈ Ine P) (s : AbsGaloisRat) : s⁻¹ * g * s ∈ Ine (s⁻¹ • P) := by
  intro x
  show _ ∈ s⁻¹ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  have := hg (s • x)
  rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
  exact this

theorem natCast_mem_smul {P : Ideal Zb} {n : ℕ} (s : AbsGaloisRat) (h : ((n : ℕ) : Zb) ∈ P) : ((n : ℕ) : Zb) ∈ s • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show s⁻¹ • ((n : ℕ) : Zb) = (n : Zb) from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s⁻¹) n]
  exact h

variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem natCast_prime_mem_Pv : ((B.p : ℕ) : Zb) ∈ A.Pv := by
  have h := D.hvv
  rw [← A.hPv.2] at h
  rw [Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact h

theorem not_samePl {P Q : Ideal Zb} (hP : ((B.p : ℕ) : Zb) ∉ P) (hQ : ((B.p : ℕ) : Zb) ∈ Q) (k : Fld) :
    ¬ ArtinGalois.Data.LieOverSamePlace k P Q := by
  intro h
  apply hP
  have : ((B.p : ℕ) : 𝓞 k) ∈ Q.under (𝓞 k) := by rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hQ
  rw [← h, Ideal.under, Ideal.mem_comap, map_natCast] at this
  exact this

theorem fE_eq_one_of_mem_inertia {P : Ideal Zb} (hP : P.IsMaximal) (hp : ((B.p : ℕ) : Zb) ∉ P) {x : AbsGaloisRat} (hx : x ∈ Ine P)
    (hxF : x ∈ Gal D.F) : x ∈ Gal (D.kF ⊔ A.M) ∧ fE A η x = 1 := by
  have h1 : x ∈ Gal (D.K ⊔ A.Mt) := A.unr P hP ⟨hx, hxF⟩
  rw [mem_gal_sup] at h1
  have hM : x ∈ Gal A.M := (mem_M A).2 ⟨hxF, ((A.hMt x).1 h1.2).2.1⟩
  have hH : x ∈ Gal (D.kF ⊔ A.M) := mem_gal_sup.2 ⟨gal_anti (kF_le_K (D := D)) h1.1, hM⟩
  refine ⟨hH, ?_⟩
  rw [fE_eq_psi_mul_eta, A.unrψ P hP hp x ⟨hx, hH⟩]
  have ha : A.a x = 0 := A.isW.ram P hP (not_samePl hp (natCast_prime_mem_Pv A) _)
    (not_samePl hp (natCast_mem_smul _ (natCast_prime_mem_Pv A)) _) x ⟨hx, hH⟩
  have hxi : A.xi x = 1 := by unfold F0.xi; rw [ha]; rfl
  rw [hxi, map_one]
  simp

theorem Am_eq_one_of_mem_inertia {P : Ideal Zb} (hP : P.IsMaximal) (hp : ((B.p : ℕ) : Zb) ∉ P) {g : AbsGaloisRat} (hg : g ∈ Ine P)
    (hgk : g ∈ Gal D.kF) : InducedCharacterMatrix A η g = 1 := by
  ext a b
  have hx := conj_mem_inertia_smul₁₄ hg (A.t a)
  have hxF : (A.t a)⁻¹ * g * A.t a ∈ Gal D.F :=
    mul_mem (mul_mem (inv_mem (t_mem_F A a)) (gal_anti (F_le_kF (D := D)) hgk)) (t_mem_F A a)
  have hP' : ((A.t a)⁻¹ • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv _ _ _).surjective
  have hp' : ((B.p : ℕ) : Zb) ∉ (A.t a)⁻¹ • P := by
    intro h; apply hp
    have := natCast_mem_smul (A.t a) h
    rwa [smul_inv_smul] at this
  obtain ⟨hH, h1⟩ := fE_eq_one_of_mem_inertia A η hP' hp' hx hxF
  simp only [InducedCharacterMatrix]
  by_cases hab : a = b
  · subst hab; rw [if_pos hH, h1, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hab, if_neg]
    intro h
    apply hab
    apply (cosets_kF A).2.1
    have := mul_mem (inv_mem hH) h
    convert this using 1
    group

end ArtinGaloisProofs.LocalInductionOfCharacter
