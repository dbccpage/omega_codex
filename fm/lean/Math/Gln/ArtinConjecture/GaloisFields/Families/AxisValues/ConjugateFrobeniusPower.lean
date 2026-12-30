import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ValuesModInertia
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeCoefficientField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob qN)

set_option synthInstance.maxHeartbeats 400000 in
theorem ext_emb {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L : Fld) (e : L →+* ℂ) :
    ∃ σ : Qb →+* Ql p, (ι.toRingHom.comp σ).comp (algebraMap L Qb) = e := by
  letI : Algebra L (Ql p) := (ι.symm.toRingHom.comp e).toAlgebra
  haveI : Algebra.IsAlgebraic L Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  refine ⟨(IsAlgClosed.lift : Qb →ₐ[L] Ql p).toRingHom, ?_⟩
  ext x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  show ι ((ι.symm.toRingHom.comp e) x) = e x
  simp

theorem conj_pow' (t f : AbsGaloisRat) (n : ℕ) : (t⁻¹ * f * t) ^ n = t⁻¹ * f ^ n * t := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

variable {B : Base} {D : Datum B}

theorem conj_red (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] (P : Ideal Zb) (f : AbsGaloisRat) (m : ℤ) (j : Fin B.p)
    (hP : P.IsMaximal) (hp : (B.p : Zb) ∉ P) (hf : IsFrob D.K P f)
    (hg : (A.t j)⁻¹ * f ^ m * A.t j ∈ Gal (D.kF ⊔ A.M)) :
    ∃ P' : Ideal Zb, P'.IsMaximal ∧ (B.p : Zb) ∉ P' ∧ ∃ f', IsFrob (D.kF ⊔ A.M) P' f' ∧ ∃ s : ℕ,
      ((A.t j)⁻¹ * f ^ m * A.t j) * (f' ^ s)⁻¹ ∈ DworkFamily.St.Ine P' ∨
      ((A.t j)⁻¹ * f ^ m * A.t j)⁻¹ * (f' ^ s)⁻¹ ∈ DworkFamily.St.Ine P' := by
  have ht : A.t j ∈ Gal D.K := A.cos.1 j
  have hmov : RegularReciprocity.Moves (A.t j)⁻¹ D.K D.K := by
    intro g
    constructor
    · intro hg'
      have := mul_mem (mul_mem ht hg') (inv_mem ht)
      simpa using this
    · intro hg'
      have := mul_mem (mul_mem (inv_mem ht) hg') ht
      simpa [mul_assoc] using this
  obtain ⟨-, -, -, -, -, hmv, -⟩ := (RegularReciprocity.fFrob D.K inferInstance).1 P hP
  obtain ⟨hP', -, -, hfr, -⟩ := hmv (A.t j)⁻¹ D.K hmov
  have hf0 : IsFrob D.K ((A.t j)⁻¹ • P) ((A.t j)⁻¹ * f * A.t j) := by simpa using hfr f hf
  have hpP' : (B.p : Zb) ∉ (A.t j)⁻¹ • P := by
    intro h
    apply hp
    have h2 := Ideal.smul_mem_pointwise_smul (A.t j) _ _ h
    have e : A.t j • (B.p : Zb) = B.p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb (A.t j)) B.p
    rwa [smul_smul, mul_inv_cancel, one_smul, e] at h2
  obtain ⟨hq0, hqL, hdL, ⟨f', hf'⟩, -⟩ := (RegularReciprocity.fFrob (D.kF ⊔ A.M) inferInstance).1 _ hP'
  obtain ⟨-, hqK, -⟩ := (RegularReciprocity.fFrob D.K inferInstance).1 _ hP'
  refine ⟨_, hP', hpP', f', hf', ?_⟩
  have hres : ∀ n : ℕ, (A.t j)⁻¹ * f ^ n * A.t j ∈ Gal (D.kF ⊔ A.M) →
      ∃ s : ℕ, ((A.t j)⁻¹ * f ^ n * A.t j) * (f' ^ s)⁻¹ ∈ DworkFamily.St.Ine ((A.t j)⁻¹ • P) := by
    intro n hn
    refine res_key hP' _ _ hq0 hdL hqL hf' hn (RegularReciprocity.resDeg D.K ((A.t j)⁻¹ • P) * n) fun x => ?_
    rw [← conj_pow', frob_pow hf0 n x, hqK, ← pow_mul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at hg ⊢
    obtain ⟨s, hs⟩ := hres n hg
    exact ⟨s, Or.inl hs⟩
  · have e : (A.t j)⁻¹ * f ^ (-(n : ℤ)) * A.t j = ((A.t j)⁻¹ * f ^ n * A.t j)⁻¹ := by
      rw [zpow_neg, zpow_natCast]; group
    rw [e] at hg ⊢
    obtain ⟨s, hs⟩ := hres n (by simpa using inv_mem hg)
    exact ⟨s, Or.inr (by simpa using hs)⟩

end ArtinGaloisProofs.HeckeCoefficientField
