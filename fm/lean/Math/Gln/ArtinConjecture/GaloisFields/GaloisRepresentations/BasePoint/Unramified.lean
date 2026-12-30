import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic

set_option autoImplicit false

open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data
noncomputable section

namespace ArtinGaloisProofs.InducedUnramifiedAwayFromP

theorem conj_sq (a : ℚ) (g s : AbsGaloisRat) (hg : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a) : (s⁻¹ * g * s) (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  have h2 : ∀ t : AbsGaloisRat, t (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ t (ArtinGalois.Data.sq a) = -(ArtinGalois.Data.sq a) := fun t => by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    have e : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)
    rw [← map_pow, e]
    exact t.commutes a
  have e1 : s⁻¹ (s (ArtinGalois.Data.sq a)) = ArtinGalois.Data.sq a := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have e2 : g (s (ArtinGalois.Data.sq a)) = s (ArtinGalois.Data.sq a) := by
    rcases h2 s with h | h <;> simp [h, hg]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2, e1]

theorem quad_one_iff (a : ℚ) (g : AbsGaloisRat) : quad a g = 1 ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  unfold quad
  split_ifs with h <;> simp [h]

theorem gal_sup {K L : Fld} {g : AbsGaloisRat} : g ∈ Gal (K ⊔ L) ↔ g ∈ Gal K ∧ g ∈ Gal L := by
  unfold DworkFamily.St.Gal
  rw [IntermediateField.fixingSubgroup_sup]
  exact Subgroup.mem_inf

theorem gal_anti {K L : Fld} (h : K ≤ L) {g : AbsGaloisRat} (hg : g ∈ Gal L) : g ∈ Gal K :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem ind_eq_one {p : ℕ} [Fact p.Prime] {N : ℕ} (s : Fin N → AbsGaloisRat) (kf Mf : Fld) (ψ : Rep p 1) (g : AbsGaloisRat)
    (hs : Cosets kf Mf s) (h1 : ∀ a, (s a)⁻¹ * g * s a ∈ Gal Mf) (h2 : ∀ a, ψ ((s a)⁻¹ * g * s a) = 1) :
    IndRep s Mf ψ g = 1 := by
  have hA : @Eq (Matrix (Fin N) (Fin N) (Ql p))
      (fun a b => if (s a)⁻¹ * g * s b ∈ Gal Mf then (ψ ((s a)⁻¹ * g * s b)).val 0 0 else 0) 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [h1 a, h2 a]
    · have : ¬ (s a)⁻¹ * g * s b ∈ Gal Mf := fun h => hab (hs.2.1 a b (by
        have e : (s a)⁻¹ * s b = ((s a)⁻¹ * g * s a)⁻¹ * ((s a)⁻¹ * g * s b) := by group
        rw [e]
        exact mul_mem (inv_mem (h1 a)) h))
      simp [this, Matrix.one_apply_ne hab]
  ext1
  unfold IndRep
  simp only [hA]
  simp

end ArtinGaloisProofs.InducedUnramifiedAwayFromP

namespace ArtinGalois.BNodes
open ArtinGaloisProofs.InducedUnramifiedAwayFromP

theorem seedUnr_holds : ArtinGalois.BNodes.SeedUnr := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 P hP hp g hg
  obtain ⟨hgI, hgG⟩ := Subgroup.mem_inf.mp hg
  obtain ⟨hgk, hgMt⟩ := gal_sup.mp hgG
  have kpk : d2.kp ≤ d7.kk :=
    d7.st2.1.1.trans ((le_sup_left : d7.s2 ≤ d7.s2 ⊔ d7.s3).trans le_sup_right)
  obtain ⟨hgkp, hc, hw⟩ := (d6.hMt g).mp hgMt
  have hsk : ∀ a, (d8.s a)⁻¹ * g * d8.s a ∈ Gal d7.kk := fun a =>
    mul_mem (mul_mem (inv_mem (d8.cos.1 a)) hgk) (d8.cos.1 a)
  have w1 : d2.ω (1 : AbsGaloisRat) = 1 := (quad_one_iff _ _).mpr rfl
  have c1 : d6.c 1 = 0 := by
    have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
    rw [w1, one_mul, Int.cast_one, one_mul] at h
    exact add_eq_left.mp h.symm
  have hcc : ∀ a, d6.c ((d8.s a)⁻¹ * g * d8.s a) = 0 := fun a => by
    have hs := gal_anti kpk (d8.cos.1 a)
    have e := d6.cocyc _ (inv_mem hs) _ hs
    rw [inv_mul_cancel, c1] at e
    rw [mul_assoc, d6.cocyc _ (inv_mem hs) _ (mul_mem hgkp hs), d6.cocyc _ hgkp _ hs, hc, hw, Int.cast_one,
      one_mul, zero_add]
    exact e.symm
  have hM : ∀ a, (d8.s a)⁻¹ * g * d8.s a ∈ Gal d7.frakKCompositumM := fun a =>
    gal_sup.mpr ⟨hsk a, (d6.hM _).mpr ⟨gal_anti kpk (hsk a), hcc a⟩⟩
  refine ind_eq_one d8.s d7.kk d7.frakKCompositumM d8.ψ g d8.cos hM fun a => ?_
  refine d8.hψ.2.2.1 (P.comap (MulSemiringAction.toRingHom AbsGaloisRat Zb (d8.s a))) ?_ ?_ _
    (Subgroup.mem_inf.mpr ⟨?_, hM a⟩)
  · exact Ideal.comap_isMaximal_of_surjective (K := P) _ (MulSemiringAction.toRingEquiv AbsGaloisRat Zb (d8.s a)).surjective
  · rw [Ideal.mem_comap, map_natCast]
    exact hp
  · intro x
    show d8.s a • (((d8.s a)⁻¹ * g * d8.s a) • x - x) ∈ P
    rw [smul_sub, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul]
    exact hgI (d8.s a • x)

end ArtinGalois.BNodes
