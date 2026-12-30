import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.StabilizerConjugation
set_option autoImplicit false
open ArtinSoluble
open DworkFamily.St (AbsGaloisRat Gal Ql)

namespace ArtinGaloisProofs.StabilizerConjugation₂

section M
variable {B : ArtinGalois.Fam.Base} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : ArtinSoluble.Main.Ground Δ c}
  {Bz : ArtinSoluble.Z.Base B.p} (M : G.Model Bz)

lemma conj_mem_kF₂ {s : 𝔾 B.p} (hs : s ∈ M.S.kF) : M.S.c * s * M.S.c⁻¹ ∈ M.S.kF := by
  have h := M.S.c_central s (mem_F_of_mem_kF _ hs)
  have e : M.S.c * s * M.S.c⁻¹ = (M.S.c * s * M.S.c⁻¹ * s⁻¹) * s := by group
  rw [e]
  exact mul_mem (M.S.K_le_kF h) hs

lemma conj_rot {s : 𝔾 B.p} (hs : s ∈ M.S.kF) (hr : M.S.rot s = 0) : M.S.rot (M.S.c * s * M.S.c⁻¹) = 0 := by
  have hcF := M.S.c_mem_F
  have hsF := mem_F_of_mem_kF _ hs
  have h1 : M.S.act M.S.c⁻¹ 0 = 0 := by
    have := act_inv M.S hcF 0
    rwa [M.S.act_c, neg_zero] at this
  rw [← act_zero, M.S.act_mul (mul_mem hcF hsF) (inv_mem hcF), M.S.act_mul hcF hsF, h1, act_zero, hr,
    M.S.act_c, neg_zero]

lemma psi_zero_conj_eq_inv {s : 𝔾 B.p} (hs : s ∈ M.S.kF) (hr : M.S.rot s = 0) :
    M.Y.ψ 0 (M.S.c * s * M.S.c⁻¹) = (M.Y.ψ 0 s)⁻¹ := by
  have hcxF : complexConjugation B.p ∈ M.S.F := by simpa using M.S.F_real 1
  have hcxE : complexConjugation B.p ∉ M.S.E.E := by simpa using M.S.E.complex 1
  have hnF : (complexConjugation B.p)⁻¹ * M.S.c ∈ M.S.F := mul_mem (inv_mem hcxF) M.S.c_mem_F
  have hnE : (complexConjugation B.p)⁻¹ * M.S.c ∈ M.S.E.E :=
    (Subgroup.mul_mem_iff_of_index_two M.S.E.index_eq).2
      ⟨fun h => absurd (by simpa using inv_mem h) hcxE, fun h => absurd h M.S.c_notMem_E⟩
  have hcx : toAbsoluteGalois B.p (complexConjugation B.p) = Qb.conj := toAbsGaloisRat_ofAbsGaloisRat _
  have hci : (Qb.conj)⁻¹ = Qb.conj := inv_eq_of_mul_eq_one_right conj_sq
  have hccx : G.A.cc Qb.conj = 0 := ((G.A.hMt _).1 (conj_mem_gal_Mt₃ G.A)).2.1
  have hrcx : M.S.rot (complexConjugation B.p)⁻¹ = 0 := by
    rw [M.fits.rot _ (inv_mem hcxF), map_inv, hcx, hci, hccx]
  have hnr : M.S.rot ((complexConjugation B.p)⁻¹ * M.S.c) = 0 := by
    rw [M.S.rot_mul _ (inv_mem hcxF) _ M.S.c_mem_F, hrcx, M.S.rot_c]; simp
  have hN := toGal M (mem_kF_of_mem_F_of_mem_E _ hnF hnE) hnr
  have hS := toGal M hs hr
  have hC : toAbsoluteGalois B.p M.S.c = Qb.conj * toAbsoluteGalois B.p ((complexConjugation B.p)⁻¹ * M.S.c) := by
    rw [map_mul, map_inv, hcx, ← mul_assoc, mul_inv_cancel, one_mul]
  have hX : toAbsoluteGalois B.p ((complexConjugation B.p)⁻¹ * M.S.c) * toAbsoluteGalois B.p s * (toAbsoluteGalois B.p ((complexConjugation B.p)⁻¹ * M.S.c))⁻¹ ∈
      Gal (G.D.kF ⊔ G.A.M) := mul_mem (mul_mem hN hS) (inv_mem hN)
  have hT : toAbsoluteGalois B.p (M.S.c * s * M.S.c⁻¹) = Qb.conj *
      (toAbsoluteGalois B.p ((complexConjugation B.p)⁻¹ * M.S.c) * toAbsoluteGalois B.p s * (toAbsoluteGalois B.p ((complexConjugation B.p)⁻¹ * M.S.c))⁻¹) * Qb.conj := by
    rw [map_mul, map_mul, map_inv, hC, mul_inv_rev, hci]; group
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  apply eq_of_coe_eO_eq M
  rw [Units.val_mul, map_mul, Subring.coe_mul, eO_psi_zero_eq_entry M (conj_mem_kF₂ M hs) (conj_rot M hs hr), eO_psi_zero_eq_entry M hs hr, hT,
    G.A.anti _ conj_cc _ hX, psi_conj_inv G.A hN hS, ← gl_one_mul_entry, inv_mul_cancel]
  simp


theorem part2 : ∀ j, ∀ g ∈ M.S.kF, M.S.act g j = j →
    M.Y.ψ (-j) (M.S.c * g * M.S.c⁻¹) = (M.Y.ψ j g)⁻¹ := by
  intro j g hg hs
  obtain ⟨h, hω, hr⟩ := M.S.rot_surj j
  have hk := mem_kF_of_mem_Komega M.S hω
  obtain ⟨e1, r1, m1⟩ := psi_conj M.Y hg hk hr hs
  have hcF := M.S.c_mem_F
  have hω' := M.S.conj_mem_Kω hcF hω
  have hr' : M.S.rot (M.S.c * h * M.S.c⁻¹) = -j := by
    rw [M.S.rot_conj hcF hω, hr]; simp
  have hgF := mem_F_of_mem_kF _ hg
  have ha : M.S.act (M.S.c * g * M.S.c⁻¹) (-j) = -j := by
    have h1 : M.S.act M.S.c⁻¹ (-j) = j := by
      have := act_inv M.S hcF j
      rwa [M.S.act_c] at this
    rw [M.S.act_mul (mul_mem hcF hgF) (inv_mem hcF), M.S.act_mul hcF hgF, h1, hs, M.S.act_c]
  obtain ⟨e2, -, -⟩ := psi_conj M.Y (conj_mem_kF₂ M hg) (mem_kF_of_mem_Komega M.S hω') hr' ha
  rw [e2, e1, ← psi_zero_conj_eq_inv M m1 r1]
  congr 1
  group

end M
end ArtinGaloisProofs.StabilizerConjugation₂
