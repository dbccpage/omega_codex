import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.HeckeCocycle
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InertiaAtSmallPlaces
set_option autoImplicit false
open ArtinSoluble
open DworkFamily.St (AbsGaloisRat Gal Ql)

namespace ArtinGaloisProofs.StabilizerConjugation₂

section R
variable {p : ℕ} [Fact p.Prime] (S : ArtinSoluble.R.Setting p)

lemma mem_F_of_mem_kF {g : 𝔾 p} (h : g ∈ S.kF) : g ∈ S.F := (Subgroup.mem_inf.1 h).1
lemma mem_E_of_mem_kF {g : 𝔾 p} (h : g ∈ S.kF) : g ∈ S.E.E := (Subgroup.mem_inf.1 h).2
lemma mem_kF_of_mem_F_of_mem_E {g : 𝔾 p} (h1 : g ∈ S.F) (h2 : g ∈ S.E.E) : g ∈ S.kF := Subgroup.mem_inf.2 ⟨h1, h2⟩
lemma mem_kF_of_mem_Komega {g : 𝔾 p} (h : g ∈ S.Kω) : g ∈ S.kF := S.K_le_kF (S.Kω_le_K h)

lemma act_zero (g : 𝔾 p) : S.act g 0 = S.rot g := by simp [ArtinSoluble.R.Setting.act]

lemma act_inv {h : 𝔾 p} (hh : h ∈ S.F) (j : ZMod p) : S.act h⁻¹ (S.act h j) = j := by
  rw [← S.act_mul (inv_mem hh) hh, inv_mul_cancel, S.act_one]

lemma act_inv' {h : 𝔾 p} (hh : h ∈ S.F) (j : ZMod p) : S.act h (S.act h⁻¹ j) = j := by
  rw [← S.act_mul hh (inv_mem hh), mul_inv_cancel, S.act_one]

variable {S} (Y : ArtinSoluble.R.Family S)

lemma psi_conj {g h : 𝔾 p} {j : ZMod p} (hg : g ∈ S.kF) (hh : h ∈ S.kF) (hr : S.rot h = j)
    (hs : S.act g j = j) : Y.ψ j g = Y.ψ 0 (h⁻¹ * g * h) ∧ S.rot (h⁻¹ * g * h) = 0 ∧ h⁻¹ * g * h ∈ S.kF := by
  have hF := mem_F_of_mem_kF S hh
  have hgF := mem_F_of_mem_kF S hg
  have hm : h⁻¹ * g * h ∈ S.kF := mul_mem (mul_mem (inv_mem hh) hg) hh
  have h0 : S.act h 0 = j := by rw [act_zero, hr]
  have ha : S.act (h⁻¹ * g * h) 0 = 0 := by
    rw [S.act_mul (mul_mem (inv_mem hF) hgF) hF, S.act_mul (inv_mem hF) hgF, h0, hs, ← h0, act_inv S hF]
  refine ⟨?_, by rw [← act_zero]; exact ha, hm⟩
  have e1 := Y.ψ_mul 0 g hg h hh
  have e2 := Y.ψ_mul 0 h hh _ hm
  rw [h0] at e1
  rw [ha, show h * (h⁻¹ * g * h) = g * h by group] at e2
  rw [e2, mul_comm] at e1
  exact (mul_right_cancel e1).symm

end R


section ConverseFromCharacters
variable {R : Type} [CommRing R]
lemma gl_one_mul_comm₅ (U V : GL (Fin 1) R) : U * V = V * U := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

lemma gl_one_mul_entry (U V : GL (Fin 1) R) : (U * V).val 0 0 = U.val 0 0 * V.val 0 0 := by
  simp [Matrix.mul_apply]
end ConverseFromCharacters

section M
variable {B : ArtinGalois.Fam.Base} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : ArtinSoluble.Main.Ground Δ c}
  {Bz : ArtinSoluble.Z.Base B.p} (M : G.Model Bz)

lemma toGal {g : 𝔾 B.p} (hg : g ∈ M.S.kF) (hr : M.S.rot g = 0) : toAbsoluteGalois B.p g ∈ Gal (G.D.kF ⊔ G.A.M) := by
  rw [ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff]
  refine ⟨?_, ?_⟩
  · show toAbsoluteGalois B.p g ∈ Gal (B.E ⊔ G.D.F)
    exact ArtinGaloisProofs.F8E_8b.gal_sup.2 ⟨(M.fits.E g).1 (mem_E_of_mem_kF _ hg), (M.fits.F g).1 (mem_F_of_mem_kF _ hg)⟩
  · rw [← M.fits.rot g (mem_F_of_mem_kF _ hg)]; exact hr

lemma eO_psi_zero_eq_entry {g : 𝔾 B.p} (hg : g ∈ M.S.kF) (hr : M.S.rot g = 0) :
    ((M.eO (M.Y.ψ 0 g : M.Y.O) : c.O) : Ql B.p) = (G.A.ψ (toAbsoluteGalois B.p g)).val 0 0 := by
  have e := M.ψ g hg hr
  rw [e]
  unfold ArtinGalois.Fam.F0.psiIntegral
  split_ifs with h
  · rfl
  · exfalso
    have hu : IsUnit (M.eO (M.Y.ψ 0 g : M.Y.O)) := (M.Y.ψ 0 g).isUnit.map M.eO
    rw [e, ArtinGalois.Fam.F0.psiIntegral, dif_neg h] at hu
    exact not_isUnit_zero hu

lemma eq_of_coe_eO_eq {x y : M.Y.O} (h : ((M.eO x : c.O) : Ql B.p) = ((M.eO y : c.O) : Ql B.p)) : x = y :=
  M.eO.injective (Subtype.ext h)

lemma psi_one {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) : A.ψ 1 = 1 := by
  have h := A.rep.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact (mul_eq_left.1 h.symm)

lemma psi_conj_inv {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) {n x : AbsGaloisRat} (hn : n ∈ Gal (D.kF ⊔ A.M))
    (hx : x ∈ Gal (D.kF ⊔ A.M)) : A.ψ (n * x * n⁻¹) = A.ψ x := by
  have r := A.rep.1
  rw [r _ (mul_mem hn hx) _ (inv_mem hn), r _ hn _ hx, gl_one_mul_comm₅ (A.ψ n), mul_assoc,
    ← r _ hn _ (inv_mem hn), mul_inv_cancel, psi_one A, mul_one]

lemma conj_sq : Qb.conj * Qb.conj = 1 :=
  AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])

lemma conj_cc : RegularReciprocity.St.IsComplexConjugationElement Qb.conj := ⟨Qb.toC, fun z => by rw [Qb.toComplex_conj]; rfl⟩

lemma conj_mem_gal_Mt₃ {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) : Qb.conj ∈ Gal A.Mt := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact A.real _ conj_cc x hx

end M

end ArtinGaloisProofs.StabilizerConjugation₂
