import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.RestrictionOfSums
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.LocalSmoothness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorClassicalPoint
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Gal AbsGaloisRat Ql)

theorem sum_same {x : LocalCorrespondence.LF} {n : ℕ} {U U' : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n}
    (h : LocalCorrespondence.WD.IsSum U 0 V) (h' : LocalCorrespondence.WD.IsSum U' 0 V) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a w, (U' a).ρ w 0 0 = (U (σ a)).ρ w 0 0 := by
  obtain ⟨J, ⟨u, rfl⟩, -, hρ⟩ := ArtinGaloisProofs.F13_zero.sum_mat h
  obtain ⟨J', ⟨u', rfl⟩, -, hρ'⟩ := ArtinGaloisProofs.F13_zero.sum_mat h'
  have e : ∀ w, Matrix.diagonal (fun k => (U k).ρ w 0 0) * (u⁻¹ * u').val
      = (u⁻¹ * u').val * Matrix.diagonal (fun k => (U' k).ρ w 0 0) := fun w => by
    have h1 : V.ρ w * u.val = u.val * Matrix.diagonal (fun k => (U k).ρ w 0 0) := hρ w
    have h2 : V.ρ w * u'.val = u'.val * Matrix.diagonal (fun k => (U' k).ρ w 0 0) := hρ' w
    have h3 : Matrix.diagonal (fun k => (U k).ρ w 0 0) = u⁻¹.val * (V.ρ w * u.val) := by
      rw [h1, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h3, Units.val_mul, mul_assoc, mul_assoc, ← mul_assoc u.val, Units.mul_inv, one_mul, h2, mul_assoc]
  have hd : (u⁻¹ * u').val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (u⁻¹ * u').isUnit).ne_zero
  rw [Matrix.det_apply] at hd
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ, fun a w => ?_⟩
  have ha : (u⁻¹ * u').val (σ a) a ≠ 0 := fun h0 => hσ
    ((congrArg (Equiv.Perm.sign σ • ·) (Finset.prod_eq_zero (f := fun j => (u⁻¹ * u').val (σ j) j) (Finset.mem_univ a) h0)).trans (smul_zero _))
  have hw := congrFun (congrFun (e w) (σ a)) a
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm ((u⁻¹ * u').val (σ a) a)] at hw
  exact (mul_right_cancel₀ ha hw).symm

theorem qUniq : ArtinGalois.Fam.TwistedEulerPolynomials₂.TwistedEulerPolynomialUnique := by
  intro B K _ n w φ η P₁ P₂ hn hI hc _ h1 h2
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn φ hc.1 hc.2 r w
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.ArtinFamilyOperations.exists_over w
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (LocalCorrespondence.lf w)
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.ArtinFamilyOperations.exists_img w i Φ
  obtain ⟨U, hU, e1⟩ := h1 ar ε r hL V hV
  obtain ⟨U', hU', e2⟩ := h2 ar ε r hL V hV
  obtain ⟨σ, hσ⟩ := sum_same hU hU'
  rw [e1 i Φ g hi hΦ hg, e2 i Φ g hi hΦ hg]
  symm
  refine Finset.prod_equiv σ (fun j => ?_) (fun j _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ]
  · rw [hσ]

theorem chv_one_eq_ite {K : Fld} [NumberField K] (g : AbsGaloisRat) : ArtinGalois.Fam.galoisCharacterValue (1 : Gal K →* ℂˣ) g = if g ∈ Gal K then 1 else 0 := by
  unfold ArtinGalois.Fam.galoisCharacterValue
  split_ifs <;> simp

end ArtinGaloisProofs.AnchorClassicalPoint
