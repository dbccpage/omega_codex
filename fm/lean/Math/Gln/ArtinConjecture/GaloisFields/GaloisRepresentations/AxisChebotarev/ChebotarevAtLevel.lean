import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.Statements
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ChebotarevSequences
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.RamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NullSequence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F10_gal
open ArtinSoluble ArtinSoluble.Main
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob)
open ArtinGalois.Fam

theorem chebotarevAtLevel : ArtinGalois.Fam.F10_gal.ChebotarevAtLevel₂ := by
  intro B D U hU hUK g hg Z hZ
  have hp : B.p.Prime := B.fp.out
  let bnd : ℕ := B.p + ∑ s ∈ hZ.toFinset, ArtinGaloisProofs.F8c_cheb.cs s
  let W : Subgroup AbsGaloisRat := Subgroup.comap (MulAut.conj g⁻¹).toMonoidHom U
  have hWo : IsOpen (W : Set AbsGaloisRat) := by
    have hc : Continuous fun x : AbsGaloisRat => g⁻¹ * x * g := (continuous_const.mul continuous_id).mul continuous_const
    have : (W : Set AbsGaloisRat) = (fun x : AbsGaloisRat => g⁻¹ * x * g) ⁻¹' (U : Set AbsGaloisRat) := by
      ext x; simp [W]
    rw [this]; exact hU.preimage hc
  obtain ⟨v, hvb, hvI, hvF⟩ := ArtinGaloisProofs.F8c_cheb.chebotarev_exists_unramified_place_open_subgroup (U := W ⊓ U) (hWo.inter hU) g⁻¹ bnd
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have h1 := hvF φ hφ
  have hgf : g⁻¹ * φ⁻¹ ∈ U := by
    have h2 : φ⁻¹ * g⁻¹ ∈ W := (Subgroup.mem_inf.1 h1).1
    simp only [W, Subgroup.mem_comap] at h2
    simpa [mul_assoc] using h2
  have hfK : φ⁻¹ ∈ Gal D.K := by
    have := mul_mem hg (hUK hgf)
    simpa using this
  have hcp : v.char.Prime := QPlace.char_prime v
  have hcm : ((v.char : ℕ) : DworkFamily.St.Zb) ∈ v.ideal := QPlace.char_mem v
  have hbot : IsFrob ⊥ v.ideal φ⁻¹ := by
    refine ⟨by simp [DworkFamily.St.Gal, IntermediateField.fixingSubgroup_bot], fun x => ?_⟩
    rw [DworkFamily.St.qN, AutomorphyLiftingStatement.card_bot hcp v.isMaximal hcm]
    simpa using hφ x
  refine ⟨LayerFamilies.pl D.K v, v.ideal, φ⁻¹, ?_, ⟨inferInstance, rfl⟩,
    (ArtinGaloisProofs.F8E_null.frob_deg_one v.isMaximal hcp hcm hbot hfK).1, ?_, ?_, hgf⟩
  · rintro ⟨u, hu, hov⟩
    rw [(LayerFamilies.place_lies_over_iff D.hFK).1 hov] at hu
    have hc := ArtinGaloisProofs.F8c_cheb.cs_eq (v := v) (s := LayerFamilies.pl D.F v) ⟨inferInstance, rfl⟩
    have hle : ArtinGaloisProofs.F8c_cheb.cs (LayerFamilies.pl D.F v) ≤ bnd :=
      (Finset.single_le_sum (f := fun s => ArtinGaloisProofs.F8c_cheb.cs s) (fun _ _ => Nat.zero_le _)
        (hZ.mem_toFinset.2 hu)).trans (Nat.le_add_left _ _)
    omega
  · intro hP
    have := QPlace.char_eq_of_mem hp hP
    omega
  · exact fun x hx => (Subgroup.mem_inf.1 (hvI v rfl hx)).2

end ArtinGaloisProofs.F10_gal
