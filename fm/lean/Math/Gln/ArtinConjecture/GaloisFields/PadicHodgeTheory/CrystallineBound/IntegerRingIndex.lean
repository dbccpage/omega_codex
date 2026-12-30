import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.AdjointSelmerVanishing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.OrderedPairCount
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

theorem inv_stepWeight_mul_two (b κ : ℕ) (hκ : 0 < κ) : PerfectRingCohomology.inv (stepWeights b κ) * 2 = (2 * b + 1) * (2 * b) := by
  classical
  let s := Finset.Icc (-(b : ℤ)) b
  have e : stepWeights b κ = (Finset.univ : Finset s).val.map fun x : s => x.1 * (κ : ℤ) := by
    rw [stepWeights, Finset.univ_eq_attach, Finset.attach_val]
    have h1 := Multiset.map_map (fun x : ℤ => x * (κ : ℤ)) Subtype.val s.val.attach
    rw [Multiset.attach_map_val] at h1
    exact h1
  rw [e, PerfectRingCohomology.CrystallineLiftingDimension.inv_map]
  have c1 : Fintype.card {ab : s × s // (ab.1 : ℤ) * κ < (ab.2 : ℤ) * κ} = Fintype.card {ab : s × s // ab.1 < ab.2} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [mul_lt_mul_iff_of_pos_right (by exact_mod_cast hκ)]; exact Subtype.coe_lt_coe)
  have c2 : Fintype.card s = 2 * b + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]; omega
  rw [c1, card_lt, c2]
  simp

theorem index_localSubgroup_eq_relIndex (j : Qb →+* Ql p) (F : Fld) (P : Ideal Zb) (hj : PadicHodge.Ind j P) :
    (PadicHodge.localGaloisComap j F P).index = (Gal F).relIndex (Dec P) := by
  have hr := (PadicHodge.trans p).range P j hj
  have hin : ∀ γ, PadicHodge.res j γ ∈ Dec P := fun γ => hr ▸ ⟨γ, rfl⟩
  let f : PadicHodge.Γ p →* Dec P := (PadicHodge.res j).codRestrict (Dec P) hin
  have hf : Function.Surjective f := fun x => by
    obtain ⟨γ, hγ⟩ : (x : G) ∈ (PadicHodge.res j).range := by rw [hr]; exact x.2
    exact ⟨γ, Subtype.ext hγ⟩
  have : PadicHodge.localGaloisComap j F P = ((Gal F).subgroupOf (Dec P)).comap f := by
    ext γ
    simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, Subgroup.mem_subgroupOf, f,
      MonoidHom.codRestrict_apply]
    exact ⟨fun h => h.2, fun h => ⟨hin γ, h⟩⟩
  rw [this, Subgroup.index_comap_of_surjective _ hf]
  rfl

theorem relIndex_ne (F : Fld) [FiniteDimensional ℚ F] (P : Ideal Zb) : (Gal F).relIndex (Dec P) ≠ 0 := by
  have : Finite (G ⧸ Gal F) := Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen F)
  have : (Gal F).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal F) (K := Dec P)
  exact Subgroup.relIndex_ne_zero

def eO (E : Cf p) : OE E →+* PadicHodge.OE E where
  toFun o := ⟨o, o.2.1, LocalLiftingRing.nle o⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end ArtinGaloisProofs.CrystallineCocycleBound
