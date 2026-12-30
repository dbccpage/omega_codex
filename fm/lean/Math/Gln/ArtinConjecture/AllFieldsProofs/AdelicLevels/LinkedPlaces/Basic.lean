import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LinkedPlaces
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount.Count
variable {p : ℕ} [Fact p.Prime]

theorem castRep_castRep_symm {n m : ℕ} (h : m = n) (r : DworkFamily.St.Rep p m) :
    ArtinGalois.BMid.castRepDimension h (ArtinGalois.BMid.castRepDimension h.symm r) = r := by
  subst h; rfl

theorem prime_mem_asIdeal_of_plOf {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] {g : 𝔾 p} {v : RamanujanSelberg.Pl k}
    (h : IsPlaceInducedBy C k g v) : (p : 𝓞 k) ∈ v.asIdeal := by
  refine (h _).2 ?_
  simp only [map_natCast]
  push_cast
  simp only [map_natCast]
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

end ArtinAllFieldsProofs.LinkedPlaces
