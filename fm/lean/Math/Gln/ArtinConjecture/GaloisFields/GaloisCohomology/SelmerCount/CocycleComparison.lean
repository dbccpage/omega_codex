import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerCount.InertiaAwayFromP
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinSoluble.PoitouTate₃.GreenbergWiles₃ ArtinGaloisProofs.TamePoitouTateOrthogonality
namespace ArtinGaloisProofs.SelmerCountProof
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}

theorem of_c1s {Y : Type} [Zero Y] (hF : FiniteDimensional ℚ F) {S : Ideal CharactersWithLocalConditions.Zb → Prop} {z : GQ → Y}
    (hz : ArtinGalois.Newton.C1S F S z) (hcut : ArtinGalois.Sel.cut (Gal F) z = z) : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 z := by
  obtain ⟨N, hN, hf⟩ := hz
  obtain ⟨N', hN'⟩ := exists_on (O := Gal F ⊓ Gal N)
    (by rw [Subgroup.coe_inf]; exact (isOpen_gal hF).inter (isOpen_gal hN.1))
  refine ⟨N', fun g j hj => ?_⟩
  have hj' := hN' hj
  by_cases hg : g ∈ Gal F
  · exact hf g hg j hj'
  · have hgj : g * j ∉ Gal F := fun h => hg (by simpa using mul_mem h (inv_mem hj'.1))
    rw [← hcut]
    simp [ArtinGalois.Sel.cut, hg, hgj]

theorem zero_on_out {Y : Type} [Zero Y] {ι : Type} {v : ι → QPlace} (hv : ArtinGalois.Newton.NumberFieldLevel p (Gal F) v) {z : GQ → Y}
    (hz : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) z) (hz1 : z 1 = 0) : ∀ j ∈ InertiaOutsidePlaces (Gal F) v, z j = 0 := by
  rintro j ⟨hjU, w, hw, hj⟩
  have hp : (p : CharactersWithLocalConditions.Zb) ∉ w.ideal := fun h => by
    obtain ⟨i, g, hg, e⟩ := hv.over_p w (QPlace.char_eq_of_mem (Fact.out) h)
    exact hw i g hg e
  obtain ⟨N, hN, hf⟩ := hz
  have := hf 1 (one_mem _) j ⟨hjU, hN.2.2 w.ideal w.isMaximal hp ⟨hj, hjU⟩⟩
  rw [one_mul] at this
  rw [this, hz1]

theorem z1_one (ha1 : ∀ x, a 1 x = x) {z : GQ → X} (hz : ArtinGalois.Newton.Z1 (Gal F) (fun g => a g) z) : z 1 = 0 := by
  have := hz 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  simpa [ha1] using this

theorem dualCocycle_apply_one (ha1 : ∀ x, a 1 x = x) {y : GQ → X →+ ZMod (p ^ m)}
    (hy : ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y) : y 1 = 0 := by
  ext x
  have := hy 1 (one_mem _) 1 (one_mem _) x
  rw [one_mul] at this
  simpa [ha1, cyclotomicMod_eq_one] using this

theorem cyc_of_z1 {z : GQ → X} (hz : ArtinGalois.Newton.Z1 (Gal F) (fun g => a g) z) : IsOneCocycleOn (ext1 (Gal F) a) (Gal F) z :=
  fun g hg h hh => by rw [ext1_of_mem hg]; exact hz g hg h hh

theorem cocycle_twistedDualAction_of_dualCocycle {y : GQ → X →+ ZMod (p ^ m)} (hy : ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y) :
    IsOneCocycleOn (twistedDualAction p m (Gal F) a) (Gal F) y := fun g hg h hh => by
  ext x
  have := hy g hg h hh x
  simp only [AddMonoidHom.add_apply, twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_mulLeft, ext1_of_mem (inv_mem hg)]
  exact this

theorem dualCocycle_cut_of_cocycle_twistedDualAction {Y : GQ → X →+ ZMod (p ^ m)} (hY : IsOneCocycleOn (twistedDualAction p m (Gal F) a) (Gal F) Y) :
    ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) (ArtinGalois.Sel.cut (Gal F) Y) := fun g hg h hh x => by
  rw [cut_of_mem (mul_mem hg hh), cut_of_mem hg, cut_of_mem hh, hY g hg h hh]
  simp only [AddMonoidHom.add_apply, twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_mulLeft, ext1_of_mem (inv_mem hg)]

theorem fin_sub {Y : Type} [AddCommGroup Y] {S : AddSubgroup Y} [Finite S] (P : Y → Prop) : Finite {h // h ∈ S ∧ P h} := by
  refine Finite.of_injective (β := ↥S) (fun x => ⟨x.1, x.2.1⟩) ?_
  intro a b h; apply Subtype.ext; simpa using congrArg Subtype.val h

end ArtinGaloisProofs.SelmerCountProof
