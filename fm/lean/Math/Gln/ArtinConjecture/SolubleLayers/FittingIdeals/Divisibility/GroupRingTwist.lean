import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Shear
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.TwistAtCharacter
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {A O O' G G' T T' : Type} [CommRing A] [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G]
  [CommGroup G'] [TopologicalSpace G'] [CommGroup T] [TopologicalSpace T] [CommGroup T'] [TopologicalSpace T']
  {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p G'] [IsFiniteZpModule p T] [IsFiniteZpModule p T'] [PComplete p A]
  (γ : G' →ₜ* T) (π : G' →ₜ* G) (U : OpenSubgroup G) (e : Iwasawa A T →+* O)

noncomputable def tw : Iwasawa A G' →+* Level O U :=
  (proj U).toRingHom.comp ((mapCoeff G e).comp ((push _ π).toRingHom.comp (shear A γ).toRingHom))

theorem tw_apply (x) : tw γ π U e x = proj U (mapCoeff G e (push _ π (shear A γ x))) := rfl

theorem map_tw (f : O →+* O') : (MonoidAlgebra.mapRingHom _ f).comp (tw γ π U e) = tw γ π U (f.comp e) :=
  RingHom.ext fun x => by rw [RingHom.comp_apply, tw_apply, tw_apply, ← proj_mapCoeff, mapCoeff_mapCoeff]

theorem tw_of {g : G'} (h1 : γ g = 1) (h2 : π g = 1) : tw γ π U e (of A g) = 1 := by
  simp only [tw_apply, shear_of, h1, map_one, one_mul, push_of, h2]

variable (O) in
noncomputable def levelChar : G →* (Level O U)ˣ := ((proj U).toMonoidHom.comp (of O)).toHomUnits

theorem coe_levelChar (g : G) : (levelChar O U g : Level O U) = .single (g : G ⧸ U.toSubgroup) 1 := proj_of U g

theorem levelChar_eq_one {g : G} (h : g ∈ U) : levelChar O U g = 1 :=
  Units.ext (by rw [coe_levelChar, (QuotientGroup.eq_one_iff g).2 h]; rfl)

theorem twistAt_eq_tw : twistAt γ ((algebraMap O (Level O U)).comp e) ((levelChar O U).comp π.toMonoidHom)
    (U.comap π.toMonoidHom π.continuous) (fun _ h => levelChar_eq_one U h) = tw γ π U e := by
  refine RingHom.ext fun x => ?_
  rw [tw_apply, proj_mapCoeff, proj_push π _ U (mem_of_mem_comap π U), twistAt_apply]
  change evalLevel _ _ _ _ (proj _ (shear A γ x)) = _
  induction proj (U.comap π.toMonoidHom π.continuous) (shear A γ x) using Level.induction with
  | single g a => rw [evalLevel_single, levelMap_single]; simp [coe_levelChar]
  | add a b ha hb => simp only [map_add, ha, hb]

variable [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]

theorem isUnit_tw [PComplete p O] {x} (h : IsUnit (e (push A γ x))) : IsUnit (tw γ π U e x) := by
  rw [tw_apply]
  exact ((isUnit_iff (p := p) _).2 (by rwa [aug_mapCoeff, aug_push, aug_shear])).map _

theorem tw_restrict (φ : T →ₜ* T') (γ' : G →ₜ* T') (h : ∀ g, φ (γ g) = γ' (π g)) (e : Iwasawa A T' →+* O) :
    tw γ π U (e.comp (push A φ).toRingHom) = (tw γ' (.id G) U e).comp (push A π).toRingHom := by
  have : (shear A γ').toRingHom.comp (push A π).toRingHom =
      (mapCoeff G (push A φ).toRingHom).comp ((push _ π).toRingHom.comp (shear A γ).toRingHom) :=
    ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
      (fun g h => by simpa using (h.map (aug _ G)).map (aug A T'))
      (fun a => by simp [Iwasawa.algebraMap_apply (R := A) (A := Iwasawa A T),
        Iwasawa.algebraMap_apply (R := A) (A := Iwasawa A T')]) fun x => by simp [h]
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, tw_apply, tw_apply, ← mapCoeff_mapCoeff, push_id]
  exact congr(proj U (mapCoeff G e ($this x))).symm

end ArtinSoluble.R.Divides
