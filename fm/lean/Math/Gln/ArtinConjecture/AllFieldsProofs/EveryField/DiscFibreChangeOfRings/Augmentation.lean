import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.ProductBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.DiscComplexOperators
open ArtinSoluble (IsFiniteZpModule)
open ArtinAllFields.Cx ArtinAllFields

variable {p : ℕ} {R : Type} [CommRing R] {H : Type} [CommGroup H]

def aug (R H : Type) [CommRing R] [CommGroup H] : MonoidAlgebra R H →+* R := (MonoidAlgebra.lift R R H 1).toRingHom

theorem aug_of (h : H) : aug R H (MonoidAlgebra.of R H h) = 1 := by simp [aug]
theorem aug_algebraMap (a : R) : aug R H (algebraMap R (MonoidAlgebra R H) a) = a := (MonoidAlgebra.lift R R H 1).commutes a
theorem aug_surjective : Function.Surjective (aug R H) := fun a => ⟨_, aug_algebraMap a⟩

theorem aug_ker {T : Set H} (top : Subgroup.closure T = ⊤) {x : MonoidAlgebra R H} (hx : aug R H x = 0) :
    x ∈ Ideal.span ((fun h => MonoidAlgebra.of R H h - 1) '' T) := by
  set I := Ideal.span ((fun h => MonoidAlgebra.of R H h - 1) '' T) with hI
  have mem (h : H) : MonoidAlgebra.of R H h - 1 ∈ I := by
    induction (show h ∈ Subgroup.closure T by simp [top]) using Subgroup.closure_induction with
    | mem h m => exact Ideal.subset_span ⟨h, m, rfl⟩
    | one => simp only [map_one, sub_self, zero_mem]
    | mul a b _ _ ha hb =>
      have e : MonoidAlgebra.of R H (a * b) - 1 = MonoidAlgebra.of R H a * (MonoidAlgebra.of R H b - 1) + (MonoidAlgebra.of R H a - 1) := by
        rw [map_mul]; ring
      rw [e]; exact add_mem (I.mul_mem_left _ hb) ha
    | inv a _ ha =>
      have k : MonoidAlgebra.of R H a⁻¹ * MonoidAlgebra.of R H a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have e : MonoidAlgebra.of R H a⁻¹ - 1 = -(MonoidAlgebra.of R H a⁻¹) * (MonoidAlgebra.of R H a - 1) := by
        linear_combination k
      rw [e]; exact I.mul_mem_left _ ha
  have key : ∀ y : MonoidAlgebra R H, y - algebraMap R (MonoidAlgebra R H) (aug R H y) ∈ I := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of g => rw [aug_of, map_one]; exact mem g
    | add a b ha hb =>
      have e := add_mem ha hb
      rw [map_add, map_add]; rwa [← add_sub_add_comm] at e
    | smul r a ha =>
      have e : r • a = algebraMap R (MonoidAlgebra R H) r * a := Algebra.smul_def r a
      rw [e, map_mul, aug_algebraMap, map_mul, ← mul_sub]
      exact I.mul_mem_left _ ha
  simpa [hx] using key x

variable [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem exists_generators_forall_quotient : ∃ (s : ℕ) (g : Fin s → G), ∀ j, Subgroup.closure (Set.range fun k => (QuotientGroup.mk (g k) : Pat.Qt G j)) = ⊤ := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  refine ⟨s.card, fun k => (s.equivFin.symm k).1, fun j => eq_top_iff.2 fun x _ => ?_⟩
  induction x using QuotientGroup.induction_on with
  | _ g =>
    have hop : IsOpen ((fun u => g * u) '' ((Pat.pw G j).toSubgroup : Set G)) := (Homeomorph.mulLeft g).isOpenMap _ (Pat.pw G j).isOpen
    obtain ⟨z, ⟨u, hu, rfl⟩, hz⟩ := hs.inter_open_nonempty _ hop ⟨g, 1, one_mem _, mul_one g⟩
    have k := Subgroup.mem_map_of_mem (QuotientGroup.mk' (Pat.pw G j).toSubgroup) hz
    rw [MonoidHom.map_closure] at k
    rw [show (QuotientGroup.mk g : Pat.Qt G j) = QuotientGroup.mk' (Pat.pw G j).toSubgroup (g * u) from QuotientGroup.eq.2 (by simpa using hu)]
    refine Subgroup.closure_mono ?_ k
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩

theorem bdd_aug {R : ℕ → Type} [∀ j, CommRing (R j)] : BddKer fun i : ArtinAllFields.EF.Sh.StageIndex₂ => aug (R i.1) (Pat.Qt G i.1) := by
  obtain ⟨s, g, top⟩ := exists_generators_forall_quotient G
  refine ⟨s, fun k i => MonoidAlgebra.of _ _ (QuotientGroup.mk (g k)) - 1, fun k i => by rw [map_sub, aug_of, map_one, sub_self], fun i a ha => ?_⟩
  have m := aug_ker (top i.1) ha
  rw [← Set.range_comp] at m
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  exact ⟨b, hb.symm⟩

end ArtinAllFieldsProofs.DiscComplexOperators
end
