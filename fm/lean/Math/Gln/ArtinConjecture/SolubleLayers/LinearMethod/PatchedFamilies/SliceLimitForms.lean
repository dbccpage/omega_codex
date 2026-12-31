import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SmallSlice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.ClassicalPointLimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Slice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Density
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
namespace ArtinSoluble.L.PatchedFamilies.SliceLimitForms
open Fam Fam.Tr Filter Topology Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base}

theorem eventually_mem_wittRing (c : ArtinGalois.Fam.Coef J) : ∀ᶠ C : Fam.Coef J.p in atTop, ∀ w : c.WW, w.1 ∈ C.WW :=
  have ⟨e, he⟩ := exists_ultralimitRing_equiv c
  (eventually_ge_atTop (coef c)).mono fun _ h => e.surjective.forall.2 fun w => by rw [he]; exact Fam.Coef.ultralimitRing_mono h w.2

theorem small_mem (c : ArtinGalois.Fam.Coef J) {O T Λ : Type} [CommRing O] [PComplete J.p O] [CommRing Λ] {n : ℕ}
    [Algebra (Iwasawa O (Multiplicative (Fin n → ℤ_[J.p]))) Λ] {s : T → Λ} (h : IsSmall (Iwasawa O (Multiplicative (Fin n → ℤ_[J.p]))) s) :
    ∃ d ≠ 0, ∀ x : Λ →+* Ultra ℂ_[J.p], x d ≠ 0 → (∀ a, ‖x a‖ ≤ 1) →
      (∀ g : Multiplicative (Fin n → ℤ_[J.p]), IsOfFinOrder (x (algebraMap _ _ (Iwasawa.of O g)))) → ∀ᶠ C : Fam.Coef J.p in atTop,
      (∀ o : O, x (algebraMap (Iwasawa O (Multiplicative (Fin n → ℤ_[J.p]))) _ (algebraMap _ _ o)) ∈ C.WW) →
        (∀ t, x (s t) ∈ C.WW) → ∀ a, x a ∈ C.WW := by
  obtain ⟨d, d0, h⟩ := h
  refine ⟨d, d0, fun x xd le fin => ?_⟩
  let f := x.comp (algebraMap (Iwasawa O (Multiplicative (Fin n → ℤ_[J.p]))) Λ)
  obtain ⟨u, hu⟩ : ∃ u : _ →* (Ultra ℂ_[J.p])ˣ, ∀ g, f (Iwasawa.of O g) = u g := ⟨(f.toMonoidHom.comp (Iwasawa.of O)).toHomUnits, fun _ => rfl⟩
  have cl : IsClosed (u.ker : Set (Multiplicative (Fin n → ℤ_[J.p]))) := isClosed_of_closure_subset fun g hg => by
    have : Iwasawa.augIdeal O (SetLike.coe u.ker) ≤ RingHom.ker f := Ideal.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; simpa [hu, sub_eq_zero] using hg)
    rw [← Iwasawa.augIdeal_topologicalClosure (p := J.p), Subgroup.closure_eq] at this
    simpa [hu, sub_eq_zero] using this (Ideal.subset_span ⟨g, hg, rfl⟩)
  obtain ⟨N, N0, hN⟩ := (IsOfFinOrder.pi fun i : Fin n => Units.isOfFinOrder_val.1 (hu (.ofAdd (Pi.single i 1)) ▸ fin _)).exists_pow_eq_one
  have := NeZero.of_pos N0
  have pw (g) : u g ^ N = 1 := (map_pow u g N).symm.trans (IsFiniteZpModule.apply_mem (G := Multiplicative (Fin n → ℤ_[J.p])) (.id _)
    (u.ker.comap (powMonoidHom N)) (cl.preimage (continuous_pow N))
    (fun i => (map_pow u ..).trans (congrFun hN i)) g :)
  have : Finite u.range := .of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity N _) (by rintro _ ⟨g, rfl⟩; exact pw g))
  obtain ⟨c', -, ζ, hζ⟩ := Cut.exists_coef c N
  filter_upwards [eventually_mem_wittRing c'] with C hC ho ht a
  have k := map_iwasawa_mem (p := J.p) (.refl _) f C.WW ho hu (fun g => by
      obtain ⟨i, -, e⟩ := ((hζ.map_of_injective (Subring.subtype_injective _)).map_of_injective (ArtinGalois.Fam.cstQ J.p).injective).eq_pow_of_pow_eq_one
        (ξ := (u g).1) (congrArg Units.val (pw g))
      exact e ▸ pow_mem (hC (ArtinGalois.Fam.oW c' ζ)) i)
    (((u.ker.isOpen_of_isClosed_of_finiteIndex cl).eventually_mem (one_mem _)).mono fun _ h => congrArg Units.val h)
  have m : ∀ a, x (d * a) ∈ C.WW := h ⟨(C.WW.comap x).toSubsemiring, k⟩ ht
  obtain ⟨z, e⟩ := (C.ultralimitRing_dvd_iff (a := ⟨_, m 1⟩) (b := ⟨_, m a⟩)).2 (by simpa using mul_le_of_le_one_right (norm_nonneg (x d)) (le a))
  have : x a = z := by simpa [xd] using congrArg Subtype.val e
  exact this ▸ z.2

set_option maxHeartbeats 800000

end ArtinSoluble.L.PatchedFamilies.SliceLimitForms
