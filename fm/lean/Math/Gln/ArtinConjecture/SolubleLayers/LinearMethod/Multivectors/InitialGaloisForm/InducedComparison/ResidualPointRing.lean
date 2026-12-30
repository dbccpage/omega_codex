import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalMapFactorisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
open IsLocalRing
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
variable {p : ℕ} [Fact p.Prime] {G Λ U C A O T W : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [CommRing U]

theorem exists_origin [CommRing O] [PComplete p O] [CommRing T] [CommRing W] {t : T →+* U} [IsLocalHom t] {k : W →+* U} {α : T →+* Iwasawa O G} {i β}
    (r : Fam.Tr.Rings t k α i β) (j : U →+* Λ) [IsLocalHom j] {κ : Λ → C} (inj : κ.Injective) (v : O → C) (e : ∀ x, κ (j (t x)) = v (Iwasawa.aug O G (α x))) :
    ∃ a : Iwasawa O G →+* Λ, IsLocalHom a ∧ (∀ x, j (t x) = a (α x)) ∧ ∀ y, κ (a y) = v (Iwasawa.aug O G y) := by
  choose s a b using r.ofO
  have h (o) : κ (j (k (i o))) = v o := by rw [← b, e, a]; simp
  refine ⟨j.comp (k.comp (i.comp (Iwasawa.aug O G).toRingHom)), ⟨fun y (u : IsUnit (j (k (i (Iwasawa.aug O G y))))) => ?_⟩,
    fun x => inj ((e x).trans (h _).symm), fun _ => h _⟩
  rw [← b, isUnit_map_iff, isUnit_map_iff] at u
  simpa [a] using u.map α

theorem exists_image (E : Edge p G) [CA.IsCNL Λ] [PComplete p Λ] [IsLocalRing U] [IsNoetherianRing U] [PComplete p U] [NormedField C] [NormedAlgebra ℚ_[p] C]
    [IsUltrametricDist C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A]
    {ι : Λ →+* A} (pt : IsPoint ι) (r : A →ₐ[C] C) (f : U →+* Λ) [IsLocalHom f] :
    ∃ (Q : Type) (_ : CommRing Q) (_ : CA.IsCNL Q) (_ : PComplete p Q) (q : Λ →+* Q) (_ : IsLocalHom q) (κ : Q →+* C), IsPoint κ ∧ Function.Injective κ ∧
      (∀ x, κ (q x) = r (ι x)) ∧ ∀ x, (E.spec f x).IsOver → (E.spec (q.comp f) x).IsOver ∧
        (fun χ => r (E.val ι (E.spec f x) χ)) =ᶠ[E.near C] E.val κ (E.spec (q.comp f) x) := by
  obtain ⟨Q, _, q, κ, sur, inj, e⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : Λ →+* Q) (κ : Q →+* C), Function.Surjective q ∧ Function.Injective κ ∧ ∀ x, κ (q x) = r (ι x) :=
    ⟨(r.toRingHom.comp ι).range, inferInstance, RingHom.rangeRestrict _, Subring.subtype _, RingHom.rangeRestrict_surjective _, Subtype.val_injective, fun _ => rfl⟩
  have := κ.domain_nontrivial
  have := CA.isCNL_of_surjective_of_nontrivial q sur
  have := IsLocalHom.of_surjective q sur
  have : PComplete p Q := .of_mem (maximalIdeal Q) (by simpa using map_nonunit q _ (PComplete.mem_maximalIdeal p Λ))
  have pt' : IsPoint κ := by
    obtain ⟨M, ρ, a, b, h⟩ := pt
    refine ⟨M, ρ, a, b, fun k x m => ?_⟩
    rw [← map_maximalIdeal_of_surjective q sur, ← Ideal.map_pow] at m
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective q sur).1 m
    rw [e]; exact (AlgHom.norm_apply_le_self r _).trans (h k x hx)
  refine ⟨Q, _, ‹_›, ‹_›, q, ‹_›, κ, pt', inj, e, fun x ov => ?_⟩
  rw [show E.spec (q.comp f) x = E.spec q (E.spec f x) from (Edge.map_map f E.isHom_id E.isHom_id q E.isHom_id x).symm]
  generalize E.spec f x = x at ov
  refine ⟨Edge.isOver_map q _ ov, ?_⟩
  have ⟨c, m, b, hb⟩ := ov
  filter_upwards [E.val_spec pt' q ov, E.eventually_conv pt c, E.eventually_conv (pt'.comp q) c] with χ s h k
  refine .trans (((Bdry.Conv.hasSum h hb).map r (map_continuous r)).unique ((Bdry.Conv.hasSum k hb).congr_fun fun n => ?_)) s.symm
  rw [Function.comp_apply, map_smul, pt.map_ev r (map_continuous r), show κ.comp q = r.toRingHom.comp ι from RingHom.ext e]

end ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
