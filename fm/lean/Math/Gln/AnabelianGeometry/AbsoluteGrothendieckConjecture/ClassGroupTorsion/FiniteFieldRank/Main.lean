import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.FixedPlaceBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusPlaces.FixedPeriodicPlaces

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem pf (hF : FrobeniusStatement) (hZ : PRankBoundOfDivisorCount) : PicardPRankBoundFiniteFieldClosure := by
  classical
  intro p _ l _ F _ _ _ _ _ g r f hg hf hd
  obtain ⟨n, σ, hn, hσ, hx, hT, hper⟩ := hF l F (Finset.univ.image f)
  obtain ⟨τ, hτ⟩ := exists_perm_place_ord_eq (k := Fb l) σ (fun c => ⟨_, hσ c⟩) fun c => by
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : l.Prime).pos n)
    exact ⟨d, by rw [← hσ, RingEquiv.symm_apply_apply]⟩
  obtain ⟨P0⟩ := C.exists_place (k := Fb l) (F := F)
  obtain ⟨s, hs, h0⟩ := exists_pow_fixes_place l n σ hσ hx τ hτ P0
  refine perfectness_main hZ p l (n * s) (Nat.mul_pos hn hs) (σ ^ s) (fun c => by rw [pow_apply_algebraMap_const hσ, pow_mul])
    (fun y => ?_) (τ ^ s) (ord_pow_apply_pow_apply_eq hτ s) P0 h0 (fun m hm => ?_) g r f hg hf
    (fun i => ringEquiv_pow_apply_of_fixed₂ (hT _ (Finset.mem_image_of_mem f (Finset.mem_univ i))) s) hd
  · obtain ⟨m, hm, e⟩ := hper y
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul]; exact ringEquiv_pow_apply_of_fixed₂ e s⟩
  · rw [← pow_mul]
    exact finite_places_fixed_by_pow l n hn σ hσ hx τ hτ _ (Nat.mul_pos hs hm)

end AbsoluteGrothendieck.ClassGroupPTorsion
