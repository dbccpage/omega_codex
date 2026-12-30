import Mathlib

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open Polynomial
noncomputable section

variable {M KK G : Type} [Field M] [Field KK] [Algebra M KK] [Group G] (af : G →* RingAut KK)

theorem ringAutAction_mul_apply₂ (f g : G) (z : KK) : af (f * g) z = af f (af g z) := by
  rw [map_mul]; rfl

theorem ringAutAction_one_apply (z : KK) : af 1 z = z := by
  rw [map_one]; rfl

theorem ringAutAction_inv_apply_apply (f : G) (z : KK) : af f⁻¹ (af f z) = z := by
  rw [← ringAutAction_mul_apply₂, inv_mul_cancel, ringAutAction_one_apply]

def ringAutStabiliser (z : KK) : Subgroup G where
  carrier := {f | af f z = z}
  one_mem' := ringAutAction_one_apply af z
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [ringAutAction_mul_apply₂, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    exact ringAutAction_inv_apply_apply af a z

variable {af} [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem finite_orbit_of_isOpen_stabiliser (hO : ∀ z : KK, IsOpen {f : G | af f z = z}) (z : KK) :
    (Set.range fun f : G => af f z).Finite := by
  have : Finite (G ⧸ ringAutStabiliser af z) := Subgroup.quotient_finite_of_isOpen _ (hO z)
  refine (Set.finite_range fun q : G ⧸ ringAutStabiliser af z => af q.out z).subset ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨(f : G ⧸ ringAutStabiliser af z), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (ringAutStabiliser af z) f
  simp only
  rw [hh, ringAutAction_mul_apply₂]
  exact congrArg (af f) h.2

theorem exists_monic_separable_splits_roots_in_orbit (hO : ∀ z : KK, IsOpen {f : G | af f z = z})
    (hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK)) (z : KK) :
    ∃ Q : M[X], Q.Monic ∧ Q.Separable ∧ aeval z Q = 0 ∧ Splits (Q.map (algebraMap M KK)) ∧
      ∀ w : KK, aeval w Q = 0 → ∃ f : G, af f z = w := by
  classical
  set s := (finite_orbit_of_isOpen_stabiliser hO z).toFinset with hs
  have mem : ∀ w : KK, w ∈ s ↔ ∃ f : G, af f z = w := fun w => by simp [s]
  set P : KK[X] := ∏ w ∈ s, (X - C w) with hP
  have hPm : P.Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C w
  have himg : ∀ f : G, s.image (af f) = s := fun f => by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨g, rfl⟩ := (mem w').1 hw'
      exact (mem _).2 ⟨f * g, ringAutAction_mul_apply₂ af f g z⟩
    · rw [Finset.card_image_of_injective _ (af f).injective]
  have hmap : ∀ f : G, P.map (af f : KK →+* KK) = P := fun f => by
    rw [hP, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    conv_rhs => rw [← himg f]
    rw [Finset.prod_image fun a _ b _ h => (af f).injective h]
    rfl
  have hl : P ∈ lifts (algebraMap M KK) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine hF _ fun f => ?_
    have := congrArg (fun q : KK[X] => q.coeff n) (hmap f)
    simpa [coeff_map] using this
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl hPm
  have hev : ∀ w : KK, aeval w Q = eval w P := fun w => by
    rw [aeval_def, eval₂_eq_eval_map, hQ]
  have hsep : P.Separable := by
    rw [hP]
    exact separable_prod_X_sub_C_iff'.2 (Set.injOn_id _)
  refine ⟨Q, hQm, (separable_map (algebraMap M KK)).1 (by rw [hQ]; exact hsep), ?_, ?_, fun w hw => ?_⟩
  · rw [hev, hP, eval_prod]
    exact Finset.prod_eq_zero ((mem z).2 ⟨1, ringAutAction_one_apply af z⟩) (by simp)
  · rw [hQ, hP]
    exact Splits.prod fun w _ => Splits.X_sub_C w
  · rw [hev, hP, eval_prod, Finset.prod_eq_zero_iff] at hw
    obtain ⟨w', hw', h0⟩ := hw
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    rw [h0]
    exact (mem w').1 hw'

theorem isGalois_of_isOpen_stabiliser (hO : ∀ z : KK, IsOpen {f : G | af f z = z})
    (hF : ∀ z : KK, (∀ f : G, af f z = z) → z ∈ Set.range (algebraMap M KK)) : IsGalois M KK := by
  have key : ∀ z : KK, IsIntegral M z ∧ (minpoly M z).Separable ∧
      Splits ((minpoly M z).map (algebraMap M KK)) := fun z => by
    obtain ⟨Q, hm, hs, hz, hsp, -⟩ := exists_monic_separable_splits_roots_in_orbit hO hF z
    have hi : IsIntegral M z := ⟨Q, hm, by rwa [aeval_def] at hz⟩
    have hd : minpoly M z ∣ Q := minpoly.dvd M z hz
    refine ⟨hi, hs.of_dvd hd, hsp.of_dvd ?_ (Polynomial.map_dvd _ hd)⟩
    exact (hm.map (algebraMap M KK)).ne_zero
  exact isGalois_iff.2 ⟨⟨fun z => (key z).2.1⟩, normal_iff.2 fun z => ⟨(key z).1, (key z).2.2⟩⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
