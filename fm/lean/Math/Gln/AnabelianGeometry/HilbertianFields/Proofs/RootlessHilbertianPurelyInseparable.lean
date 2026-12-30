import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.FrobeniusOnCoefficients
set_option autoImplicit false
open Polynomial

theorem HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.isGenericallySeparable_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {a b h : R[X]} {d : R}
    (e : a * h + b * derivative h = C d) (d0 : φ d ≠ 0) : HilbertianFields.IsGenericallySeparable (h.map φ) :=
  ⟨a.map φ, b.map φ, φ d, d0, by
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e, map_C]⟩

theorem HilbertianFields.HilbertianProofs.rootlessHilbertianPurelyInseparable_of_separableIff (sep : HilbertianFields.GenericallySeparableIffSeparable) : HilbertianFields.RootlessHilbertianPurelyInseparable := by
  intro K M _ _ _ _ hK H g g0 hH
  classical
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have hq : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
  have hi : Function.Injective (mapRingHom (algebraMap K M)) := map_injective _ (algebraMap K M).injective
  have hj := IsFractionRing.injective M[X] (FractionRing M[X])
  have key : ∀ h : M[X][X], ∃ (h' : K[X][X]) (d : K[X]), h ∈ H → d ≠ 0 ∧ (h'.Monic ∧ HilbertianFields.IsGenericallySeparable h' ∧ ∀ x, ¬ h'.IsRoot x) ∧
      ∀ a, d.eval a ≠ 0 → (∀ x, h'.evalEval a x ≠ 0) → ∀ x, h.evalEval (algebraMap K M a) x ≠ 0 := fun h => by
    by_cases c : h ∈ H
    swap
    · exact ⟨0, 0, fun c' => absurd c' c⟩
    obtain ⟨hm, hs, hr⟩ := hH h c
    obtain ⟨e, h', hh⟩ := HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.exists_map_eq_map_iterateFrobenius (K := K) p h
    have s1 : HilbertianFields.IsGenericallySeparable h' := by
      obtain ⟨a, b, d, d0, hd⟩ := hs
      have := (sep _ _ _ _ hj).1 (HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.isGenericallySeparable_map (iterateFrobenius M[X] p e) hd (pow_ne_zero _ d0))
      rw [← hh, Polynomial.map_map] at this
      exact (sep _ _ _ _ (by rw [RingHom.coe_comp]; exact hj.comp hi)).2 this
    obtain ⟨a, b, d, d0, hd⟩ := s1
    refine ⟨h', d, fun _ => ⟨d0, ⟨monic_of_injective hi (by rw [hh]; exact hm.map _), ⟨a, b, d, d0, hd⟩, fun x hx => ?_⟩,
      fun t ht hn x hx => ?_⟩⟩
    · obtain ⟨y, hy⟩ := HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.exists_isRoot_of_isRoot_map_iterateFrobenius p e hm ((sep _ _ _ _ hj).1 hs) (z := mapRingHom (algebraMap K M) x)
        (by rw [← hh]; exact hx.map)
      exact hr y hy
    · have s2 := (sep K K (RingHom.id K) _ fun _ _ h => h).1 (HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.isGenericallySeparable_map (evalRingHom t) hd ht)
      rw [Polynomial.map_id] at s2
      obtain ⟨x', hx'⟩ := HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.exists_root_of_root_purelyInseparable p hh s2 hx
      exact hn x' hx'
  choose f d hf using key
  obtain ⟨e, g', hg⟩ := (HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing.eventually_pow_mem_range_mapRingHom (K := K) p g).exists
  have g1 : g' ≠ 0 := fun c => pow_ne_zero _ g0 (by rw [← hg, c, map_zero])
  obtain ⟨a, ha, hb⟩ := hK (H.image f) (g' * ∏ h ∈ H, d h)
    (mul_ne_zero g1 (Finset.prod_ne_zero_iff.2 fun h c => (hf h c).1)) (fun h' c' => by
      obtain ⟨h, c, rfl⟩ := Finset.mem_image.1 c'
      exact (hf h c).2.1)
  rw [eval_mul, eval_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ha
  refine ⟨algebraMap K M a, fun c => ha.1 ?_,
    fun h c => (hf h c).2.2 a (ha.2 h c) (hb _ (Finset.mem_image_of_mem f c))⟩
  have := congrArg (eval (algebraMap K M a)) hg
  rw [eval_pow, c, zero_pow (expChar_pow_pos K p e).ne', coe_mapRingHom, eval_map, eval₂_at_apply, map_eq_zero] at this
  exact this
