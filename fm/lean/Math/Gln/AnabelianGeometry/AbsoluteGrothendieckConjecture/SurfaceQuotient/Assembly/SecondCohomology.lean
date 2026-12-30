import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section

theorem isContinuousHomOn_map_one {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
    {U : Subgroup G} {χ : G → M} (h : IsContinuousHomOn U χ) : χ 1 = 0 := by
  have := h.2 1 U.one_mem 1 U.one_mem
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem isContinuousHomOn_map_inv {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
    {U : Subgroup G} {χ : G → M} (h : IsContinuousHomOn U χ) {y : G} (hy : y ∈ U) : χ y⁻¹ = -χ y := by
  have := h.2 y hy y⁻¹ (U.inv_mem hy)
  rw [mul_inv_cancel, isContinuousHomOn_map_one h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem as_h2 : H2_Cut := by
  intro Φ _ _ _ _ _ _ Φ' _ _ _ _ _ _ M _ _ _ _ R B θ β hn hc hRB hθ hB hon hI hE
  obtain ⟨χ', hχ', hext⟩ := hE
  classical
  let zz : Φ → Φ' := fun y => if h : y ∈ B then (hon y h).choose else 1
  have hzz : ∀ y ∈ B, y * (θ (zz y))⁻¹ ∈ R := fun y hy => by
    simp only [zz, dif_pos hy]
    exact (hon y hy).choose_spec
  let χ : Φ → M := fun y => β (y * (θ (zz y))⁻¹) + χ' (zz y)
  have wd : ∀ r ∈ R, ∀ z : Φ', χ (r * θ z) = β r + χ' z := by
    intro r hr z
    have hy : r * θ z ∈ B := B.mul_mem (hRB hr) (hB z)
    have h1 := hzz _ hy
    set w := zz (r * θ z) with hw
    have h2 : θ (z * w⁻¹) ∈ R := by
      have := R.mul_mem (R.inv_mem hr) h1
      rw [map_mul, map_inv]
      simpa [mul_assoc] using this
    have h3 : r * θ z * (θ w)⁻¹ = r * θ (z * w⁻¹) := by rw [map_mul, map_inv, mul_assoc]
    have h4 := hext (z * w⁻¹) (Subgroup.mem_comap.2 h2)
    have h5 := hχ'.2 z (Subgroup.mem_top _) w⁻¹ (Subgroup.mem_top _)
    rw [isContinuousHomOn_map_inv hχ' (Subgroup.mem_top _)] at h5
    show β (r * θ z * (θ w)⁻¹) + χ' w = _
    rw [h3, hI.1.2 r hr _ h2]
    beta_reduce at h4
    rw [← h4, h5]
    abel
  have dec : ∀ y ∈ B, ∃ r ∈ R, ∃ z : Φ', y = r * θ z := fun y hy =>
    ⟨_, hzz y hy, zz y, by simp⟩
  refine ⟨χ, ⟨?_, ?_⟩, fun r hr => ?_⟩
  · have : CompactSpace R := isCompact_iff_compactSpace.1 hc.isCompact
    let f : R × Φ' → B := fun q => ⟨q.1 * θ q.2, B.mul_mem (hRB q.1.2) (hB q.2)⟩
    have hf : Continuous f :=
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul (hθ.comp continuous_snd)) _
    have hs : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨r, hr, z, e⟩ := dec y hy
      exact ⟨(⟨r, hr⟩, z), Subtype.ext e.symm⟩
    have hq := hf.isClosedMap.isQuotientMap hf hs
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    have e : (B : Set Φ).domRestrict χ ∘ f = fun q : R × Φ' => β q.1 + χ' q.2 :=
      funext fun q => wd q.1 q.1.2 q.2
    rw [e]
    have c1 : Continuous fun r : R => β r := continuousOn_iff_continuous_domRestrict.1 hI.1.1
    have c2 : Continuous χ' := by simpa using hχ'.1
    exact (c1.comp continuous_fst).add (c2.comp continuous_snd)
  · intro y hy y' hy'
    obtain ⟨r, hr, z, rfl⟩ := dec y hy
    obtain ⟨r', hr', z', rfl⟩ := dec y' hy'
    have hm : θ z * r' * (θ z)⁻¹ ∈ R := hn.conj_mem _ hr' _
    have e : r * θ z * (r' * θ z') = r * (θ z * r' * (θ z)⁻¹) * θ (z * z') := by
      rw [map_mul]; group
    rw [e, wd _ (R.mul_mem hr hm), wd _ hr, wd _ hr', hI.1.2 _ hr _ hm, hI.2 _ (hB z) _ hr',
      hχ'.2 z (Subgroup.mem_top _) z' (Subgroup.mem_top _)]
    abel
  · have := wd r hr 1
    rw [map_one, mul_one, isContinuousHomOn_map_one hχ', add_zero] at this
    exact this

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
