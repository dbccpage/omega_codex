import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

private theorem sq_eq (n i : ℕ) : sq n i = Hat.of (QuotientGroup.mk (sd n i) : BraidModFullTwist n) := by
  simp [sq, sb, qq, Hat.lift_of]

private theorem sq_two_braid_relation : sq 2 0 * sq 2 1 * sq 2 0 = sq 2 1 * sq 2 0 * sq 2 1 := by
  have : sd 2 0 * sd 2 1 * sd 2 0 = sd 2 1 * sd 2 0 * sd 2 1 := by
    rw [show sd 2 0 = PresentedGroup.of 0 by simp [sd],
      show sd 2 1 = PresentedGroup.of 1 by simp [sd], ← mul_inv_eq_one]
    exact PresentedGroup.one_of_mem (rels := artinBraidRelations 2) ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  simp only [sq_eq, ← map_mul, ← QuotientGroup.mk_mul, this]

private theorem rel_tw : sq 2 0 * sq 2 0 * (sq 2 1 * (sq 2 0 * sq 2 0) * sq 2 1) = 1 := by
  simp only [sq_eq, ← map_mul, ← QuotientGroup.mk_mul]
  have : (QuotientGroup.mk (om (sd 2) 3) : BraidModFullTwist 2) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have e : om (sd 2) 3 = sd 2 0 * sd 2 0 * (sd 2 1 * (sd 2 0 * sd 2 0) * sd 2 1) := by
    simp [om, yy]
  rw [← e, this, map_one]

private theorem grp {G : Type} [Group G] {s t : G} (h : s * t * s = t * s * t)
    (k : s * s * (t * (s * s) * t) = 1) :
    (s * t * s * s ^ 2 * (s * t * s)⁻¹ = t ^ 2 ∧ s * t * s * t ^ 2 * (s * t * s)⁻¹ = s ^ 2) ∧
    s * t * s ^ 2 * (s * t)⁻¹ = t ^ 2 ∧ s * t * t ^ 2 * (s * t)⁻¹ = (s ^ 2 * t ^ 2)⁻¹ := by
  have a : s * t * s * (s * t)⁻¹ = t := by rw [h]; group
  have b : s * t * s * s * (s * t * s)⁻¹ = t := by
    calc _ = s * t * s * (s * t)⁻¹ := by group
      _ = t := a
  have c : s * t * s * t * (s * t * s)⁻¹ = s := by
    calc _ = s * (t * s * t) * (s * t * s)⁻¹ := by group
      _ = s := by rw [← h]; group
  refine ⟨⟨by rw [← conj_pow, b], by rw [← conj_pow, c]⟩, by rw [← conj_pow, a], ?_⟩
  refine eq_inv_of_mul_eq_one_left ?_
  calc _ = s * t * (t * s * t) * t := by simp only [pow_two]; group
    _ = s * (t * s * t) * s * t := by rw [← h]; simp only [mul_assoc]; rw [← mul_assoc t s, ← mul_assoc (t * s) t, ← h]; simp only [mul_assoc]
    _ = 1 := by rw [← h, ← k]; simp only [mul_assoc]

theorem A3Of_holds : BraidActionImplication4 := by
  intro hF hH m β hβ
  have inj : Function.Injective e3 := Set.injOn_univ.1 hF.injOn
  have sur : ∀ g ∈ AuxiliaryBraidTypeOfRank 2, ∃ w, e3 w = g := fun g hg => by
    obtain ⟨w, -, h⟩ := hF.surjOn hg; exact ⟨w, h⟩
  let E : F2 →* AuxiliaryBraidTypeOfRank 2 := e3.toMonoidHom.codRestrict (AuxiliaryBraidTypeOfRank 2) fun w => hF.mapsTo (Set.mem_univ w)
  have hE : ∀ w, (E w).1 = e3 w := fun _ => rfl
  have Ec : Continuous E := e3.continuous.subtype_mk _
  have rg : ∀ g, β 2 g ∈ AuxiliaryBraidTypeOfRank 2 := fun g => by
    have : β 2 g ∈ Set.range (β 2) := ⟨g, rfl⟩
    rwa [hβ.rng] at this
  choose e0 he using fun w => sur _ (rg (E w))
  let e : F2 →ₜ* F2 :=
    ⟨MonoidHom.mk' e0 fun a b => inj (by rw [map_mul, he, he, he, map_mul, map_mul]),
      (e3.continuous.isClosedEmbedding inj).isInducing.continuous_iff.2 (by
        have : (e3 : F2 → ProfiniteBraidModFullTwist 2) ∘ e0 = β 2 ∘ E := funext he
        exact this ▸ (β 2).continuous.comp Ec)⟩
  have he' : ∀ w, e3 (e w) = β 2 (E w) := he
  have bij : Function.Bijective e := by
    refine ⟨fun a b h => inj ?_, fun v => ?_⟩
    · rw [← hE, ← hE, hβ.inj 2 (by rw [← he', ← he', h] : β 2 (E a) = β 2 (E b))]
    · have : e3 v ∈ Set.range (β 2) := by rw [hβ.rng]; exact (E v).2
      obtain ⟨g, hg⟩ := this
      obtain ⟨w, hw⟩ := sur _ g.2
      refine ⟨w, inj ?_⟩
      rw [he', ← hg, show E w = g from Subtype.ext hw]
  have ex : e3 fx = sq 2 0 ^ 2 := ev_x _ _
  have ey : e3 fy = sq 2 1 ^ 2 := ev_y _ _
  have eqv : ∀ (b : ProfiniteBraidModFullTwist 2) (p q : F2), b * sq 2 0 ^ 2 * b⁻¹ = e3 p → b * sq 2 1 ^ 2 * b⁻¹ = e3 q →
      ∃ u, ∀ w, ev p q (e w) = u * e (ev p q w) * u⁻¹ := by
    intro b p q hp hq
    have t : ∀ w, e3 (ev p q w) = b * e3 w * b⁻¹ := fun w => by
      rw [ev_map, ← hp, ← hq, ev_conj]; rfl
    obtain ⟨u, hu, h⟩ := hβ.cj 2 b
    obtain ⟨v, rfl⟩ := sur u hu
    refine ⟨v⁻¹, fun w => inj ?_⟩
    rw [map_mul, map_mul, he', h (E w) (E (ev p q w)) (t w), t, he', inv_inv, map_inv]
    group
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := grp sq_two_braid_relation rel_tw
  have cx : IsConj (lp fx m) (e fx) := by
    obtain ⟨u, hu, h⟩ := hβ.tw 2 2 (by omega)
    obtain ⟨v, rfl⟩ := sur u hu
    refine isConj_iff.2 ⟨v, inj ?_⟩
    rw [he', h (E fx) (by rw [hE, ex]; simp [om, yy, pow_two]), hE, map_mul, map_mul, map_inv,
      lp_map]
  obtain ⟨f, u, hf, hu⟩ := hH m e bij cx (eqv _ _ _ (g1.trans ey.symm) (g2.trans ex.symm))
    (eqv _ _ _ (g3.trans ey.symm) (by rw [g4, map_inv, map_mul, ex, ey]))
  refine ⟨f, hf, e3 u, (E u).2, fun w g hg => ?_⟩
  rw [show g = E w from Subtype.ext hg, ← he', hu, map_mul, map_mul, map_inv]

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
