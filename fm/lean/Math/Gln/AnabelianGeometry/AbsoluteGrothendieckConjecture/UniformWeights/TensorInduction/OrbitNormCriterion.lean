import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.ProjectorNormCriterion

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)
variable {Y : Type} [Fintype Y] (act : G → Y → Y) (hone : ∀ y, act 1 y = y)
  (hmul : ∀ g h y, act (g * h) y = act g (act h y))
include hone hmul

def actionOrbitSetoid : Setoid Y where
  r a b := ∃ g, act g a = b
  iseqv := ⟨fun a => ⟨1, hone a⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hmul, inv_mul_cancel, hone]⟩,
    fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [hmul, hg, hh]⟩⟩

def orbitRepresentative (y : Y) : Y := @Quotient.out _ (actionOrbitSetoid act hone hmul) (@Quotient.mk _ (actionOrbitSetoid act hone hmul) y)

theorem exists_act_orbitRepresentative_eq (y : Y) : ∃ g, act g (orbitRepresentative act hone hmul y) = y :=
  @Quotient.mk_out _ (actionOrbitSetoid act hone hmul) y

theorem orbitRepresentative_act (g : G) (y : Y) : orbitRepresentative act hone hmul (act g y) = orbitRepresentative act hone hmul y := by
  unfold orbitRepresentative
  congr 1
  exact (@Quotient.sound _ (actionOrbitSetoid act hone hmul) _ _ ⟨g, rfl⟩).symm

theorem hasE_orb {M : Type} [AddCommGroup M] [Module (ZMod p) M] (ρ : Representation (ZMod p) G M)
    (E : Y → Module.End (ZMod p) M) (hE1 : ∀ g y, ρ g * E y = E (act g y) * ρ g) (hE2 : ∑ y, E y = 1)
    (hfree : ∀ g y, act g y = y → g ∈ U) : IdIsNormOfEndomorphism p U F.x ρ := by
  classical
  have hinv : ∀ g y, act g⁻¹ (act g y) = y := fun g y => by rw [← hmul, inv_mul_cancel, hone]
  let rp := orbitRepresentative act hone hmul
  let Y' : Finset Y := Finset.univ.filter (fun y => ∃ u ∈ U, act u (rp y) = y)
  have hY'u : ∀ u ∈ U, ∀ y ∈ Y', act u y ∈ Y' := by
    intro u hu y hy
    simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨w, hw, hwy⟩ := hy
    refine ⟨u * w, U.mul_mem hu hw, ?_⟩
    simp only [rp] at hwy ⊢
    rw [orbitRepresentative_act, hmul, hwy]
  have hc : ∀ g y, ρ g * E y * ρ g⁻¹ = E (act g y) := by
    intro g y; rw [hE1, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine ⟨∑ y ∈ Y', E y, ?_, ?_⟩
  · intro u hu
    rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [hE1]
    exact Finset.sum_nbij' (fun y => act u⁻¹ y) (fun y => act u y) (fun y hy => hY'u u⁻¹ (U.inv_mem hu) y hy)
      (fun y hy => hY'u u hu y hy) (fun y _ => by rw [← hmul, mul_inv_cancel, hone])
      (fun y _ => hinv u y) (fun y _ => by rw [← hmul, mul_inv_cancel, hone])
  · simp_rw [Finset.mul_sum, Finset.sum_mul, hc]
    rw [← hE2, ← Finset.sum_product']
    apply Finset.sum_nbij (fun z => act (F.x ^ z.1) z.2)
    · intro z _; exact Finset.mem_univ _
    · rintro ⟨t, y1⟩ h1 ⟨s, y2⟩ h2 heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Y',
        Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 heq
      obtain ⟨⟨ht, u1, hu1, hy1⟩, ⟨hs, u2, hu2, hy2⟩⟩ := And.intro h1 h2
      have hr : rp y1 = rp y2 := by
        simp only [rp]
        rw [← orbitRepresentative_act act hone hmul (F.x ^ t) y1, heq, orbitRepresentative_act]
      rw [← hy1, ← hy2, ← hmul, ← hmul, hr] at heq
      have hg := hfree _ _ (show act ((F.x ^ s * u2)⁻¹ * (F.x ^ t * u1)) (rp y2) = rp y2 by
        rw [hmul, heq, hinv])
      rw [F.hker, F.hmul, cyclicCharacter_inv, F.hmul, F.hmul, cyclicCharacter_pow_generator, cyclicCharacter_pow_generator, χ_U F _ hu1,
        χ_U F _ hu2] at hg
      have hts : (t : ZMod p) = s := by linear_combination hg
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at hts
      subst hts
      have key : act u1 (rp y2) = act u2 (rp y2) := by
        have := congrArg (act (F.x ^ t)⁻¹) heq
        rwa [hmul, hmul (F.x ^ t) u2, hinv, hinv] at this
      simp only [Prod.mk.injEq, true_and]
      rw [← hy1, ← hy2, hr, key]
    · intro y _
      obtain ⟨g, hg⟩ := exists_act_orbitRepresentative_eq act hone hmul y
      let t := (F.χ g).val
      have hu : (F.x ^ t)⁻¹ * g ∈ U := by
        rw [F.hker, F.hmul, cyclicCharacter_inv, cyclicCharacter_pow_generator, ZMod.natCast_zmod_val]; ring
      refine ⟨(t, act ((F.x ^ t)⁻¹ * g) (rp y)), ?_, ?_⟩
      · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Y',
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨ZMod.val_lt _, _, hu, ?_⟩
        have e : orbitRepresentative act hone hmul (orbitRepresentative act hone hmul y) = orbitRepresentative act hone hmul y := by
          conv_rhs => rw [← hg]
          rw [orbitRepresentative_act]
        simp only [rp]; rw [orbitRepresentative_act, e]
      · simp only [rp]
        rw [← hmul, mul_inv_cancel_left, hg]
    · intro z _; rfl

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
