import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.SubgroupFamily

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
theorem exists_open_normal_character_vanishes {S : Subgroup G} (χ : S →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) :
    ∃ W : Subgroup G, W.Normal ∧ IsOpen (W : Set G) ∧ ∀ w ∈ W, characterExtendZero χ w = 0 := by
  obtain ⟨t, ht, e⟩ := isOpen_induced_iff.1 (hχ.isOpen_fiber 1)
  have h1 : (1 : G) ∈ t := by
    have : (1 : S) ∈ Subtype.val ⁻¹' t := by rw [e]; exact map_one χ
    exact this
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1
  refine ⟨W.toSubgroup, W.isNormal', W.isOpen', fun w hw => ?_⟩
  by_cases h : w ∈ S
  · have : (⟨w, h⟩ : S) ∈ Subtype.val ⁻¹' t := hW hw
    rw [e] at this
    exact (characterExtendZero_eq_zero_iff χ h).2 this
  · exact dif_neg h
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem exists_equivariant_invariant_function {S W : Subgroup G} [hW : W.Normal] (χ : S →* Multiplicative (ZMod p)) (h : ∀ w ∈ W, characterExtendZero χ w = 0) :
    ∃ φ : G → ZMod p, (∀ g : G, ∀ s ∈ S, φ (g * s) = φ g + characterExtendZero χ s) ∧ ∀ g : G, ∀ w ∈ W, φ (w * g) = φ g := by
  have ex : ∀ g : G, ∃ s ∈ S, ((g : G ⧸ (W ⊔ S)).out)⁻¹ * g * s⁻¹ ∈ W := fun g => by
    have h1 : ((g : G ⧸ (W ⊔ S)).out)⁻¹ * g ∈ W ⊔ S := QuotientGroup.eq.1 (Quotient.out_eq _)
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at h1
    obtain ⟨w, hw, s, hs, e⟩ := h1
    exact ⟨s, hs, by rw [← e]; simpa using hw⟩
  choose σ h1 h2 using ex
  have un : ∀ g : G, ∀ s ∈ S, ((g : G ⧸ (W ⊔ S)).out)⁻¹ * g * s⁻¹ ∈ W → characterExtendZero χ (σ g) = characterExtendZero χ s := fun g s hs k => by
    have e := h _ (W.mul_mem (W.inv_mem k) (h2 g))
    have e2 := characterExtendZero_map_mul χ (S.mul_mem hs (S.inv_mem (h1 g))) (h1 g)
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, inv_mul_cancel, mul_one] at e e2
    rw [e2, e, zero_add]
  refine ⟨fun g => characterExtendZero χ (σ g), fun g s hs => ?_, fun g w hw => ?_⟩
  · rw [← characterExtendZero_map_mul χ (h1 g) hs]
    refine un _ _ (S.mul_mem (h1 g) hs) ?_
    rw [QuotientGroup.mk_mul_of_mem g (Subgroup.mem_sup_right hs)]
    simpa [mul_assoc] using h2 g
  · refine un _ _ (h1 g) ?_
    have e : ((w * g : G) : G ⧸ (W ⊔ S)) = g := QuotientGroup.eq.2 (Subgroup.mem_sup_left (by
      simpa [mul_assoc] using hW.conj_mem _ (W.inv_mem hw) g⁻¹))
    rw [e]
    simpa [mul_assoc] using W.mul_mem (hW.conj_mem _ hw ((g : G ⧸ (W ⊔ S)).out)⁻¹) (h2 g)
variable {a b : ℕ} {D : GraphActionData G a b}
theorem exists_equivariant_function_of_character (χ : ∀ i : Fin a, D.St i →* Multiplicative (ZMod p)) (hχ : ∀ i : Fin a, IsLocallyConstant (χ i)) :
    ∃ (W : Subgroup G) (φ : Fin a → G → ZMod p), IsOpen (W : Set G) ∧
      (∀ (i : Fin a) (g : G), ∀ s ∈ D.St i, φ i (g * s) = φ i g + characterExtendZero (χ i) s) ∧
      ∀ (i : Fin a) (g : G), ∀ w ∈ W, φ i (w * g) = φ i g := by
  choose W w1 w2 w3 using fun i : Fin a => exists_open_normal_character_vanishes (χ i) (hχ i)
  choose φ f1 f2 using fun i : Fin a => exists_equivariant_invariant_function (hW := w1 i) (χ i) (w3 i)
  refine ⟨⨅ i : Fin a, W i, φ, ?_, f1, fun i g w hw => f2 i g w (Subgroup.mem_iInf.1 hw i)⟩
  rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite w2
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem exists_const_edge_difference_antisymm (hp : p ≠ 2) (χ : ∀ i : Fin a, D.St i →* Multiplicative (ZMod p)) (φ : Fin a → G → ZMod p)
    (hφ : ∀ (i : Fin a) (g : G), ∀ s ∈ D.St i, φ i (g * s) = φ i g + characterExtendZero (χ i) s) (j : Fin b)
    (hf : ∀ g : G, ∀ t ∈ D.R j, D.FixesEnds j t → φ (D.i2 j) (g * t * D.n2 j) - φ (D.i1 j) (g * t * D.n1 j) =
      φ (D.i2 j) (g * D.n2 j) - φ (D.i1 j) (g * D.n1 j)) :
    ∃ c : ZMod p, ∀ g : G, ∀ t ∈ D.R j, D.SwapsEnds j t → φ (D.i2 j) (g * t * D.n2 j) - φ (D.i1 j) (g * t * D.n1 j) - c =
      - (φ (D.i2 j) (g * D.n2 j) - φ (D.i1 j) (g * D.n1 j) - c) := by
  by_cases hs : ∃ s ∈ D.R j, D.SwapsEnds j s
  · obtain ⟨s, hs, e, s1, s2⟩ := hs
    have h2 : (2 : ZMod p) ≠ 0 := fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
    refine ⟨(characterExtendZero (χ (D.i1 j)) ((D.n1 j)⁻¹ * s * D.n2 j) - characterExtendZero (χ (D.i1 j)) ((D.n2 j)⁻¹ * s * D.n1 j)) / 2,
      fun g t ht ⟨_, t1, t2⟩ => ?_⟩
    have k := hf (g * s) (s⁻¹ * t) ((D.R j).mul_mem ((D.R j).inv_mem hs) ht)
      ⟨by simpa [mul_assoc] using (D.St _).mul_mem ((D.St _).inv_mem s2) t2,
        by rw [← e]; simpa [mul_assoc] using (D.St _).mul_mem ((D.St _).inv_mem s1) t1⟩
    have k1 := hφ _ (g * D.n1 j) _ s1
    have k2 := hφ _ (g * D.n2 j) _ s2
    simp only [mul_assoc, mul_inv_cancel_left, ← e] at k k1 k2 ⊢
    rw [k, k1, k2]; field_simp; ring
  · exact ⟨0, fun g t ht h => absurd ⟨t, ht, h⟩ hs⟩
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
