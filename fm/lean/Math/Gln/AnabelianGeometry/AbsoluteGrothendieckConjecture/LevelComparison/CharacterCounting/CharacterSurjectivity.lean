import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.ConstantTerm

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {a b : ℕ} {D : GraphActionData G a b} {J : Finset (Fin b)}
omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem exists_locallyConstant_character_eq (l : G → ZMod p) (h : ∀ u v : G, l (u * v) = l u + l v) {W : Subgroup G} (hW : IsOpen (W : Set G))
    (h0 : ∀ w ∈ W, l w = 0) : ∃ ψ : G →* Multiplicative (ZMod p), IsLocallyConstant ψ ∧ ∀ g : G, (ψ g).toAdd = l g := by
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (l g)) fun u v => by rw [h, ofAdd_add], ?_, fun g => rfl⟩
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun u => g⁻¹ * u) ⁻¹' W,
    hW.preimage (continuous_const.mul continuous_id), by simp, fun u hu => ?_⟩
  have := h g (g⁻¹ * u)
  rw [mul_inv_cancel_left, h0 _ hu, add_zero] at this
  exact congrArg Multiplicative.ofAdd this
theorem exists_character_with_vertex_edge_values (hp : p ≠ 2) (hc : D.Con p) (he : D.InvariantFamilyCondition p) (hJ : ∀ j ∈ J, ∀ t ∈ D.R j, ¬ D.SwapsEnds j t) (i0 : Fin a)
    (χ : ∀ i : Fin a, D.St i →* Multiplicative (ZMod p)) (hχ : ∀ i : Fin a, IsLocallyConstant (χ i))
    (hk : ∀ j : Fin b, ∀ t ∈ D.R j, D.FixesEnds j t →
      characterExtendZero (χ (D.i2 j)) ((D.n2 j)⁻¹ * t * D.n2 j) = characterExtendZero (χ (D.i1 j)) ((D.n1 j)⁻¹ * t * D.n1 j))
    (m : J → ZMod p) (z : ZMod p) :
    ∃ (ψ : {ψ : G →* Multiplicative (ZMod p) // IsLocallyConstant ψ}) (c : Fin a → ZMod p),
      (∀ i : Fin a, ∀ s ∈ D.St i, (ψ.1 s).toAdd = characterExtendZero (χ i) s) ∧
      (∀ j : J, (ψ.1 (D.n2 j)).toAdd + c (D.i2 j) - (ψ.1 (D.n1 j)).toAdd - c (D.i1 j) = m j) ∧ c i0 = z := by
  classical
  obtain ⟨W, φ, hW, f1, f2⟩ := exists_equivariant_function_of_character χ hχ
  have hf : ∀ (j : Fin b) (g : G), ∀ t ∈ D.R j, D.FixesEnds j t → φ (D.i2 j) (g * t * D.n2 j) - φ (D.i1 j) (g * t * D.n1 j) =
      φ (D.i2 j) (g * D.n2 j) - φ (D.i1 j) (g * D.n1 j) := fun j g t ht h => by
    have k := hk j t ht h
    have k1 := f1 _ (g * D.n1 j) _ h.1
    have k2 := f1 _ (g * D.n2 j) _ h.2
    simp only [mul_assoc, mul_inv_cancel_left] at k k1 k2 ⊢
    rw [k1, k2, k]; ring
  choose c0 hc0 using fun j : Fin b => exists_const_edge_difference_antisymm hp χ φ f1 j (hf j)
  let c : Fin b → ZMod p := fun j => if h : j ∈ J then m ⟨j, h⟩ else c0 j
  obtain ⟨f, U, hU, g1, g2, g3⟩ := he W (fun j g => φ (D.i2 j) (g * D.n2 j) - φ (D.i1 j) (g * D.n1 j) - c j) hW
    (fun j g u hu => by simp only [mul_assoc, f2 _ _ u hu]) fun j g t ht => ⟨fun h => by simp only [hf j g t ht h], fun h => by
      have hj : j ∉ J := fun hj => hJ j hj t ht h
      simp only [c, dif_neg hj]; exact hc0 j g t ht h⟩
  have k : ∀ (u : G) (i : Fin a) (g : G), φ i (u * g) - f i (u * g) - (φ i g - f i g) =
      φ i0 (u * 1) - f i0 (u * 1) - (φ i0 1 - f i0 1) := fun u i g => by
    refine hc ((W ⊓ U) ⊓ (W ⊓ U).comap (MulAut.conj u).toMonoidHom)
      (fun i g => φ i (u * g) - f i (u * g) - (φ i g - f i g))
      ((hW.inter hU).inter ((hW.inter hU).preimage (IsTopologicalGroup.continuous_conj u)))
      (fun i g s hs => ?_) (fun i g w hw => ?_) (fun j g => ?_) _ _ _ _
    · simp only [← mul_assoc, f1 _ _ s hs, g1 _ _ s hs]; ring
    · have e : u * (w * g) = u * w * u⁻¹ * (u * g) := by group
      simp only [e, f2 _ _ w hw.1.1, g2 _ _ w hw.1.2, f2 _ _ (u * w * u⁻¹) hw.2.1, g2 _ _ (u * w * u⁻¹) hw.2.2]
    · have e1 := g3 j g
      have e2 := g3 j (u * g)
      simp only [mul_assoc] at e1 e2 ⊢
      linear_combination e1 - e2
  obtain ⟨ψ, hψ, e⟩ := exists_locallyConstant_character_eq (fun u => φ i0 (u * 1) - f i0 (u * 1) - (φ i0 1 - f i0 1))
    (fun u v => by have := k u i0 (v * 1); simp only [mul_assoc] at this ⊢; linear_combination this)
    (W := W ⊓ U) (hW.inter hU) fun w hw => by simp only [f2 _ _ w hw.1, g2 _ _ w hw.2, sub_self]
  refine ⟨⟨ψ, hψ⟩, fun i => φ i 1 - f i 1 - (φ i0 1 - f i0 1) + z, fun i s hs => ?_, fun j => ?_, by simp⟩
  · have e1 := k s i 1
    have e2 := f1 i 1 s hs
    have e3 := g1 i 1 s hs
    simp only [e, mul_one, one_mul] at e1 e2 e3 ⊢
    linear_combination e2 - e3 - e1
  · have e1 := k (D.n1 j) (D.i1 j) 1
    have e2 := k (D.n2 j) (D.i2 j) 1
    have e3 := g3 j 1
    simp only [e, mul_one, one_mul, c, dif_pos j.2] at e1 e2 e3 ⊢
    linear_combination e1 - e2 - e3
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
