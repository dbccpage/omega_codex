import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.Statement

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem exists_algEquiv_sup_adjoin_of_fixes {K E : Type} [Field K] [Field E] [Algebra K E] {L₀ L : IntermediateField K E} (hL : L₀ ≤ L) (A : Set E) (σ : E ≃ₐ[L] E)
    (hA : ∀ a ∈ A, σ a = a) : ∃ s : E ≃ₐ[(L₀ ⊔ adjoin K A : IntermediateField K E)] E, ∀ x, s x = σ x := by
  let T : IntermediateField K E := (AlgHom.equalizer (σ.restrictScalars K).toAlgHom (AlgHom.id K E)).toIntermediateField (by
    intro x hx
    have : σ x = x := hx
    show σ x⁻¹ = x⁻¹
    rw [map_inv₀, this])
  have h : L₀ ⊔ adjoin K A ≤ T := sup_le (fun x hx => σ.commutes ⟨x, hL hx⟩) (adjoin_le_iff.2 fun x hx => hA x hx)
  exact ⟨{ σ.toRingEquiv with commutes' := fun x => h x.2 }, fun _ => rfl⟩
theorem finiteDimensional_sup_adjoin_of_finite {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] (L : IntermediateField K E) [FiniteDimensional K L] {A : Set E} (hA : A.Finite) :
    FiniteDimensional K (L ⊔ adjoin K A : IntermediateField K E) := by
  haveI := hA.to_subtype
  haveI : FiniteDimensional K (adjoin K A) := finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  infer_instance
theorem exists_fin_embedding_map_univ_eq {E : Type} (D : Finset E) {n : ℕ} (h : D.card = n) : ∃ c : Fin n ↪ E, Finset.univ.map c = D := by
  refine ⟨(D.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((D.equivFinOfCardEq h).symm i).2
  · intro hx
    exact ⟨D.equivFinOfCardEq h ⟨x, hx⟩, by simp⟩
theorem rigidityConstants_of_rootsMovedByInertia (kr : ProPGrothendieck.AbsoluteGenusZero.RootsMovedByInertia) : ProPGrothendieck.AbsoluteGenusZero.RigidityConstants := by
  intro p _ L D e Z p2 ln fd wd
  obtain ⟨c, rfl⟩ := exists_fin_embedding_map_univ_eq D wd.2.2.2.2.1.symm
  generalize hN : Z.card = N at c wd ⊢
  obtain ⟨z, rfl⟩ := exists_fin_embedding_map_univ_eq Z hN
  obtain ⟨w1, ⟨u₁, hu₁, w2⟩, ⟨u₀, ⟨hu₀, w3⟩, w3'⟩, w4, -, w6, w7⟩ := wd
  obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.1 hu₁
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_map.1 hu₀
  have hc : ∀ i, c i ∈ Finset.univ.map c := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have hz : ∀ i, z i ∈ Finset.univ.map z := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  simp only [Finset.sum_map, Finset.prod_map] at w4 w6 w7
  have zc : ∀ j t, z j - c t ≠ 0 := fun j t h => ((w6 _).1 (hz j)).1 (sub_eq_zero.1 h ▸ hc t)
  have nf : ∀ i j, i ≠ j → ¬ IsOfFinOrder (∏ t, ((z i - c t) / (z j - c t)) ^ e (c t)) := fun i j h k => h (z.injective ((w7 _ (hz i) _ (hz j)).2 k))
  have H := ln p2 N c (fun o => o.elim (-∑ i, e (c i)) fun i => e (c i)) z (by simp [Fintype.sum_option])
    (by rintro (_ | i); exacts [neg_ne_zero.2 w4.ne', w1 _ (hc i)])
    (by
      refine Set.ncard_eq_two.2 ⟨none, some i₀, by simp, ?_⟩
      ext (_ | i)
      · simpa using w4
      · simp only [Set.mem_setOf_eq, Option.elim, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, false_or, Option.some.injEq]
        exact ⟨fun h => c.injective (w3' _ ⟨hc i, h⟩), fun h => h ▸ w3⟩)
    ⟨some i₁, w2⟩ (fun j => ⟨fun ⟨t, h⟩ => zc j t (by rw [h, sub_self]), ((w6 _).1 (hz j)).2⟩) nf
  let L' : IntermediateField ℚ_[p] (PadicAlgCl p) := L ⊔ adjoin ℚ_[p] (Set.range c ∪ Set.range z)
  haveI : FiniteDimensional ℚ_[p] L' := finiteDimensional_sup_adjoin_of_finite L ((Set.finite_range c).union (Set.finite_range z))
  have cL : ∀ t, c t ∈ L' := fun t => (le_sup_right : _ ≤ L') (subset_adjoin _ _ (Or.inl ⟨t, rfl⟩))
  have zL : ∀ t, z t ∈ L' := fun t => (le_sup_right : _ ≤ L') (subset_adjoin _ _ (Or.inr ⟨t, rfl⟩))
  have G : ∀ᶠ m in Filter.atTop, ∀ i j, i ≠ j → ∀ r, r ^ p ^ m = ∏ t, ((z i - c t) / (z j - c t)) ^ e (c t) →
      ∃ σ ∈ InertiaFixingSet L' {x | x ^ p ^ m = 1}, σ (r ^ N) ≠ r ^ N := by
    simp only [Filter.eventually_all]
    intro i j h
    exact Filter.eventually_atTop.2 (kr p L' _ N (prod_mem fun t _ => zpow_mem (div_mem (sub_mem (zL i) (cL t)) (sub_mem (zL j) (cL t))) _)
      (Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (div_ne_zero (zc i t) (zc j t))) (nf i j h) (Fin.pos i).ne')
  filter_upwards [H, G] with m H G ζ₀ hζ
  let k : IntermediateField ℚ_[p] (PadicAlgCl p) := L ⊔ adjoin ℚ_[p] (insert ζ₀ (Set.range c))
  have fk : FiniteDimensional ℚ_[p] k := finiteDimensional_sup_adjoin_of_finite L ((Set.finite_range c).insert _)
  have ck : ∀ t, c t ∈ k := fun t => (le_sup_right : _ ≤ k) (subset_adjoin _ _ (Or.inr ⟨t, rfl⟩))
  have ζk : ζ₀ ∈ k := (le_sup_right : _ ≤ k) (subset_adjoin _ _ (Or.inl rfl))
  refine ⟨k, ⟨ζ₀, ζk⟩, le_sup_left, rfl, fun v hv => ?_, fun θ hθ F _ _ _ u y Y d π τ η a b hy => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
    exact ck i
  rw [Finset.prod_map] at hy
  refine H k _ ⟨ζ₀, ζk⟩ θ fk ck (IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ) hθ rfl (fun i j => ⟨?_, fun h => ?_⟩) F u y Y d π τ η a b hy
  · obtain ⟨σ, ⟨s1, s2⟩, s3⟩ := (w7 _ (hz i) _ (hz j)).1
    obtain ⟨s, hs⟩ := exists_algEquiv_sup_adjoin_of_fixes le_rfl (insert ζ₀ (Set.range c)) σ (by
      rintro _ (rfl | ⟨t, rfl⟩)
      exacts [s1 _ (Or.inr ⟨m, hζ.pow_eq_one⟩), s1 _ (Or.inl (hc t))])
    exact ⟨s, fun x hx => by rw [hs]; exact s2 x hx, (hs _).trans s3⟩
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t, ((z i - c t) / (z j - c t)) ^ e (c t)) (pow_pos (Fact.out : p.Prime).pos m)
    obtain ⟨σ, ⟨s1, s2⟩, s3⟩ := G i j h w hw
    obtain ⟨s, hs⟩ := exists_algEquiv_sup_adjoin_of_fixes (le_sup_left : L ≤ L') (insert ζ₀ (Set.range c)) σ (by
      rintro _ (rfl | ⟨t, rfl⟩)
      exacts [s1 _ hζ.pow_eq_one, σ.commutes ⟨_, cL t⟩])
    exact ⟨s, fun x hx => by rw [hs]; exact s2 x hx, fun t => (hs _).trans (σ.commutes ⟨_, zL t⟩), w, hw, by rw [hs]; exact s3⟩
end ProPGrothendieck.AbsoluteGenusZero
