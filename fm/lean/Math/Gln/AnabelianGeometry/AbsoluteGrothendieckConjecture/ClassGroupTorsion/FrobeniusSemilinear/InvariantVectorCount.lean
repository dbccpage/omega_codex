import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusSemilinear.InvariantSpan

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem ncard_invariant_eq_pow_finrank (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Algebra (Fb l) F] (n : ℕ) (hn : 1 ≤ n)
    (σ : F ≃+* F) (hσ : ∀ c : Fb l, σ (algebraMap (Fb l) F c) = algebraMap (Fb l) F (c ^ l ^ n))
    (hper : ∀ y : F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y) (W : Submodule (Fb l) F) [FiniteDimensional (Fb l) W]
    (hW : ∀ y ∈ W, σ y ∈ W) : {y : F | y ∈ W ∧ σ y = y}.Finite ∧
      {y : F | y ∈ W ∧ σ y = y}.ncard = (l ^ n) ^ Module.finrank (Fb l) W := by
  classical
  have hQ : 1 < l ^ n := Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt
  have hsp := span_invariant_eq_of_stable hQ hσ (fun s hs => by
    obtain ⟨R, h1, h2⟩ := exists_finset_pow_prime_pow_eq_self l (j := n * s) (Nat.mul_pos hn hs)
    rw [pow_mul] at h1 h2
    exact ⟨R, h1, fun c hc => (h2 c).1 hc⟩) hper hW
  obtain ⟨R, hc, hR⟩ := exists_finset_pow_prime_pow_eq_self l hn
  obtain ⟨b, hb, hbs, hli⟩ := exists_linearIndependent (Fb l) {y : F | y ∈ W ∧ σ y = y}
  rw [hsp] at hbs
  have hbf : b.Finite := by
    have h1 : LinearIndependent (Fb l) fun i : b => (⟨i.1, (hb i.2).1⟩ : W) :=
      LinearIndependent.of_comp W.subtype hli
    have := h1.finite_of_isNoetherian
    exact Set.toFinite b
  have := hbf.fintype
  have hrs : Submodule.span (Fb l) (Set.range (Subtype.val : b → F)) = W := by rw [Subtype.range_coe, hbs]
  have hd : Module.finrank (Fb l) W = Fintype.card b := by rw [← hrs, finrank_span_eq_card hli]
  let e : (b → Fb l) → F := fun c => ∑ i, c i • (i : F)
  have he : Function.Injective e := fun c c' h => funext (Fintype.linearIndependent_iffₛ.1 hli c c' h)
  have hσe : ∀ c : b → Fb l, σ (e c) = e fun i => c i ^ l ^ n := fun c => by
    simp only [e]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [semilinear_map_smul hσ, (hb i.2).2]
  have hset : {y : F | y ∈ W ∧ σ y = y} = e '' (Fintype.piFinset fun _ : b => R : Finset (b → Fb l)) := by
    ext y
    constructor
    · rintro ⟨hy, hy2⟩
      rw [← hrs] at hy
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
      refine ⟨c, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => (hR _).2 ?_), rfl⟩
      exact congrFun (he ((hσe c).symm.trans hy2)) i
    · rintro ⟨c, hc2, rfl⟩
      refine ⟨W.sum_mem fun i _ => W.smul_mem _ (hb i.2).1, ?_⟩
      rw [hσe]
      exact congrArg e (funext fun i => (hR _).1 (Fintype.mem_piFinset.1 (Finset.mem_coe.1 hc2) i))
  rw [hset]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ he, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, hc,
    Finset.card_univ, hd]

end
end AbsoluteGrothendieck.ClassGroupPTorsion
