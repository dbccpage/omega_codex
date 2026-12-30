import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
section
variable {E : Type} [Field E] {G G' : Set E} {q : ℕ}
def productPowerAddSpan (G G' : Set E) (q m : ℕ) : AddSubgroup E := AddSubgroup.closure {y | ∃ z ∈ G', ∃ u : Fin m → E, (∀ i, u i ∈ G) ∧ y = z ^ q * ∏ i, u i}
theorem mul_mem_productPowerAddSpan {a b i m} (u : a ∈ productSumsSubgroup G i) (v : b ∈ productPowerAddSpan G G' q m) : a * b ∈ productPowerAddSpan G G' q (i + m) := by
  refine (AddSubgroup.closure_le ((productPowerAddSpan G G' q (i + m)).comap (AddMonoidHom.mulRight b))).2 ?_ u
  rintro _ ⟨w, x, rfl⟩
  refine (AddSubgroup.closure_le ((productPowerAddSpan G G' q (i + m)).comap (AddMonoidHom.mulLeft (∏ i, w i)))).2 ?_ v
  rintro _ ⟨z, zG, w', x', rfl⟩
  exact AddSubgroup.subset_closure ⟨z, zG, Fin.append w w', Fin.addCases (by simpa using x) (by simpa using x'), by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact mul_left_comm _ _ _⟩
theorem mem_productSumsSubgroup_of_mem_productPowerAddSpan {P b m} (hz : ∀ z ∈ G', z ^ q ∈ productSumsSubgroup G P) (v : b ∈ productPowerAddSpan G G' q m) : b ∈ productSumsSubgroup G (P + m) := by
  refine (AddSubgroup.closure_le _).2 ?_ v
  rintro _ ⟨z, zG, w, x, rfl⟩
  exact mul_mem_productSumsSubgroup (hz z zG) (AddSubgroup.subset_closure ⟨w, x, rfl⟩)
theorem productSumsSubgroup_fixed_and_smul_mem {F : Type} [Group F] [MulSemiringAction F E] {V : Subgroup F} (hG : ∀ y ∈ G, (∀ γ ∈ V, γ • y = y) ∧ ∀ γ : F, γ • y ∈ G) {n a} (u : a ∈ productSumsSubgroup G n) :
    (∀ γ ∈ V, γ • a = a) ∧ ∀ g : F, g • a ∈ productSumsSubgroup G n := by
  induction u using AddSubgroup.closure_induction with
  | mem _ r =>
    obtain ⟨m, x, rfl⟩ := r
    exact ⟨fun g o => by simp only [Finset.smul_prod', fun i => (hG _ (x i)).1 g o], fun g => AddSubgroup.subset_closure ⟨_, fun i => (hG _ (x i)).2 g, Finset.smul_prod'⟩⟩
  | zero => exact ⟨fun g _ => smul_zero g, fun g => by simp⟩
  | add a b _ _ u v => exact ⟨fun g o => by rw [smul_add, u.1 g o, v.1 g o], fun g => smul_add g a b ▸ add_mem (u.2 g) (v.2 g)⟩
  | neg a _ u => exact ⟨fun g o => by rw [smul_neg, u.1 g o], fun g => smul_neg g a ▸ neg_mem (u.2 g)⟩
end
theorem exists_place_regular_on_ratios {p : ℕ} (hp : p.Prime) {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c) {G : Set E} (fG : G.Finite) {y' z' : E} (yG : y' ∈ G) (zG : z' ∈ G)
    (tr : Transcendental k (y' / z')) {y : E} (y0 : y ≠ 0) (b : E) : ∃ W, IsPlaceTrivialOnConstants k W ∧ (∀ z ∈ G, z / y ∈ W) ∧ b ∈ W := by
  let A := Algebra.adjoin k (insert b ((· / y) '' G))
  have : Algebra.FiniteType k A := .adjoin_of_finite ((fG.image _).insert b)
  obtain ⟨F⟩ := nonempty_algHom_of_finiteType_isAlgClosed₂ k A
  obtain ⟨W, a1, a2, -⟩ := exists_valuationSubring_over_point₂ A.val.toRingHom Subtype.val_injective F
  obtain ⟨m₁, mG, li⟩ : ∃ m₁ ∈ G, ∀ c : k, m₁ ≠ c • y := (forall_ne_smul_or_of_transcendental_div tr y).elim (fun q => ⟨_, yG, q⟩) fun q => ⟨_, zG, q⟩
  refine ⟨W, isPlace_of_ne_top_of_algebraic_over_prime_field hp hk fun o => ?_, fun z m => (W.valuation_le_one_iff _).1 (a1 ⟨_, Algebra.subset_adjoin (.inr ⟨z, m, rfl⟩)⟩), (W.valuation_le_one_iff _).1 (a1 ⟨b, Algebra.subset_adjoin (.inl rfl)⟩)⟩
  let a : A := ⟨m₁ / y, Algebra.subset_adjoin (.inr ⟨m₁, mG, rfl⟩)⟩
  have e : m₁ / y - algebraMap k E (F a) = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (a2 (a - algebraMap _ _ (F a)) (by simp))).resolve_right (not_not.2 (o.ge trivial))
  refine li (F a) ?_
  rw [Algebra.smul_def, ← sub_eq_zero.1 e, div_mul_cancel₀ _ y0]
theorem valuation_sub_lt_one_of_fixes_ratios {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p] {W : ValuationSubring E} {l a b : E} {e n' : ℕ} (hn : p ^ e = n' + 1) (lW : l ∈ W) (aW : a ∈ W) (bW : b ∈ W)
    (k2 : W.valuation (l ^ n' * l - 1) < 1) (k1 : W.valuation (l ^ n' * b - a) < 1) : W.valuation (b - a) < 1 := by
  have k3 : W.valuation (l - 1) < 1 := by
    have := k2
    rw [← pow_succ, ← hn, ← one_pow (p ^ e), ← sub_pow_char_pow, map_pow] at this
    exact lt_of_not_ge fun r => this.not_ge (one_le_pow₀ r)
  have le := fun {x} (m : x ∈ W) => (W.valuation_le_one_iff x).2 m
  have t1 : W.valuation ((l ^ n' * b - a) * l) < 1 := by rw [map_mul]; exact mul_lt_one_of_lt_of_le k1 (le lW)
  have t2 : W.valuation ((l ^ n' * l - 1) * b) < 1 := by rw [map_mul]; exact mul_lt_one_of_lt_of_le k2 (le bW)
  have t3 : W.valuation ((l - 1) * a) < 1 := by rw [map_mul]; exact mul_lt_one_of_lt_of_le k3 (le aW)
  have := W.valuation.map_add_lt (W.valuation.map_sub_lt t1 t2) t3
  rwa [show (l ^ n' * b - a) * l - (l ^ n' * l - 1) * b + (l - 1) * a = b - a by ring] at this
end ProPGrothendieck.CurveTowers.W
