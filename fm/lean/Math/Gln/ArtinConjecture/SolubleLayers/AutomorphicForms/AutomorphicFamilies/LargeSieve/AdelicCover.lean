import Mathlib
open NumberField IsDedekindDomain Filter Topology WithZero
namespace ArtinSoluble.X.Fr.LargeSieve₂.AdelicCoverCount
variable {k : Type} [Field k] [NumberField k]

theorem exists_near (v : HeightOneSpectrum (𝓞 k)) {t z : v.adicCompletion k} (t0 : t ≠ 0) (t1 : Valued.v t ≤ 1) (h : Valued.v z ≤ 1) :
    ∃ o : 𝓞 k, Valued.v (algebraMap k _ o - z) ≤ Valued.v t := by
  have e (x : k) : Valued.v (algebraMap k (v.adicCompletion k) x) = v.valuation k x := v.valuedAdicCompletion_eq_valuation' x
  obtain ⟨x, hx⟩ := (v.denseRange_algebraMap k).exists_dist_lt z (norm_pos_iff.2 t0)
  rw [dist_comm, dist_eq_norm] at hx
  replace hx := Valued.toNormedField.norm_le_iff.1 hx.le
  have x1 := Valued.v.map_add_le (hx.trans t1) h
  rw [sub_add_cancel, e] at x1
  obtain ⟨o, ho⟩ := v.exists_valuation_sub_lt_of_integer x1 (.mk0 (Valued.v t) (by simpa))
  rw [← e, map_sub] at ho
  exact ⟨o, by simpa only [sub_add_sub_cancel, Units.val_mk0] using Valued.v.map_add_le ho.le hx⟩

theorem exists_loc (v : HeightOneSpectrum (𝓞 k)) {t : v.adicCompletion k} {l : ℕ} (h : Valued.v t = exp (-l : ℤ)) :
    ∃ f : v.adicCompletion k → 𝓞 k ⧸ v.asIdeal ^ l, ∀ a b, Valued.v a ≤ 1 → Valued.v b ≤ 1 → f a = f b → Valued.v (a - b) ≤ Valued.v t := by
  choose! o ho using fun z => exists_near v (t := t) (z := z) (Valued.v.ne_zero_iff.1 (h.trans_ne exp_ne_zero))
    (by rw [h, ← exp_zero, exp_le_exp]; omega)
  refine ⟨fun z => Ideal.Quotient.mk _ (o z), fun a b ha hb e => ?_⟩
  have : Valued.v (algebraMap k (v.adicCompletion k) (algebraMap _ k (o a - o b))) ≤ Valued.v t :=
    (v.valuedAdicCompletion_eq_valuation' _).trans_le (by
      rw [h]; exact (v.valuation_of_algebraMap _).trans_le ((v.intValuation_le_pow_iff_mem _ _).2 (Ideal.Quotient.eq.1 e)))
  rw [map_sub, map_sub] at this
  exact (congrArg Valued.v (by ring)).trans_le (Valued.v.map_add_le this (Valued.v.map_sub_le (ho b hb) (ho a ha)))

theorem eq_zero {y : k} (f : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k y ≤ 1) (a : ∀ w : InfinitePlace k, w y < 1) : y = 0 := by
  obtain ⟨o, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k y f
  by_contra n
  exact (a (Classical.arbitrary _)).not_ge (InfinitePlace.one_le_of_lt_one (a := o) (by simpa using n) fun z _ => a z)

def U : Set (AdeleRing (𝓞 k) k) := {x | (∀ w, ‖x.1 w‖ < 1 / 2) ∧ ∀ v, Valued.v (x.2 v) ≤ 1}

theorem hU : U (k := k) ∈ 𝓝 0 := by
  have a : ∀ᶠ x : ∀ w : InfinitePlace k, w.Completion in 𝓝 0, ∀ w, ‖x w‖ < 1 / 2 := eventually_all.2 fun w =>
    ContinuousAt.eventually_lt (continuous_norm.comp (continuous_apply w)).continuousAt continuousAt_const (by simp)
  have b := (RestrictedProduct.isOpen_forall_mem (A := fun v : HeightOneSpectrum (𝓞 k) => (v.adicCompletionIntegers k : Set (v.adicCompletion k)))
    fun v => Valued.isOpen_valuationSubring _).mem_nhds (x := 0) fun v => zero_mem (v.adicCompletionIntegers k)
  exact prod_mem_nhds a b

theorem eq_zero_of_close {A B t : AdeleRing (𝓞 k) k} {y : k} (ha : A ∈ U) (hb : B ∈ U) (d : A - B = algebraMap k _ y * t) (arch : t.1 = 1)
    {l : _ → ℤ} (val : ∀ v, Valued.v (t.2 v) = exp (l v)) (h : ∀ v, Valued.v (A.2 v - B.2 v) ≤ Valued.v (t.2 v)) : y = 0 := by
  refine eq_zero (fun v => ?_) fun w => ?_
  · have := h v
    rw [show A.2 v - B.2 v = algebraMap k _ y * t.2 v from congrArg (·.2 v) d, map_mul, val, mul_le_iff_le_one_left exp_pos] at this
    exact (v.valuedAdicCompletion_eq_valuation' y).ge.trans this
  · have : A.1 - B.1 = algebraMap k _ y * t.1 := congrArg Prod.fst d
    rw [arch, mul_one] at this
    have : ‖A.1 w - B.1 w‖ = w y := (congrArg (‖· w‖) this).trans (InfinitePlace.Completion.norm_coe w _)
    linarith [norm_sub_le (A.1 w) (B.1 w), ha.1 w, hb.1 w]

theorem exists_code {K : Set (AdeleRing (𝓞 k) k)} (c : IsCompact K) : ∃ C : ℕ, ∀ (T : Finset (HeightOneSpectrum (𝓞 k))) (l : _ → ℕ)
    (t : AdeleRing (𝓞 k) k), (∀ v ∉ T, l v = 0) → t.1 = 1 → (∀ v, Valued.v (t.2 v) = exp (-l v : ℤ)) →
    ∃ (F : Type) (f : K → F), Finite F ∧ Nat.card F = C * ∏ v ∈ T, Ideal.absNorm v.asIdeal ^ l v ∧
      ∀ a b y, f a = f b → a.1 - b.1 = algebraMap k _ y * t → y = 0 := by
  obtain ⟨s, -, cov⟩ := c.elim_nhds_subcover (fun c => (· - c) ⁻¹' U) fun c _ => (continuous_sub_right c).tendsto' c 0 (sub_self c) hU
  have : ∀ a : K, ∃ c : s, a.1 - c.1 ∈ U := fun a => let ⟨c, m, h⟩ := Set.mem_iUnion₂.1 (cov a.2); ⟨⟨c, m⟩, h⟩
  choose c hc using this
  refine ⟨s.card, fun T l t off arch val => ?_⟩
  choose f hf using fun v => exists_loc v (val v)
  have (v : T) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (l v) v.1.ne_bot)
  refine ⟨s × ∀ v : T, 𝓞 k ⧸ v.1.asIdeal ^ l v, fun a => (c a, fun v => f v ((a.1 - (c a).1).2 v)), inferInstance, ?_, fun a b y e d => ?_⟩
  · rw [Nat.card_prod, Nat.card_pi, Nat.card_eq_finsetCard, ← T.prod_coe_sort]; simp only [← map_pow]; simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  replace d : (a.1 - (c a).1) - (b.1 - (c b).1) = algebraMap k _ y * t := by rwa [e1, sub_sub_sub_cancel_right]
  refine eq_zero_of_close (hc a) (hc b) d arch val fun v => ?_
  by_cases m : v ∈ T
  · have := congrFun e2 ⟨v, m⟩
    exact hf v _ _ ((hc a).2 v) ((hc b).2 v) this
  · rw [val, off v m, Nat.cast_zero, neg_zero, exp_zero]; exact Valued.v.map_sub_le ((hc a).2 v) ((hc b).2 v)

theorem count {r : ℕ} {E : Set (Fin r → AdeleRing (𝓞 k) k)} (c : IsCompact E) : ∃ C : ℕ, ∀ (T : Finset (HeightOneSpectrum (𝓞 k)))
    (l : _ → Fin r → ℕ) (t : Matrix (Fin r) (Fin r) (AdeleRing (𝓞 k) k)), (∀ i, ∀ v ∉ T, l v i = 0) → (∀ i, (t i i).1 = 1) →
    (∀ i v, Valued.v ((t i i).2 v) = exp (-l v i : ℤ)) → (∀ i j, j < i → t i j = 0) →
    ∃ S : Finset (Fin r → k), S.card ≤ C * ∏ v ∈ T, Ideal.absNorm v.asIdeal ^ ∑ b, l v b ∧ ∀ x, Matrix.vecMul (algebraMap k _ ∘ x) t ∈ E → x ∈ S := by
  choose C h using fun i => exists_code (c.image (continuous_apply i))
  refine ⟨∏ i, C i, fun T l t off arch val tri => ?_⟩
  choose F f fin card hf using fun i => h i T (l · i) _ (off i) (arch i) (val i)
  let S := {x : Fin r → k | Matrix.vecMul (algebraMap k _ ∘ x) t ∈ E}
  have inj : Function.Injective fun (x : S) i => f i ⟨_, _, x.2, rfl⟩ := fun x y e => Subtype.ext <| funext fun i => by
    induction i using WellFoundedLT.induction with | _ i ih
    refine sub_eq_zero.1 (hf i _ _ _ (congrFun e i) ?_)
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, Function.comp, map_sub]
    exact Fintype.sum_eq_single i fun j n => n.lt_or_gt.elim (fun h => by rw [ih j h, sub_self, zero_mul]) fun h => by rw [tri _ _ h, mul_zero]
  have fS : S.Finite := Finite.of_injective _ inj
  refine ⟨fS.toFinset, ((Nat.card_eq_card_finite_toFinset fS).ge.trans (Nat.card_le_card_of_injective _ inj)).trans_eq ?_, fun _ => fS.mem_toFinset.2⟩
  simp only [Nat.card_pi, card, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]

end ArtinSoluble.X.Fr.LargeSieve₂.AdelicCoverCount
