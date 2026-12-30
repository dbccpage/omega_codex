import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegreeDividesIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CanonicalMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticInvolution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz.ChainRule

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
def placeComapOfNeTop {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] (j : E →+* F)
    (hj : ∀ c, j (algebraMap k E c) = algebraMap k F c) (W : Place k F) (v : E) (hv : j v ∉ W.1) : Place k E :=
  ⟨W.1.comap j, fun c => by rw [ValuationSubring.mem_comap, hj]; exact W.2.1 c,
    fun e => hv (ValuationSubring.mem_comap.1 (e ▸ trivial))⟩
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem card_poles_le_finrank_adjoin (f : F) (s : Finset (Place k F)) (h : ∀ V ∈ s, f ∉ V.1) : s.card ≤ Module.finrank k⟮f⟯ F := by
  classical
  zify
  rw [finrank_adjoin_eq_finsum_poles, finsum_eq_sum_of_support_subset (s := (finite_support_pole_order f).toFinset ∪ s) _ (by simp)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => le_max_left _ _)
  rw [Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_le_sum fun V hV => ?_
  have := h V hV
  rw [mem_iff_ord] at this
  omega
theorem mem_place_iff_on_adjoin_of_poles (v : F) (W W' : Place k F) (h : v ∉ W.1) (h' : v ∉ W'.1) : ∀ z ∈ k⟮v⟯, z ∈ W.1 ↔ z ∈ W'.1 := by
  classical
  let x : k⟮v⟯ := ⟨v, mem_adjoin_simple_self k v⟩
  obtain ⟨-, m, i1, i2, i3, -⟩ := finiteDimensional_and_genus_of_subfield_ne_bot (k := k) (M := F) ⟨_, inferInstance, inferInstance, rfl⟩ x fun e => by
    obtain ⟨c, hc⟩ := mem_bot.1 e
    exact h (show v ∈ W.1 from (show algebraMap k F c = v from hc) ▸ W.2.1 c)
  let j := algebraMap k⟮v⟯ F
  have a := card_poles_le_finrank_adjoin (k := k) x {placeComapOfNeTop (k := k) j (fun _ => rfl) W x h, placeComapOfNeTop (k := k) j (fun _ => rfl) W' x h'} (by
    intro V hV
    rcases Finset.mem_insert.1 hV with e | e
    · rw [e]; exact h
    · rw [Finset.mem_singleton.1 e]; exact h')
  rw [← relfinrank_adjoin_coe_eq_finrank, relfinrank_self] at a
  have e := Finset.card_le_one.1 a _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact fun z hz => SetLike.ext_iff.1 (congrArg Subtype.val e) ⟨z, hz⟩
theorem dx_algebraMap_ratFunc_X₃ : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
  rw [extendsRatFuncDeriv_dx, ratDeriv_X_eq_one, map_one]
theorem algEquiv_apply_mem_can (σ : F ≃ₐ[k] F) : ∀ z ∈ can k F, σ z ∈ can k F := by
  have : can k F ≤ (can k F).comap (σ : F →ₐ[k] F) := adjoin_le_iff.2 <| by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    let x := algebraMap (RatFunc k) F RatFunc.X
    have h0 : dx k F (σ x) ≠ 0 := fun e => by
      obtain ⟨c, hc⟩ := exists_const_of_dx_eq_zero e
      have := dx_algebraMap_ratFunc_X₃ (k := k) (F := F)
      rw [← σ.commutes, σ.injective.eq_iff] at hc
      rw [show algebraMap (RatFunc k) F RatFunc.X = _ from hc, Derivation.map_algebraMap] at this
      exact zero_ne_one this
    refine subset_adjoin _ _ ⟨_, (invo σ).1 f x (by rwa [dx_algebraMap_ratFunc_X₃, mul_one]), _, (invo σ).1 g x (by rwa [dx_algebraMap_ratFunc_X₃, mul_one]), ?_⟩
    rw [mul_div_mul_right _ _ h0, ← map_div₀]; rfl
  exact fun z hz => this hz
theorem exists_generator_common_pole (σ : F ≃ₐ[k] F) (u : F) (hu : ¬ ∃ c, algebraMap k F c = u) :
    ∃ (v : F) (W : Place k F), k⟮v⟯ = k⟮u⟯ ∧ v ∉ W.1 ∧ σ v ∉ W.1 := by
  by_contra hn
  push Not at hn
  have hp : ∀ f : F, (¬ ∃ c, algebraMap k F c = f) → ∃ W : Place k F, f ∉ W.1 := fun f hf =>
    not_forall.1 fun h => hf (exists_algebraMap_eq_of_forall_mem_place f h)
  obtain ⟨P, hP⟩ := hp u hu
  have h1 : σ u - u ∉ P.1 := fun h => hP (by simpa using sub_mem (hn u P rfl hP) h)
  obtain ⟨W, hW⟩ := hp (σ u - u)⁻¹ fun ⟨c, hc⟩ => h1 (by rw [← inv_inv (σ u - u), ← hc, ← map_inv₀]; exact P.2.1 _)
  have h2 : W.1.valuation (σ u - u) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]; exact Or.inr hW
  have h3 : σ u - u ∈ W.1 := (W.1.valuation_le_one_iff _).1 h2.le
  have h4 : u ∈ W.1 := by_contra fun h => h (by simpa using sub_mem (hn u W rfl h) h3)
  obtain ⟨c, hc⟩ := ord_value W (g := 1) (f := u) one_ne_zero (ord_one W) (Or.inr ((mem_iff_ord W u).1 h4))
  rw [zero_add, ← val_lt_one_iff, ← Algebra.algebraMap_eq_smul_one] at hc
  have h5 : u - algebraMap k F c ≠ 0 := fun e => hu ⟨c, (sub_eq_zero.1 e).symm⟩
  have h6 : W.1.valuation (σ (u - algebraMap k F c)) < 1 := by
    have := W.1.valuation.map_add_lt h2 hc
    rwa [sub_add_sub_cancel, ← σ.commutes, ← map_sub] at this
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc h6
  refine h6.resolve_left ((map_ne_zero σ).2 h5) ?_
  rw [← map_inv₀]
  refine hn _ W (le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)) (hc.resolve_left h5)
  · exact inv_mem (sub_mem (mem_adjoin_simple_self k u) (IntermediateField.algebraMap_mem _ c))
  · simpa using add_mem (inv_mem (mem_adjoin_simple_self k (u - algebraMap k F c)⁻¹)) (IntermediateField.algebraMap_mem _ c)
theorem can_eq_top_of_no_fixed_place (σ : F ≃ₐ[k] F) (hg : 2 ≤ gen k F) (h1 : ∀ W : Place k F, ¬ ∀ z, z ∈ W.1 ↔ σ z ∈ W.1)
    (h2 : ∀ W : Place k F, ¬ ∀ z, z ∈ W.1 ↔ σ (σ z) ∈ W.1) : can k F = ⊤ := by
  classical
  refine (canonical_map_birational_or_hyperelliptic hg).1.resolve_right fun ⟨hd, u, hu⟩ => ?_
  have hs := algEquiv_apply_mem_can σ
  rw [hu] at hd hs
  obtain ⟨v, W, e, a, b⟩ := exists_generator_common_pole σ u fun h => by rw [(finrank_adjoin_eq_zero_iff u).2 h] at hd; omega
  rw [← e] at hd hs
  let W1 := placeComapOfNeTop (σ : F →+* F) σ.commutes W v b
  have c : σ v ∉ W1.1 := fun h => b ((mem_place_iff_on_adjoin_of_poles v W W1 a b _ (hs v (mem_adjoin_simple_self k v))).2 h)
  let W2 := placeComapOfNeTop (σ : F →+* F) σ.commutes W1 v c
  have d := card_poles_le_finrank_adjoin v {W, W1, W2} (by
    intro V hV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hV
    rcases hV with e | e | e <;> rw [e]
    exacts [a, b, c])
  rw [Finset.card_eq_three.2 ⟨W, W1, W2, fun e => h1 W (SetLike.ext_iff.1 (congrArg Subtype.val e)),
    fun e => h2 W (SetLike.ext_iff.1 (congrArg Subtype.val e)), fun e => h1 W1 (SetLike.ext_iff.1 (congrArg Subtype.val e)), rfl⟩] at d
  omega
theorem exists_derivation_algebraMap_eq_dx_mul {L : Type} [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (D : Derivation k L L) :
    ∃ c : L, ∀ a : F, D (algebraMap F L a) = algebraMap F L (dx k F a) * c := by
  let c := D (algebraMap F L (algebraMap (RatFunc k) F RatFunc.X))
  let E : Derivation k F L := D.compAlgebraMap F - (LinearMap.toSpanSingleton F L c).compDer (dx k F)
  have hE : ∀ b : F, E b = D (algebraMap F L b) - algebraMap F L (dx k F b) * c := fun b => by
    simp [E, Algebra.smul_def]
  exact ⟨c, fun a => sub_eq_zero.1 ((hE a).symm.trans (derivation_eq_zero_of_apply_X_eq_zero E (by rw [hE, dx_algebraMap_ratFunc_X₃, map_one, one_mul, sub_self]) a))⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
