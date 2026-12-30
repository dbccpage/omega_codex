import Gln.AnabelianGeometry.SectionConjecture.GenusInequality.Reductions

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.GenusInequality₂
open scoped IntermediateField Classical
open Filter Module

variable {Ω κ L : Type} [Field Ω] [IsAlgClosed Ω] [Field κ] [IsAlgClosed κ] [Field L] [Algebra Ω L] (ρ : Red Ω κ) (t : L)
  {r : ℕ} {L' : Fin r → Type} [∀ i, Field (L' i)] [∀ i, Algebra κ (L' i)] (R : ∀ i, Red L (L' i)) (t' : ∀ i, L' i)

structure Fam : Prop where
  curve : IsCurve Ω L
  tr : Transcendental Ω t
  const (i) : (R i).Const ρ t (t' i)
  inj : Function.Injective (fun i => (R i).W)
  deg : ∑ i, finrank κ⟮t' i⟯ (L' i) = finrank Ω⟮t⟯ L

theorem adjoin_inv {k F : Type} [Field k] [Field F] [Algebra k F] (t : F) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  refine le_antisymm ?_ ?_ <;> rw [IntermediateField.adjoin_simple_le_iff]
  · exact inv_mem (IntermediateField.mem_adjoin_simple_self k t)
  · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)

theorem tr_ne {k F : Type} [Field k] [Field F] [Algebra k F] {t : F} (h : Transcendental k t) : t ≠ 0 :=
  fun e => h (e ▸ isAlgebraic_zero)

variable {ρ t R t'} (H : Fam ρ t R t')
include H

namespace Fam

theorem inv : Fam ρ t⁻¹ R fun i => (t' i)⁻¹ where
  curve := H.curve
  tr h := H.tr (IsAlgebraic.inv_iff.1 h)
  const i := { H.const i with
    sends := s_inv (H.const i).sends (tr_ne (H.const i).transcendental)
    transcendental h := (H.const i).transcendental (IsAlgebraic.inv_iff.1 h) }
  inj := H.inj
  deg := by
    rw [adjoin_inv t, ← H.deg]
    exact Finset.sum_congr rfl fun i _ => by rw [adjoin_inv (t' i)]

theorem const_mem (i) (a : Ω) : algebraMap Ω L a ∈ (R i).W ↔ a ∈ ρ.W := by
  rw [← (H.const i).above.1]; rfl

variable (h0 : I0)
include h0

theorem i0 : GaussExtensionsValuationTheory Ω κ L ρ t r L' R t' := h0 _ _ _ _ _ _ _ _ _ H.curve H.tr H.const H.inj

theorem red_int {y : L} (hy : IsIntegral (Algebra.adjoin Ω {t}) y) (hW : ∀ i, y ∈ (R i).W) {i} {y' : L' i}
    (h : (R i).Sends y y') : IsIntegral (Algebra.adjoin κ {t' i}) y' := by
  refine (integral_iff _ _).2 fun w hw => s_integral ((H.i0 h0).integral H.deg y hy hW) w.1 ?_ h
  rintro _ (rfl | ⟨a, ha, rfl⟩)
  · exact ⟨_, hw, (H.const i).sends⟩
  · obtain ⟨b, hb⟩ := s_ex ha
    exact ⟨_, w.2.mem b, (H.const i).above.2 a b hb⟩

theorem red_V {m : ℕ} {y : L} (hy : y ∈ V Ω t m) {y' : ∀ i, L' i} (h : ∀ i, (R i).Sends y (y' i)) (i) : y' i ∈ V κ (t' i) m := by
  rw [mem_V] at hy ⊢
  have h2 : ∀ i, (R i).Sends (y / t ^ m) (y' i / t' i ^ m) := fun i => by
    simpa only [div_eq_mul_inv, inv_pow] using s_mul (h i) (s_pow (H.inv.const i).sends m)
  exact ⟨H.red_int h0 hy.1 (fun i => (h i).1) (h i), H.inv.red_int h0 hy.2 (fun i => (h2 i).1) (h2 i)⟩

section eval
variable {E : Red L Ω} (hE : ∀ a, E.Sends (algebraMap Ω L a) a) (ht : ∃ a ∈ ρ.W, E.Sends t a)
include hE ht

theorem val_mem {y : L} (hy : IsIntegral (Algebra.adjoin Ω {t}) y) (hW : ∀ i, y ∈ (R i).W) {a : Ω} (h : E.Sends y a) : a ∈ ρ.W := by
  refine s_integral ((H.i0 h0).integral H.deg y hy hW) ρ.W ?_ h
  rintro _ (rfl | ⟨a, ha, rfl⟩)
  exacts [ht, ⟨a, ha, hE a⟩]

theorem val_nonunit {y : L} (hy : IsIntegral (Algebra.adjoin Ω {t}) y) (hW : ∀ i, (R i).Sends y 0) {a : Ω} (h : E.Sends y a) :
    a ∈ ρ.W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, or_iff_not_imp_left]
  intro ha hi
  have hy0 : y ≠ 0 := fun e => ha (s_uniq (e ▸ h) s_zero)
  obtain ⟨b, b', hb, hs⟩ := (H.i0 h0).basis H.deg (Ω ∙ y)
  let j : Fin (finrank Ω (Ω ∙ y)) := ⟨0, by rw [finrank_span_singleton hy0]; exact one_pos⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (b j).2
  have hs := hs j
  rw [← hc, Algebra.smul_def] at hs
  have hint : IsIntegral (Algebra.adjoin Ω {t}) (algebraMap Ω L c * y) :=
    (integral_iff _ _).2 fun w hw => mul_mem (w.2.mem c) ((integral_iff _ _).1 hy w hw)
  have h1 := mul_mem (H.val_mem h0 hE ht hint (fun i => (hs i).1) (s_mul (hE c) h)) hi
  rw [mul_inv_cancel_right₀ ha] at h1
  refine hb.ne_zero j (funext fun i => s_uniq (hs i) (s_zero_iff.2 ?_))
  exact mul_nonunit ((H.const_mem i c).2 h1) (s_zero_iff.1 (hW i))
end eval

theorem arch (h : Arch ρ.W) (i) : Arch (R i).W := by
  intro x hx y hy
  by_cases hx0 : x = 0
  · exact ⟨1, by simp [hx0]⟩
  obtain ⟨a, x', hx', ha⟩ := (H.i0 h0).scale i x hx0
  obtain ⟨b, y', hy', hb⟩ := (H.i0 h0).scale i y hy
  have ha1 : a ∉ ρ.W := fun e => hx' (s_uniq ha (s_zero_iff.2 (mul_nonunit ((H.const_mem i a).2 e) hx)))
  have ha0 : algebraMap Ω L a ≠ 0 := (map_ne_zero _).2 fun e => ha1 (e ▸ zero_mem _)
  have hb0 : algebraMap Ω L b ≠ 0 := fun e => hy' (s_uniq hb (by rw [e, zero_mul]; exact s_zero))
  obtain ⟨M, hM⟩ := (arch_ev h ((ValuationSubring.inv_mem_nonunits_iff _).2 (.inr ha1)) b).exists
  refine ⟨M, ?_⟩
  convert mul_mem (mul_mem ((H.const_mem i _).2 hM) (pow_mem ha.1 M)) (s_inv hb hy').1 using 1
  rw [map_mul, map_pow, map_inv₀, mul_pow, inv_pow]
  field_simp

variable (hB : Basics) {g : ℕ} {g' : Fin r → ℕ} (hg : genus Ω L = g) (hg' : ∀ i, genus κ (L' i) = g' i)
include hB hg hg'

theorem count : ∀ᶠ m in atTop, (finrank Ω (V Ω t m) : ℤ) - finrank κ (∀ i, V κ (t' i) m) = ∑ i, ((g' i : ℤ) - 1) - (g - 1) := by
  have h1 := fun i => hB.dimV κ (L' i) (t' i) (g' i) ((H.i0 h0).curve i).1 (H.const i).transcendental (hg' i)
  filter_upwards [(hB.dimV Ω L t g H.curve H.tr hg).2.1, eventually_all.2 fun i => (h1 i).2.1] with m hm hm'
  have := fun i => (h1 i).1 m
  have h2 : ∀ i, (g' i : ℤ) - 1 = m * finrank κ⟮t' i⟯ (L' i) - finrank κ (V κ (t' i) m) := fun i => by
    have := hm' i; zify at this; linarith
  have h3 := H.deg
  zify at hm h3
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, h3]
  push_cast
  linarith

theorem basisV (m : ℕ) : FiniteDimensional κ (∀ i, V κ (t' i) m) ∧ ∃ (b : Fin (finrank Ω (V Ω t m)) → V Ω t m)
    (b' : Fin (finrank Ω (V Ω t m)) → ∀ i, V κ (t' i) m), LinearIndependent κ b' ∧ ∀ j i, (R i).Sends (b j) (b' j i) := by
  have := fun i => (hB.dimV κ (L' i) (t' i) (g' i) ((H.i0 h0).curve i).1 (H.const i).transcendental (hg' i)).1 m
  have := (hB.dimV Ω L t g H.curve H.tr hg).1 m
  obtain ⟨b, b', hb, hs⟩ := (H.i0 h0).basis H.deg (V Ω t m)
  refine ⟨inferInstance, b, fun j i => ⟨b' j i, H.red_V h0 (b j).2 (hs j) i⟩, ?_, hs⟩
  exact LinearIndependent.of_comp (LinearMap.pi fun i => (V κ (t' i) m).subtype ∘ₗ LinearMap.proj i) hb

theorem le : ∑ i, ((g' i : ℤ) - 1) ≤ g - 1 := by
  obtain ⟨m, hm⟩ := (H.count h0 hB hg hg').exists
  obtain ⟨_, b, b', hb, -⟩ := H.basisV h0 hB hg hg' m
  have := hb.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem onto (e : ∑ i, ((g' i : ℤ) - 1) = g - 1) : ∀ᶠ m in atTop, ∀ y' : ∀ i, L' i, (∀ i, y' i ∈ V κ (t' i) m) →
    ∃ y ∈ V Ω t m, ∀ i, (R i).Sends y (y' i) := by
  filter_upwards [H.count h0 hB hg hg'] with m hm y' hy'
  obtain ⟨_, b, b', hb, hs⟩ := H.basisV h0 hB hg hg' m
  rcases isEmpty_or_nonempty (Fin r) with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, zero_mem _, fun i => isEmptyElim i⟩
  have hsp := hb.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 
    (Submodule.eq_top_iff'.1 hsp fun i => ⟨y' i, hy' i⟩)
  choose a ha using fun j => (H.const i₀).onto₀ (c j)
  refine ⟨∑ j, algebraMap Ω L (a j) * b j, sum_mem fun j _ => ?_, fun i => ?_⟩
  · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (b j).2
  · have := congrArg Subtype.val (congrFun hc i)
    simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
    rw [← this]
    exact s_sum _ fun j => s_mul ((H.const i).above.2 _ _ ⟨(a j).2, ha j⟩) (hs j i)

theorem idem (e : ∑ i, ((g' i : ℤ) - 1) = g - 1) (i) :
    ∃ y, IsIntegral (Algebra.adjoin Ω {t}) y ∧ (R i).Sends y 1 ∧ ∀ j, j ≠ i → (R j).Sends y 0 := by
  obtain ⟨m, hm⟩ := (H.onto h0 hB hg hg' e).exists
  obtain ⟨y, hy, hs⟩ := hm (Pi.single i 1) fun j => by
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same, mem_V, one_div, ← inv_pow]
      exact ⟨isIntegral_one, (integral_iff _ _).2 fun w hw => pow_mem hw m⟩
    · rw [Pi.single_eq_of_ne h]; exact zero_mem _
  exact ⟨y, ((mem_V _ _ _).1 hy).1, by simpa using hs i, fun j h => by simpa [h] using hs j⟩

theorem one (hR : RiemannRochStatement) (e : ∑ i, ((g' i : ℤ) - 1) = g - 1) (hA : Arch ρ.W) : r = 1 := by
  have hL := hR Ω L H.curve
  by_contra hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    have := (hL.poles t H.tr).1
    have h1 := H.deg
    have h2 : 0 < finrank Ω⟮t⟯ L := finrank_pos
    simp at h1; omega
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : Place Ω L, t ∉ P.1 := not_forall.1 fun h => H.tr (algebraic_of_places h)
  obtain ⟨E, hEW, hE⟩ := exists_eval P (hL.value P)
  have hE1 : ∀ a, E.Sends (algebraMap Ω L a) a := fun a => (hE _ _).2 (by rw [sub_self]; exact zero_mem _)
  have hPi : t⁻¹ ∈ P.1.nonunits := (ValuationSubring.inv_mem_nonunits_iff _).2 (.inr hP)
  have hE2 : ∃ a ∈ ρ.W, E.Sends t⁻¹ a := ⟨0, zero_mem _, (hE _ _).2 (by simpa using hPi)⟩
  choose ε hε hε1 hε0 using H.idem h0 hB hg hg' e
  choose δ hδ hδ1 hδ0 using H.inv.idem h0 hB hg hg' e
  have hδW : ∀ i j, δ i ∈ (R j).W := fun i j => if h : j = i then h ▸ (hδ1 j).1 else (hδ0 i j h).1
  choose a ha using fun i => s_ex (R := E) (hEW ▸ (integral_iff _ _).1 (hδ i) P (ValuationSubring.nonunits_subset hPi))
  obtain ⟨i, hi⟩ : ∃ i, a i ∈ ρ.W.nonunits := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin r)
    have h1 := H.inv.val_nonunit h0 hE1 hE2 ((hδ i).mul (hδ j)) (fun l => s_zero_iff.2 ?_) (s_mul (ha i) (ha j))
    · by_contra hn
      simp only [not_exists, ValuationSubring.mem_nonunits_iff, not_lt, map_mul] at hn h1
      exact h1.not_ge (one_le_mul (hn i) (hn j))
    · by_cases h : l = j
      · rw [mul_comm]; exact mul_nonunit (hδW _ _) (s_zero_iff.1 (hδ0 i l (h ▸ hij.symm)))
      · exact mul_nonunit (hδW _ _) (s_zero_iff.1 (hδ0 j l h))
  have ha0 : ∀ j, (R j).Sends (algebraMap Ω L (a i)) 0 := fun j => by
    simpa using (H.const j).above.2 _ _ (s_zero_iff.2 hi)
  have key : ∀ (h : L) (h' : L' i), (∀ v : Place Ω L, v ≠ P → h ∈ v.1) → (R i).Sends h h' → IsAlgebraic κ h' := by
    intro h h' hv hs
    have ev : ∀ x : L, (R i).Sends x 1 → (∀ j, j ≠ i → (R j).Sends x 0) →
        ∀ᶠ M : ℕ in atTop, (∀ j, x ^ M * h ∈ (R j).W) ∧ (R i).Sends (x ^ M * h) h' := fun x h1 h2 => by
      have h3 : ∀ M : ℕ, (R i).Sends (x ^ M * h) h' := fun M => by simpa using s_mul (s_pow h1 M) hs
      refine (eventually_all.2 fun j => ?_).and (.of_forall h3)
      by_cases hj : j = i
      · subst hj; exact .of_forall fun M => (h3 M).1
      · exact arch_ev (H.arch h0 hA j) (s_zero_iff.1 (h2 j hj)) h
    obtain ⟨M, h1, h2⟩ := (ev _ (hε1 i) (hε0 i)).exists
    obtain ⟨N, ⟨h3, h4⟩, h5⟩ := ((ev (δ i - algebraMap Ω L (a i)) (by simpa using s_sub (hδ1 i) (ha0 i))
      fun j hj => by simpa using s_sub (hδ0 i j hj) (ha0 j)).and (arch_ev (arch_of_discreteValuationRing (hL.isDiscreteValuationRingPlace P)) ((hE _ _).1 (ha i)) h)).exists
    have h6 := H.red_int h0 (((hε i).pow M).mul ((integral_iff _ _).2 fun w hw => hv w fun e => hP (e ▸ hw))) h1 h2
    have h7 := H.inv.red_int h0 ((integral_iff _ _).2 fun w hw => if e : w = P then e ▸ h5 else
      mul_mem (pow_mem (sub_mem ((integral_iff _ _).1 (hδ i) w hw) (w.2.mem _)) N) (hv w e)) h3 h4
    exact algebraic_of_places fun w => (w.1.mem_or_inv_mem (t' i)).elim ((integral_iff _ _).1 h6 w) ((integral_iff _ _).1 h7 w)
  obtain ⟨n, ⟨f, hf, hfv⟩, hn⟩ := (((hB.onePole Ω L H.curve).2 P).and (eventually_gt_atTop 0)).exists
  have hft : Transcendental Ω f := fun h => by
    obtain ⟨c, rfl⟩ := H.curve.const f h
    have := (mem_iff_ord (hL.isDiscreteValuationRingPlace P) _).1 (P.2.mem c)
    omega
  have := (hL.poles f hft).1
  obtain ⟨d, hd0, hd⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite Ω⟮f⟯ t)).exists_integral_multiple
  obtain ⟨c, d', hd', hs⟩ := (H.i0 h0).scale i d fun h => hd0 (Subtype.ext h)
  have h1 := key _ _ (fun v hv => mul_mem (v.2.mem c) ((integral_iff _ _).1 (isIntegral_algebraMap (x := d)) v (hfv v hv))) hs
  have h2 := key _ _ (fun v hv => by
    rw [mul_assoc]; exact mul_mem (v.2.mem c) ((integral_iff _ _).1 hd v (hfv v hv))) (s_mul hs (H.const i).sends)
  exact (H.const i).transcendental (by simpa [hd'] using h1.inv.mul h2)

end Fam
end SectionsAndComplements.FunctionField₂.GenusInequality₂
