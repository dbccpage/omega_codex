import Gln.AnabelianGeometry.SectionConjecture.GenusInequality.ZariskiConnectedness

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.GenusInequality₂
open scoped IntermediateField Classical
open Filter Module

section curve
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {t : F} (hF : RiemannRochForCurve k F) (ht : Transcendental k t)
include hF ht

theorem ev_mem_V {y : F} (hy : IsIntegral (Algebra.adjoin k {t}) y) : ∀ᶠ m in atTop, y ∈ V k t m := by
  obtain ⟨-, D, hD, -⟩ := hF.poles t ht
  have h1 : ∀ w ∈ D.support, ∀ᶠ m : ℕ in atTop, t⁻¹ ^ m * y ∈ w.1 := fun w hw => by
    refine arch_ev (arch_of_discreteValuationRing (hF.isDiscreteValuationRingPlace w)) ((nonunit_iff_ord (hF.isDiscreteValuationRingPlace w) _).2 (.inr ?_)) y
    rw [Finsupp.mem_support_iff, hD] at hw
    rw [ord_inv (hF.isDiscreteValuationRingPlace w)]; omega
  filter_upwards [(eventually_all_finset _).2 h1] with m hm
  refine (mem_V _ _ _).2 ⟨hy, (integral_iff _ _).2 fun w hw => ?_⟩
  rw [div_eq_inv_mul, ← inv_pow]
  by_cases h : w ∈ D.support
  · exact hm w h
  · rw [Finsupp.notMem_support_iff, hD] at h
    exact mul_mem (pow_mem hw m) ((integral_iff _ _).1 hy w ((mem_iff_ord (hF.isDiscreteValuationRingPlace w) _).2 (by omega)))

theorem separate (hB : Basics) (hc : IsCurve k F) (P Q : Place k F)
    (h : ∀ y, IsIntegral (Algebra.adjoin k {t}) y → ∃ a, y - algebraMap k F a ∈ P.1.nonunits ∧ y - algebraMap k F a ∈ Q.1.nonunits) :
    P = Q := by
  by_contra hne
  obtain ⟨a, h1, h2⟩ := h t ((integral_iff _ _).2 fun _ h => h)
  have hs : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have hd := hF.isDiscreteValuationRingPlace P
  have he := ((nonunit_iff_ord hd _).1 h1).resolve_left hs
  obtain ⟨e, hE⟩ := Int.eq_ofNat_of_zero_le he.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hB.onePole k F hc).2 P)
  have he' : 0 < e := by omega
  obtain ⟨f, hf, hfv⟩ := hN ((N + 1) * e) (by nlinarith)
  have hf0 : f ≠ 0 := by
    rintro rfl
    have h3 := (mem_iff_ord hd 0).1 (zero_mem _)
    have : 0 < (N + 1) * e := by positivity
    omega
  have hz : ord P.1 (f * (t - algebraMap k F a) ^ (N + 1)) = 0 := by
    rw [ord_mul hd hf0 (pow_ne_zero _ hs), ord_pow hd, hf, hE]; push_cast; ring
  obtain ⟨b, h3, h4⟩ := h (f * (t - algebraMap k F a) ^ (N + 1)) ((integral_iff _ _).2 fun w hw =>
    if e : w = P then e ▸ (mem_iff_ord hd _).2 hz.ge else mul_mem (hfv w e) (pow_mem (sub_mem hw (w.2.mem a)) _))
  have h5 : f * (t - algebraMap k F a) ^ (N + 1) ∈ Q.1.nonunits := by
    rw [pow_succ]
    exact mul_nonunit (hfv Q (Ne.symm hne)) (mul_nonunit (pow_mem (ValuationSubring.nonunits_subset h2 : _ ∈ Q.1) N) h2)
  have hb : b = 0 := const_nonunit Q (by simpa using sub_mem h5 h4)
  rw [hb, map_zero, sub_zero, nonunit_iff_ord hd, hz] at h3
  exact mul_ne_zero hf0 (pow_ne_zero _ hs) (h3.resolve_right (lt_irrefl _))
end curve

theorem sp (hR : RiemannRochStatement) (hB : Basics) (h0 : I0)
    (Ω κ L L' : Type) [Field Ω] [IsAlgClosed Ω] [Field κ] [IsAlgClosed κ] [Field L] [Field L'] [Algebra Ω L] [Algebra κ L']
    (ρ : Red Ω κ) (R : Red L L') (t : L) (t' : L') (P : Place Ω L) (hG : R.Good ρ t t')
    (hP : ∃ a ∈ ρ.W, t - algebraMap Ω L a ∈ P.1.nonunits) : ∃! P' : Place κ L', R.SpecialisesTo₃ ρ t P.1 P'.1 := by
  have ht : Transcendental Ω t := fun h => by
    obtain ⟨c, rfl⟩ := hG.curve.const t h
    obtain ⟨c', hc⟩ := s_ex (R := ρ) (x := c) (hG.above.1 ▸ hG.sends.1)
    exact hG.transcendental (s_uniq (hG.above.2 c c' hc) hG.sends ▸ isAlgebraic_algebraMap c')
  have H : Fam (r := 1) (L' := fun _ => L') ρ t (fun _ => R) (fun _ => t') :=
    ⟨hG.curve, ht, fun _ => hG.toConst, Function.injective_of_subsingleton _, by simpa using hG.degree⟩
  have hL := hR Ω L hG.curve
  have hc' : IsCurve κ L' := ((H.i0 h0).curve 0).1
  have hL' := hR κ L' hc'
  obtain ⟨g, hg, -⟩ := hL.riemannRoch
  obtain ⟨E, hEW, hE⟩ := exists_eval P (hL.value P)
  have hE1 : ∀ a, E.Sends (algebraMap Ω L a) a := fun a => (hE _ _).2 (by rw [sub_self]; exact zero_mem _)
  simp only [← hE] at hP
  have htP : t ∈ P.1 := hEW ▸ hP.choose_spec.2.1
  have lift : ∀ y', IsIntegral (Algebra.adjoin κ {t'}) y' →
      ∃ y a, IsIntegral (Algebra.adjoin Ω {t}) y ∧ R.Sends y y' ∧ E.Sends y a := fun y' hy' => by
    obtain ⟨m, h1, h2⟩ := ((H.onto h0 hB hg (g' := fun _ => g) (fun _ => hG.genus.trans hg) (by simp)).and
      (ev_mem_V hL' hG.transcendental hy')).exists
    obtain ⟨y, hy, hs⟩ := h1 (fun _ => y') fun _ => h2
    have hy := ((mem_V _ _ _).1 hy).1
    obtain ⟨a, ha⟩ := s_ex (R := E) (hEW ▸ (integral_iff _ _).1 hy P htP)
    exact ⟨y, a, hy, hs 0, ha⟩
  refine existsUnique_of_exists_of_unique ?_ fun P₁ P₂ h1 h2 => separate hL' hG.transcendental hB hc' _ _ fun y' hy' => ?_
  · let A := (integralClosure (Algebra.adjoin κ {t'}) L').toSubring
    let I : Ideal A :=
      { carrier := {y' | ∃ y, IsIntegral (Algebra.adjoin Ω {t}) y ∧ R.Sends y y'.1 ∧ E.Sends y 0}
        add_mem' := fun ⟨_, a, b, c⟩ ⟨_, d, e, f⟩ => ⟨_, a.add d, s_add b e, by simpa using s_add c f⟩
        zero_mem' := ⟨0, isIntegral_zero, s_zero, s_zero⟩
        smul_mem' := fun c _ ⟨_, d, e, f⟩ => by
          obtain ⟨y, a, h1, h2, h3⟩ := lift c.1 c.2
          exact ⟨_, h1.mul d, s_mul h2 e, by simpa using s_mul h3 f⟩ }
    have hI : I ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one]
      rintro ⟨y, h1, h2, h3⟩
      have := H.val_nonunit h0 hE1 hP (isIntegral_one.sub h1) (fun _ => by simpa using s_sub s_one h2) (s_sub s_one h3)
      simp [ValuationSubring.mem_nonunits_iff] at this
    obtain ⟨B, hA, hB⟩ := I.image_subset_nonunits_valuationSubring hI
    have hS : R.SpecialisesTo₃ ρ t P.1 B := fun y y' a h1 h2 h3 => by
      have h3 := (hE _ _).2 h3
      obtain ⟨a', ha⟩ := s_ex (H.val_mem h0 hE1 hP h1 (fun _ => h2.1) h3)
      have h4 := h1.sub ((integral_iff t _).2 fun w _ => w.2.mem a)
      have h5 := s_sub h2 (hG.above.2 _ _ ha)
      exact ⟨a', ha, hB ⟨⟨_, H.red_int h0 h4 (fun _ => h5.1) (i := 0) h5⟩, ⟨_, h4, h5, by simpa using s_sub h3 (hE1 a)⟩, rfl⟩⟩
    refine ⟨⟨B, ?_, fun a => hA ((integral_iff t' _).2 fun w _ => w.2.mem a)⟩, hS⟩
    rintro rfl
    obtain ⟨a, -, ha⟩ := hP
    obtain ⟨a', -, h⟩ := hS t t' a ((integral_iff _ _).2 fun _ h => h) hG.sends ((hE _ _).1 ha)
    rw [ValuationSubring.mem_nonunits_iff_or] at h
    exact hG.transcendental (sub_eq_zero.1 (h.resolve_right fun h => h trivial) ▸ isAlgebraic_algebraMap a')
  · obtain ⟨y, a, h3, h4, h5⟩ := lift y' hy'
    obtain ⟨a₁, b₁, c₁⟩ := h1 y y' a h3 h4 ((hE _ _).1 h5)
    obtain ⟨a₂, b₂, c₂⟩ := h2 y y' a h3 h4 ((hE _ _).1 h5)
    exact ⟨a₁, c₁, s_uniq b₂ b₁ ▸ c₂⟩

end GenusInequality₂

theorem i1 (hR : RiemannRochStatement) (hB : Basics) (h0 : I0) : I1 where
  main _ _ _ _ _ _ _ _ _ ρ t _ _ _ _ R t' _ _ a b c d e hg hg' :=
    have H : GenusInequality₂.Fam ρ t R t' := ⟨a, b, c, d, e⟩
    ⟨H.le h0 hB hg hg', H.onto h0 hB hg hg', H.one h0 hB hg hg' hR⟩
  sp := GenusInequality₂.sp hR hB h0

end SectionsAndComplements.FunctionField₂
