import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.DivisorValues

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (OnK Val IsPrincipalDivisorOf Fx)
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
theorem valuation_lt_one_of_isDivOf_eq_one {f : F} {X : HDiv k F} {V : HPlace k F} (hU : ∃ t : F, IsUnif V t) (hf : IsDivOf k F f X) (h : X V = 1) : V.1.valuation f < 1 := by
  obtain ⟨t, ht⟩ := hU
  rw [hf V t ht, h, zpow_one]; exact ht.1
theorem isDivOf_unique₂ (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {X Y : HDiv k F} (hX : IsDivOf k F f X) (hY : IsDivOf k F f Y) : X = Y := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact zpow_right_injective₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.ne ((hX V t ht).symm.trans (hY V t ht))
theorem isDivOf_zpow_zsmul {f : F} {X : HDiv k F} (hf : IsDivOf k F f X) (m : ℤ) : IsDivOf k F (f ^ m) (m • X) := fun V t ht => by
  rw [map_zpow₀, hf V t ht, Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
theorem isDivOf_prod {I : Type} (S : Finset I) (f : I → F) (X : I → HDiv k F) (h : ∀ i ∈ S, IsDivOf k F (f i) (X i)) : IsDivOf k F (∏ i ∈ S, f i) (∑ i ∈ S, X i) := by
  induction S using Finset.induction_on with
  | empty => intro V t _; simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact PadicSections.V.isDivOf_mul_add₄ (h i (Finset.mem_insert_self _ _)) (ih fun j m => h j (Finset.mem_insert_of_mem m))
theorem val_pow_of_valuation_eq_one {V : HPlace k F} {w : F} {d : k} (h : Val V w d) (h1 : V.1.valuation w = 1) (n : ℕ) : Val V (w ^ n) (d ^ n) := by
  induction n with
  | zero => simp [PadicSections.V.IsValueAtPlace]
  | succ n ih => rw [pow_succ, pow_succ]; exact PadicSections.K.ClPairV_isval_mul ih h h1
theorem value_fixed_of_push_eq {s : ConstantPreservingAut₃ k F} {g : k ≃+* k} (hg : OnK s g) {Q : HPlace k F} (hQ : HPlace.push s Q = Q) {w : F} {d : k} (hw : s.σ w = w) (h : Val Q w d) : g d = d := by
  have := PadicSections.V.isValue_push_of_constantsAut s g hg h
  rw [hQ, hw] at this
  exact PadicSections.V.valueAtPlace_unique this h
variable [IsAlgClosed k] (hF : IsFunField k F)
include hF
theorem exists_fixed_function_move_divisor_off (S : Finset (HPlace k F)) : ∃ J : Finset F, ∀ s : ConstantPreservingAut₃ k F, Fx J s → ∀ D : HDiv k F, ∃ (u : F) (D' : HDiv k F), u ≠ 0 ∧ s.σ u = u ∧ IsDivOf k F u D' ∧ ∀ V ∈ S, (D + D') V = 0 := by
  choose t E t0 dt ht using fun Q : HPlace k F => PadicSections.K.moving_lemma_curve k F hF (-Finsupp.single Q 1) (insert Q S)
  refine ⟨S.image t, fun s hs D => ⟨∏ Q ∈ S, t Q ^ (-(D Q)), ∑ Q ∈ S, (-(D Q)) • E Q, Finset.prod_ne_zero_iff.2 fun Q _ => zpow_ne_zero _ (t0 Q), ?_, isDivOf_prod S _ _ fun Q _ => isDivOf_zpow_zsmul (dt Q) _, fun V hV => ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl fun Q m => by rw [map_zpow₀, hs _ (Finset.mem_image_of_mem _ m)]
  · have e : ∀ Q ∈ S, ((-(D Q)) • E Q) V = -(D Q) * (Finsupp.single Q (1 : ℤ) V) := fun Q _ => by
      have := ht Q V (Finset.mem_insert_of_mem hV)
      rw [Finsupp.add_apply, Finsupp.neg_apply] at this
      rw [Finsupp.smul_apply, smul_eq_mul]; congr 1; linarith
    rw [Finsupp.add_apply, Finsupp.finset_sum_apply, Finset.sum_congr rfl e, Finset.sum_eq_single V]
    · simp
    · intro Q _ hne; simp [Finsupp.single_apply, hne]
    · intro h; exact (h hV).elim
theorem exists_finset_fixed_imp_push_eq (Q : HPlace k F) : ∃ J : Finset F, ∀ s : ConstantPreservingAut₃ k F, Fx J s → HPlace.push s Q = Q := by
  obtain ⟨-, hU, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨t, Et, -, dt, ht⟩ := PadicSections.K.moving_lemma_curve k F hF (-Finsupp.single Q 1) {Q}
  obtain ⟨a, Ea, -, da, ha⟩ := PadicSections.K.moving_lemma_curve k F hF (-Finsupp.single Q 1) (insert Q Et.support)
  have t1 : Et Q = 1 := by have := ht Q (Finset.mem_singleton_self _); simp at this; linarith
  have a1 : Ea Q = 1 := by have := ha Q (Finset.mem_insert_self _ _); simp at this; linarith
  refine ⟨{t, a}, fun s hs => by_contra fun hne => ?_⟩
  have key : ∀ z : F, s.σ z = z → Q.1.valuation z < 1 → (HPlace.push s Q).1.valuation z < 1 := fun z hz h => by
    have e : s.σ.symm z = z := by rw [RingEquiv.symm_apply_eq]; exact hz.symm
    have := (HPlace.push_lt_iff s Q z 1).2 (by rw [e, map_one, map_one]; exact h)
    rwa [map_one] at this
  have pt := key t (hs t (by simp)) (valuation_lt_one_of_isDivOf_eq_one (hU Q) dt t1)
  have pa := key a (hs a (by simp)) (valuation_lt_one_of_isDivOf_eq_one (hU Q) da a1)
  have m : HPlace.push s Q ∈ Et.support := Finsupp.mem_support_iff.2 fun h0 => pt.ne (PadicSections.V.valuation_eq_one_of_isDivOf_apply_zero hU dt h0)
  have z := ha _ (Finset.mem_insert_of_mem m)
  simp [Finsupp.single_apply, Ne.symm hne] at z
  exact pa.ne (PadicSections.V.valuation_eq_one_of_isDivOf_apply_zero hU da z)
theorem values_differ_by_fixed_pow (Q : HPlace k F) : ∃ J : Finset F, ∀ (s : ConstantPreservingAut₃ k F) (g : k ≃+* k) (n : ℕ) (f : F), OnK s g → Fx J s → n ≠ 0 → PadicSections.G.LocalCurveModels.HasDivisibleDivisor₂ k n f →
    (∃ u c, c ≠ 0 ∧ s.σ u = u ∧ Val Q (f * u ^ n) c) ∧ ∀ u c u' c', c ≠ 0 → c' ≠ 0 → s.σ u = u → s.σ u' = u' → Val Q (f * u ^ n) c → Val Q (f * u' ^ n) c' → ∃ d, d ≠ 0 ∧ g d = d ∧ c' = c * d ^ n := by
  obtain ⟨-, hU, -, -, -, hD1, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨J1, h1⟩ := exists_finset_fixed_imp_push_eq hF Q
  obtain ⟨J2, h2⟩ := exists_fixed_function_move_divisor_off hF {Q}
  refine ⟨J1 ∪ J2, fun s g n f hg hs n0 ⟨X, f0, dX⟩ => ⟨?_, fun u c u' c' c0 c0' su su' hv hv' => ?_⟩⟩
  · obtain ⟨u, D', -, su, du, hz⟩ := h2 s (fun z m => hs z (Finset.mem_union_right _ m)) X
    have dv : IsDivOf k F (f * u ^ n) (n • (X + D')) := by rw [smul_add]; exact PadicSections.V.isDivOf_mul_add₄ dX (PadicSections.V.isDivOf_pow_nsmul₁₂ du n)
    have v1 : Q.1.valuation (f * u ^ n) = 1 := PadicSections.V.valuation_eq_one_of_isDivOf_apply_zero hU dv (by rw [Finsupp.smul_apply, hz Q (Finset.mem_singleton_self _), smul_zero])
    exact ⟨u, _, PadicSections.V.unitValueAtPlace_ne_zero Q _, su, PadicSections.V.isValue_unitValueAtPlace Q (hD1 Q) v1⟩
  · have hQ := h1 s fun z m => hs z (Finset.mem_union_left _ m)
    have q := PadicSections.V.isValue_div hv' hv c0
    rw [mul_div_mul_left _ _ f0, ← div_pow] at q
    have w1 : Q.1.valuation (u' / u) = 1 := by
      have := PadicSections.V.valuation_eq_one_of_value_ne_zero₆ q (div_ne_zero c0' c0)
      rw [map_pow] at this
      exact (pow_eq_one_iff.1 this).resolve_right n0
    have sp := PadicSections.V.isValue_unitValueAtPlace Q (hD1 Q) w1
    refine ⟨_, PadicSections.V.unitValueAtPlace_ne_zero Q (u' / u), value_fixed_of_push_eq hg hQ (by rw [map_div₀, su, su']) sp, ?_⟩
    rw [← PadicSections.V.valueAtPlace_unique q (val_pow_of_valuation_eq_one sp w1 n), mul_div_cancel₀ _ c0]
theorem reciprocity_value_divisor_eq_pow (h : F) (E : HDiv k F) (hE : IsPrincipalDivisorOf h E) : ∃ J : Finset F, ∀ (s : ConstantPreservingAut₃ k F) (g : k ≃+* k) (n : ℕ) (f : F), OnK s g → Fx J s → n ≠ 0 → s.σ f = f → PadicSections.G.LocalCurveModels.HasDivisibleDivisor₂ k n f →
    ∃ u d, s.σ u = u ∧ (∀ Q ∈ E.support, Q.1.valuation (f * u ^ n) = 1) ∧ d ≠ 0 ∧ g d = d ∧ PadicSections.V.ValueProdOnDivisor (f * u ^ n) E = d ^ n := by
  obtain ⟨-, hU, -, -, -, hD1, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨J, hJ⟩ := exists_fixed_function_move_divisor_off hF E.support
  refine ⟨insert h J, fun s g n f hg hs n0 sf ⟨X, f0, dX⟩ => ?_⟩
  obtain ⟨u, D', u0, su, du, hz⟩ := hJ s (fun z m => hs z (Finset.mem_insert_of_mem m)) X
  have sh : s.σ h = h := hs h (Finset.mem_insert_self _ _)
  have dv : IsDivOf k F (f * u ^ n) (n • (X + D')) := by rw [smul_add]; exact PadicSections.V.isDivOf_mul_add₄ dX (PadicSections.V.isDivOf_pow_nsmul₁₂ du n)
  have dj : Disjoint (X + D').support E.support := Finset.disjoint_right.2 fun V m => Finsupp.notMem_support_iff.2 (hz V m)
  have dj' : Disjoint (n • (X + D')).support E.support := Finset.disjoint_right.2 fun V m => Finsupp.notMem_support_iff.2 (by rw [Finsupp.smul_apply, hz V m, smul_zero])
  have pu : HDiv.push s (X + D') = X + D' := by
    have a := PadicSections.V.isDivOf_push₆ s dv
    rw [map_mul, map_pow, sf, su, map_nsmul] at a
    have b := isDivOf_unique₂ hU a dv
    ext V
    have c := DFunLike.congr_fun b V
    rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at c
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) c
  refine ⟨u, PadicSections.V.ValueProdOnDivisor h (X + D'), su, PadicSections.K.ClPairV3_v1 hU dv dj', PadicSections.V.valueProdOnDivisor_ne_zero _ _, ?_, ?_⟩
  · have a := PadicSections.K.ClPairV2_push hD1 s g hg (f := h) (X := X + D') (PadicSections.K.ClPairV3_v1 hU hE.2 dj.symm)
    rw [sh, pu] at a; exact a.symm
  · rw [PadicSections.K.divisorValue_weil_reciprocity₂ hF PadicSections.K.weil_reciprocity_algClosed hU hD1 (mul_ne_zero f0 (pow_ne_zero _ u0)) hE.1 dv hE.2 dj', PadicSections.V.valueProdOnDivisor_nsmul]
end
end ProPGrothendieck.PlaceModelReduction.L
