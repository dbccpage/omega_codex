import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.ConjugateConstituents
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.OpenSubcurve
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.PurityOfConjugateDualTraces
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent ConjugateConstituents LocalSystemEquidistribution SimpleSystemsOnChart IsCompactTestForm TestFunctionFixedPoints MvPolynomial
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem cut {n z} (hz : z ∈ RationalChartPoints C S n) : ∃ (S' : ValuationSubringSet K) (v : MvPolynomial (Fin C.m) ka), S ⊆ S' ∧ S'.Finite ∧ Cut C S' v ∧ z ∈ RationalChartPoints C S' n := by
  have := h.2.2.1
  obtain ⟨⟨s₀, a0, b0⟩, c0⟩ := hz
  obtain ⟨b1, -, -, -, -, -, -, b2, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K h.2.2.2.1
  choose t ht using b1
  have f : {W : P ka K | W.1 ∈ insert (below s₀) S}.Finite := (h.2.2.2.2.1.insert _).preimage Subtype.val_injective.injOn
  obtain ⟨x, hx⟩ := b2 f.toFinset (fun W => if W.1 ∈ S then (t W)⁻¹ else 0) t 0 fun W _ => ht W
  simp only [zpow_zero, ValuationSubring.valuation_le_one_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
  have x0 := hx (pl ka _ (CapGL1AConvA.below_ne_top s₀ a0.1)) (.inl rfl)
  rw [if_neg (by exact b0), sub_zero] at x0
  obtain ⟨b, hb, c, hc, c1, c2⟩ := (h.2.2.2.2.2.1 _ b0).2 x x0
  rw [Algebra.adjoin_range_eq_range_aeval] at hb hc
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨v, rfl⟩ := hc
  change _ = aeval C.t b at c2
  change (below s₀).valuation (aeval C.t v) = 1 at c1
  refine ⟨S ∪ {V | V.valuation (aeval C.t v) ≠ 1}, v, Set.subset_union_left, h.2.2.2.2.1.union (fin_ne h.2.2.2.1 fun e => by simp [e] at c1), fun s z hz => ?_, ⟨s₀, a0, by simp [b0, c1]⟩, c0⟩
  rw [Ne, aeval_eq_zero_iff_below_valuation_lt_one h hz]
  have hm := fun P : MvPolynomial (Fin C.m) ka => ((below s).valuation_le_one_iff _).2 (ev_mem _ _ (t_mem hz) P)
  refine not_congr ⟨fun e => Or.inr e.ne, fun e => lt_of_le_of_ne (hm _) fun u => e.elim (fun e => ?_) fun e => e u⟩
  let W := pl ka _ (CapGL1AConvA.below_ne_top s hz.1)
  have y := hx W (.inr e)
  rw [if_pos (by exact e)] at y
  have y2 : x ∈ W.1 := by
    have := hm b
    rw [← c2, map_mul] at this
    exact ((below s).valuation_le_one_iff _).1 (by rwa [show (below s).valuation ((aeval C.t).toRingHom v) = 1 from u, mul_one] at this)
  have y3 := (W.1.valuation_le_one_iff _).2 (sub_mem y2 y)
  rw [sub_sub_cancel, map_inv₀, inv_le_one₀ (unif_pos (ht W))] at y3
  exact y3.not_gt (ht W).1
theorem dic (hD : EquidistributionPlaceCorrespondence) (hl : l ≠ C.p) {c : ℕ} (hc : 1 ≤ c) {m z₀} (hm : 1 ≤ m) (h0 : z₀ ∈ RationalChartPoints C S (c * m)) :
    ∃ (k kb A : Type) (_ : Field k) (_ : Field kb) (_ : Algebra k kb) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c) (a : A)
      (φ : (A →ₐ[k] kb) → ClosureCoordinateTuple C), Base k kb l ∧ Algebra.trdeg k A = 1 ∧ Nice k A a ∧ (∃ y ∈ RationalPointsOfBasicOpen k kb a m, φ y = z₀) ∧ (∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, φ z ∈ RationalChartPoints C S (c * n)) ∧
      ∀ (R : Sys C l S) (hd : R.c ∣ c), (sy i R hd).Unr kb k a ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, (sy i R hd).ev n z = R.ev (c * n) (φ z) := by
  obtain ⟨i1, i2, hf⟩ := DegreeCharacterDensity.chr h
  have := h.2.2.1
  have : NeZero c := ⟨by omega⟩
  let k := FiniteField.Extension ka C.p c
  let kb := AlgebraicClosure k
  have : IsAlgClosure ka kb := ⟨inferInstance, Algebra.IsAlgebraic.trans ka k kb⟩
  have hb : Base k kb l := CliffordBaseChange.base (VariableExtension.base h hl)
  obtain ⟨A, _, _, _, t, i, -, a1, -, -, -, a4⟩ := hD ka kb k K C S IsAlgClosed.lift c h hc (FiniteField.finrank_extension ka C.p c)
  obtain ⟨S', v, hS, b2, b3, b4⟩ := cut h h0
  obtain ⟨n1, n2, n3⟩ := a4 S' v _ hS b2 b3 rfl
  generalize eval₂ _ t v = a at n1 n2 n3
  obtain ⟨F, hF⟩ := exF h
  refine ⟨k, kb, A, _, _, _, _, inferInstance, _, i, a, _, hb, a1, n1, (n2 m hm).2.2 b4, fun n hn z hz => mem_XQ_of_subset hS ((n2 n hn).1 hz), fun R hd => ?_⟩
  have hU : (sy i R hd).Unr kb k a := fun z hz g hg => by
    obtain ⟨b, s, s1, s2⟩ := (n3 z g hz).1.1 hg
    have := n1.2.1
    obtain ⟨n, hn, r⟩ := FrobeniusElementExistence₄.ex_rat hb z
    exact R.unr s s1.1 (off h (frobeniusTwist_mem_rationalChartPoints_of_degree (by simpa using hF.pow (c * b)) (mem_XQ_of_subset hS ((n2 n hn).1 ⟨hz, r⟩))) s1) _ s2
  refine ⟨hU, fun n hn z hz => ?_⟩
  have hx := mem_XQ_of_subset hS ((n2 n hn).1 hz)
  have ex : ∃ g, Frb z n g := by
    obtain ⟨s, g, s1, s2⟩ := ex_g h hc (Nat.mul_pos hc hn) (dvd_mul_right _ _) hx
    obtain ⟨g, rfl⟩ := i.surjective g
    exact ⟨g, ((n3 z g hz.1).2 n hn).2 ⟨0, s, by convert s1 using 1; ext; simp [th], s2, hz.2⟩⟩
  rw [LadicGaloisSystem.ev, dif_pos ex]
  have hg := ex.choose_spec
  generalize ex.choose = g at hg
  obtain ⟨b, s, s1, s2, -⟩ := ((n3 z g hz.1).2 n hn).1 hg
  rw [← SimpleSystemsOnChart.per h R (Nat.mul_pos hc hn) (hd.mul_right n) (hd.mul_right b) hx,
    DegreeCharacterDensity.ev_eq h R (frobeniusTwist_mem_rationalChartPoints_of_degree (by simpa using hF.pow (c * b)) hx) s1 ⟨i g, gc_le hd (i g).2⟩ s2, map_inv, map_inv]; rfl
theorem pure_of_dual_trace_eq_conj (hD : EquidistributionPlaceCorrespondence) (rc : RealC) (hl : l ≠ C.p) (R : Sys C l S) (d : 1 ≤ R.d) (hs : Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val) = ⊤) (f : HasFiniteDeterminant₂ R)
    (H : ∀ (io : PadicAlgCl l →+* ℂ) n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, io ((DualAndTwist.du R).tr n z) = conj (io (R.tr n z))) : R.Pure := by
  refine pure_of_forall_norm_ev_eq_one _ fun io n hn z hz x hx => ?_
  obtain ⟨m, rfl⟩ : R.c ∣ n := by by_contra u; simp [InductionUnramifiedTrace.ev0 h R u] at hx
  have hm := Nat.pos_of_mul_pos_left hn
  obtain ⟨k, kb, A, _, _, _, _, _, _, i, a, φ, hb, a1, a2, ⟨y, hy, rfl⟩, a3, a4⟩ := dic h hD hl R.hc hm hz
  have hs' : Submodule.span (PadicAlgCl l) (Set.range fun g => ((DualAndTwist.du R).ρ g).val) = ⊤ := by
    have := congrArg (Submodule.map (Matrix.transposeLinearEquiv _ _ (PadicAlgCl l) _).toLinearMap) hs
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at this
    refine eq_top_iff.2 (this.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g⁻¹, congrArg (fun g => (R.ρ g).val.transpose) (inv_inv g)⟩
  obtain ⟨w, hw⟩ := rc k kb l A a 2 ![sy i R dvd_rfl, sy i (DualAndTwist.du R) dvd_rfl] io hb a2 a1 (Fin.forall_fin_two.2
    ⟨⟨⟨d, (congrArg _ (i.surjective.range_comp fun g => (R.ρ g).val)).trans hs⟩, (a4 R dvd_rfl).1⟩, ⟨d, (congrArg _ (i.surjective.range_comp fun g => ((DualAndTwist.du R).ρ g).val)).trans hs'⟩, (a4 (DualAndTwist.du R) dvd_rfl).1⟩)
    (fun n hn z hz => by
      have := H io _ (Nat.mul_pos R.hc hn) _ (a3 n hn z hz)
      rw [Sys.tr, Sys.tr, ← (a4 R dvd_rfl).2 n hn z hz, ← (a4 (DualAndTwist.du R) dvd_rfl).2 n hn z hz] at this
      rw [Fin.sum_univ_two, map_add]
      show (io ((sy i R dvd_rfl).ev n z).sum + io ((sy i (DualAndTwist.du R) dvd_rfl).ev n z).sum).im = 0
      rw [this]; simp) 0
  have e : ∀ x ∈ (sy i R dvd_rfl).ev m y, _ := hw m hm y hy.1
  rw [(a4 R dvd_rfl).2 m hm y hy] at e
  obtain ⟨M, m1, m2⟩ := fd1 f
  have := congrArg (fun x => ‖io x‖) (m2 (R.c * m) (φ y))
  simp only [map_pow, map_one, norm_one] at this
  have := norm_eq_one_of_norm_pow_eq_one m1 this
  rw [map_multiset_prod, ← normHom_apply, map_multiset_prod, Multiset.map_map, show (normHom ∘ io) = fun y => ‖io y‖ from rfl, Multiset.map_congr rfl (g := fun _ => ‖io x‖) fun y hy =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((e y hy).trans (e x hx).symm), Multiset.map_const', Multiset.prod_replicate, ← norm_pow] at this
  exact norm_eq_one_of_norm_pow_eq_one (Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩) this
end PadicSections.G.FunctionFieldLanglands.PurityOfConjugateDualTraces
