import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.GlobalClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.Tubes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Main

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair graph band IsGauss IsFinite)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Summit.Exact (Pulls Term TubeFamily Suite scale place)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place)

variable {n N d m : ℕ} [NeZero d] {P : Type} [Divisors P] {W D U L : P → ℝ} {ζ ξ : Exact.Class P}

theorem class_congr (valid : ζ.IsValid m) (div : L ∈ (whole P).Div) (a : D ∈ (whole P).Div ∧ 0 ≤ D) (b : U ∈ (whole P).Div ∧ 0 ≤ U)
    (eq : ∀ j, ∀ t ∈ ζ.terms j, ∀ p, 0 < L p → 0 < t.e p → D p = U p) :
    ∀ᶠ T in theories P d, ∀ j ⦃c χ M⦄, T.IsTest (T.LiesOn L) c χ → T.LiesOn L M → T.op (ζ.poly D j) χ M = T.op (ζ.poly U j) χ M := by
  refine eventually_theories_of_rich (eventually_countable_forall.2 fun j => (eventually_null (ζ := ζ.poly D j - ζ.poly U j) (toChow_eq.1 ?_) div).mono
    fun T h _ _ _ t o => by simpa [sub_eq_zero] using h t o)
  simp only [Exact.Class.poly, map_multiset_sum, Multiset.map_map, Function.comp_def, Term.poly, map_mul, mk_X]
  refine congrArg _ (Multiset.map_congr rfl fun t m => congrArg (· * _) (cls_congr (fun p q => congrArg (t.f p * ·) ?_) ((valid j t m).first a.1 a.2) ((valid j t m).first b.1 b.2)))
  obtain l | l := le_or_gt (t.e p) 0
  exacts [(min_eq_right (l.trans (a.2 p))).trans (min_eq_right (l.trans (b.2 p))).symm, congrArg (min · _) (eq j t m p q l)]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr pr' : P → Pair n} {ψ ρ : ℝ → ℝ} {s : ℝ} {𝔭 : Place (Fld n)}

variable (pr D U) in
structure Trims : Prop where
  left : D ∈ (whole P).Div ∧ 0 ≤ D
  right : U ∈ (whole P).Div ∧ 0 ≤ U
  eq (p) : IsFinite (pr p).det → D p = U p
  below (𝔭 : Place (Fld n)) : Below (leg pr 𝔭 ⊓ U) (special pr 𝔭)

theorem band_det_scale (p : Pair n) : band (scale s p).det ψ = band p.det fun σ => ψ (σ - s) := by
  simpa [band, Exact.scale_graph] using (Equiv.addRight s).tsum_eq fun σ => graph p.det σ * ψ (σ - s)

theorem exists_trims (h : IsFamily pr) (cont : Continuous ψ) (compact : HasCompactSupport ψ) (s : ℝ) : ∃ u ∈ units P, (∀ p ∈ sharp pr, 0 < u p → IsFinite (pr p).det) ∧
    ∀ D ∈ (whole P).Div, 0 ≤ D → (∀ p, IsFinite (pr p).det → D p ≤ max (band (scale s (pr p)).det ψ) 0) → Trims D (D ⊓ (u ⊔ 0)) pr := by
  replace cont : Continuous fun σ => ψ (σ - s) := by fun_prop
  replace compact : HasCompactSupport fun σ => ψ (σ - s) := compact.comp_homeomorph (.subRight s)
  simp only [band_det_scale]
  generalize (fun σ => ψ (σ - s)) = ψ at cont compact
  obtain ⟨u, unit, big, finite⟩ := h.dets.exists_cover cont compact
  replace finite (p) (z : p ∈ sharp pr) := finite p (.inl ((Graph.z_eq_of_fieldAnomaly (pr p).first).trans z))
  refine ⟨u, unit, finite, fun D div pos le => ?_⟩
  have nonneg : 0 ≤ D ⊓ (u ⊔ 0) := le_inf pos le_sup_right
  refine ⟨⟨div, pos⟩, ⟨inf_div div (sup_div (Space.mem_div (unit_convex unit)) (zero_mem _)), nonneg⟩, fun p f => ?_, fun 𝔭 => ?_⟩
  · rw [Pi.inf_apply, Pi.sup_apply, left_eq_inf]; grw [le p f, big p f]; rfl
  obtain ⟨C, one, k⟩ := Period.Plain.exists_meet (m := Graph.base n) cont compact 𝔭
  refine ⟨C, by positivity, fun p => ?_⟩
  have a : 0 ≤ leg pr 𝔭 p := mul_nonneg (Grand.Chain.zFin_nonneg ..) Graph.GraphBandOrders.step_pos.le
  have b : 0 ≤ leg' pr 𝔭 p := mul_nonneg (Grand.Chain.zFin_nonneg ..) Graph.GraphBandOrders.step_pos.le
  replace k : min (leg pr 𝔭 p) (band (pr p).det ψ) ≤ C * leg' pr 𝔭 p := k _ (pr p).det_fixed
  have low (q : 0 < leg pr 𝔭 p) (l : 0 < u p) := le p (finite p ((isNode_leg h 𝔭).mem p q) l)
  have facts : 0 ≤ D p ∧ _ := ⟨pos p, And.intro (le_mul_of_one_le_left a one) (mul_nonneg (zero_le_one.trans one) b)⟩
  simp only [special, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, mul_min_of_nonneg _ _ (zero_le_one.trans one)]
  generalize C * leg pr 𝔭 p = x, C * leg' pr 𝔭 p = y, band (pr p).det ψ = B at k low facts
  generalize leg pr 𝔭 p = z at a k low facts
  clear * - a k low facts; grind (splits := 30)

omit [IsGauss (Fld n)] in
theorem max_le_max_band {ε o V} {A : TubeFamily N pr ε} (h : A.IsBand o ψ V) {p} (f : IsFinite (pr p).det) : max (V p) 0 ≤ max (band (pr p).det ψ) 0 := by
  obtain ⟨M, -, k⟩ := h.strict.order
  have e : band (pr p).det ψ = _ := ((k p).finite f).tsum_eq
  simp only [f.1, f.2, Pi.smul_apply, smul_eq_mul] at e
  exact max_le (by linarith [le_max_left (band (pr p).det ψ) 0, le_max_right (band (pr p).det ψ) 0, (pr p).det.fibreWeight_nonneg N, (pr p).det.fibreWeight_nonneg A.d]) le_sup_right

variable [NeZero N] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} (fam : IsFamily pr) (rank : 2 ≤ frank n)
include fam rank

variable (N) in
theorem eventually_extends : ∀ᶠ ε in 𝓝[>] 0, ∀ {A : TubeFamily N pr ε} {f F} {ζ : Exact.Class P}, A.Splits f F → ζ.IsValid (frank n - 1) →
    ζ.Extends (fun p => (pr p).chain.z) (Exact.patch (A.patches f)) → Extends pr A.W ζ F 0 := by
  filter_upwards [eventually_cycles (N := N) fam rank] with ε k A f F ζ splits valid finite
  choose I late r eq low using finite
  have one i : (Term.mk ((A.patches f).w i) ((A.patches f).e i) ((1 : ℝ) • (A.patches f).Θ i)).IsValid (frank n - 1) := Pi.single_eq_same (M := fun _ => ℝ) i 1 ▸
    A.patch_valid { f with c := Pi.single i 1, rapid := fun _ => (hasSum_single i fun _ ne => by simp [ne]).summable } i
  simp only [one_smul] at one
  refine ⟨f.c, _, (.range <| I ·), fun i => ⟨one i, (eventually_gt_atTop i).mono fun j l => Finset.mem_range.2 (l.trans_le (late j))⟩,
    k A.bases A.tubes A.quarter A.real.close.choose_spec A.real.thom _ splits.1 splits.2, fun j => ⟨r j, fun t m => ?_, eq j⟩⟩
  have v := valid j t (eq j ▸ Multiset.mem_add.2 (.inr m))
  exact ⟨v, fun p z => (((low j t m).choose_spec p).trans_eq (mul_eq_zero_of_right _ z)).antisymm (v.nonneg p)⟩

theorem eventually_suite {k S α} (all : IsFamily (Exact.moved k pr)) (form : Grand.Cusp.IsForm S α φ) (tame : IsTame N φ) :
    ∃ c : ℝ → ℂ, (∀ s, ‖c s‖ = Real.exp ((frank n - 1) / 2 * -s)) ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ {A : TubeFamily N (Exact.moved k pr) ε} {J : Type} {V F o κ} (S : Suite (J := J) A V F o κ)
      {a b} {ρ : ℝ → ℝ}, F a = weight N φ (ρ ·) → F b = weight N (Complex.I • φ) (ρ ·) → ∀ s, Extends pr (A.W ∘ place k (-s))
        ((c s).re • (S.ζ a).pull (place k (-s)) + (c s).im • (S.ζ b).pull (place k (-s))) (weightOf N φ (cutoffAt n ρ s)) (-s) := by
  choose c norm phase using exists_phase form tame
  refine ⟨c, norm, (eventually_extends N all rank).mono fun ε h A _ V F o κ S a b ρ x y s => ?_⟩
  have pulls := Exact.pulls_place (P := P) (k := k) (-s)
  have one a := (h (S.splits a) (S.valid a) (S.finite a)).pull pulls (isUnits_look ⟨fam.chains.2, fam.chains.3⟩ (Exact.scalar n (-s)))
  exact phase s (x ▸ one a) (y ▸ one b)

variable (tame : IsTame N φ) (cut : IsCutoff s ρ) (good : ↑N ∉ 𝔭.asIdeal) (h : Extends pr W ζ (weightOf N φ ρ) (-s)) (trim : Trims D U pr) (le : U ≤ W ⊔ 0)
include tame cut good h trim le

theorem Extends.single : ∀ᶠ T in theories P d, ∀ ⦃b χ M⦄, T.IsTest (T.LiesOn (leg pr 𝔭)) b χ → T.LiesOn (leg pr 𝔭) M →
    Tendsto (fun j => T.op (ζ.poly D j) χ M) atTop (𝓝 (T.res U (test pr T (weightOf N φ ρ) (special pr 𝔭) χ) M)) := by
  have z := isSpecial fam rank good; have node := isNode_leg fam 𝔭
  filter_upwards [h.tendsto z (cut.isShort tame) node trim.right.1 trim.right.2 (trim.below 𝔭) le,
    class_congr (h.exists_sum node).1 node.div trim.1 trim.2 fun _ _ m p q e => trim.eq p (h.isFinite z m (node.mem p q) e)] with T k eq b χ M t o
  exact (k t (t.mono fun _ m => m.mono fun _ _ => inf_le_left) M o).congr fun j => (eq j t o).symm

theorem Extends.square (fam' : IsFamily pr') {φ'} (tame' : IsTame N φ') (h' : Extends pr' W ξ (weightOf N φ' ρ) (-s))
    (same : sharp pr = sharp pr') (legs : special pr' 𝔭 = special pr 𝔭) :
    ∀ᶠ T in theories P d, ∀ ⦃b χ M⦄, T.IsTest (T.LiesOn (leg pr 𝔭)) b χ → T.LiesOn (leg pr 𝔭) M →
      Tendsto (fun j => T.op ((ζ * ξ).poly D j) χ M) atTop (𝓝 (T.res U (test pr T (weightOf N φ ρ) (special pr 𝔭) (test pr' T (weightOf N φ' ρ) (special pr 𝔭) χ)) M)) := by
  have z := isSpecial fam rank good; have node := isNode_leg fam 𝔭
  filter_upwards [h.tendsto_mul z (cut.isShort tame) node trim.right.1 trim.right.2 (trim.below 𝔭) le h' (legs ▸ isSpecial fam' rank good) (cut.isShort tame') le same,
    class_congr ((h.exists_sum node).1.mul (h'.exists_sum (same ▸ node)).1) node.div trim.1 trim.2 fun _ _ m p q e => by
      simp only [Exact.Class.mul_terms, Multiset.mem_bind, Multiset.mem_map] at m
      obtain ⟨_, m, _, -, rfl⟩ := m
      exact trim.eq p (h.isFinite z m (node.mem p q) (lt_min_iff.1 e).1)] with T k eq b χ M t o
  exact (k t (t.mono fun _ m => m.mono fun _ _ => inf_le_left) M o).congr fun j => (eq j t o).symm

end FormsAsCovers.Summit.Fibres
