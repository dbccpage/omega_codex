import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.WeightBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Integrability
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.LoneResidue (Sm measurable_pairFactor zre mem_re' measurable_pairL_comp rank_star th_pos)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

section meas
variable {P : Type} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]

lemma measurable_groupPairFactor_strip (hAx : W.Ax c) (hs : Sm W c i) {M : Set B.Form} {κ κ₁ : Kind B} (hκ : IsAdmissibleKind W c i M κ)
    (hκ₁ : IsAdmissibleKind W c i M κ₁) {s s₁ : P → ℂ} (c0 : Continuous s) (c1 : Continuous s₁)
    (r : ∀ q, W.ι i ≤ (s q).re ∧ (s q).re ≤ 2 * W.ι i)
    (r₁ : ∀ q, W.ι i ≤ (s₁ q).re ∧ (s₁ q).re ≤ 2 * W.ι i) :
    Measurable fun q => pfG W 0 (κ, s q) (κ₁, s₁ q) := by
  have := hs.ι0
  have hγ : Continuous fun _ : P => (0 : ℂ) := continuous_const
  have hg : ∀ q : P, 0 ≤ ((fun _ : P => (0 : ℂ)) q).re := fun q => by simp
  have up : ∀ {u : P → ℂ}, (∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 2 * W.ι i) →
      ∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 3 * W.ι i :=
    fun h q => ⟨(h q).1, (h q).2.trans (by linarith)⟩
  have dn : ∀ {u : P → ℂ} {π π' : B.Form} {z : ℂ}, Couple W c i π π' z →
      (∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 2 * W.ι i) →
      ∀ q, W.ι i ≤ (u q - z).re ∧ (u q - z).re ≤ 3 * W.ι i := by
    intro u π π' z h hu q
    have := zre hAx hs h
    rw [Complex.sub_re]
    constructor <;> linarith [hu q]
  rcases κ with π | ⟨π, π', z⟩ <;> rcases κ₁ with π₁ | ⟨π₁, π₁', z₁⟩ <;>
    simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · exact measurable_pairFactor hAx hs hκ.1 hκ₁.1 hγ c0 c1 hg (up r) (up r₁)
  · have p := hκ₁.1
    exact (measurable_pairFactor hAx hs hκ.1 p.2.1.1 hγ c0 c1 hg (up r) (up r₁)).mul
      (measurable_pairFactor hAx hs hκ.1 p.2.2.1.1 hγ c0 (c1.sub continuous_const) hg (up r) (dn p r₁))
  · have p := hκ.1
    exact (measurable_pairFactor hAx hs p.2.1.1 hκ₁.1 hγ c0 c1 hg (up r) (up r₁)).mul
      (measurable_pairFactor hAx hs p.2.2.1.1 hκ₁.1 hγ (c0.sub continuous_const) c1 hg (dn p r) (up r₁))
  · have p := hκ.1
    have p₁ := hκ₁.1
    exact ((measurable_pairFactor hAx hs p.2.1.1 p₁.2.1.1 hγ c0 c1 hg (up r) (up r₁)).mul
      (measurable_pairFactor hAx hs p.2.1.1 p₁.2.2.1.1 hγ c0 (c1.sub continuous_const) hg (up r) (dn p₁ r₁))).mul
      ((measurable_pairFactor hAx hs p.2.2.1.1 p₁.2.1.1 hγ (c0.sub continuous_const) c1 hg (dn p r) (up r₁)).mul
      (measurable_pairFactor hAx hs p.2.2.1.1 p₁.2.2.1.1 hγ (c0.sub continuous_const) (c1.sub continuous_const) hg
        (dn p r) (dn p₁ r₁)))

lemma wt_gen (hAx : W.Ax c) (hs : Sm W c i) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) {M : Set B.Form} {κ : Kind B}
    (hκ : IsAdmissibleKind W c i M κ) {s : P → ℂ} (c0 : Continuous s) (r : ∀ q, W.ι i ≤ (s q).re ∧ (s q).re ≤ 2 * W.ι i) :
    Measurable fun q => wt W c i (κ, s q) := by
  have hm := fun q => mem_re' hAx hs hκ (s q) (r q)
  have hχ : Continuous (W.χ c i) := (hnu B c W hAx i).2.1.continuous
  have hy := hs.ιy
  have ht' : c.y = c.ϑ / 20 := rfl
  have := th_pos c
  have := hs.ι0
  have hω : ∀ (π : B.Form), B.rank π ≤ c.R → ∀ u : P → ℂ, Continuous u →
      (∀ q, W.ι i ≤ (u q).re ∧ (u q).re ≤ 3 * W.ι i) →
      Measurable fun q => W.ω i π (u q) * W.χ c i (u q) := fun π h u hc hr =>
    (((hAx.a5.ωhol i π h).continuousOn.comp_continuous hc fun q =>
      ⟨by linarith [(hr q).1], by linarith [(hr q).2]⟩).mul (hχ.comp hc)).measurable
  rcases κ with π | ⟨π, π', z⟩ <;>
    simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm <;>
    simp only [wt]
  · exact hω π hκ.1 _ c0 fun q => (hm q).2
  · obtain ⟨hc, -⟩ := hκ
    have hz := zre hAx hs hc
    obtain ⟨-, p, p', -⟩ := hc
    refine (((((hω π p.1 _ c0 fun q => (hm q).1.2).mul
      (hω π' p'.1 _ (c0.sub continuous_const) fun q => (hm q).2.2)).mul
      (measurable_pairL_comp hAx (rank_star hAx p.1) p'.1 (by fun_prop) fun q => ?_)).mul
      (measurable_pairL_comp hAx p.1 (rank_star hAx p'.1) (by fun_prop) fun q => ?_)).mul_const _).mul_const _
    all_goals
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re]
      linarith [r q]

end meas


section hzm
variable {M : Set B.Form} {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

lemma flat_ofFn (κ : Fr mt → Kind B) (y : Fr mt → ℂ) :
    (((Finset.univ.sort).map fun a => (κ a, y a)).flatMap kindPointMembers) =
      List.ofFn fun j : Fin ((Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)).length =>
        ((((Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)).get j).2.1,
          y (((Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)).get j).1 +
            (((Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)).get j).2.2) := by
  set idx := (Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)
  have h1 : (List.ofFn fun j : Fin idx.length => ((idx.get j).2.1, y (idx.get j).1 + (idx.get j).2.2)) =
      idx.map fun r => (r.2.1, y r.1 + r.2.2) :=
    List.ofFn_getElem_eq_map idx fun r => (r.2.1, y r.1 + r.2.2)
  rw [h1, List.flatMap_map, List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun a => ?_)
  rw [ArtinGaloisProofs.ContourIntegrability.members_eq_map_members_zero, List.map_map]
  rfl

lemma head_mem (κ : Kind B) (y : ℂ) : (kindFirstForm κ, y) ∈ kindPointMembers (κ, y) := by
  rcases κ with ρ | ⟨p, p', z⟩ <;> simp [kindPointMembers, kindFirstForm]

lemma mem_re_st {Q : ℝ} (g : ArtinGaloisProofs.ContourWeightMass.Gd W c i Q) (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ) (s : ℂ)
    (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) (a : Fr mt) :
    ∀ u ∈ kindPointMembers (kindOf W c i π mt a, Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s a),
      W.Pool c i u.1 ∧ W.ι i ≤ u.2.re ∧ u.2.re ≤ W.ι i + dl W i := by
  have hD' := hD
  obtain ⟨hM, -, hpool, -, hP, -, hq⟩ := hD'
  have e0 := g.e0
  have eb := g.eb
  rw [← dl_eq_bb] at eb
  by_cases h : a = q
  · subst h
    rw [kind_q hM hP a hq, y_q (q := a)]
    simp only [kindPointMembers, List.mem_singleton]
    rintro u rfl
    exact ⟨hpool _, hs1, hs2⟩
  rw [update_xs_apply_of_ne t s a h]
  rcases kind_cases hM hP a with hk | ⟨p', w, hk, hc, hp', hS⟩
  · simp only [hk, kindPointMembers, List.mem_singleton]
    rintro u rfl
    refine ⟨hpool _, ?_, ?_⟩ <;> simp <;> split_ifs <;> linarith
  · have hn : w.re < 0 := g.neg _ _ _ hc.2.1 hc.2.2.1 (g.coupleIsZeroInRegion _ _ _ hc)
    have hw : -ArtinGaloisProofs.ContourWeightMass.ee W i ≤ w.re := hc.2.2.2.2.1
    simp only [hk, kindPointMembers, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl)
    · exact ⟨hpool _, by simp [hS], by simp [hS]; linarith⟩
    · exact ⟨hc.2.2.1, by simp [hS]; linarith, by simp [hS]; linarith⟩

lemma measurable_horizontal_integrand (hAx : W.Ax c) (hs : Sm W c i) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (hk : SymmetricJointContinuity) {Q : ℝ}
    (g : ArtinGaloisProofs.ContourWeightMass.Gd W c i Q) (hb2 : 2 * dl W i ≤ W.ι i) (hD : Dat W c i M Φ b π S q) (hh : ℝ)
    (hle : W.ι i ≤ W.ι i + dl W i) :
    Measurable fun p : (OtherUnmatchedIndex q → ℝ) × ℝ => gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q p.1
      (((Set.projIcc (W.ι i) (W.ι i + dl W i) hle p.2 : ℝ) : ℂ) + (hh : ℂ) * I) := by
  have hD' := hD
  obtain ⟨hM, hΦ, hpool, hR, hP, -, -⟩ := hD'
  have hι := hs.ι0
  set s : (OtherUnmatchedIndex q → ℝ) × ℝ → ℂ := fun p => ((Set.projIcc (W.ι i) (W.ι i + dl W i) hle p.2 : ℝ) : ℂ) + (hh : ℂ) * I
  have sre : ∀ p, W.ι i ≤ (s p).re ∧ (s p).re ≤ W.ι i + dl W i := fun p => by
    simp only [s]; simp; exact (Set.projIcc (W.ι i) (W.ι i + dl W i) hle p.2).2
  set Y : (OtherUnmatchedIndex q → ℝ) × ℝ → Fr mt → ℂ := fun p => Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q p.1)) q (s p)
  have Yc : ∀ a, Continuous fun p => Y p a := by
    intro a
    by_cases h : a = q
    · subst h
      simp only [Y, Function.update_self, s]
      fun_prop
    · simp only [Y]
      have : (fun p : (OtherUnmatchedIndex q → ℝ) × ℝ => Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q p.1)) q (s p) a) =
          fun p => ((W.ι i + (if a.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + ((p.1 ⟨a, h⟩ : ℝ) : ℂ) * I := by
        funext p; exact update_xs_apply_of_ne p.1 (s p) a h
      rw [this]; fun_prop
  have mr : ∀ p a, ∀ u ∈ kindPointMembers (kindOf W c i π mt a, Y p a),
      W.Pool c i u.1 ∧ W.ι i ≤ u.2.re ∧ u.2.re ≤ W.ι i + dl W i :=
    fun p a => mem_re_st g hD p.1 (s p) (sre p).1 (sre p).2 a
  have Yr : ∀ a p, W.ι i ≤ (Y p a).re ∧ (Y p a).re ≤ 2 * W.ι i := by
    intro a p
    obtain ⟨-, h2, h3⟩ := mr p a _ (head_mem _ _)
    exact ⟨h2, by linarith⟩
  have KP : ∀ a, IsAdmissibleKind W c i M (kindOf W c i π mt a) := fun a => ArtinGaloisProofs.ContourIntegrability.kind_pool hpool hP a
  set κ := kindOf W c i π mt
  set idx := (Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)
  have e : ∀ p, (((Finset.univ.sort).map fun a => (κ a, Y p a)).flatMap kindPointMembers) =
      List.ofFn fun j : Fin idx.length => ((idx.get j).2.1, Y p (idx.get j).1 + (idx.get j).2.2) :=
    fun p => flat_ofFn κ (Y p)
  have memj : ∀ p (j : Fin idx.length), W.Pool c i (idx.get j).2.1 ∧ W.ι i ≤ (Y p (idx.get j).1 + (idx.get j).2.2).re ∧
      (Y p (idx.get j).1 + (idx.get j).2.2).re ≤ W.ι i + dl W i := by
    intro p j
    have hm : ((idx.get j).2.1, Y p (idx.get j).1 + (idx.get j).2.2) ∈
        (((Finset.univ.sort).map fun a => (κ a, Y p a)).flatMap kindPointMembers) := by
      rw [e p, List.mem_ofFn]; exact ⟨j, rfl⟩
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨_, ⟨a, -, rfl⟩, hu⟩ := hm
    exact mr p a _ hu
  have p0 : (OtherUnmatchedIndex q → ℝ) × ℝ := (fun _ => 0, 0)
  have hrk : ∑ j : Fin idx.length, B.rank (idx.get j).2.1 ≤ c.R := by
    have h1 : rkL (((Finset.univ.sort).map fun a => (κ a, Y p0 a)).flatMap kindPointMembers) ≤ c.R := by
      rw [listRank_flatMap_members, List.map_map]
      refine le_trans (le_of_eq ?_) ((rk_free π mt M hP.1).trans hR)
      exact sum_sort (fun a => kindRank (κ a))
    rw [e p0] at h1
    have h2 : rkL (List.ofFn fun j : Fin idx.length => ((idx.get j).2.1, Y p0 (idx.get j).1 + (idx.get j).2.2)) =
        ∑ j : Fin idx.length, B.rank (idx.get j).2.1 := by
      simp only [rkL, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rwa [h2] at h1
  have hK := hk B c W i Φ b hι hΦ idx.length (fun j => (idx.get j).2.1) (fun j => (memj p0 j).1) hrk
  have hΦc : Continuous fun p => Φ (((Finset.univ.sort).map fun a => (κ a, Y p a)).flatMap kindPointMembers) := by
    have := hK.comp_continuous (f := fun p : (OtherUnmatchedIndex q → ℝ) × ℝ => fun j : Fin idx.length =>
        Y p (idx.get j).1 + (idx.get j).2.2) (continuous_pi fun j => (Yc _).add continuous_const)
      (fun p j => ⟨by linarith [(memj p j).2.1], by linarith [(memj p j).2.2]⟩)
    refine this.congr fun p => ?_
    simp only [Function.comp_apply, e p]
  unfold gs MatchingStateIntegrand
  refine Measurable.mul (Measurable.mul ?_ ?_) hΦc.measurable
  · refine Finset.measurable_prod _ fun a _ => Finset.measurable_prod _ fun b' _ => ?_
    by_cases hab : a < b'
    · simp only [hab, if_true]
      exact measurable_groupPairFactor_strip hAx hs (KP a) (KP b') (Yc a) (Yc b') (fun p => Yr a p) (fun p => Yr b' p)
    · simp only [hab, if_false]
      exact measurable_const
  · exact Finset.measurable_prod _ fun a _ => wt_gen hAx hs hnu (KP a) (Yc a) (fun p => Yr a p)

lemma aestronglyMeasurable_horizontalEnds (hAx : W.Ax c) (hs : Sm W c i) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (hk : SymmetricJointContinuity) {Q : ℝ}
    (g : ArtinGaloisProofs.ContourWeightMass.Gd W c i Q) (hb2 : 2 * dl W i ≤ W.ι i) (hD : Dat W c i M Φ b π S q) :
    AEStronglyMeasurable (HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q) (volume.restrict (Box' W c i π q)) := by
  have hle : W.ι i ≤ W.ι i + dl W i := by
    have : 0 ≤ dl W i := by unfold dl; exact Real.rpow_nonneg (by linarith [hs.L2]) _
    linarith
  have G : ∀ hh : ℝ, StronglyMeasurable fun t : OtherUnmatchedIndex q → ℝ => ∫ x in (W.ι i)..(W.ι i + dl W i),
      gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t ((x : ℂ) + (hh : ℂ) * I) := by
    intro hh
    have hF := (measurable_horizontal_integrand hAx hs hnu hk g hb2 hD hh hle).stronglyMeasurable
    have := hF.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Set.Ioc (W.ι i) (W.ι i + dl W i)))
    convert this using 1
    funext t
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only
    rw [Set.projIcc_of_mem hle ⟨hx.1.le, hx.2⟩]
  have : HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q = fun t =>
      -I * ((∫ x in (W.ι i)..(W.ι i + dl W i),
        gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t ((x : ℂ) + ((-(3 * W.H c i) : ℝ) : ℂ) * I)) -
      ∫ x in (W.ι i)..(W.ι i + dl W i),
        gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t ((x : ℂ) + ((3 * W.H c i : ℝ) : ℂ) * I)) := by
    funext t; rfl
  rw [this]
  exact (stronglyMeasurable_const.mul ((G _).sub (G _))).aestronglyMeasurable

end hzm

end ArtinGaloisProofs.HorizontalEndsEstimate
