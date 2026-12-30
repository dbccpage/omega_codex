import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.PairFactorBounded
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.StripContinuity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ContourIntegrability
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims ArtinGaloisProofs.ContourWeightMass
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {Q : ℝ} {M : Set B.Form}
variable {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

lemma kind_cases (a : Fr mt) : kindOf W c i π mt a = .inl (π a.1) ∨
    ∃ x z, kindOf W c i π mt a = .inr (π a.1, π x, z) ∧ mt x = some a.1 ∧ Couple W c i (π a.1) (π x) z := by
  unfold kindOf
  split_ifs with h
  · exact Or.inr ⟨h.choose.1, h.choose.2, rfl, h.choose_spec.1, h.choose_spec.2⟩
  · exact Or.inl rfl

lemma kind_M (hM : Choice W c i M) (hP : IsReachedMatchingState W c i M π S mt) (a : Fr mt) (ha : π a.1 ∈ M) :
    kindOf W c i π mt a = .inl (π a.1) := by
  rcases kind_cases (W := W) (c := c) (i := i) (π := π) a with h | ⟨x, z, -, hx, hc⟩
  · exact h
  · exact absurd (hP.1.1 _ _ hx).1 ((hM.1 _ _ _ hc).1 ha)

lemma kind_pool (hπ : ∀ a, W.Pool c i (π a)) (hP : IsReachedMatchingState W c i M π S mt) (a : Fr mt) :
    IsAdmissibleKind W c i M (kindOf W c i π mt a) := by
  rcases kind_cases (W := W) (c := c) (i := i) (π := π) a with h | ⟨x, z, h, hx, hc⟩ <;> rw [h]
  · exact hπ a.1
  · exact ⟨hc, (hP.1.1 _ _ hx).1⟩

lemma kind_at (hM : Choice W c i M) (hπ : ∀ a, W.Pool c i (π a)) (hP : IsReachedMatchingState W c i M π S mt) (a : Fr mt) :
    IsOccurringKindShift W c i M (kindOf W c i π mt a) (if a.1 ∈ S then dl W i else 0) := by
  refine ⟨kind_pool hπ hP a, ?_⟩
  split_ifs with h
  · exact Or.inr ⟨π a.1, kind_M hM hP a (hP.2.1 _ h), hP.2.1 _ h, rfl⟩
  · exact Or.inl rfl

lemma rk_sum : ∑ a : Fr mt, kindRank (kindOf W c i π mt a) ≤ ∑ a, B.rank (π a) := by
  let r : Fin m → ℕ := fun x => B.rank (π x)
  have h1 : ∀ a : Fr mt, kindRank (kindOf W c i π mt a) ≤ r a.1 + ∑ x, if mt x = some a.1 then r x else 0 := by
    intro a
    rcases kind_cases (W := W) (c := c) (i := i) (π := π) a with h | ⟨x, z, h, hx, -⟩ <;> rw [h]
    · exact Nat.le_add_right _ _
    · refine Nat.add_le_add le_rfl ?_
      exact le_trans (le_of_eq (by simp [r, hx]))
        (Finset.single_le_sum (f := fun y => if mt y = some a.1 then r y else 0) (fun y _ => Nat.zero_le _)
          (Finset.mem_univ x))
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h2 : ∑ a : Fr mt, r a.1 = ∑ x, if mt x = none then r x else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) _).symm
  have h3 : ∀ x, (∑ a : Fr mt, if mt x = some a.1 then r x else 0) ≤ if mt x = none then 0 else r x := by
    intro x
    rcases hx : mt x with _ | y
    · simp
    · simp only [Option.some.injEq, reduceCtorEq, if_false]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Finset.card_le_one.2 ?_)) (le_of_eq (one_mul _))
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Subtype.ext (ha.symm.trans hb)
  refine (Nat.add_le_add h2.le (Finset.sum_le_sum fun x _ => h3 x)).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [r]

lemma members_eq_map_members_zero (κ : Kind B) (s : ℂ) : kindPointMembers (κ, s) = (kindPointMembers (κ, (0 : ℂ))).map fun ξ => (ξ.1, s + ξ.2) := by
  rcases κ with π | ⟨p, p', z⟩ <;> simp [kindPointMembers, sub_eq_add_neg]

lemma rkL_mems_eq_rkK (κ : Kind B) (s : ℂ) : rkL (kindPointMembers (κ, s)) = kindRank κ := by
  rcases κ with π | ⟨p, p', z⟩ <;> simp [kindPointMembers, rkL, kindRank]

lemma listRank_flatMap {α : Type} (l : List α) (f : α → List (Ptc B)) : rkL (l.flatMap f) = (l.map fun a => rkL (f a)).sum := by
  induction l with
  | nil => simp [rkL]
  | cons a l ih => simp [rkL] at ih ⊢; rw [ih]

lemma box_compact : IsCompact (Box W c i π mt) := isCompact_univ_pi fun _ => rng_compact _

lemma phi_part (g : Gd W c i Q) (hb2 : 2 * bb W i ≤ W.ι i) (hk : SymmetricJointContinuity) (hι : 0 < W.ι i) (hM : Choice W c i M)
    {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b) (hπ : ∀ a, W.Pool c i (π a))
    (hr : ∑ a, B.rank (π a) ≤ c.R) (hP : IsReachedMatchingState W c i M π S mt) :
    ContinuousOn (fun t : Fr mt → ℝ =>
      Φ (((Finset.univ.sort).map fun a => (kindOf W c i π mt a, xs W i S mt t a)).flatMap kindPointMembers)) (Box W c i π mt) ∧
    ∀ t ∈ Box W c i π mt,
      ‖Φ (((Finset.univ.sort).map fun a => (kindOf W c i π mt a, xs W i S mt t a)).flatMap kindPointMembers)‖ ≤ b := by
  set κ := kindOf W c i π mt
  let idx : List (Fr mt × B.Form × ℂ) := (Finset.univ.sort).flatMap fun a => (kindPointMembers (κ a, (0 : ℂ))).map fun ξ => (a, ξ)
  have e : ∀ t, (((Finset.univ.sort).map fun a => (κ a, xs W i S mt t a)).flatMap kindPointMembers) =
      List.ofFn fun j : Fin idx.length => ((idx.get j).2.1, xs W i S mt t (idx.get j).1 + (idx.get j).2.2) := by
    intro t
    have h1 : (List.ofFn fun j : Fin idx.length => ((idx.get j).2.1, xs W i S mt t (idx.get j).1 + (idx.get j).2.2)) =
        idx.map fun r => (r.2.1, xs W i S mt t r.1 + r.2.2) :=
      List.ofFn_getElem_eq_map idx fun r => (r.2.1, xs W i S mt t r.1 + r.2.2)
    rw [h1, List.flatMap_map, List.map_flatMap]
    refine congrArg (fun f => List.flatMap f _) (funext fun a => ?_)
    rw [members_eq_map_members_zero, List.map_map]
    rfl
  have hmem : ∀ t ∈ Box W c i π mt, ∀ ξ ∈ (((Finset.univ.sort).map fun a => (κ a, xs W i S mt t a)).flatMap kindPointMembers),
      W.Pool c i ξ.1 ∧ W.ι i ≤ ξ.2.re ∧ ξ.2.re ≤ W.ι i + bb W i := by
    intro t ht ξ hξ
    simp only [List.mem_flatMap, List.mem_map] at hξ
    obtain ⟨_, ⟨a, -, rfl⟩, hξ⟩ := hξ
    obtain ⟨h1, h2, h3, -⟩ := mem_q g hM (kind_at hM hπ hP a) (ht a (Set.mem_univ _)) ξ hξ
    exact ⟨h1, h2, h3⟩
  have hrk : ∀ t, rkL (((Finset.univ.sort).map fun a => (κ a, xs W i S mt t a)).flatMap kindPointMembers) ≤ c.R := by
    intro t
    rw [listRank_flatMap, List.map_map]
    have e1 : ((fun ξ : KindPoint B => rkL (kindPointMembers ξ)) ∘ fun a => (κ a, xs W i S mt t a)) = fun a => kindRank (κ a) :=
      funext fun a => rkL_mems_eq_rkK _ _
    rw [show ((fun a : KindPoint B => rkL (kindPointMembers a)) ∘ fun a => (κ a, xs W i S mt t a)) = fun a => kindRank (κ a) from e1]
    have e2 : ((Finset.univ.sort (α := Fr mt)).map fun a => kindRank (κ a)).sum = ∑ a, kindRank (κ a) := by
      rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rw [e2]
    exact rk_sum.trans hr
  refine ⟨?_, fun t ht => hΦ.2.1 _ (fun ξ hξ => ?_) (hrk t)⟩
  · by_cases hne : (Box W c i π mt).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have hp : ∀ j : Fin idx.length, W.Pool c i (idx.get j).2.1 := fun j => by
        refine (hmem t₀ ht₀ ((idx.get j).2.1, xs W i S mt t₀ (idx.get j).1 + (idx.get j).2.2) ?_).1
        rw [e t₀, List.mem_ofFn]
        exact ⟨j, rfl⟩
      have hk' := hk B c W i Φ b hι hΦ idx.length (fun j => (idx.get j).2.1) hp ?_
      · refine (hk'.comp (f := fun t j => xs W i S mt t (idx.get j).1 + (idx.get j).2.2) ?_ fun t ht j => ?_).congr
          fun t _ => ?_
        · refine Continuous.continuousOn ?_
          unfold xs
          fun_prop
        · obtain ⟨-, h2, h3⟩ := hmem t ht ((idx.get j).2.1, xs W i S mt t (idx.get j).1 + (idx.get j).2.2)
            (by rw [e t, List.mem_ofFn]; exact ⟨j, rfl⟩)
          simp only at h2 h3
          exact ⟨by linarith, by linarith⟩
        · simp only [Function.comp_apply, e t]
      · have := hrk t₀
        rw [e t₀] at this
        simpa [rkL, List.sum_ofFn, Function.comp_def] using this
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact continuousOn_empty _
  · obtain ⟨h1, h2, h3⟩ := hmem t ht ξ hξ
    exact ⟨h1, by linarith, by linarith [g.ba, g.e0, g.eb]⟩

lemma measurable_pairFactor₂ (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) {κ κ₁ : Kind B} {e e₁ : ℝ} (h : IsOccurringKindShift W c i M κ e)
    (h₁ : IsOccurringKindShift W c i M κ₁ e₁) (hb : 0 ≤ bb W i ∧ bb W i ≤ W.ι i) {f f₁ : (Fr mt → ℝ) → ℝ} (hf : Continuous f)
    (hf₁ : Continuous f₁) : Measurable fun t => pfG W 0 (κ, q W i e (f t)) (κ₁, q W i e₁ (f₁ t)) := by
  have he : ∀ {κ e}, IsOccurringKindShift W c i M κ e → W.ι i ≤ W.ι i + e ∧ W.ι i + e ≤ 2 * W.ι i := by
    rintro κ e ⟨-, he⟩
    rcases he with rfl | ⟨_, -, -, rfl⟩ <;> constructor <;> linarith [hs.ι0]
  have hr : ∀ {κ e} {x : B.Form} {z : ℂ}, IsOccurringKindShift W c i M κ e → (x, z) ∈ kindPointMembers (κ, (0 : ℂ)) → ∀ u : ℝ,
      B.rank x ≤ c.R ∧ W.ι i ≤ (q W i e u + z).re ∧ (q W i e u + z).re ≤ 3 * W.ι i := by
    intro κ e x z ha hx u
    have := he ha
    have := hs.ι0
    rcases κ with π | ⟨p, p', w⟩
    · simp [kindPointMembers] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨ha.1.1, ?_, ?_⟩ <;> simp [q] <;> linarith
    · obtain ⟨hc, -⟩ := ha.1
      have hz := ArtinGaloisProofs.LoneResidue.zre ax hs hc
      simp [kindPointMembers] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hc.2.1.1, ?_, ?_⟩ <;> simp [q] <;> linarith
      · refine ⟨hc.2.2.1.1, ?_, ?_⟩ <;> simp [q] <;> linarith
  have key : ∀ {x y : B.Form} {z z₁ : ℂ}, (x, z) ∈ kindPointMembers (κ, (0 : ℂ)) → (y, z₁) ∈ kindPointMembers (κ₁, (0 : ℂ)) →
      Measurable fun t => W.pf 0 (x, q W i e (f t) + z) (y, q W i e₁ (f₁ t) + z₁) := fun {x y z z₁} hx hy =>
    ArtinGaloisProofs.LoneResidue.measurable_pairFactor ax hs (hr h hx 0).1 (hr h₁ hy 0).1 continuous_const (by unfold q; fun_prop)
      (by unfold q; fun_prop) (by simp) (fun t => (hr h hx (f t)).2) fun t => (hr h₁ hy (f₁ t)).2
  have eq : (fun t => pfG W 0 (κ, q W i e (f t)) (κ₁, q W i e₁ (f₁ t))) = fun t =>
      ((kindPointMembers (κ, (0 : ℂ))).map fun a => ((kindPointMembers (κ₁, (0 : ℂ))).map fun a' =>
        W.pf 0 (a.1, q W i e (f t) + a.2) (a'.1, q W i e₁ (f₁ t) + a'.2)).prod).prod := funext fun t => by
    unfold pfG
    rw [members_eq_map_members_zero κ (q W i e (f t)), members_eq_map_members_zero κ₁ (q W i e₁ (f₁ t))]
    simp only [List.map_map, Function.comp_def]
  rw [eq]
  have e1 : ∀ (l : List (Ptc B)) (F : Ptc B → (Fr mt → ℝ) → ℂ), (∀ a ∈ l, Measurable (F a)) →
      Measurable fun t => (l.map fun a => F a t).prod := by
    intro l F
    induction l with
    | nil => intro _; simpa using measurable_const
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons]
      exact (hl a (by simp)).mul (ih fun x hx => hl x (by simp [hx]))
  exact e1 _ _ fun a ha => e1 _ _ fun a' ha' => key ha ha'

lemma measurable_weight_comp (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) {κ : Kind B} {e : ℝ}
    (h : IsOccurringKindShift W c i M κ e) (hb : 0 ≤ bb W i ∧ bb W i ≤ W.ι i) {f : (Fr mt → ℝ) → ℝ} (hf : Continuous f) :
    Measurable fun t => wt W c i (κ, q W i e (f t)) := by
  obtain ⟨hk, he⟩ := h
  rcases κ with π | ⟨p, p', w⟩
  · simp only [wt]
    have hy : c.y = c.ϑ / 20 := rfl
    have := hs.ιy
    have := hs.ι0
    refine (((ax.a5.ωhol i π hk.1).continuousOn.comp_continuous (by unfold q; fun_prop) fun t => ?_).mul
      ((hnu B c W ax i).2.1.continuous.comp (by unfold q; fun_prop))).measurable
    show 0 < (q W i e (f t)).re ∧ (q W i e (f t)).re ≤ 2 * c.y
    rcases he with rfl | ⟨_, -, -, rfl⟩ <;> simp [q] <;> constructor <;> linarith
  · obtain rfl : e = 0 := he.resolve_right (by simp)
    simpa [q, pt] using ArtinGaloisProofs.LoneResidue.wt_meas ax hs hnu (κ := .inr (p, p', w)) hk hf

lemma wt_bdd (g : Gd W c i Q) (hM : Choice W c i M) {κ : Kind B} {e : ℝ} (h : IsOccurringKindShift W c i M κ e) :
    ∃ K : ℝ, ∀ t ∈ rng W c i κ, ‖wt W c i (κ, q W i e t)‖ ≤ K := by
  obtain ⟨hk, he⟩ := h
  rcases κ with π | ⟨p, p', w⟩
  · refine ⟨Q / W.Res π, fun t ht => g.om π hk _ ?_ ?_ (by simpa [q] using rng_abs ht)⟩
    all_goals rcases he with rfl | ⟨_, -, -, rfl⟩ <;> simp [q] <;> linarith [g.e0, g.eb, g.ba]
  · obtain rfl : e = 0 := he.resolve_right (by simp)
    exact ⟨Q ^ 8 / rho W (.inr (p, p', w)), fun t ht => wt_le g hM (ξ := (.inr (p, p', w), q W i 0 t)) ⟨hk, t, ht, by simp [q, pt]⟩⟩

lemma integrableOn_Ig_box (g : Gd W c i Q) (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) (hb2 : 2 * bb W i ≤ W.ι i)
    (hk : SymmetricJointContinuity) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (hM : Choice W c i M)
    {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b) (hπ : ∀ a, W.Pool c i (π a))
    (hr : ∑ a, B.rank (π a) ≤ c.R) (hP : IsReachedMatchingState W c i M π S mt) :
    IntegrableOn (fun t => MatchingStateIntegrand W c i (fun l => Φ (l.flatMap kindPointMembers)) π mt (xs W i S mt t)) (Box W c i π mt) := by
  have hb : 0 ≤ bb W i ∧ bb W i ≤ W.ι i := ⟨by linarith [g.e0, g.eb], by linarith [g.ba, g.e0]⟩
  have hat := kind_at hM hπ hP
  obtain ⟨hc, hn⟩ := phi_part g hb2 hk hs.ι0 hM hΦ hπ hr hP
  choose Kp hKp using fun a b => exists_norm_groupPairFactor_le g ax hs hM (hat a) (hat b)
  choose Kw hKw using fun a => wt_bdd g hM (hat a)
  have cpt := box_compact (W := W) (c := c) (i := i) (π := π) (mt := mt)
  refine IntegrableOn.of_bound cpt.measure_lt_top ?_
    ((∏ a : Fr mt, ∏ b, if a < b then Kp a b else 1) * (∏ a, Kw a) * b) ?_
  · refine ((Measurable.aestronglyMeasurable ?_).mul (Measurable.aestronglyMeasurable ?_)).mul
      (hc.aestronglyMeasurable cpt.measurableSet)
    · refine Finset.measurable_prod _ fun a _ => Finset.measurable_prod _ fun a' _ => ?_
      by_cases h : a < a'
      · simp only [if_pos h]
        exact measurable_pairFactor₂ ax hs (hat a) (hat a') hb (continuous_apply a) (continuous_apply a')
      · simp only [if_neg h]
        exact measurable_const
    · exact Finset.measurable_prod _ fun a _ => measurable_weight_comp ax hs hnu (hat a) hb (continuous_apply a)
  · filter_upwards [ae_restrict_mem cpt.measurableSet] with t ht
    have h1 : ‖∏ a : Fr mt, ∏ a', if a < a' then pfG W 0 (kindOf W c i π mt a, xs W i S mt t a)
        (kindOf W c i π mt a', xs W i S mt t a') else 1‖ ≤ ∏ a : Fr mt, ∏ a', if a < a' then Kp a a' else 1 := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun a' _ => norm_nonneg _) fun a' _ => ?_
      split_ifs
      · exact hKp a a' (t a) (ht a (Set.mem_univ _)) (t a') (ht a' (Set.mem_univ _))
      · simp
    have h2 : ‖∏ a, wt W c i (kindOf W c i π mt a, xs W i S mt t a)‖ ≤ ∏ a, Kw a := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hKw a (t a) (ht a (Set.mem_univ _))
    simp only [MatchingStateIntegrand, norm_mul]
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (hn t ht) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2))

lemma good_ev (hS : Symm) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (ax : W.Ax c) : ∃ K T₀ : ℝ, ∀ i, T₀ ≤ W.T i →
    Gd W c i (K * W.T i ^ (1 : ℝ)) ∧ ArtinGaloisProofs.LoneResidue.Sm W c i ∧ 2 * bb W i ≤ W.ι i := by
  obtain ⟨K, T₁, -, h⟩ := exists_sizeConditions_and_bound_rpow hS hnu ax 1 one_pos
  obtain ⟨T₂, h'⟩ := ArtinGaloisProofs.LoneResidue.exists_small_of_large_parameter W c
  refine ⟨K, max T₁ T₂, fun i hi => ?_⟩
  obtain ⟨s, g⟩ := h i ((le_max_left _ _).trans hi)
  refine ⟨g, h' i ((le_max_right _ _).trans hi), ?_⟩
  have := s.step (show (1 : ℕ) < 4 by norm_num)
  rw [← s.iota_eq] at this
  simpa [bb] using this

end ArtinGaloisProofs.ContourIntegrability
