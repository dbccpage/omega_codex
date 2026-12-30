import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Mathlib.Analysis.Complex.RemovableSingularity
section
noncomputable section
namespace UniformisedCohomology
open Set
section
variable {T : Type} [TopologicalSpace T] {I : Type} (R : I → Type) [∀ i, TopologicalSpace (R i)]

theorem conn_of_lim [CompactSpace T] [Preorder I] [IsDirectedOrder I] [Nonempty I] [∀ i, T2Space (R i)]
    [∀ i, ConnectedSpace (R i)] (π : ∀ i, C(T, R i)) (ρ : ∀ i j, i ≤ j → R j → R i)
    (hρ : ∀ i j h t, ρ i j h (π j t) = π i t) (hs : ∀ i, Function.Surjective (π i))
    (sep : ∀ t t', (∀ i, π i t = π i t') → t = t') : ConnectedSpace T := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  haveI : Nonempty T := by
    obtain ⟨r⟩ := (inferInstance : Nonempty (R i₀)); obtain ⟨t, -⟩ := hs i₀ r; exact ⟨t⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun A hA => ?_, toNonempty := inferInstance }
  by_contra hne
  have hAn : A.Nonempty := nonempty_iff_ne_empty.2 fun h => hne (Or.inl h)
  have hBn : Aᶜ.Nonempty := by
    by_contra h; apply hne; right; rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h; exact h
  let Z : I → Set (T × T) := fun i => {p | p.1 ∈ A ∧ p.2 ∈ Aᶜ ∧ π i p.1 = π i p.2}
  have hZc : ∀ i, IsClosed (Z i) := fun i =>
    (hA.1.preimage continuous_fst).inter ((hA.2.isClosed_compl.preimage continuous_snd).inter
      (isClosed_eq ((π i).continuous.comp continuous_fst) ((π i).continuous.comp continuous_snd)))
  have hZn : ∀ i, (Z i).Nonempty := by
    intro i
    have hcA : IsClosed (π i '' A) := (hA.1.isCompact.image (π i).continuous).isClosed
    have hcB : IsClosed (π i '' Aᶜ) := (hA.2.isClosed_compl.isCompact.image (π i).continuous).isClosed
    have hcov : univ ⊆ π i '' A ∪ π i '' Aᶜ := by
      intro r _; obtain ⟨t, rfl⟩ := hs i r
      by_cases ht : t ∈ A
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
    obtain ⟨r, -, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ hcA hcB hcov
      (by simpa using hAn.image (π i)) (by simpa using hBn.image (π i))
    exact ⟨(a, b), ha, hb, hab.symm⟩
  have hdir : Directed (· ⊇ ·) Z := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    refine ⟨k, ?_, ?_⟩
    · rintro p ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← hρ i k hik, ← hρ i k hik, h3]⟩
    · rintro p ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← hρ j k hjk, ← hρ j k hjk, h3]⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z hdir hZn
    (fun i => (hZc i).isCompact) hZc
  rw [mem_iInter] at hp
  have heq : p.1 = p.2 := sep _ _ fun i => (hp i).2.2
  exact (hp i₀).2.1 (heq ▸ (hp i₀).1)

theorem totallyDisconnected_of_finite_images [∀ i, T2Space (R i)] (π : ∀ i, C(T, R i)) (sep : ∀ t t', (∀ i, π i t = π i t') → t = t')
    (S : Set T) (hS : ∀ i, (π i '' S).Finite) : TotallyDisconnectedSpace S := by
  have : TotallySeparatedSpace S := by
    refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
    have : ∃ i, π i x.1 ≠ π i y.1 := by
      by_contra h; push Not at h; exact hxy (Subtype.ext (sep _ _ h))
    obtain ⟨i, hi⟩ := this
    let f : S → R i := fun s => π i s.1
    have hf : Continuous f := (π i).continuous.comp continuous_subtype_val
    refine ⟨f ⁻¹' {π i x.1}, ⟨?_, ?_⟩, rfl, hi.symm⟩
    · exact (isClosed_singleton).preimage hf
    · have : f ⁻¹' {π i x.1} = (f ⁻¹' ((π i '' S) \ {π i x.1}))ᶜ := by
        ext s; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_sdiff, not_and, not_not, f]
        exact ⟨fun h _ => h, fun h => h ⟨s.1, s.2, rfl⟩⟩
      rw [this]; exact ((hS i).sdiff.isClosed.preimage hf).isOpen_compl
  infer_instance
end
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
open Filter Topology

def fold (c : OnePoint ℂ) : ℂ := c.elim 0 fun c => c / ((1 + ‖c‖ ^ 2 : ℝ) : ℂ)

theorem FoldMapNorm.norm_fold (c : ℂ) : ‖fold c‖ = ‖c‖ / (1 + ‖c‖ ^ 2) := by
  show ‖c / ((1 + ‖c‖ ^ 2 : ℝ) : ℂ)‖ = _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem fold_cont : Continuous fold := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [Filter.coclosedCompact_eq_cocompact]
    show Tendsto (fun c : ℂ => fold c) (cocompact ℂ) (𝓝 0)
    refine squeeze_zero_norm (fun c => ?_) ((tendsto_inv_atTop_zero).comp tendsto_norm_cocompact_atTop)
    rw [FoldMapNorm.norm_fold, Function.comp_apply]
    rcases eq_or_lt_of_le (norm_nonneg c) with h | h
    · rw [← h]; simp
    · rw [div_le_iff₀ (by positivity)]
      calc ‖c‖ = ‖c‖⁻¹ * (‖c‖ * ‖c‖) := by field_simp
        _ ≤ ‖c‖⁻¹ * (1 + ‖c‖ ^ 2) := by gcongr; nlinarith
  · show Continuous fun c : ℂ => c / ((1 + ‖c‖ ^ 2 : ℝ) : ℂ)
    refine continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2)))
      fun c => ?_
    rw [Complex.ofReal_ne_zero]; positivity

theorem fold_fin (w : ℂ) : {c : OnePoint ℂ | fold c = w}.Finite := by
  by_cases hw : w = 0
  · refine (Set.toFinite ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))).subset ?_
    intro c hc
    induction c using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe c =>
      right
      simp only [Set.mem_ofPred_eq, hw] at hc
      change c / ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) = 0 at hc
      rw [div_eq_zero_iff, Complex.ofReal_eq_zero] at hc
      rcases hc with h | h
      · rw [h]; rfl
      · exfalso; have : (0 : ℝ) < 1 + ‖c‖ ^ 2 := by positivity
        linarith
  · let p : Polynomial ℝ := Polynomial.C ‖w‖ * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ‖w‖
    have hp : p ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h
      simp [p] at this; exact hw this
    refine ((Polynomial.finite_setOfPred_isRoot hp).image
      fun r : ℝ => (((w * ((1 + r ^ 2 : ℝ) : ℂ)) : ℂ) : OnePoint ℂ)).subset ?_
    intro c hc
    induction c using OnePoint.rec with
    | infty => exact absurd hc.symm hw
    | coe c =>
      change c / ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) = w at hc
      have hd : ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
      have hc' : c = w * ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) := by rw [← hc]; field_simp
      refine ⟨‖c‖, ?_, by simp only; rw [← hc']⟩
      have hn : ‖c‖ = ‖w‖ * (1 + ‖c‖ ^ 2) := by
        conv_lhs => rw [hc']
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination -hn
end UniformisedCohomology
end
end
section
open CategoryTheory EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
section
variable {L : Type} [Field L] [Algebra ℂ L] [Algebra (RatFunc ℂ) L] [IsScalarTower ℂ (RatFunc ℂ) L]
  [Algebra.IsAlgebraic (RatFunc ℂ) L]

theorem PlaceSpaceCohomologicalDimension.conn (hC : PlacesCompactHausdorff) (hR : PlaceRestrictionContinuous)
    (hK : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StConnK K) : ConnectedSpace (Pl L) := by
  haveI := hC L
  haveI : ∀ E : Lvl L, T2Space (Pl E.1) := fun E => (hC E.1).toT2Space
  haveI : ∀ E : Lvl L, ConnectedSpace (Pl E.1) := fun E => hK E.1
  exact conn_of_lim (fun E : Lvl L => Pl E.1) (lπ hR) (fun E E' h => lρ E E' h) (fun E E' h t => lρ_lπ hR E E' h t)
    (lπ_surj hR) (lπ_sep hR)

def placeCoordinate (t : Pl L) : OnePoint ℂ := t.val (algebraMap (RatFunc ℂ) L RatFunc.X)

theorem continuous_zL : Continuous (placeCoordinate : Pl L → OnePoint ℂ) :=
  (continuous_apply _).comp continuous_subtype_val

theorem z_levelProj_eq_zL (hR : PlaceRestrictionContinuous) (E : Lvl L) (t : Pl L) : (lπ hR E t).z = placeCoordinate t := rfl

theorem PlaceSpaceCohomologicalDimension.td (hR : PlaceRestrictionContinuous) (hC : PlacesCompactHausdorff)
    (hZ : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StOpenZ K) (S : Set (OnePoint ℂ)) (hS : S.Finite) :
    TotallyDisconnectedSpace {t : Pl L | placeCoordinate t ∈ S} := by
  haveI : ∀ E : Lvl L, T2Space (Pl E.1) := fun E => (hC E.1).toT2Space
  refine totallyDisconnected_of_finite_images (fun E : Lvl L => Pl E.1) (lπ hR) (lπ_sep hR) _ fun E => ?_
  refine (hS.biUnion fun c _ => (hZ E.1).2 c).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  exact Set.mem_biUnion ht rfl

variable (Λ : Type) [CommRing Λ]

theorem PlaceSpaceCohomologicalDimension.cd2 (hC : PlacesCompactHausdorff) (hR : PlaceRestrictionContinuous)
    (hZ : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StOpenZ K)
    (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ) (h2 : CohDimFibreBound Λ) : CohomologicalDimLE (Pl L) Λ 2 := by
  haveI := hC L
  let F : Pl L → ℂ := fun t => fold (placeCoordinate t)
  have hF : Continuous F := fold_cont.comp continuous_zL
  let T := Set.range F
  haveI : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_range hF)
  haveI : CHaus T := {}
  let φ : C(Pl L, T) := ⟨fun t => ⟨F t, t, rfl⟩, hF.subtype_mk _⟩
  let ι : C(T, Fin 2 → ℝ) := ⟨fun p => ![p.1.re, p.1.im], continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val⟩
  have hι : Function.Injective ι := by
    intro p q h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    exact Subtype.ext (Complex.ext h0 h1)
  have hT : CohomologicalDimLE T Λ 2 := h1 T 2 ι hι
  have exists_place_above₆ : ∀ p : T, CohomologicalDimLE (φ ⁻¹' {p} : Set (Pl L)) Λ 0 := by
    intro p
    have hcl : IsClosed (φ ⁻¹' {p} : Set (Pl L)) := isClosed_singleton.preimage φ.continuous
    haveI : CHaus (φ ⁻¹' {p} : Set (Pl L)) := CHaus.closed hcl
    have heq : (φ ⁻¹' {p} : Set (Pl L)) = {t : Pl L | placeCoordinate t ∈ {c | fold c = p.1}} := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, φ, F]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    haveI : TotallyDisconnectedSpace (φ ⁻¹' {p} : Set (Pl L)) := by
      rw [heq]; exact PlaceSpaceCohomologicalDimension.td hR hC hZ _ (fold_fin p.1)
    exact h0 _
  exact h2 T (Pl L) φ 2 0 hT exists_place_above₆
end

theorem stConnL (hC : PlacesCompactHausdorff) (hR : PlaceRestrictionContinuous)
    (hK : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StConnK K) : StConnL := by
  intro L _ _ hL
  obtain ⟨_, _, _⟩ := fnFld_alg L hL
  exact PlaceSpaceCohomologicalDimension.conn hC hR hK

theorem placeSpaceCohDimTwo_of_cohDim (Λ : Type) [CommRing Λ] (hC : PlacesCompactHausdorff) (hR : PlaceRestrictionContinuous)
    (hZ : ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
      [FiniteDimensional (RatFunc ℂ) K], StOpenZ K)
    (h0 : CohDimTotallyDisconnected Λ) (h1 : CohDimEuclideanSubspace Λ) (h2 : CohDimFibreBound Λ) : PlaceSpaceCohDimLETwo Λ := by
  intro L _ _ hL
  obtain ⟨_, _, _⟩ := fnFld_alg L hL
  exact PlaceSpaceCohomologicalDimension.cd2 Λ hC hR hZ h0 h1 h2
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace InverseAnalyticTaylor

theorem taylor (N : ℕ) : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 →
    ∃ (a : ℕ → ℂ) (K ε : ℝ), 0 < ε ∧ ∀ w : ℂ, ‖w‖ < ε →
      ‖g w - ∑ i ∈ Finset.range N, a i * w ^ i‖ ≤ K * ‖w‖ ^ N := by
  induction N with
  | zero =>
    intro g hg
    have h : ∀ᶠ w in 𝓝 (0 : ℂ), ‖g w‖ < ‖g 0‖ + 1 :=
      hg.continuousAt.norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨fun _ => 0, ‖g 0‖ + 1, ε, hε, fun w hw => ?_⟩
    simpa using (h (y := w) (by simpa using hw)).le
  | succ N ih =>
    intro g hg
    obtain ⟨p, hp⟩ := hg
    obtain ⟨a, K, ε, hε, h⟩ := ih (g := dslope g 0) ⟨_, hp.has_fpower_series_dslope_fslope⟩
    refine ⟨fun i => if i = 0 then g 0 else a (i - 1), K, ε, hε, fun w hw => ?_⟩
    have h1 := h w hw
    have h2 : g w = g 0 + w * dslope g 0 w := by
      have h0 := sub_smul_dslope g 0 w
      simp only [sub_zero, smul_eq_mul] at h0
      rw [h0]; ring
    have h3 : ∑ i ∈ Finset.range (N + 1), (if i = 0 then g 0 else a (i - 1)) * w ^ i
        = g 0 + w * ∑ i ∈ Finset.range N, a i * w ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [if_true, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        if_false, Nat.add_sub_cancel]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    calc ‖g w - (g 0 + w * ∑ i ∈ Finset.range N, a i * w ^ i)‖
        = ‖w‖ * ‖dslope g 0 w - ∑ i ∈ Finset.range N, a i * w ^ i‖ := by
          rw [← norm_mul]; congr 1; linear_combination h2
      _ ≤ ‖w‖ * (K * ‖w‖ ^ N) := by gcongr
      _ = K * ‖w‖ ^ (N + 1) := by ring

theorem inv_analytic {φ : ℂ → ℂ} {ρ : ℝ} (han : ∀ c : ℂ, ρ < ‖c‖ → AnalyticAt ℂ φ c)
    {k : ℕ} {C ρ' : ℝ} (hb : ∀ c : ℂ, ρ' ≤ ‖c‖ → ‖φ c‖ ≤ C * ‖c‖ ^ k) :
    AnalyticAt ℂ (fun w : ℂ => w ^ (k + 1) * φ w⁻¹) 0 := by
  set R : ℝ := max (max ρ ρ') 1 + 1 with hR
  have hR1 : 1 < R := by have := le_max_right (max ρ ρ') 1; linarith
  have hRρ : ρ < R := by
    have := le_max_left (max ρ ρ') 1; have := le_max_left ρ ρ'; linarith
  have hRρ' : ρ' < R := by
    have := le_max_left (max ρ ρ') 1; have := le_max_right ρ ρ'; linarith
  have hR0 : 0 < R := by linarith
  have hball : ∀ w : ℂ, w ≠ 0 → ‖w‖ < R⁻¹ → R < ‖w⁻¹‖ := by
    intro w hw hlt
    rw [norm_inv]
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    exact (lt_inv_comm₀ hw0 hR0).1 hlt
  have hnear : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < R⁻¹ := by
    have := Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 hR0)
    filter_upwards [this] with w hw
    simpa using hw
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with w hw hw0
    have hw0' : w ≠ 0 := hw0
    have h1 : DifferentiableAt ℂ φ w⁻¹ :=
      (han _ (hRρ.trans (hball w hw0' hw))).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ => φ w⁻¹) w :=
      DifferentiableAt.comp w h1 (differentiableAt_inv hw0')
    exact (differentiableAt_id.pow _).mul h2
  · have hb' : ∀ᶠ w : ℂ in 𝓝 0, ‖w ^ (k + 1) * φ w⁻¹‖ ≤ |C| * ‖w‖ := by
      filter_upwards [hnear] with w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      have hlarge := hball w hw0 hw
      have hbd := hb w⁻¹ (hRρ'.le.trans hlarge.le)
      have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [norm_mul, norm_pow]
      calc ‖w‖ ^ (k + 1) * ‖φ w⁻¹‖ ≤ ‖w‖ ^ (k + 1) * (C * ‖w⁻¹‖ ^ k) := by gcongr
        _ = C * ‖w‖ := by
          rw [norm_inv, inv_pow]; field_simp; ring
        _ ≤ |C| * ‖w‖ := by gcongr; exact le_abs_self C
    have hz : Tendsto (fun w : ℂ => |C| * ‖w‖) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun w : ℂ => |C| * ‖w‖) := by fun_prop
      simpa using this.tendsto 0
    have ht := squeeze_zero_norm' hb' hz
    rw [ContinuousAt, show ((0 : ℂ) ^ (k + 1) * φ 0⁻¹) = 0 by simp]
    exact ht

end InverseAnalyticTaylor

theorem phLaurI : LaurentTruncationInfinity := by
  rintro φ ρ han ⟨k, C, ρ', hb⟩ m
  obtain ⟨a, K, ε, hε, hT⟩ := InverseAnalyticTaylor.taylor (m + (k + 1)) (InverseAnalyticTaylor.inv_analytic han hb)
  set N := m + (k + 1) with hN
  refine ⟨m, ∑ i ∈ Finset.range N, Polynomial.C (a i) * Polynomial.X ^ (N - i), |K|,
    max 1 (max ρ' (2 / ε)), fun c hc => ?_⟩
  have hc1 : 1 ≤ ‖c‖ := (le_max_left _ _).trans hc
  have hc2 : 2 / ε ≤ ‖c‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc1; linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hw : ‖c⁻¹‖ < ε := by
    rw [norm_inv, inv_lt_comm₀ hcpos hε]
    have : ε⁻¹ < 2 / ε := by
      rw [div_eq_mul_inv]; have := inv_pos.2 hε; linarith
    linarith
  have hbd := hT c⁻¹ hw
  have heq : c ^ m * φ c - (∑ i ∈ Finset.range N, Polynomial.C (a i) * Polynomial.X ^ (N - i)).eval c
      = c ^ N * ((c⁻¹) ^ (k + 1) * φ c⁻¹⁻¹ - ∑ i ∈ Finset.range N, a i * c⁻¹ ^ i) := by
    rw [Polynomial.eval_finsetSum, mul_sub, Finset.mul_sum, inv_inv]
    congr 1
    · have h1 : c ^ (k + 1) * c⁻¹ ^ (k + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hc0, one_pow]
      rw [hN, pow_add]
      linear_combination (-(c ^ m * φ c)) * h1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := (Finset.mem_range.1 hi).le
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have : c ^ N = c ^ (N - i) * c ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [this, inv_pow]; field_simp
  rw [heq, norm_mul, norm_pow]
  have hmain : ‖c‖ ^ N * ‖(c⁻¹) ^ (k + 1) * φ c⁻¹⁻¹ - ∑ i ∈ Finset.range N, a i * c⁻¹ ^ i‖ ≤ |K| := by
    calc _ ≤ ‖c‖ ^ N * (K * ‖c⁻¹‖ ^ N) := by gcongr
      _ = K := by rw [norm_inv, inv_pow]; field_simp
      _ ≤ |K| := le_abs_self K
  gcongr

end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
theorem phLaurF : LaurentTruncationFinite := by
  intro φ c₀ hφ m
  obtain ⟨n, p, hp⟩ := hφ
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow (n + m)).bound
  refine ⟨n, ∑ k ∈ Finset.range (n + m),
    Polynomial.C (p.coeff k) * (Polynomial.X - Polynomial.C c₀) ^ k, C, ?_⟩
  have hT : Tendsto (fun c : ℂ => c - c₀) (𝓝[≠] c₀) (𝓝 0) := by
    have h : Tendsto (fun c : ℂ => c - c₀) (𝓝 c₀) (𝓝 (c₀ - c₀)) :=
      (continuous_id.sub continuous_const).tendsto c₀
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [hT.eventually hC] with c hc
  have e : c₀ + (c - c₀) = c := by ring
  have hs : p.partialSum (n + m) (c - c₀) = Polynomial.eval c (∑ k ∈ Finset.range (n + m),
      Polynomial.C (p.coeff k) * (Polynomial.X - Polynomial.C c₀) ^ k) := by
    simp only [FormalMultilinearSeries.partialSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  rw [e, hs] at hc
  simpa [smul_eq_mul, norm_pow] using hc
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
theorem phTriv : CocycleTrivialNearFibres := by
  intro X Y _ _ _ _ _ q hq hf ι _ M _ U z hz y
  obtain ⟨hUo, hcov, hlc, hcoc⟩ := hz
  choose c hc using hcov
  obtain ⟨W, hW, hdis⟩ := (hf y).t2_separation
  let V : X → Set X := fun x => W x ∩ U (c x)
  have hVo : ∀ x, IsOpen (V x) := fun x => (hW x).2.inter (hUo _)
  have hVx : ∀ x, x ∈ V x := fun x => ⟨(hW x).1, hc x⟩
  let A : Set X := ⋃ x ∈ q ⁻¹' {y}, V x
  have hAo : IsOpen A := isOpen_biUnion fun x _ => hVo x
  have hKc : IsClosed (q '' Aᶜ) := (hAo.isClosed_compl.isCompact.image hq).isClosed
  refine ⟨(q '' Aᶜ)ᶜ, hKc.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hxA, hxy⟩
    exact hxA (mem_biUnion (show x ∈ q ⁻¹' {y} from hxy) (hVx x))
  classical
  let p : X → X := fun t => if h : ∃ x ∈ q ⁻¹' {y}, t ∈ V x then h.choose else t
  have hp : ∀ x ∈ q ⁻¹' {y}, ∀ t ∈ V x, p t = x := by
    intro x hx t ht
    have h : ∃ x ∈ q ⁻¹' {y}, t ∈ V x := ⟨x, hx, ht⟩
    simp only [p, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    by_contra hne
    exact Set.disjoint_left.1 (hdis h1 hx hne) h2.1 ht.1
  have hA : ∀ t, q t ∈ (q '' Aᶜ)ᶜ → ∃ x ∈ q ⁻¹' {y}, t ∈ V x := by
    intro t ht
    by_contra h
    refine ht ⟨t, fun hm => h ?_, rfl⟩
    obtain ⟨x, hx, htx⟩ := mem_iUnion₂.1 hm
    exact ⟨x, hx, htx⟩
  refine ⟨fun i t => z i (c (p t)) t, ?_, ?_⟩
  · rintro i t ⟨htB, hti⟩
    obtain ⟨x, hx, htx⟩ := hA t htB
    filter_upwards [hlc i (c x) t ⟨hti, htx.2⟩, (hVo x).mem_nhds htx] with s hs hsV
    simp only [hp x hx s hsV, hp x hx t htx, hs]
  · intro i j t htB hi hj
    obtain ⟨x, hx, htx⟩ := hA t htB
    simp only [hp x hx t htx]
    rw [← hcoc i j (c x) t hi hj htx.2]
    abel
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace LocallyConstantGluing
section loc
variable {X : Type} [TopologicalSpace X] {d : ℕ}
theorem exists_sep (hd : 0 < d) (p : ZMod d → ℂ) (hp : Function.Injective p) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x y, ‖p x - p y‖ < 3 * ε → x = y := by
  have : NeZero d := ⟨hd.ne'⟩
  classical
  let g : ZMod d × ZMod d → ℝ := fun q => if q.1 = q.2 then 1 else ‖p q.1 - p q.2‖
  obtain ⟨q, hq⟩ := Finite.exists_min g
  have hg : 0 < g q := by
    by_cases h : q.1 = q.2
    · simp [g, h]
    · simp only [g, if_neg h]; exact norm_pos_iff.2 (sub_ne_zero.2 fun e => h (hp e))
  refine ⟨min (g q / 3) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _, fun x y hxy => ?_⟩
  by_contra hne
  have h1 := hq (x, y)
  simp only [g, if_neg (show (x, y).1 ≠ (x, y).2 from hne)] at h1
  have h2 : 3 * min (g q / 3) (1 / 2) ≤ g q := by
    have := min_le_left (g q / 3) (1 / 2); linarith
  exact absurd (hxy.trans_le h2) (not_lt.2 h1)
theorem exists_loc {Gd : Set X} (hG : Dense Gd) [NeZero d] (t₀ : X) {v : X → OnePoint ℂ} (hv : Continuous v)
    {ε : ℝ} (hε : 0 < ε) {p : ZMod d → ℂ} (hp : ∀ x y, ‖p x - p y‖ < 3 * ε → x = y) {R : X → ZMod d → Prop}
    (h : ∀ᶠ t in 𝓝 t₀, t ∈ Gd → ∃ k, R t k ∧ ∃ c : ℂ, v t = c ∧ ‖p k - c‖ ≤ ε) :
    ∃ k, ∀ᶠ t in 𝓝 t₀, t ∈ Gd → R t k := by
  let B : Set ℂ := ⋃ k : ZMod d, Metric.closedBall (p k) ε
  have hB : IsCompact B := isCompact_iUnion fun k => isCompact_closedBall _ _
  have hC : IsClosed ((fun c : ℂ => (c : OnePoint ℂ)) '' B) :=
    (hB.image OnePoint.continuous_coe).isClosed
  have hfr : ∃ᶠ t in 𝓝 t₀, t ∈ Gd := mem_closure_iff_frequently.1 (hG t₀)
  have hmem : v t₀ ∈ (fun c : ℂ => (c : OnePoint ℂ)) '' B := by
    refine hC.mem_of_frequently_of_tendsto ((hfr.and_eventually h).mono ?_) (hv.tendsto t₀)
    rintro t ⟨htG, ht⟩
    obtain ⟨k, -, c, hc, hk⟩ := ht htG
    refine ⟨c, mem_iUnion.2 ⟨k, ?_⟩, hc.symm⟩
    rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  obtain ⟨c₀, hc₀, hvc⟩ := hmem
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hc₀
  have hop : IsOpen ((fun c : ℂ => (c : OnePoint ℂ)) '' Metric.ball c₀ ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hnear : ∀ᶠ t in 𝓝 t₀, v t ∈ (fun c : ℂ => (c : OnePoint ℂ)) '' Metric.ball c₀ ε :=
    hv.continuousAt.eventually (hop.mem_nhds ⟨c₀, Metric.mem_ball_self hε, hvc⟩)
  refine ⟨k₀, (h.and hnear).mono ?_⟩
  rintro t ⟨ht, c', hc', hvt⟩ htG
  obtain ⟨k, hR, c, hc, hk⟩ := ht htG
  have hcc : c' = c := OnePoint.coe_injective (hvt.trans hc)
  subst hcc
  have h1 : ‖c' - c₀‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hc'
  have h2 : ‖c₀ - p k₀‖ ≤ ε := by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hk₀
  have h3 : ‖p k - p k₀‖ < 3 * ε := by
    have : p k - p k₀ = (p k - c') + (c' - c₀) + (c₀ - p k₀) := by ring
    rw [this]
    exact (norm_add₃_le).trans_lt (by linarith)
  rwa [← hp _ _ h3]
theorem exists_exp {M : Type} [Zero M] {Gd : Set X} (hG : Dense Gd) {W : Set X} (hW : IsOpen W) {R : X → M → Prop}
    (hu : ∀ t ∈ Gd, t ∈ W → ∀ k k', R t k → R t k' → k = k')
    (hloc : ∀ t₀ ∈ W, ∃ k, ∀ᶠ t in 𝓝 t₀, t ∈ Gd → R t k) :
    ∃ B : X → M, LcOn W B ∧ ∀ t ∈ W, t ∈ Gd → R t (B t) := by
  classical
  let B : X → M := fun t => if h : t ∈ W then (hloc t h).choose else 0
  have hB : ∀ t (h : t ∈ W), ∀ᶠ s in 𝓝 t, s ∈ Gd → R s (B t) := fun t h => by
    simp only [B, dif_pos h]; exact (hloc t h).choose_spec
  refine ⟨B, fun x hx => ?_, fun t ht htG => (hB t ht).self_of_nhds htG⟩
  filter_upwards [eventually_eventually_nhds.2 (hB x hx), hW.mem_nhds hx] with y hy hyW
  have hfr : ∃ᶠ t in 𝓝 y, t ∈ Gd := mem_closure_iff_frequently.1 (hG y)
  obtain ⟨t, htG, h1, h2, h3⟩ := (hfr.and_eventually ((hB y hyW).and (hy.and (hW.mem_nhds hyW)))).exists
  exact hu t htG h3 _ _ (h1 htG) (h2 htG)
end loc
section glue
variable {X T ι Ω M : Type} [TopologicalSpace X] [TopologicalSpace T] [AddCommGroup M]
omit [AddCommGroup M] in
theorem lc_comp {φ : X → T} (hφ : Continuous φ) {O : Set T} {f : T → M} (h : LcOn O f) :
    LcOn (φ ⁻¹' O) (fun t => f (φ t)) := fun x hx => hφ.continuousAt.eventually (h (φ x) hx)
theorem glue {φ : X → T} (hφ : Continuous φ) {Gd : Set X} (hG : Dense Gd) {U : ι → Set T} (hU : ∀ i, IsOpen (U i))
    {O : Ω → Set T} (hO : ∀ a, IsOpen (O a)) (hc : ∀ t, ∃ a, t ∈ O a) {e : Ω → ι → T → M}
    (he : ∀ a i, LcOn (O a ∩ U i) (e a i)) {z : ι → ι → T → M}
    (hz : ∀ a i j t, t ∈ O a → t ∈ U i → t ∈ U j → z i j t = e a i t - e a j t)
    {B : Ω → X → M} (hB : ∀ a, LcOn (φ ⁻¹' O a) (B a))
    (hr : ∀ a b i t, t ∈ Gd → φ t ∈ O a → φ t ∈ O b → φ t ∈ U i → B a t - B b t = e a i (φ t) - e b i (φ t)) :
    ∃ b : ι → X → M, (∀ i, LcOn (φ ⁻¹' U i) (b i)) ∧
      ∀ i j t, φ t ∈ U i → φ t ∈ U j → z i j (φ t) = b i t - b j t := by
  have hopen : ∀ (A : Set T), IsOpen A → ∀ t, φ t ∈ A → ∀ᶠ s in 𝓝 t, φ s ∈ A := fun A hA t ht =>
    hφ.continuousAt.eventually (hA.mem_nhds ht)
  have hr' : ∀ a b i t, φ t ∈ O a → φ t ∈ O b → φ t ∈ U i → B a t - B b t = e a i (φ t) - e b i (φ t) := by
    intro a b i t ha hb hi
    have hfr : ∃ᶠ s in 𝓝 t, s ∈ Gd := mem_closure_iff_frequently.1 (hG t)
    obtain ⟨s, hsG, ⟨ha', hb', hi'⟩, h1, h2, h3, h4⟩ := (hfr.and_eventually
      (((hopen _ (hO a) t ha).and ((hopen _ (hO b) t hb).and (hopen _ (hU i) t hi))).and
      ((hB a t ha).and ((hB b t hb).and ((lc_comp hφ (he a i) t ⟨ha, hi⟩).and
        (lc_comp hφ (he b i) t ⟨hb, hi⟩)))))).exists
    have := hr a b i s hsG ha' hb' hi'
    have h3' : e a i (φ s) = e a i (φ t) := h3
    have h4' : e b i (φ s) = e b i (φ t) := h4
    rwa [h1, h2, h3', h4'] at this
  let α : X → Ω := fun t => (hc (φ t)).choose
  have hα : ∀ t, φ t ∈ O (α t) := fun t => (hc (φ t)).choose_spec
  have hb : ∀ a i t, φ t ∈ O a → φ t ∈ U i → e (α t) i (φ t) - B (α t) t = e a i (φ t) - B a t := by
    intro a i t ha hi
    have := hr' (α t) a i t (hα t) ha hi
    rw [sub_eq_sub_iff_sub_eq_sub, this]
  refine ⟨fun i t => e (α t) i (φ t) - B (α t) t, fun i t₀ h₀ => ?_, fun i j t hi hj => ?_⟩
  · filter_upwards [hopen _ (hO (α t₀)) t₀ (hα t₀), hopen _ (hU i) t₀ h₀, hB (α t₀) t₀ (hα t₀),
      lc_comp hφ (he (α t₀) i) t₀ ⟨hα t₀, h₀⟩] with s h1 h2 h3 h4
    have h4' : e (α t₀) i (φ s) = e (α t₀) i (φ t₀) := h4
    show e (α s) i (φ s) - B (α s) s = _
    rw [hb _ i s h1 h2, h3, h4']
  · rw [hz (α t) i j _ (hα t) hi hj]; exact (sub_sub_sub_cancel_right _ _ _).symm
end glue
end LocallyConstantGluing
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace NearbyRootSelection
section val
variable {L : Type} [Field L] [Algebra ℂ L]
theorem root_fin (t : Pl L) {h g : L} {d : ℕ} (hd : 0 < d) (hh : h ^ d = g) (hg : g ≠ 0)
    (hv : t.val g ≠ OnePoint.infty) : t.val h ≠ OnePoint.infty := by
  intro hi
  have h0 : h ≠ 0 := by rintro rfl; rw [zero_pow hd.ne'] at hh; exact hg hh.symm
  have h1 : t.val h⁻¹ = ((0 : ℂ) : OnePoint ℂ) := by rw [PlaceValueArithmetic₂.val_inv t h0, hi]; rfl
  have h2 := PlaceValueArithmetic₂.val_pow t h1 d
  rw [inv_pow, hh, zero_pow hd.ne'] at h2
  exact hv (PlaceValueArithmetic₂.val_inv_infty t hg h2)
theorem near_root (t : Pl L) {h g A : L} {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hh : h ^ d = g) (hv : t.val h ≠ OnePoint.infty) (hg : t.cv g ≠ 0) {f : ℂ} (hf : f ^ d = t.cv g)
    (hA : ‖f - t.cv A‖ ^ d ≤ ε ^ d * ‖t.cv g‖) :
    ∃ k : ZMod d, f = rootUnity d ^ k.val * t.cv h ∧ ∃ c : ℂ, t.val (A * h⁻¹) = c ∧ ‖rootUnity d ^ k.val - c‖ ≤ ε := by
  have : NeZero d := ⟨hd.ne'⟩
  have hx := PlaceValueArithmetic₂.val_of_ne hv
  have hcg : t.cv g = t.cv h ^ d := by rw [← hh]; exact PlaceValueArithmetic₂.cv_eq_of_val_eq (PlaceValueArithmetic₂.val_pow t hx d)
  have hx0 : t.cv h ≠ 0 := by
    intro e; rw [hcg, e, zero_pow hd.ne'] at hg; exact hg rfl
  have h1 : (f / t.cv h) ^ d = 1 := by rw [div_pow, hf, hcg, div_self (pow_ne_zero _ hx0)]
  obtain ⟨i, hi, hi'⟩ := (RootOfUnityTransitionFunction.rootUnity_isPrimitiveRoot hd).eq_pow_of_pow_eq_one h1
  have hval : ((i : ZMod d)).val = i := ZMod.val_cast_of_lt hi
  have hpos : 0 < ‖t.cv g‖ := norm_pos_iff.2 hg
  have hfn : ‖f‖ ^ d = ‖t.cv g‖ := by rw [← norm_pow, hf]
  have hAf : t.val A ≠ OnePoint.infty := by
    intro e
    have h0 : t.cv A = 0 := by simp [Pl.cv, e]
    rw [h0, sub_zero, hfn] at hA
    have : ε ^ d < 1 := pow_lt_one₀ hε.le hε1 hd.ne'
    nlinarith
  have hAv := PlaceValueArithmetic₂.val_of_ne hAf
  refine ⟨(i : ZMod d), ?_, t.cv A * (t.cv h)⁻¹, PlaceValueArithmetic₂.val_mul t hAv (PlaceValueArithmetic₂.val_inv' t hx hx0), ?_⟩
  · rw [hval, hi', div_mul_cancel₀ _ hx0]
  · rw [hval, hi']
    have h2 : ‖f - t.cv A‖ ≤ ε * ‖t.cv h‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hd.ne').1 ?_
      rw [hcg, norm_pow] at hA; rw [mul_pow]; exact hA
    have h3 : f / t.cv h - t.cv A * (t.cv h)⁻¹ = (f - t.cv A) * (t.cv h)⁻¹ := by ring
    rw [h3, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_le_iff₀ (norm_pos_iff.2 hx0)).2 h2
end val
end NearbyRootSelection
open NearbyRootSelection LocallyConstantGluing in
theorem phGlue : KummerDataGivesCoboundary := by
  intro L _ _ _ _ K hal hden d hd hK ι _ U z hz
  obtain ⟨Ω, _, O, e, F, G, S, hOo, hOc, he, hze, hG0, hGv, hFd, hFF, hA⟩ := hK ι U z hz
  have : NeZero d := ⟨hd.ne'⟩
  have hφ : Continuous (Pl.res : Pl L → Pl K) :=
    Continuous.subtype_mk (continuous_pi fun a => PlaceValueArithmetic₂.continuous_val (algebraMap K L a)) _
  obtain ⟨ε, hε, hε2, hsep⟩ := exists_sep hd (fun k : ZMod d => rootUnity d ^ k.val) fun x y h => RootOfUnityTransitionFunction.rootUnity_pow_val_inj hd h
  have hε1 : ε < 1 := by linarith
  obtain ⟨h, hh⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L G) hd
  have hg0 : algebraMap K L G ≠ 0 := (map_ne_zero _).2 hG0
  have hGd := hden S
  set Gd : Set (Pl L) := {t : Pl L | ∃ c : ℂ, c ∉ S ∧ t.z = (c : OnePoint ℂ)} with hGdef
  have hgood : ∀ t ∈ Gd, t.val h ≠ OnePoint.infty ∧ t.cv (algebraMap K L G) ≠ 0 := by
    rintro t ⟨c, hc, htz⟩
    have := hGv (Pl.res t) c hc htz
    exact ⟨root_fin t hd hh hg0 this.1, this.2⟩
  have hh0 : ∀ t ∈ Gd, t.cv h ≠ 0 := by
    intro t ht e0
    obtain ⟨h1, h2⟩ := hgood t ht
    have hcg : t.cv (algebraMap K L G) = t.cv h ^ d := by
      rw [← hh]; exact PlaceValueArithmetic₂.cv_eq_of_val_eq (PlaceValueArithmetic₂.val_pow t (PlaceValueArithmetic₂.val_of_ne h1) d)
    rw [hcg, e0, zero_pow hd.ne'] at h2; exact h2 rfl
  let R : Ω → Pl L → ZMod d → Prop := fun a t k => F a (Pl.res t) = rootUnity d ^ k.val * t.cv h
  have hex : ∀ a, ∃ B : Pl L → ZMod d, LcOn ((Pl.res : Pl L → Pl K) ⁻¹' O a) B ∧
      ∀ t ∈ (Pl.res : Pl L → Pl K) ⁻¹' O a, t ∈ Gd → R a t (B t) := by
    intro a
    refine exists_exp hGd ((hOo a).preimage hφ) ?_ ?_
    · intro t ht _ k k' h1 h2
      have h3 : rootUnity d ^ k.val * t.cv h = rootUnity d ^ k'.val * t.cv h := h1.symm.trans h2
      exact RootOfUnityTransitionFunction.rootUnity_pow_val_inj hd (mul_right_cancel₀ (hh0 t ht) h3)
    · intro t₀ ht₀
      obtain ⟨A, hAe⟩ := hA a _ ht₀ (ε ^ d) (by positivity)
      refine exists_loc hGd t₀ (PlaceValueArithmetic₂.continuous_val (algebraMap K L A * h⁻¹)) hε
        (p := fun k : ZMod d => rootUnity d ^ k.val) hsep ?_
      filter_upwards [hφ.continuousAt.eventually hAe, ((hOo a).preimage hφ).mem_nhds ht₀] with t h1 h2 ht
      obtain ⟨c, hc, htz⟩ := id ht
      obtain ⟨g1, g2⟩ := hgood t ht
      exact near_root t hd hε hε1 hh g1 g2 (hFd a (Pl.res t) c hc htz h2) (h1 c hc htz)
  choose B hB1 hB2 using hex
  refine glue hφ hGd hz.1 hOo hOc he hze hB1 ?_
  intro a b i t ht ha hb hi
  obtain ⟨c, hc, htz⟩ := id ht
  have h1 : F a (Pl.res t) = _ := hB2 a t ha ht
  have h2 : F b (Pl.res t) = _ := hB2 b t hb ht
  have h3 := hFF a b i (Pl.res t) c hc htz ha hb hi
  rw [h1, h2, ← mul_assoc, ← RootOfUnityTransitionFunction.rootUnity_pow_val_add hd] at h3
  rw [sub_eq_iff_eq_add]
  exact RootOfUnityTransitionFunction.rootUnity_pow_val_inj hd (mul_right_cancel₀ (hh0 t ht) h3)
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace SphereOpenAvoidsFiniteSet
theorem exists_coe {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hne : W.Nonempty) (S : Finset ℂ) :
    ∃ c : ℂ, c ∉ S ∧ (c : OnePoint ℂ) ∈ W := by
  have hfin : (insert OnePoint.infty ((fun c : ℂ => (c : OnePoint ℂ)) '' (S : Set ℂ))).Finite :=
    (S.finite_toSet.image _).insert _
  obtain ⟨x, hxW, hx⟩ := (dense_univ.sdiff_finite hfin).inter_open_nonempty W hW hne
  induction x using OnePoint.rec with
  | infty => exact absurd (mem_insert _ _) hx.2
  | coe c =>
    refine ⟨c, fun hc => hx.2 (mem_insert_of_mem _ ⟨c, hc, rfl⟩), hxW⟩
end SphereOpenAvoidsFiniteSet
theorem phDense : PlacesOffFiniteSetDense := by
  intro hZ hR L _ _ _ _ hal S
  rw [dense_iff_inter_open]
  rintro O hO ⟨t₀, ht₀⟩
  obtain ⟨u, hu, huO⟩ := mem_nhds_subtype _ _ _ |>.1 (hO.mem_nhds ht₀)
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨I, hI, W, hW, hWu⟩ := hu
  have hIf : Finite I := hI.to_subtype
  let K : IntermediateField (RatFunc ℂ) L := IntermediateField.adjoin (RatFunc ℂ) I
  have hfd : FiniteDimensional (RatFunc ℂ) K :=
    IntermediateField.finiteDimensional_adjoin (S := I) (fun x _ => (hal.isAlgebraic x).isIntegral)
  let ι : I → K := fun a => ⟨a.1, IntermediateField.subset_adjoin _ _ a.2⟩
  let V : Set (Pl K) := ⋂ a : I, {s | s.1 (ι a) ∈ interior (W a.1)}
  have hV : IsOpen V := isOpen_iInter_of_finite fun a =>
    isOpen_interior.preimage ((continuous_apply (ι a)).comp continuous_subtype_val)
  have hres : (Pl.res t₀ : Pl K) ∈ V := mem_iInter.2 fun a => mem_interior_iff_mem_nhds.2 (hW a.1)
  have hopen := (hZ K).1 V hV
  obtain ⟨c, hcS, s, hsV, hsz⟩ := SphereOpenAvoidsFiniteSet.exists_coe hopen ⟨_, Pl.res t₀, hres, rfl⟩ S
  have hKL : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := RatFunc ℂ) K
  obtain ⟨t, rfl⟩ := (hR K L).2 inferInstance s
  refine ⟨t, huO (hWu fun a ha => interior_subset (mem_iInter.1 hsV ⟨a, ha⟩)), c, hcS, ?_⟩
  exact hsz
end UniformisedCohomology
end
end
section
open Topology Filter Set
noncomputable section
namespace UniformisedCohomology
namespace FiniteCoefficientReduction
variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
theorem fin_image {Y : Type} {C O : Set T} {f : T → Y} (hC : IsCompact C) (hO : C ⊆ O) (h : LcOn O f) :
    (f '' C).Finite := by
  refine hC.induction_on (p := fun s => (f '' s).Finite) (by simp)
    (fun s t hst ht => ht.subset (image_mono hst))
    (fun s t hs ht => by rw [image_union]; exact hs.union ht) ?_
  intro x hx
  refine ⟨{y | f y = f x}, mem_nhdsWithin_of_mem_nhds (h x (hO hx)), (finite_singleton (f x)).subset ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy
theorem cocyclesBecomeCoboundaries_of_split {φ : T' → T} {M : Type} [AddCommGroup M] {κ : Type} [Fintype κ] (A : κ → Type)
    [∀ c, AddCommGroup (A c)] (π : ∀ c, M →+ A c) (s : ∀ c, A c →+ M) (hs : ∀ m, ∑ c, s c (π c m) = m)
    (h : ∀ c, CocyclesBecomeCoboundaries φ (A c)) : CocyclesBecomeCoboundaries φ M := by
  intro ι _ U z hz
  obtain ⟨ho, hc, hl, hk⟩ := hz
  have key : ∀ c, IsCoc U (fun i j t => π c (z i j t)) := fun c =>
    ⟨ho, hc, fun i j x hx => (hl i j x hx).mono fun y hy => by simp only [hy],
      fun i j k t a b d => by rw [← map_add, hk i j k t a b d]⟩
  choose b hb1 hb2 using fun c => h c ι U _ (key c)
  refine ⟨fun i t => ∑ c, s c (b c i t), fun i x hx => ?_, fun i j t hi hj => ?_⟩
  · have : ∀ᶠ y in 𝓝 x, ∀ c, b c i y = b c i x := eventually_all.2 fun c => hb1 c i x hx
    exact this.mono fun y hy => by simp only [hy]
  · rw [← Finset.sum_sub_distrib, ← hs (z i j (φ t))]
    exact Finset.sum_congr rfl fun c _ => by rw [hb2 c i j t hi hj, map_sub]
theorem cocyclesBecomeCoboundaries_of_finite {φ : T' → T} {n : ℕ} (h : ∀ d, d ∣ n → CocyclesBecomeCoboundaries φ (ZMod d)) (M : Type) [AddCommGroup M]
    [Finite M] (hM : ∀ m : M, n • m = 0) : CocyclesBecomeCoboundaries φ M := by
  obtain ⟨κ, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite M
  classical
  have hd : ∀ c, p c ^ e c ∣ n := fun c => by
    have h1 := hM (f.symm (DirectSum.of (fun c => ZMod (p c ^ e c)) c 1))
    rw [← map_nsmul, ← map_nsmul] at h1
    have h2 : DirectSum.of (fun c => ZMod (p c ^ e c)) c (n • 1) = 0 := by
      simpa using h1
    have h3 : n • (1 : ZMod (p c ^ e c)) = 0 :=
      DirectSum.of_injective (β := fun c => ZMod (p c ^ e c)) c (by rw [h2, map_zero])
    rw [nsmul_one] at h3
    exact (ZMod.natCast_eq_zero_iff _ _).1 h3
  refine cocyclesBecomeCoboundaries_of_split (fun c => ZMod (p c ^ e c))
    (fun c => (DFinsupp.evalAddMonoidHom c).comp f.toAddMonoidHom)
    (fun c => f.symm.toAddMonoidHom.comp (DirectSum.of (fun c => ZMod (p c ^ e c)) c))
    (fun m => ?_) (fun c => h _ (hd c))
  apply f.injective
  simp only [AddMonoidHom.comp_apply, map_sum]
  simp
  exact DirectSum.sum_univ_of (f m)
end FiniteCoefficientReduction
open FiniteCoefficientReduction in
theorem phRedM : CyclicToTorsionCoefficients := by
  intro T T' _ _ _ φ n hn h M _ hM ι _ U z hz
  obtain ⟨ho, hc, hl, hk⟩ := hz
  have hU : ⋃ i, U i = univ := eq_univ_of_forall fun t => mem_iUnion.2 (hc t)
  obtain ⟨W, hW, hWo, hWc⟩ := exists_iUnion_eq_closure_subset ho (fun x => toFinite _) hU
  have hWU : ∀ i, W i ⊆ U i := fun i => subset_closure.trans (hWc i)
  have hF : (⋃ i, ⋃ j, z i j '' (closure (W i) ∩ closure (W j))).Finite :=
    finite_iUnion fun i => finite_iUnion fun j =>
      fin_image (isClosed_closure.inter isClosed_closure).isCompact
        (inter_subset_inter (hWc i) (hWc j)) (hl i j)
  set M₀ : AddSubgroup M := AddSubgroup.closure (⋃ i, ⋃ j, z i j '' (closure (W i) ∩ closure (W j))) with hM₀
  have hfg : AddSubgroup.FG M₀ := (AddSubgroup.fg_iff _).2 ⟨_, rfl, hF⟩
  have : AddGroup.FG M₀ := (AddGroup.fg_iff_addSubgroup_fg _).2 hfg
  have htor : IsAddTorsion M₀ := fun m =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, Subtype.ext (hM m)⟩
  have : Finite M₀ := AddCommGroup.finite_of_fg_isAddTorsion M₀ htor
  have hmem : ∀ i j t, t ∈ W i → t ∈ W j → z i j t ∈ M₀ := fun i j t hi hj =>
    AddSubgroup.subset_closure (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j,
      ⟨t, ⟨subset_closure hi, subset_closure hj⟩, rfl⟩⟩⟩)
  classical
  let z₀ : ι → ι → T → M₀ := fun i j t => if h : z i j t ∈ M₀ then ⟨_, h⟩ else 0
  have hz₀ : ∀ i j t, t ∈ W i → t ∈ W j → (z₀ i j t : M) = z i j t := fun i j t hi hj => by
    simp only [z₀, dif_pos (hmem i j t hi hj)]
  have hcoc : IsCoc W z₀ := by
    refine ⟨hWo, fun t => mem_iUnion.1 (hW ▸ mem_univ t), fun i j x hx => ?_, fun i j k t hi hj hk' => ?_⟩
    · have h1 := hl i j x ⟨hWU i hx.1, hWU j hx.2⟩
      have h2 : ∀ᶠ y in 𝓝 x, y ∈ W i ∩ W j := ((hWo i).inter (hWo j)).mem_nhds hx
      filter_upwards [h1, h2] with y hy1 hy2
      apply Subtype.ext
      rw [hz₀ i j y hy2.1 hy2.2, hz₀ i j x hx.1 hx.2, hy1]
    · apply Subtype.ext
      rw [AddSubgroup.coe_add, hz₀ i j t hi hj, hz₀ j k t hj hk', hz₀ i k t hi hk']
      exact hk i j k t (hWU i hi) (hWU j hj) (hWU k hk')
  obtain ⟨b, hb1, hb2⟩ := cocyclesBecomeCoboundaries_of_finite h M₀ (fun m => Subtype.ext (hM m)) ι W z₀ hcoc
  have hbz : ∀ i j t, φ t ∈ W i → φ t ∈ W j → z i j (φ t) = (b i t : M) - (b j t : M) := fun i j t hi hj => by
    rw [← hz₀ i j _ hi hj, hb2 i j t hi hj, AddSubgroup.coe_sub]
  have hex : ∀ t, ∃ k, t ∈ W k := fun t => mem_iUnion.1 (hW ▸ mem_univ t)
  choose k hkW using hex
  have hindep : ∀ i l t, φ t ∈ U i → φ t ∈ W l →
      z i (k (φ t)) (φ t) + (b (k (φ t)) t : M) = z i l (φ t) + (b l t : M) := fun i l t hi hl' => by
    have h1 := hk i (k (φ t)) l (φ t) hi (hWU _ (hkW _)) (hWU l hl')
    rw [← h1, hbz _ l t (hkW _) hl']
    abel
  refine ⟨fun i t => z i (k (φ t)) (φ t) + (b (k (φ t)) t : M), fun i x hx => ?_, fun i j t hi hj => ?_⟩
  · have hcont : ContinuousAt φ x := φ.continuous.continuousAt
    have hxW := hkW (φ x)
    have hx' : φ x ∈ U i := hx
    have h1 : ∀ᶠ y in 𝓝 x, φ y ∈ U i := hcont.eventually ((ho i).mem_nhds hx')
    have h2 : ∀ᶠ y in 𝓝 x, φ y ∈ W (k (φ x)) := hcont.eventually ((hWo _).mem_nhds hxW)
    have h3 : ∀ᶠ y in 𝓝 x, z i (k (φ x)) (φ y) = z i (k (φ x)) (φ x) :=
      hcont.eventually (hl i (k (φ x)) (φ x) ⟨hx', hWU _ hxW⟩)
    have h4 := hb1 (k (φ x)) x hxW
    filter_upwards [h1, h2, h3, h4] with y e1 e2 e3 e4
    rw [hindep i (k (φ x)) y e1 e2, e3, e4]
  · have h1 := hk i j (k (φ t)) (φ t) hi hj (hWU _ (hkW _))
    beta_reduce
    rw [← h1]
    abel
end UniformisedCohomology
end
end
section
open Topology Filter Set CategoryTheory EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace LocallyConstantOnOpen
variable {X Y : Type} [TopologicalSpace X]

theorem lcOn_of {O : Set X} {f : X → Y} (hO : IsOpen O) (h : IsLocallyConstant fun t : O => f t) : LcOn O f := by
  intro x hx
  have h2 : 𝓝 x = map Subtype.val (𝓝 (⟨x, hx⟩ : O)) := (hO.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨x, hx⟩ : O)).symm
  rw [h2, eventually_map]
  exact h.eventually_eq ⟨x, hx⟩

theorem lc_of {O : Set X} {f : X → Y} (h : LcOn O f) : IsLocallyConstant fun t : O => f t :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    (continuous_subtype_val.tendsto t).eventually (h t t.2)
end LocallyConstantOnOpen

theorem phTop (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] : PlaceH1FiniteLevelReduction Λ n := by
  intro hCO hH1 hC hR hRed hD L _ _ hL M
  obtain ⟨_, _, hA⟩ := fnFld_alg L hL
  have := hC L
  have : ∀ E : Lvl L, CHaus (Pl E.1) := fun E => hC E.1
  refine ⟨fun a b => ?_⟩
  have key : ∀ c : EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions (Pl L))).obj ((cst Λ _).obj M)) 1, c = 0 := by
    intro c
    obtain ⟨E, c', rfl⟩ := hCO (Pl L) (Lvl L) (fun E => Pl E.1) (lπ hR) (fun E E' h => lρ E E' h)
      (lπ_surj hR) (fun E E' h => lρ_comp hR E E' h) (lπ_sep hR) M 1 c
    obtain ⟨ι, _, U, z, hU, hcov, hlc, hco, hcr⟩ := hH1 (Pl E.1) M c'
    have hz : IsCoc U z := ⟨hU, hcov, fun i j => LocallyConstantOnOpen.lcOn_of ((hU i).inter (hU j)) (hlc i j), hco⟩
    have hM : ∀ m : M, n • m = 0 := fun m => by
      rw [← Nat.cast_smul_eq_nsmul Λ n m, Tor.tor (Λ := Λ), zero_smul]
    obtain ⟨b, hb, hbz⟩ := hRed (Pl E.1) (Pl L) (lπ hR E) n (Tor.ne Λ)
      (fun d hd => hD L hL.1 hA E.1 E.2 d hd) M hM ι U z hz
    exact hcr (Pl L) (lπ hR E) b (fun i => LocallyConstantOnOpen.lc_of (hb i)) hbz
  rw [key a, key b]
end UniformisedCohomology
end
end
