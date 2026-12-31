import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.FibreRecurrence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.ConcaveApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild

open Filter Topology NumberField Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Hecke (Good)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Bound.Flat (Values)
open Summit.Boundary (Covers)
open Short (Contracts)

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {B E V W : P → ℝ} {π : P → P} {δ : ℝ}

variable (X) in
theorem polars_over (cv : IsConvex W) : ∀ᶠ U in polars P, ∃ R ≥ (1 : ℝ), ∀ ⦃Φ⦄, IsConvex Φ → ∀ ⦃p : Sheaves P → Prop⦄, (∀ᶠ T in theories P d, R • T.H - (W + Φ) ∈ T.Nef → p T) →
    ∀ᶠ H in polars P, IsConvex (H.1 - (U.1 + Φ)) → ∀ (Y : X.Over) (V : Values), p ((Y.all.cox H).sheaves (Y.all.regular H) V.R) := by
  refine (polars_mem (Space.mem_div (Y := convex P) cv)).mono fun U ⟨c, dom⟩ => ⟨c ⊔ 1, le_sup_right, fun Φ cΦ p k => ?_⟩
  filter_upwards [polars_mem (Space.mem_div (Y := convex P) (Divisors.add_mem cv cΦ)), polars_all k X] with H m k above Y V
  refine k Y V ⟨(c ⊔ 1 : ℝ) • (Y.all.axes H).h - ⟨W + Φ, m⟩, ?_, rfl⟩
  change (c ⊔ 1 : ℝ) • H.1 - (W + Φ) ∈ (convex P).Convex
  convert add_mem (add_mem (add_mem dom.2 ((convex P).Convex.smul_mem (sub_nonneg.2 (le_max_left c 1)) U.2)) ((convex P).Convex.smul_mem (zero_le_one.trans (le_max_right c 1)) above))
    ((convex P).Convex.smul_mem (sub_nonneg.2 (le_max_right c 1)) cΦ) using 1
  module

omit [NeZero d] in
theorem exists_covers (inscribes : X.NearlyContainsPolytopes) (pulls : Exact.Pulls π) (less : ∀ p, X.weak (π p) ≤ X.weak p) (div : E ∈ (convex P).Div) (cv : IsConvex V ∧ 0 ≤ V) (neg : X.Negligible B V)
    (pos : 0 < δ) : ∃ S, Covers X B ((E ∘ π) + V) (δ + δ) S ∧ ∀ u ∈ S, ∃ C ≤ E, IsConvex (-C) ∧ (C - δ • majorant) ∘ π ⊔ 0 = u := by
  obtain ⟨s, each, cover⟩ := Short.exists_concave inscribes div pos
  have all := List.forall_mem_map (l := s.toList) (f := fun C => (C - δ • majorant) ∘ π ⊔ 0) (P := (0 ≤ ·)) |>.2 fun _ _ => le_sup_right
  refine ⟨s.toList.map fun C => (C - δ • majorant) ∘ π ⊔ 0, ⟨List.forall_mem_map.2 fun C m => ⟨le_sup_right, Space.sup_div (Y := convex P) (pulls.div (sub_mem
    (neg_mem_iff.1 (Space.mem_div (Y := convex P) (each C (Finset.mem_toList.1 m)).1)) (Submodule.smul_mem _ _ (Space.mem_div (Y := convex P) Divisors.majorant_mem)))) (zero_mem _)⟩,
    V, Space.mem_div (Y := convex P) cv.1, cv.2, neg, fun p => ?_⟩, List.forall_mem_map.2 fun C m => have k := each C (Finset.mem_toList.1 m); ⟨C, k.2, k.1, rfl⟩⟩
  obtain ⟨C, m, near⟩ := cover (π p)
  have le := (le_max_left (C (π p) - δ * majorant (π p)) 0).trans (List.single_le_sum all _ (List.mem_map_of_mem (Finset.mem_toList.2 m)) p)
  change E (π p) + V p ≤ _ + ((δ + δ) * X.weak p + V p)
  linarith only [near, le, mul_le_mul_of_nonneg_left (less p) pos.le, mul_le_mul_of_nonneg_left (X.le_weak (π p)) pos.le]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [Graph.IsGauss (Fld n)] {G : Good n N} {pr : P → Graph.Pair n}

set_option quotPrecheck false

local notation "𝐒" => special pr G.v

set_option maxHeartbeats 800000 in
theorem exists_contracted_cover (fam : IsFamily pr) (rank : 2 ≤ frank n) {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {τ s : ℝ} {g : Polynomial ℝ}
    {l : List ((P → Graph.Pair n) × ℂ)} {v : _ → P → ℝ} {B : (convex P).Convex} (tame : Cusp.IsTame N φ) (cut : IsCutoff 0 ρ) (τ0 : 0 < τ) (g0 : g ≠ 0) (neg : X.Negligible B.1 0)
    (inscribes : X.NearlyContainsPolytopes) (pulls : Exact.Pulls π) (idem : ∀ p, π (π p) = π p) (less : ∀ p, X.weak (π p) ≤ X.weak p) (keeps : ∀ x ∈ l, ∀ p, x.1 (π p) = x.1 p)
    (h : ∀ x ∈ l, IsFamily x.1 ∧ (∀ p, (x.1 p).det = (pr p).det) ∧ Summit.Boundary.IsSolid X B (v x) x.1 ∧ Prime.SatisfiesHeckeRecurrence₂ 𝐒 (fading d pr G) N (x.2 • φ) ρ x.1 g τ s) :
    ∀ᶠ U in polars P, ∀ ε > 0, ∀ δ > 0, ∃ S, Covers X B (l.map v).sum δ S ∧ ∀ D ∈ S, D ∘ π = D ∧ ∃ Φ, Contracts π Φ D ∧
      ∀ᶠ σ in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - (U.1 + Φ)) → IsFaintPlusBounded G pr X H (weightTestProduct N φ l 𝐒 (cutoffAt n ρ s)) ε 𝐒 σ := by
  have short (a : ℂ) (s) : ∃ σ, IsShort (weightOf N (a • φ) (cutoffAt n ρ s)) σ := ⟨_, (cut.cutoffAt s).isShort (tame_smul tame a)⟩
  have sp x (m : x ∈ l) : IsSpecial 𝐒 N x.1 := (vanishingSubmodule_congr (d := d) (G := G) (h x m).2.1).1 ▸ isSpecial (h x m).1 rank G.not_mem
  have words {k} (sub : k ⊆ l) := exists_word tame (cut.cutoffAt (n := n) s) fun x (m : x ∈ k) => sp x (sub m)
  let good (U : (convex P).Convex) (ε u δ) := ∃ S, Covers X B u δ S ∧ ∀ D ∈ S, D ∘ π = D ∧ ∃ Φ, Contracts π Φ D ∧
    ∀ᶠ σ in atTop, ∀ᶠ H in polars P, IsConvex (H.1 - (U.1 + Φ)) → IsFaintPlusBounded G pr X H (weightTestProduct N φ l 𝐒 (cutoffAt n ρ s)) ε 𝐒 σ
  have add {U ε u u' δ δ'} : good U ε u δ → good U ε u' δ' → good U ε (u + u') (δ + δ') := fun ⟨_, a, b⟩ ⟨_, x, y⟩ => ⟨_, a.add x, List.forall_mem_append.2 ⟨b, y⟩⟩
  have mono {U ε u u' δ δ'} (h : good U ε u δ) (a : u' ≤ u) (b : δ ≤ δ') : good U ε u' δ' := h.imp fun _ => .imp_left (·.mono a b)
  have weak {U ε} (δ : ℝ) : good U ε (δ • X.weak) δ := ⟨[], ⟨by simp, 0, zero_mem _, le_rfl, neg, by simp⟩, nofun⟩
  have zero {U ε} : good U ε 0 0 := mono (weak 0) (zero_smul ..).ge le_rfl
  suffices each : ∀ x ∈ l, ∀ᶠ U in polars P, ∀ ε > 0, ∀ δ > 0, good U ε (v x) δ from (l.finite_toSet.eventually_all.2 each).mono fun U each ε p =>
    List.sum_induction (fun u => ∀ δ > 0, good U ε u δ) (fun _ _ h k δ p => mono (add (h _ (half_pos p)) (k _ (half_pos p))) le_rfl (add_halves δ).le)
      (fun _ p => mono zero le_rfl p.le) (List.forall_mem_map.2 (each · · ε p))
  intro x m
  obtain ⟨fx, det, ⟨toric, base⟩, recurs⟩ := h x m
  have z := sp x m
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  obtain ⟨w, is, eq⟩ := words (k := a ++ b) (by simp)
  obtain ⟨⟨a', ia, ea⟩, b', ib, eb⟩ := And.intro (words (k := a) (by simp)) (words (k := b) (by simp))
  obtain ⟨q, one, rapid⟩ := Box.isRapid (tame_smul tame x.2) (ψ := fun y => ρ (s + y)) (by have := cut.1.continuous; fun_prop)
    (.intro (isCompact_closedBall (-s) (1 / 4)) fun y o => by_contra fun k => o (by simpa [Real.dist_eq, add_comm] using cut.2 (Complex.ofReal_ne_zero.1 k))) τ0
  replace rapid : FormsAsCovers.Boundary.Good.IsRapid q fun j => weightOf N (x.2 • φ) (cutoffAt n ρ (s + j * τ)) := by
    convert Summit.Boundary.isRapid_exp rapid (-((frank n - 1) / 2 * s)) (-((frank n - 1) / 2 * τ)) using 3 with j y
    refine .trans ?_ (congrFun (Summit.Boundary.weight_smul _ _ _) y)
    unfold weightOf
    congr 1; funext σ
    simp only [cutoffAt, ← Complex.ofReal_mul, mul_assoc (ρ _), ← Real.exp_add]; ring_nf
  obtain ⟨G₀, cv, parts⟩ := Short.exists_shrunk_parts d z pulls idem (fun p => ⟨keeps x m p, by simp only [special, leg, leg', Pi.inf_apply, ← det, keeps x m]⟩) one rapid
    (fun _ => short ..) fx (fun p q => ((x.1 p).chain.fieldMirror_z.symm.trans (Graph.z_eq_of_fieldAnomaly (x.1 p).second).symm).trans (by
      simpa only [det, Grand.Chain.fieldMirror_z] using (on_special fam rank q).1.2)) g0
  obtain ⟨H₀, cH, norm⟩ := bounded_word (d := d) is
  filter_upwards [polars_over X cv, polars_exceed X cH] with U ⟨R, R1, nef⟩ ⟨R', R2, others⟩ ε ε0 δ δ0
  obtain ⟨A, norm⟩ := norm H₀ (by simpa using! Divisors.unit_mem (zero_mem _)) R' R2
  have part {E V Ψ θ} (p : 0 < θ) (small : (|A| + 1) * θ ≤ ε) (div : E ∈ (convex P).Div) (mem : V ∈ Summit.Boundary.base x.1)
      (span : Ψ ∈ Submodule.span ℝ (.range (Summit.Boundary.recurrence 𝐒 x.1 (fun j => weightOf N (x.2 • φ) (cutoffAt n ρ (s + j * τ))) g)))
      (shrunk : Short.Shrunk π 𝐒 G₀ d R (fun p => E (π p) - V p) ((fun T => test x.1 T (weightOf N (x.2 • φ) (cutoffAt n ρ (s + (0 : ℤ) * τ))) 𝐒) - Ψ) θ) :
      good U ε (E ∘ π) (θ + θ) := by
    have cv := Summit.Boundary.base_convex fx mem
    have same (p) : V (π p) = V p := Summit.Boundary.base_congr mem (keeps x m p)
    obtain ⟨S, covers, each⟩ := exists_covers inscribes pulls less (sub_mem div (Space.mem_div (Y := convex P) cv.1)) cv (base _ mem) p
    refine ⟨S, covers.mono (fun q => by simp [same]) le_rfl, fun u i => ?_⟩
    obtain ⟨C, le, concavity, rfl⟩ := each u i
    obtain ⟨Φ, k, clip⟩ := shrunk concavity (fun q pos => pos.trans_le ((le _).trans_eq (congrArg (_ - ·) (same q)))) θ p
    refine ⟨funext fun q => by simp only [Function.comp_apply, Pi.sup_apply, Pi.zero_apply, idem], Φ,
      ⟨k.convex, k.nonneg, k.flat, fun q pos => k.apart q ((lt_max_iff.1 pos).resolve_right (lt_irrefl _))⟩, ?_⟩
    obtain ⟨null, bound⟩ := (Submodule.span_le (p := (fading d pr G ⊓ bounded d 𝐒).comap (Summit.Hecke.after (Prime.word 𝐒 w)))).2 (Set.range_subset_iff.2 fun j =>
      have e : Summit.Hecke.after (Prime.word 𝐒 w) (Summit.Boundary.recurrence 𝐒 x.1 (fun j => weightOf N (x.2 • φ) (cutoffAt n ρ (s + j * τ))) g j) =
          ∑ e ∈ g.support, g.coeff e • Prime.word 𝐒 ((x.1, weightOf N (x.2 • φ) (cutoffAt n ρ (s + (j + e) * τ))) :: w) := by
        funext T χ; simp [Summit.Boundary.recurrence, Prime.word, Summit.Hecke.after]
      Submodule.mem_comap.2 (e ▸ Submodule.mem_inf.2
        ⟨recurs j w is, sum_mem fun _ _ => Submodule.smul_mem _ _ (bounded_word (List.forall_mem_cons.2 ⟨⟨z, short ..⟩, is⟩))⟩)) span
    refine (small_test_of_null X fam rank null).mono fun σ main => ?_
    filter_upwards [main, nef k.convex clip, others norm, polars_all (z.comm (short x.2 s).choose_spec (ia.isLocal (d := d))) X,
      polars_bounded X (bounded_word ib), polars_bounded X bound] with H main clip norm comm t bound above
    refine (main (a := |A| * θ) θ p fun Y c χ test => .intro (bound Y test) fun V =>
      ⟨_, (clip above Y V (norm ((above.add k.convex).congr fun _ => by simp only [Pi.sub_apply, Pi.add_apply]; ring) Y V (test V))).of_le
        (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg p.le (test V).nonneg)]), fun M on _ => sub_left_inj.2 ?_⟩).mono (by rwa [← add_one_mul])
    simpa [eq, ea, eb, weightTestProduct] using (comm Y V ((t Y test).choose_spec V) M on).symm
  have unit (ψ) {δ} (δ0 : 0 < δ) : good U ε (fun p => |(x.1 p).chain.val ψ|) δ := by
    obtain ⟨θ, p, narrow, small⟩ : ∃ θ > 0, θ ≤ δ / 7 ∧ (|A| + 1) * θ ≤ ε :=
      let ⟨θ, p, l⟩ := exists_pos_mul_lt ε0 (|A| + 1); ⟨δ / 7 ⊓ θ, lt_min (by positivity) p, inf_le_left, by grw [min_le_right, l]⟩
    obtain ⟨ψ', same⟩ : ∃ ψ', ∀ c : Grand.Chain n, (Tube.view c 1).val ψ' = c.val ψ :=
      have k (γ : GL (Fin n) Grand.𝔸) : ∃ ψ', ∀ c : Grand.Chain n, (γ • c).val ψ' = c.val ψ := ⟨γ • ψ, fun c => by rw [Grand.Chain.smul_val, inv_smul_smul]⟩; k _
    obtain ⟨E, le, k⟩ := parts R R1 ψ' 0 θ p
    have each (i) : good U ε (E i ∘ π) (θ + θ) := let ⟨div, _, mem, _, span, shrunk⟩ := k i; part p small div mem span shrunk
    refine mono (add (add (add (each 0) (each 1)) (each 2)) (weak θ)) (fun q => ?_) (by linarith only [narrow])
    have := le (π q)
    rw [same, keeps x m, Fin.sum_univ_three] at this
    exact this.trans (add_le_add_right (mul_le_mul_of_nonneg_left ((X.le_weak _).trans (less q)) p.le) _)
  obtain ⟨k, ψ, u, du, u0, nu, le⟩ := toric _ (half_pos δ0)
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos δ0) k
  refine mono (add (u := (δ / 2) • X.weak + u) (δ := δ / 2) ⟨[], ⟨by simp, u, du, u0, nu, by simp⟩, nofun⟩ (Finset.sum_hom_rel (s := .univ) (r := good U ε) zero
    fun i _ _ => add (unit (ψ i) θ0))) (fun p => (le p).trans_eq ?_) (by simp; linarith)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; ring

end FormsAsCovers.Summit.Far.Wild

namespace FormsAsCovers.Summit.Far.Short

open Filter Topology Main Fibres Joint
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {mid : P → P} {g : Tests.Hecke.Good G.n C.N}

set_option maxHeartbeats 800000 in
theorem IsWhole.exists_contracted (whole : IsWhole w mid) (raws : HasUnnormalisedClasses C) (good : g.v ∉ G.bad) (inscribes : X.NearlyContainsPolytopes) (less : ∀ p, X.weak (mid p) ≤ X.weak p) :
    ∃ U, IsConvex U ∧ ∀ (s : ℚ) (ρ : Rig w s) c, ∀ a > 0, ∀ δ > 0, ∃ S, Summit.Boundary.Covers X (pencils w) majorant δ S ∧
      ∀ u ∈ S, u ∘ mid = u ∧ ∃ Φ, Contracts mid Φ u ∧ ρ.HasLocalTestBound g c (U + Φ) ∅ a := by
  have rank := Nat.le_of_succ_le G.rank
  have tame := C.classes.kit.suits.tame
  choose l eq _ lifts using fun s c => raws.exists_lifts (w := w) g s c
  have factor {s c y} (m : y ∈ l s c) : ∃ x ∈ w.l, (fun q => C.pr (x.1 q).1) = y.1 := List.mem_map.1 (eq s c ▸ List.mem_map_of_mem m)
  have special (s c y) (m : y ∈ l s c) : IsSpecial (special (C.pr <| w.σ ·) g.v) C.N y.1 := by
    obtain ⟨x, m, e⟩ := factor m
    obtain ⟨-, -, fam, det, -⟩ := w.factors.each x m
    exact e ▸ (Wild.vanishingSubmodule_congr (d := d) (G := g) det).1 ▸ isSpecial fam rank g.not_mem
  obtain ⟨f, temp, dvd⟩ := Prime.exists_tempered fun i => (G.ramanujan _ good i).le
  have cover (s : ℚ) (c) := Wild.exists_contracted_cover (G := g) (X := X) (s := s) (l := l s c) (v := (factorBoundarySum w ·.1)) (B := ⟨_, convex_pencils w⟩) w.factors.family rank tame
    (isCutoff (C := C)) (Real.log_pos (Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm g.v))) temp.monic.ne_zero (.zero (pencils_nonneg w)) inscribes whole.pulls whole.idem less
    (fun y m q => let ⟨x, m, e⟩ := factor m; by simp only [← e, whole.factor x m]) fun y m => by
      obtain ⟨x, m, e⟩ := factor m
      obtain ⟨-, -, fam, det, -⟩ := w.factors.each x m
      rw [← e]
      exact ⟨fam, det, whole.isSolid m, Wild.recurs_factor fam rank det (tame_smul tame _) (satake_smul (G.form.satake _ good) _) isCutoff dvd s⟩
  obtain ⟨U, cover⟩ := (eventually_countable_forall.2 fun s => eventually_countable_forall.2 (cover s)).exists
  refine ⟨U.1, U.2, fun s ρ c a a0 δ δ0 => ?_⟩
  obtain ⟨S, covers, each⟩ := cover s c _ (div_pos a0 (Wild.pointsCostConstant_pos (d := d) (ρ.lineTestList c).length)) δ δ0
  exact ⟨S, whole.covers (by rwa [← eq s c, List.map_map]), fun u m => (each u m).imp_right <| .imp fun Φ => .imp_right <|
    ρ.hasLocalTestBound_of_lifts ⟨lifts s c ρ, special s c, .inl rfl⟩ (by rw [sub_self]; exact .zero)⟩

end FormsAsCovers.Summit.Far.Short
