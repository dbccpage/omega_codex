import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.ExceptionalCurve
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.NearClass.CycleDegrees.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TestsCommute
import Gln.GaussianModel.FormsAsCovers.Examples.CrossingNumber

namespace FormsAsCovers.Infinity.True

open Filter Topology Tests Tests.Space Tests.Sheaves Tests.Global Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement Near
open Near.Copy (whole isWhole IsCopy)
open FormsAsCovers.Graph (graph band step PairPlaces pair leg pole Realises Joined IsDivisor Meets)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open FormsAsCovers.Near.Cross (IsProfile IsCrossing)
open Near.Number (wide)
open MvPolynomial (X rename supported)

section

variable {P P' : Type} {Y : Tests.Space P} {Y' : Tests.Space P'}

theorem op_of_hilbert {T : Sheaves P} {T' : Sheaves P'} (φ : P' ↪ P) (const : T'.C = T.C) {V : Submodule ℝ (P → ℝ)} (div : ∀ u ∈ V, u ∈ T.Div ∧ u ∘ φ ∈ T'.Div)
    {χ : T.Ob → ℝ} {χ' : T'.Ob → ℝ} {M M'} (same : ∀ u ∈ V, χ' (T'.twist (u ∘ φ) M') = χ (T.twist u M)) {ζ : Tests.Poly P} (mem : ζ ∈ supported ℝ V) :
    T'.op (rename (· ∘ φ) ζ) χ' M' = T.op ζ χ M := by
  have e : ⇑(Copy.move φ one_pos) = (· ∘ φ) := funext fun _ => one_smul ℝ _
  rw [← e, ← Copy.moved_op]
  exact tendsto_const_nhds_iff.1 (Tests.Alike.op (l := pure ()) (S := fun _ => Copy.moved T' φ one_pos) (χ := fun _ => χ') (M := fun _ => M')
    ⟨fun _ => const, fun _ u m => Copy.moved_div.2 (e ▸ (div u m).2), fun u m => (div u m).1⟩ mem fun u m => tendsto_const_nhds_iff.2 (by
      show χ' (T'.twist (Copy.move φ one_pos u) M') = _; rw [e, same u m]))

theorem rename_supported {s : Set (P → ℝ)} {t : Set (P' → ℝ)} {f} (h : Set.MapsTo f s t) {ζ : Tests.Poly P} (m : ζ ∈ supported ℝ s) : rename f ζ ∈ supported ℝ t :=
  Algebra.adjoin_le (S := (supported ℝ t).comap (rename f)) (by rintro _ ⟨u, m, rfl⟩; simpa using h m) m

theorem exists_lift [Divisors P] {S : Set P} {ζ : Tests.Poly S} (m : ζ ∈ supported ℝ (space S).Div) :
    ∃ ξ ∈ supported ℝ ((whole P).Div : Set (P → ℝ)), rename (· ∘ Subtype.val) ξ = ζ :=
  Algebra.adjoin_le (S := (supported ℝ ((whole P).Div : Set (P → ℝ))).map (rename (· ∘ Subtype.val))) (by
    rintro _ ⟨u, m, rfl⟩
    obtain ⟨v, d, e⟩ := Flat.mem_div_iff.1 m
    exact ⟨X v, MvPolynomial.X_mem_supported.2 (isWhole.div.2 d), (MvPolynomial.rename_X ..).trans (congrArg X (funext (by simp [e])))⟩) m

def IsVisible {d} [Meets d P] (G : P → ℝ) (ζ : ℕ → Tests.Poly P) : Prop :=
  ∀ᶠ T in (whole P).rich, T.C = Cox.const (d + 1) 0 → ∀ a χ O, T.IsTest (fun _ => True) a χ →
  (∀ u ∈ T.Div, χ (T.twist u O) = Tests.volume u) → 
    ∃ b χ M x, x ≠ 0 ∧ T.LiesOn G M ∧ T.IsTest (fun _ => True) b χ ∧ Tendsto (fun j => T.op (ζ j) χ M) atTop (𝓝 x)

end

variable {n N j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {v : HeightOneSpectrum (𝓞 (Fld n))} {ψ ρ : ℝ → ℝ} {P : Type}

theorem Extends.of_hilbert [Divisors P] {S : Set P} {c τ} {K : Charts S (n := n) c τ N} {ζ F z W D G} (h : Extends K id ζ F z W D) (polys : ∀ j, ζ j ∈ supported ℝ (whole P).Div)
    (dG : IsDivisor G) (off : ∀ p, 0 < G p → z p = 0) : ∀ᶠ T' in (space S).rich, ∀ᶠ T in (whole P).rich, T'.C = T.C → ∀ a χ' M' χ M, letI B (p : S) := max (W p) 0
      T'.IsTest (T'.LiesOn B) a χ' → T'.LiesOn B M' ∨ T'.IsTest (fun _ => True) a χ' ∧ T'.LiesOn (G ·) M' →
      (∀ u ∈ T.Div, u ∘ Subtype.val ∈ T'.Div → χ' (T'.twist (u ∘ Subtype.val) M') = χ (T.twist u M)) →
        Arch.nearTest T ζ χ M = T'.res (D ·) (K.net.test T' F B χ') M' := by
  have count : (⋃ j, ((ζ j).vars : Set (P → ℝ))).Countable := Set.countable_iUnion fun _ => Finset.countable_toSet _
  have div := Set.iUnion_subset fun j => MvPolynomial.mem_supported.1 (polys j)
  filter_upwards [h G dG off, (eventually_countable_ball count).2 fun u m =>
    eventually_div (Y := space S) (u := u ∘ Subtype.val) (Flat.mem_div_iff.2 ⟨_, isWhole.div.1 (div m), fun _ => rfl⟩)] with T' lim acts
  filter_upwards [(eventually_countable_ball count).2 fun u m => eventually_div (div m)] with T all const a χ' M' χ M test on same
  have both u (m : u ∈ Submodule.span ℝ _) := And.intro (Submodule.span_le.2 all m) ((Submodule.span_le (p := T'.Div.comap (.funLeft ℝ ℝ Subtype.val))).2 acts m)
  exact (((lim a χ' M' test on).congr fun j => op_of_hilbert (.subtype (· ∈ S)) const both (fun u m => (both u m).elim (same u))
    (MvPolynomial.mem_supported.2 fun u m => Submodule.subset_span (Set.mem_iUnion.2 ⟨j, m⟩))).mono_left Nat.hyperfilter_le_atTop).limUnder_eq

theorem isCrossing {m : ℕ} [Divisors P] {S : Set P} {c : P → Chain n} {d : P → Chain m} [HasField m] [FormsAsCovers.Graph.RankOne m] [FormsAsCovers.Graph.IsGauss (Fld m)]
    [IsPrincipalIdealRing (𝓞 (Fld m))] (h : AtPrime N S c d v) (U : Flat.IsUnits c) (pos : j ≠ 0) (near : IsProfile ψ 0) (mem : ∀ t, ψ t ∈ Set.Icc 0 1)
    (narrow : ∀ t, ψ t ≠ 0 → |t| ≤ 1 / 10) :
    letI W := strict N S c d ψ
    letI B (p : S) := band (d p) fun t => wide 0 (t + j * step v)
    letI z := Global.fibre S c v
    IsCrossing (space S) W B z (z + B) ∧ X W ∈ (space S).null (W ⊓ z) ∧ 0 ≤ B ∧ ∀ p, 0 < z p → z p < W p → B p = z p := by
  obtain ⟨_, -, O⟩ := h.isGood
  have two := Real.log_two_gt_d9
  have sp := FormsAsCovers.Graph.GraphBandOrders.step_pos (v := v)
  have long : 0 < j * step v := by positivity
  have fin (p m) := (h.finite p m).2
  have far := Number.isProfile_shift (Number.isProfile_bump (wide 0) le_rfl) (j * step v)
  obtain ⟨dW, a, cv, ea⟩ := strict_concave (N := N) U h.dets fin near.smooth near.compact
  have dz := mem_div O.flat.1
  have single {p : S} {ψ : ℝ → ℝ} {σ t} (near : IsProfile ψ σ) (ne : graph (d p) t ≠ 0) (l : |t - σ| ≤ 1 / 5) : band (d p) ψ = graph (d p) t * ψ t :=
    tsum_eq_single t fun r => not_imp_comm.1 fun n => graph_apart (h.dets.fixed p) (left_ne_zero_of_mul n) ne
      (by rw [abs_lt]; constructor <;> linarith [abs_le.1 l, abs_le.1 (near.near r (right_ne_zero_of_mul n))])
  have flat {χ σ} (k : IsProfile χ σ) : (space S).cls (strict N S c d ψ ⊓ Global.fibre S c v) (fun p : S => band (d p) χ) = 0 := by
    obtain ⟨B, B', cB, cB', eB⟩ := h.dets.flatOn_finite_band k.smooth k.compact
    have on (p) (q : 0 < (strict N S c d ψ ⊓ Global.fibre S c v) p) := eB p (finite_of_strict h.dets (lt_min_iff.1 q).1)
    exact cls_flat ⟨⟨_, ⟨B, cB, rfl⟩, fun p q => (on p q).1⟩, _, ⟨B', cB', rfl⟩, fun p q => neg_eq_iff_eq_neg.2 (on p q).2⟩ (band_mem_div h.dets fin k.smooth k.compact).1
  have eq {p} (q : 0 < Global.fibre S c v p) (w : 0 < strict N S c d ψ p) : strict N S c d ψ p = band (d p) ψ := by
    simp only [strict, O.level p q] at w ⊢; clear * - w; grind
  have pB (p : S) : 0 ≤ band (d p) fun t => wide 0 (t + j * step v) := tsum_nonneg fun t => mul_nonneg (FormsAsCovers.Graph.graph_nonneg ..) (wide 0).nonneg
  refine ⟨⟨⟨dW, fun _ => le_max_right ..⟩, ⟨dz, O.nonneg⟩, .of_le O.nonneg (le_add_of_nonneg_right pB),
    mem_small.2 ⟨(band_mem_div h.dets fin far.smooth far.compact).1, .of_le pB (le_add_of_nonneg_left O.nonneg)⟩,
    ⟨_, (space S).sup_mem cv O.flat.2, fun p q => by simp [← @ea p (lt_min_iff.1 q.out).1, neg_inf]⟩, cls_eq_zero.1 (flat far),
    cls_eq_zero.1 (cls_flat ⟨⟨_, O.flat.1, fun _ _ => rfl⟩, _, O.flat.2, fun _ _ => rfl⟩ dz)⟩,
    cls_eq_zero.1 ((Space.cls_congr (fun p q => eq (lt_min_iff.1 q).2 (lt_min_iff.1 q).1) dW (band_mem_div h.dets fin near.smooth near.compact).1).trans (flat near)), pB,
    fun p q deep => ?_⟩
  rw [eq q (q.trans deep)] at deep
  obtain ⟨t, n⟩ : ∃ t, graph (d p) t * ψ t ≠ 0 := not_forall.1 fun z => (q.trans deep).ne' (by simp [band, z])
  obtain ⟨ne, n'⟩ := mul_ne_zero_iff.1 n
  replace deep := deep.trans_le ((single near ne (near.near t n')).trans_le (mul_le_of_le_one_right (FormsAsCovers.Graph.graph_nonneg ..) (mem t).2))
  have down (i : ℕ) : graph (d p) (t - i * step v) ≠ 0 := by
    obtain ⟨w, s, legs⟩ := h.legs
    induction i with
    | zero => simpa using ne
    | succ i ih => simpa [s, add_mul, sub_sub] using (FormsAsCovers.Graph.GraphBandOrders.graph_down (v := w) (h.dets.fixed p) ((legs p p.2).1 ▸ pos_of_mul_pos_left q sp.le) ih).1
  have e₁ := (h.mass ne).2 ((min_le_left ..).trans_lt deep)
  have e₂ := mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (show -t < -(t - j * step v) by linarith)) (pos_of_mul_pos_right (q.trans_eq e₁.symm) (Real.exp_nonneg _))
  rw [e₁] at e₂
  have e₃ := h.mass (down j)
  rw [min_eq_left e₂.le] at e₃
  beta_reduce
  rw [single far (down j) (by simpa using near.near t n'), sub_add_cancel, (wide 0).one_of_mem_closedBall (by simpa [wide] using narrow t n'), mul_one,
    e₃.1.antisymm (not_lt.1 fun l => e₂.ne' (e₃.2 l))]

variable [FormsAsCovers.Graph.IsGauss (Fld n)] [PairPlaces n P] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n} {Z : Set _} {σ : ℝ}

theorem exist_of_realises (h : Realises P J.numbers Z) (two : 2 ≤ frank n) :
    Stage.Exist (GaussianFoundations.Laurent.Op J.k.lin) P ∧ ∃ U : P → ℝ, IsConvex U ∧ 0 < Tests.volume (U ⊔ 0) := by
  have dim : 2 * frank n = 2 * frank n - 1 + 1 := by omega
  have unit (φ) : (fun p : P => (pair p).val φ) ∈ units P := add_mem ((PairPlaces.chains P).unit _) ((PairPlaces.dets P).unit _)
  exact ⟨Stage.exist h.computes dim (fun u => ⟨fun m => (PairPlaces.exists_exponent m).imp fun _ e => (funext e).symm, fun ⟨φ, e⟩ => e ▸ unit φ⟩)
      fun s => by obtain ⟨E, a, b, f, X, -, -, c, d, -⟩ := J.variety s; exact ⟨E, a, b, f, X, c, d⟩, J.Q ∘ fun p : P => (pair p).val,
    by obtain ⟨s, ne, e⟩ := J.polytope; rw [e]; exact .sup' ne fun φ _ => .of_unit (unit φ),
    by rw [sup_of_le_left fun _ => J.nonneg _, Stage.volume_eq h.computes dim J.polytope]; exact div_pos J.big (by positivity)⟩

variable (trop : ∀ p : P, FormsAsCovers.Tube.Tropical (pair p).chain (graph (pair p).det))
  (K : Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N)
include trop K

open FormsAsCovers.Graph Tests.Box in
theorem strict_ne_zero (near : IsProfile ψ σ) {f l} (ne : Near.Cross.mass K f l ≠ 0) (s : f ∈ K.atlas.smooth) (one : ∀ z, f z ≠ 0 → ψ (spot z) = 1) :
    strict N {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => (pair p).det) ψ ≠ 0 := fun zero => ne <| by
  obtain ⟨E, b, e⟩ := Flat.mem_div_iff.1 (K.patch (K.net.chart l)).isLabel.div
  rw [Near.Cross.mass_eq K (fun _ => id) (U := 0) (.of_unit (zero_mem _)) b e fun p => by_contra fun o => ?_]
  · simp
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 o
  have pos := ((K.patch (K.net.chart l)).isLabel.nonneg p).lt_of_ne' b
  replace a : (K.net.part l * f) (K.point (K.net.chart l) p) ≠ 0 := fun z => a ((Atlas.weight_eq (K.net.part_smooth l s) pos).trans z)
  have e₁ := one _ (right_ne_zero_of_mul a)
  have e₂ := (K.of_core pos (K.net.part_core l f a)).1
  have e₃ : _ = graph (pair p.1).det (spot (K.point (K.net.chart l) p)) - _ := (K.isChart _).main pos
  obtain ⟨-, main, e₄⟩ := K.band_eq_graph_mul₂ (PairPlaces.dets P) (fun p _ => trop p) (ψ := ψ) pos fun t o => by
    rw [abs_lt]; constructor <;> linarith [abs_le.1 (near.near t o), abs_le.1 (near.near _ (e₁.trans_ne one_ne_zero)), Real.log_two_gt_d9]
  have := (le_max_left ..).trans (congrFun zero p).le
  rw [Tube.view_zParameter] at e₂
  rw [e₁] at e₄
  dsimp at this pos
  linarith

set_option maxHeartbeats 1600000 in
theorem exists_visible (h : Realises P J.numbers Z) (three : 3 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ) {α} (good : (N : 𝓞 (Fld n)) ∉ v.asIdeal)
    (satake : HasSatake v φ α) {g} (ne : φ g ≠ 0) (zero : RamanujanBound.Change.detPos g = 0) (near : IsProfile ψ 0) (mem : ∀ t, ψ t ∈ Set.Icc 0 1) (narrow : ∀ t, ψ t ≠ 0 → |t| ≤ 1 / 10)
    (one : ψ =ᶠ[𝓝 0] 1) (r : IsProfile ρ 0) (nn : ∀ t, 0 ≤ ρ t) (top : ρ 0 = 1) {P' : Type} [Divisors P'] {σ : P → P'} (pulls : ∀ u : P' → ℝ, IsConvex u → IsConvex (u ∘ σ))
    {ζ : ℂ → ℕ → Tests.Poly P'} {z : P' → ℝ} (polys : ∀ c ∈ ({1, Complex.I} : Set ℂ), ∀ j, ζ c j ∈ supported ℝ (whole P').Div) {a b : ℝ} (a0 : a ≠ 0)
    (ext : letI V := strict N {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => (pair p).det) ψ
      ∀ c ∈ ({1, Complex.I} : Set ℂ), ∃ W D : P' → ℝ, IsDivisor D ∧ 0 ≤ D ∧ K.atlas.Admits {x | |spot x| ≤ 1 / 5} (fun p => max (W (σ p)) 0) 1 ∧
        Extends K σ (ζ c) (weight N φ (c * ρ ·)) z W D ∧ ∀ p, 0 < V p → 0 < leg v p.1 → V p ≤ 4 * W (σ p) ∧ D (σ p) = a * min (V p) (leg v p.1) + b * V p) :
    ∃ c ∈ ({1, Complex.I} : Set ℂ), ∀ G : P → ℝ, (∀ p : {p : P | (pair p).chain.z = 0}, 0 < leg v p.1 →
      letI V := strict N _ (fun p => (pair p).chain) (fun p => (pair p).det) ψ p; 0 < V → V ≤ 4 * G p) → IsVisible G fun j => rename (· ∘ σ) (ζ c j) := by
  obtain ⟨j, pos, re⟩ := Number.CrossingNumberExamples.exists_power (by omega) (RamanujanBound.Cusp.satake_ne_zero cusp satake)
  choose! W D dD pD adm ext curve using ext
  let S := {p : P | (pair p).chain.z = 0}
  let V := strict N S (fun p => (pair p).chain) (fun p => (pair p).det) ψ
  let y := Global.fibre S (fun p => (pair p).chain) v
  let ψ' t := wide 0 (t + j * step v)
  have A := Near.Cross.atPrime (S := S) (fun _ => id) (fun p _ => trop p) good
  have far : IsProfile ψ' _ := Number.isProfile_shift (Number.isProfile_bump (wide 0) le_rfl) (j * step v)
  have lip {ρ σ} (r : IsProfile ρ σ) : LocallyLipschitz ρ := (r.smooth.of_le (by simp)).locallyLipschitz
  have rapid {ρ σ} (r : IsProfile ρ σ) (c) := (Near.Cross.isWeight_turn tame (lip r) r.compact c).rapid K (Z := {x | |spot x - σ| ≤ 1 / 5})
    (Cusp.support_weight.trans fun x n => r.near _ (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul n)))
  have heavy {ρ} (r : IsProfile ρ 0) (nn : ∀ t, 0 ≤ ρ t) (top : ρ 0 = 1) :=
    Near.Cross.exists_square_pos K (fun _ => id) _ (Near.Cross.hasNumbers_joined h (by omega)) tame (lip r) r.compact nn ne (by simp [zero, top])
  have nonempty : V ≠ 0 := by
    obtain ⟨e, p, k⟩ := Metric.nhds_basis_closedBall.mem_iff.1 one
    let β : ContDiffBump (0 : ℝ) := ⟨_, e, half_pos p, half_lt_self p⟩
    have on {t} (n : β t ≠ 0) : ψ t = 1 := k (Number.bump_near β n)
    have pro : IsProfile β 0 := ⟨β.contDiff, fun t n => near.near t (by simp [on n])⟩
    obtain ⟨l, q⟩ := heavy pro β.nonneg' (β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le))
    exact strict_ne_zero trop K near q.ne' (Near.Cross.smooth_square K tame (lip pro) pro.compact) fun _ n => on (left_ne_zero_of_mul n)
  obtain ⟨cross, flat, pB, deep⟩ := isCrossing A K.units pos near mem narrow
  obtain ⟨H, _, bounded⟩ := K.net_bounded
  have adm' := Number.admits_far A K pos near mem
  choose G part node using fun c : ℂ => exists_node K.net (g := weight N φ (c * ψ' ·)) bounded cross flat deep adm' fun i p q =>
    (K.band_eq_graph_mul₂ (ψ := 0) A.dets A.tropical q (by simp)).2.1
  let Ix := ({1, Complex.I} : Set ℂ) × ℕ × Fin (frank n) × Fin (frank n)
  choose ξ mξ eξ using fun i : Ix => exists_lift ((K.patch (K.net.chart i.2.1)).form_mem (w := K.atlas.weight (K.net.chart i.2.1) (K.net.part i.2.1 * weight N φ (i.1.1 * ψ' ·)))
    (fun _ => ⟨(K.patch _).left.div _, (K.patch _).right.div _, (K.patch _).weigh_a _ _, (K.patch _).weigh_b _ _⟩) i.2.2.1 i.2.2.2)
  obtain ⟨u, unit, iff, poles⟩ : ∃ u ∈ units P, (∀ p, p ∈ S ↔ u p ≤ 0) ∧ -u ⊔ 0 = leg v := by
    have a (p : P) := mul_nonneg ((pair p).chain.zFin_nonneg v) (FormsAsCovers.Graph.GraphBandOrders.step_pos (v := v)).le
    have b (p : P) z := mul_pos (div_pos (FormsAsCovers.Graph.GraphBandOrders.step_pos (v := v)) (Nat.cast_pos.2 (NeZero.pos (fdeg n)))) ((pair p).chain.z_nonneg.lt_of_ne' z)
    refine ⟨_, neg_mem (FormsAsCovers.Graph.unit_leg (P := P) (v := v)), fun p => ?_, funext fun p => ?_⟩ <;> by_cases z : (pair p).chain.z = 0
    · simpa [S, pole, leg, z] using a p
    · simpa [S, pole, leg, z, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)] using b p z
    · simpa [pole, leg, z] using a p
    · simpa [pole, leg, (pair p).chain.zFin_of_z_pos ((pair p).chain.z_nonneg.lt_of_ne' z)] using (b p z).le
  have lifts (i : Ix) : ∃ E ∈ (whole P).Div, 0 ≤ E ∧ E ≤ -u ⊔ 0 ∧ E ∘ Subtype.val = G i.1 i.2.1 i.2.2 := by
    obtain ⟨d, p, l⟩ := part i.1 i.2.1 i.2.2
    obtain ⟨E, d, e⟩ := Flat.mem_div_iff.1 d
    refine ⟨(E ⊔ 0) ⊓ (-u ⊔ 0), inf_div (sup_div (isWhole.div.2 d) (zero_mem _)) (sup_div (mem_div (Y := whole P) (IsConvex.of_unit (neg_mem unit))) (zero_mem _)),
      le_inf le_sup_right le_sup_right, inf_le_right, funext fun q => ?_⟩
    rw [poles]; show min (max (E q) 0) _ = _
    rw [show E q = G i.1 i.2.1 i.2.2 q by simp [e], max_eq_left (b := 0) (p q)]; exact min_eq_left ((l q).trans (min_le_right ..))
  choose E dE pE lE eE using lifts
  have pull {u : P' → ℝ} : IsDivisor u → IsDivisor (u ∘ σ) := fun ⟨H, a, b⟩ => ⟨H ∘ σ, pulls _ a, pulls _ b⟩
  let η (i : Ix) j := ξ i * rename (· ∘ σ) (ζ i.1 j)
  let s : Set (P → ℝ) := .range E ∪ ⋃ (i) (j), (η i j).vars
  have count : s.Countable := (Set.countable_range _).union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _)
  have div : s ⊆ (whole P).Div := Set.union_subset (Set.range_subset_iff.2 dE) (Set.iUnion₂_subset fun i j => MvPolynomial.mem_supported.1
    (mul_mem (mξ i) (rename_supported (fun u m => isWhole.div.2 (pull (isWhole.div.1 m))) (polys _ i.1.2 j))))
  have res {u : P → ℝ} (d : IsDivisor u) : u ∘ Subtype.val ∈ (space S).Div := Flat.mem_div_iff.2 ⟨_, d, fun _ => rfl⟩
  have inside c m p (q : 0 < (V ⊓ y) p) : (V ⊓ y) p ≤ (4 : ℕ) * max (W c (σ p)) 0 := (min_le_left ..).trans
    ((curve c m p (lt_min_iff.1 q).1 (lt_min_iff.1 q).2).1.trans (by simp))
  have admV := K.admits (I := {t | |t - 0| ≤ 1 / 5}) A.dets (fun p m => (A.finite p m).2) A.tropical near.smooth near.compact (fun t => (mem t).2) fun t m r n => by
    rw [abs_lt]; constructor <;> linarith [abs_le.1 m.out, abs_le.1 (near.near r n), Real.log_two_gt_d9]
  have admM : K.atlas.Admits {x | |spot x - 0| ≤ 1 / 5} (V ⊓ y) 1 := ⟨adm'.div, adm'.nonneg, one_pos, fun i p e c s => inf_le_left.trans (admV.le i p e c s)⟩
  have classD c (m : c ∈ ({1, Complex.I} : Set ℂ)) : X ((D c ∘ σ) ∘ Subtype.val) - .C a * X (V ⊓ y) ∈ (space S).null (V ⊓ y) := by
    have := adm'.div; have := cross.near.1
    rw [← toChow_eq, map_mul, mk_X, mk_X, mk_C, Space.cls_congr (D := V ⊓ y) (u := (D c ∘ σ) ∘ Subtype.val) (v := a • (V ⊓ y) + b • V)
      (fun p q => (curve c m p (lt_min_iff.1 q).1 (lt_min_iff.1 q).2).2) (res (pull (dD c m)))
      (add_mem (Submodule.smul_mem _ _ adm'.div) (Submodule.smul_mem _ _ this)), Space.cls_add (Submodule.smul_mem _ _ adm'.div) (Submodule.smul_mem _ _ this),
      Space.cls_smul _ adm'.div, Space.cls_smul _ this, cls_eq_zero.2 flat, mul_zero, add_zero]
  have formal := (Near.Cross.formally_and (Near.Cross.crossing_number K (fun _ => .rfl) (fun p _ => trop p) three good tame cusp satake pos near mem far r far _ cross.big
    (mem_small.1 cross.far).2) (Near.Cross.formally_and (node 1 (rapid far 1)) (node .I (rapid far _)))).of_complete cross.fibre.1 cross.near.1
    (add_mem cross.fibre.1 (mem_small.1 cross.far).1) cross.near.2 nonempty (add_nonneg cross.fibre.2 pB) cross.big 2 fun p q => (le_or_gt (V p) (y p)).elim
      (fun l => (min_le_left ..).trans (l.trans (le_mul_of_one_le_left q.le (by simp)))) fun l => (min_le_right ..).trans 
      (by have := deep p q l; dsimp only [Pi.add_apply] at this ⊢; push_cast; linarith)
  obtain ⟨ex, U, cU, big⟩ := exist_of_realises h (by omega)
  have each c (m : c ∈ ({1, Complex.I} : Set ℂ)) : ∀ᶠ T in (space S).rich, ∀ χ, T.IsTest (fun _ => True) 1 χ → letI t := K.net.test T (weight N φ (c * ρ ·)) (V ⊓ y) χ
      (∃ a, T.IsTest (T.LiesOn (V ⊓ y)) a t) ∧ ∀ M, T.LiesOn (V ⊓ y) M →
        Tendsto (fun j => T.op (rename (fun u (p : S) => u (σ p)) (ζ c j)) χ M) atTop (𝓝 ((a • T.op (X (V ⊓ y)) t) M)) := by
    filter_upwards [eventually_div (res (pull (dD c m))), eventually_null (classD c m) adm'.div, ext c m 0 .zero (by simp), K.net.isTest bounded admM cross.concave (rapid r c),
      K.net.test_mono (by simpa only [sub_zero] using adm c m) admM (rapid r c).smooth (rapid r c).support 4 (inside c m)] with T mD null ext ⟨_, far⟩ mono χ test
    replace far := (far 1 χ (test.mono (by simp))).2
    refine ⟨⟨_, far⟩, fun M on => (ext 1 χ M (test.mono (by simp)) (.inl (on.of_le _ (inside c m)))).trans_eq (congrArg _ ?_)⟩
    have eff : T.Eff ((D c ∘ σ) ∘ Subtype.val) := ⟨mD, fun _ => pD c m _⟩
    exact ((thick_liesOn _).res_congr eff (fun N on _ => (mono 1 χ (test.mono (by simp)) N on).symm) on).trans
      (((thick_liesOn _).res_eq_op eff far.additive on).trans (sub_eq_zero.1 (by simpa [op_mul] using null far on)))
  obtain ⟨T', χ', O, ⟨⟨formal, my⟩, acts, each⟩, const, test, complete, counts, hilbert⟩ := exists_layers unit iff ex cU big
    ((formal.and (eventually_div cross.fibre.1)).and
      (((eventually_countable_ball count).2 fun u m => eventually_div (res (isWhole.div.1 (div m)))).and ((eventually_countable_ball (Set.to_countable _)).2 each)))
    count (fun u m => isWhole.div.1 (div m)) (z := y) (funext fun p => (congrFun poles p.1).symm.trans (max_eq_left (neg_nonneg.2 ((iff p).1 p.2))))
  obtain ⟨F, on, cone, number, n₁, n₂⟩ := formal O complete
  let t (c : ℂ) := K.net.test T' (weight N φ (c * ρ ·)) (V ⊓ y) χ'
  obtain ⟨i, nz⟩ : ∃ i : Ix, O.res (E i ∘ Subtype.val) (T'.op (rename (· ∘ Subtype.val) (ξ i)) (T'.op (X (V ⊓ y)) (t i.1))) ≠ 0 := by
    by_contra! none
    replace none i := eξ i ▸ eE i ▸ none i
    have none c m := (each c m χ' test).1.imp fun _ k => And.intro k fun l x => none (⟨c, m⟩, l, x)
    obtain ⟨⟨_, x⟩, _, x'⟩ := And.intro (none 1 (.inl rfl)) (none .I (.inr rfl))
    have sum := number on 1 χ' _ _ _ 1 (test.mono (by simp)) (Near.Cross.restricts_todd_of_cone_eq (O.liesOn ⟨my, cross.fibre.2⟩ (.of_le cross.fibre.2 le_rfl)) cone) fun U k => by
      rw [one_mul, ← poles, ← counts U k, op_apply, Near.Cross.act_comm]; rfl
    rw [Finset.sum_pair (by simp [Complex.ext_iff]), n₁ on O cone _ _ x.1 x.2, n₂ on O cone _ _ x'.1 x'.2, add_zero] at sum
    simp only [ψ', sub_add_cancel] at sum
    have pro : IsProfile (fun t => ψ t * (ρ t * wide 0 t * wide 0 t)) 0 :=
      ⟨near.smooth.mul ((r.smooth.mul (wide 0).contDiff).mul (wide 0).contDiff), fun t n => near.near t (left_ne_zero_of_mul n)⟩
    have p t : 0 ≤ ψ t * (ρ t * wide 0 t * wide 0 t) := mul_nonneg (mem t).1 (mul_nonneg (mul_nonneg (nn t) (wide 0).nonneg) (wide 0).nonneg)
    obtain ⟨l, q⟩ := heavy pro p (by simp [one.self_of_nhds, top, (wide 0).one_of_mem_closedBall (Metric.mem_closedBall_self (wide 0).rIn_pos.le)])
    have cancel {c : ℝ} {f : ℕ → ℝ} (s : HasSum (c * f ·) 0) (z : c ≠ 0) : HasSum f 0 := (hasSum_mul_left_iff z).1 (by rwa [mul_zero])
    refine q.not_ge (le_hasSum (cancel sum ?_) l fun _ _ =>
      Near.Cross.mass_nonneg K (fun _ => id) (Near.Cross.smooth_square K tame (lip pro) pro.compact) (fun _ => mul_nonneg (p _) (Complex.normSq_nonneg _)) _)
    exact mul_ne_zero (by simp [Near.Cross.factor_ne, FormsAsCovers.Graph.GraphBandOrders.step_pos.ne', NeZero.ne, Ideal.absNorm_eq_zero_iff, v.ne_bot]) re
  have mE : E i ∈ Submodule.span ℝ s := Submodule.subset_span (.inl ⟨i, rfl⟩)
  replace acts : ∀ u ∈ Submodule.span ℝ s, u ∘ Subtype.val ∈ T'.Div := Submodule.span_le (p := T'.Div.comap (.funLeft ℝ ℝ Subtype.val)) |>.2 acts
  obtain ⟨U, mU, nz⟩ : ∃ U ∈ Submodule.span ℝ s,
      T'.op (rename (· ∘ Subtype.val) (ξ i)) (T'.op (X (V ⊓ y)) (t i.1)) (T'.twist (U ∘ Subtype.val) (O.cone (E i ∘ Subtype.val))) ≠ 0 := by
    contrapose! nz
    refine todd_const (Q := fun M => ∃ U ∈ Submodule.span ℝ s, T'.twist (U ∘ Subtype.val) (O.cone (E i ∘ Subtype.val)) = M) (acts _ mE) ?_ ?_ _ ⟨0, zero_mem _, T'.twist_zero _⟩ <;>
      rintro _ ⟨U, m, rfl⟩
    exacts [⟨_, add_mem (neg_mem mE) m, T'.twist_add (neg_mem (acts _ mE)) (acts _ m) _⟩, nz U m]
  refine ⟨i.1, i.1.2, fun B above => ((eventually_countable_ball count).2 fun u m => eventually_div (div m)).mono fun T all dim k χ O₀ bound volume => ?_⟩
  replace all : ∀ u ∈ Submodule.span ℝ s, u ∈ T.Div := Submodule.span_le.2 all
  obtain ⟨k', bound'⟩ := thick_top.exists_op bound (ξ i)
  refine ⟨k', _, T.twist U (T.cone (E i) O₀), _, mul_ne_zero a0 nz, (thick_liesOn _).twist _ ((liesOn_cone ⟨all _ mE, pE i⟩ _).of_le 4 fun p q => ?_), bound', ?_⟩
  · have fibre := q.trans_le (lE i p)
    let x : S := ⟨p, (iff p).2 (le_of_lt (by simpa using fibre))⟩
    have le := (congrFun (eE i) x).trans_le (((part _ _ _).2.2 x).trans (min_le_left ..))
    exact le.trans (above x (poles ▸ fibre) (q.trans_le le))
  have lim := tendsto_act (thick_liesOn _) (each _ i.1.2 χ' test).2 (MvPolynomial.aeval T'.log (rename (· ∘ Subtype.val) (ξ i))) ((thick_liesOn _).twist (U ∘ Subtype.val)
    ((O.liesOn (D := E i ∘ Subtype.val) ⟨acts _ mE, fun _ => pE i _⟩ (eE i ▸ .of_le (part _ _ _).2.1 ((part _ _ _).2.2.trans inf_le_right))).mono fun p _ => eE i ▸ (part _ _ _).2.2 p))
  rw [← op_apply, map_smul] at lim
  refine lim.congr fun j => .trans ?_ (.trans (op_of_hilbert (T := T) (T' := T') (χ := χ) (χ' := χ') (M := T.twist U (T.cone (E i) O₀))
    (M' := T'.twist (U ∘ Subtype.val) (O.cone (E i ∘ Subtype.val))) (.subtype (· ∈ S)) (const.trans dim.symm) (fun u m => ⟨all u m, acts u m⟩) (fun u m => ?_) (ζ := η i j)
    (MvPolynomial.mem_supported.2 fun u m => Submodule.subset_span (.inr (Set.mem_iUnion₂.2 ⟨i, j, m⟩)))) ?_)
  · simp only [η, map_mul, MvPolynomial.rename_rename]; rfl
  · have sum := bound.additive (T.ext_twist (u + U) (T.ext_cone ⟨all _ mE, pE i⟩ O₀)) trivial trivial trivial
    have m' := add_mem m mU
    rw [← T.twist_add (all _ m') (neg_mem (all _ mE)), volume _ (all _ m'), volume _ (all _ (add_mem m' (neg_mem mE))), ← sub_eq_add_neg] at sum
    rw [← T.twist_add (all _ m) (all _ mU), eq_sub_of_add_eq' sum.symm, ← hilbert _ (.inl ⟨i, rfl⟩) (pE i) (lE i) _ m']
    exact congrArg χ' (T'.twist_add (acts _ m) (acts _ mU) _).symm
  · rw [← op_mul, mul_comm]

end FormsAsCovers.Infinity.True
