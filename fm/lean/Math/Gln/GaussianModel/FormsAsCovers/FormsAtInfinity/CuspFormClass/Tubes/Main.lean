import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.Weights
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.Patch
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.TubeEdges
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.RealThomPolynomial

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.Tubes

open Filter Topology NumberField Patch
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open Polar (move complex large Labels)
open Tests.Flat (std)
open Tests.Global (mark span frames)
open Near.Copy (Unimodular push Many Parts IsWhole)
open FormsAsCovers.Graph (IsDivisor)
open scoped Classical

variable {n k N j d : ℕ} {P : Type} [Divisors P] {x : Point k}

theorem eventually_atlas [NeZero k] (L : Labels k P) : ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Norm.Fibre Y), IsWhole Y → F.z = L.z → F.H = H →
    ∀ N ≥ 3, ∀ κ, ∃ A : Norm.Atlas k F, L.IsAtlas A N κ y₀ := by
  obtain ⟨y₁, pos, h⟩ := L.exists_atlas
  filter_upwards [Ioc_mem_nhdsGT pos] with y₀ le
  refine h.mono fun H h Y F hY ez eH N three κ => ?_
  obtain ⟨A, a⟩ := h F hY ez eH N three κ
  have s : Polar.domain k y₀ ⊆ A.Ω := a.domain ▸ fun _ m => ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.trans_le le.2⟩
  exact ⟨⟨A.Γ, A.discrete, A.At, A.same, _, Polar.isOpen_domain y₀, fun m => A.ne (s m), fun h i c => A.coord h i (c.imp fun _ => .imp_left (·.trans s)), fun h m => A.flat h (s m)⟩,
    a.group, a.labels, rfl, ⟨a.crude.count, fun a b c d => ⟨a, b, c, d⟩, a.crude.frame.imp fun _ h R x m => h R x (s m)⟩,
    fun D ε p => (a.sharp D ε p).imp fun _ h K l x m => h K l x (s m), a.base.imp fun _ h K l x m => h K l x (s m)⟩

theorem Generic.move (h : Generic x) {a γ : Matrix (Fin k) (Fin k) ℂ} (u : IsUnit a.det) (v : IsUnit γ.det) : Generic (move a γ x) :=
  ⟨mt (Matrix.eq_zero_of_mulVec_eq_zero u.ne_zero) h.1, mt (Matrix.eq_zero_of_vecMul_eq_zero v.ne_zero) h.2.1, by
    rw [detAt, Exact.move_fst, Matrix.det_mul, Matrix.det_mul]; exact ((u.mul h.2.2.isUnit).mul v).ne_zero⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero (frank n)] {pr : P → Graph.Pair n} {K : Complexify n (frank n)} (S : Planar K pr)

theorem Planar.exists_isPatch [NeZero N] {W D ε δ t l} {T : Near.Copy.Tubes j N d pr W D ε δ t l} {u} (real : IsTrue K T u) (pε : 0 < ε) {y₀} (small : IsSmall K ε y₀)
    (leaf : ∀ {c b}, IsComplex K c → InPatch c ε b → ∃ x, Represents K b.toBallForms x) :
    ∃ C > 0, ∀ (o h : Unimodular n) {Y : Tests.Space P} {F : Norm.Setup Y} {A : Norm.Atlas (frank n) F.toFibre}, IsWhole Y → F.z = S.labels.z → A.At = S.Lies N o →
      (∀ x ∈ A.Ω, S.labels.Lifts F.toFibre x ∧ S.labels.Flat F.H x) → (∀ s, (fun p => (u s).1 (h, p)) ∈ F.Tame) →
        IsPatch K A (Joins N K o h) (back K h) (ε / 2) δ C W (fun p => T.e (h, p)) (fun p => T.data.m (h, p)) (fun p => T.data.g (h, p))
          (MvPolynomial.rename (fun v p => v (h, p)) (polyOf u)) := by
  obtain ⟨⟨C₁, thin⟩, C₂, E, finds, ee⟩ := And.intro real.thin T.finds
  obtain ⟨C, l₁, l₂⟩ := exists_ge_ge C₁ C₂
  refine ⟨C.exp, C.exp_pos, fun o h Y F A hY ez eA loc tame => ?_⟩
  have zed p : F.z p = (pr p).chain.z := ez ▸ S.z_eq p
  have moved p : (Many.pair (j := j) pr (h, p)).chain.z = F.z p := (Grand.Chain.smul_z ..).trans (zed p).symm
  have pos {p y} (l : A.At p y) : 0 < F.z p := by rw [eA] at l; exact ez ▸ l.choose_spec.1.pos
  have label {p o γ} (z : 0 < F.z p) (q : 0 < T.e (h, p)) (joins : Joins N K o h γ) :
      ∃ y, S.Lies N o p y ∧ OnTube K (ε / 2) C.exp (W p / F.z p) (T.data.m (h, p)) (T.data.g (h, p)) (move (back K h) (complex γ.1) y) := by
    have lab := T.data.labelled _ q
    generalize T.data.g (h, p) = g at lab
    cases lab with
    | sharp e => exact (z.ne' (by rwa [Tube.view_z, moved] at e)).elim
    | @blurred b patch cells =>
    have wide := patch.mono (half_le_self pε.le); have hb := patch.1
    obtain ⟨pW, up, lo⟩ := thin _ b q wide
    rw [Many.view_eq] at wide hb
    obtain ⟨x, r⟩ := leaf S.isComplex_look wide
    have near := (inPatch_iff patch.1 r).1 patch; have pos := rho_pos hb
    rw [moved] at up lo; rw [rho_eq_radius r] at up lo pos
    obtain ⟨y, lies, e⟩ := S.exists_lies ⟨b, hb, rfl, r⟩ (cells_iff.1 cells) (det_ne K (a := 1) (γ := 1) (by simpa using small.drift (near.trans (half_le_self pε.le)))) joins
    refine ⟨y, lies, e ▸ ⟨near, congrArg Tests.Global.columns (g_eq r), div_pos pW z, pos, ?_, fun m => ?_⟩⟩ <;> rw [← Real.exp_log pos, ← Real.exp_add, Real.exp_le_exp]
    · linarith [(div_le_iff₀ z).2 up]
    · linarith [((le_div_iff₀ z).2 (lo m)).trans_eq (mul_div_assoc ..)]
  refine ⟨fun p => ee ▸ le_max_right .., pos, fun {p y} l q => ?_, fun z q => eA ▸ label z q, fun {p y γ} l joins near le => ?_, fun {x γ} mem joins near c => ?_⟩
  · obtain ⟨x, lies, on⟩ := label (pos l) q joins_one
    obtain ⟨γ, joins, c, d, one, rfl⟩ := S.exists_joins (eA ▸ l) lies
    rw [Polar.move_rescale, Polar.move_move, Units.val_one, map_one, mul_one, mul_one] at on
    exact ⟨γ, joins, (congrArg _ (rescale_inv one).2).mpr (on.rescale (rescale_inv (x := y) one).1)⟩
  · obtain ⟨b, c, d, one, hb, cells, r⟩ := S.exists_ball (eA ▸ l) joins
    have low := finds.le_of_blurredBall (p := (h, p)) (b := b) (by rwa [Many.view_eq, inPatch_iff hb r, phase_invariant_gap K c d one]) (cells_iff.2 cells)
    rw [← phase_invariant_radius K c d one, ← rho_eq_radius r, ← Real.exp_log (rho_pos hb), ← Real.exp_add, Real.exp_le_exp, ← mul_div_assoc, le_div_iff₀ (pos l)] at le
    rw [Tube.view_z, moved] at low
    have : 2 * W p ≤ E (h, p) := by nlinarith [pos l]
    rw [ee]; change W p ≤ max (min (E (h, p) - W p) (3 * W p)) 0
    generalize E (h, p) = x at this; clear * - this; grind
  obtain ⟨⟨k, chart⟩, v, unit, ev⟩ := And.intro (Generic.exists_chart (A.ne mem)) (S.exists_unit h)
  convert chart.hasForm (A := A) (A.ne mem) (fun s => ⟨_, tame s⟩) (fun s => chart.reads (A.ne mem) eA hY ez (loc x mem).1 (loc x mem).2 (Submodule.smul_mem _ (-wt s) unit) ?_) c using 2
  · exact (Thom.graded_hom (MvPolynomial.rename (R := ℝ) fun (v : Many n P j → ℝ) p => v (h, p)).toRingHom).thomPoly fun a => by unfold Thom.slots; split_ifs <;> simp
  filter_upwards [Generic.eventually (A.ne mem), ((continuous_gap K).comp continuous_move).continuousAt.eventually_le_const (near.trans_lt (half_lt_self pε))] with y gen near p l
  obtain ⟨b, c, d, one, hb, cells, r⟩ := S.exists_ball (eA ▸ l) joins
  have gen := (gen.move (Matrix.isUnit_det_of_right_inverse (S.back_mul_fore_eq_one (h := h))) (isUnit_complex γ.isUnit)).rescale one
  obtain ⟨ν, -, a⟩ := ev ⟨b, hb, rfl, r⟩ gen.2.2 1
  rw [Units.val_one, map_one] at a
  have gen := gen.move (γ := 1) (Matrix.isUnit_det_of_left_inverse (S.back_mul_fore_eq_one (h := h))) (by simp)
  have := zed p ▸ pos l
  refine ⟨ν, _, a, (real.values s h p b _ ⟨by rwa [Many.view_eq, inPatch_iff hb r, phase_invariant_gap K c d one], cells_iff.2 cells, r⟩).trans ?_⟩
  rw [weight_level s _ _ (exp_phase _) _ gen.1, gen.level, S.z_eq, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, frameComplexMatrix, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

theorem Planar.exists_orbits {ι} (m : Matches K ι) : ∀ᶠ y₀ in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ {φ μ}, Tests.Cusp.IsTame N φ →
    (∀ x, ∃ f, Capelli.IsOrbit ι φ x f ∧ Capelli.HasCharacter μ f) → (∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) →
    ∃ (I : Type) (_ : Fintype I) (κ : I → S.labels.Cell) (g : I → Capelli.Weights (frank n)), (∀ c, ∃ x, RamanujanBound.Cusp.compArch x = 1 ∧ Capelli.IsOrbit ι φ x (g c)) ∧
      (∀ c, Exact.Cuspidal N μ (g c)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {j d W D δ t l} (T : Near.Copy.Tubes j N d pr W D ε δ t l) {u}, IsTrue K T u → 0 < δ → ∀ (f : Parts n δ) {χ},
        (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ min δ ε) →
        (∀ x ∈ frames n, HasSum (fun i => f.c i * push (mark N (f.h i).1) (f.w i) (span N x)) (Tests.Cusp.weight N φ χ (span N x))) →
        ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (hY : IsWhole Y) (F : Norm.Setup Y), F.z = (fun p => (pr p).chain.z) → F.H = H →
          ∀ (A : I → Norm.Atlas (frank n) F.toFibre) {τ V η} (s), (∀ c, S.labels.IsAtlas (A c) N (κ c) y₀) → (∀ c, IsSlender (A c).At F.z τ V W y₀ η) →
            IsDivisor V → IsDivisor W → (∀ σ, |σ| ≤ 2 * η → χ σ = 1) → IsFibreComponentAtlas A τ V W ((T.copies f hY s).patches (polyOf u)) fun c => g c := by
  obtain ⟨⟨y₁, p₁, lifts⟩, ⟨y₂, p₂, flat⟩, ⟨r, p₃, leaf⟩, B, pB, sized⟩ :=
    And.intro S.labels.eventually_lifts (And.intro S.labels.eventually_flat (And.intro (exists_leaf K) (exists_sized K)))
  obtain ⟨e, ne, power⟩ := ((eventually_ne_atTop 0).and (late (Polar.pol fun R => B * R))).exists
  filter_upwards [Ioc_mem_nhdsGT p₁, Ioc_mem_nhdsGT p₂, Ioc_mem_nhdsGT two_pos] with y₀ l₁ l₂ l₃ N _ three φ μ tame orbits decays
  obtain ⟨I, _, o, all, apart⟩ := exists_components N K
  choose g orbit cusp frame value using fun c => m.exists_orbit tame orbits decays (o c)
  refine ⟨I, ‹_›, fun c => S.cell (o c), g, orbit, cusp, ?_⟩
  filter_upwards [eventually_small K l₁.1, Ioc_mem_nhdsGT p₃, S.eventually_push N, Ioo_mem_nhdsGT (show (0 : ℝ) < 5⁻¹ by simp)]
    with ε small ⟨pε, lε⟩ off tiny j d W D δ t l T u real pδ f χ supp sum
  obtain ⟨C, pC, patch⟩ := S.exists_isPatch real pε small fun c h => leaf c (h.mono lε)
  have half := half_le_self pε.le
  replace small : IsSmall K (ε / 2) y₀ := ⟨by grw [half, small.1], fun x l => small.2 x (l.trans half)⟩
  replace sized (i : ℕ) : Exact.Sized ((i + 2) ^ e) (back K (f.h i)) := (sized _ _ S.toReal_back.symm).mono ((power _ (by simp)).trans' (by
    rw [show Tests.Global.size (f.h i).1.1.1⁻¹ = (f.h i).size from max_comm ..]; gcongr; linarith [f.size i]))
  have dominated s := let ⟨M, d⟩ := (Near.Copy.eventually_domLE (Near.Copy.isWhole.div.1 (u s).2)).exists
    Near.Arch.eventually_dominates (u := fun i p => (u s).1 (f.h i, p)) (R := fun i : ℕ => (i + 2) ^ (j + 2)) (fun _ => by positivity) (Polar.summable_squares.mul_left |M|)
      fun i => (Many.domLE (d.mono (le_abs_self M)) (f.h i)).mono (by grw [f.pow_le i le_rfl]; apply le_of_eq; field_simp; ring)
  filter_upwards [lifts, flat, eventually_all.2 dominated] with H lifts flat dom Y hY F ez eH A τ V η s atlas slender dV dW one
  replace ez : F.z = S.labels.z := ez.trans (funext S.z_eq).symm
  replace patch c i := patch (o c) (f.h i) hY ez (atlas c).labels (fun x m => by
    rw [(atlas c).domain] at m
    exact ⟨lifts _ hY ez eH x m.1 m.2.2.1 (m.2.2.2.le.trans l₁.2), eH ▸ flat x m.1 m.2.1 m.2.2.1 (m.2.2.2.le.trans l₂.2)⟩) fun s => ⟨_, by positivity, dom s F hY eH i⟩
  refine ⟨fun {a b _ _ _} p q _ _ => ?_, fun i U fin on esc => ?_, fun i => ?_, ?_⟩
  · rw [(atlas _).labels] at p q; exact apart _ _ _ (S.exists_joins p q).choose_spec.1
  · obtain ⟨c, γ, joins⟩ := all (f.h i)
    exact (patch c i).escape small (sized i).unit (atlas c).domain (slender c) joins (hY.div.2 dV) (hY.div.2 dW) fin on (esc c)
  · obtain ⟨c, γ, joins⟩ := all (f.h i)
    exact ((patch c i).edge small (sized i).unit (atlas c).domain (slender c) joins pC).imp fun _ h U l fin on => ⟨c, h U l (fin.1.and on)⟩
  refine (eventually_all.2 fun c => eventually_covers small (atlas c).domain (atlas c).group three (slender c) pC pδ l₃.2 ne).exists.imp fun B covers c x mem => ?_
  have det := ((A c).ne mem.1).2.2
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero (.of x.1) det
  have each i : ∃ h, h x.1 = push (mark N (f.h i).1) (f.w i) (span N (frameOf K (o c) G)) ∧ Covers (A c) V W ((T.copies f hY s).patches (polyOf u)) B x i h := by
    have near y ne := (supp i y ne).trans (min_le_right ..)
    by_cases good : ∃ γ, Joins N K (o c) (f.h i) γ ∧ drift K (move (back K (f.h i)) (complex γ.1) x) < 5⁻¹
    · obtain ⟨γ, joins, lt⟩ := good
      exact ⟨f.w i ∘ _, (S.push_eq (fun _ ne => norm_le_dist.trans ((near _ ne).trans tiny.2.le)) rfl joins lt.le).symm,
        covers c (patch c i) (sized i) (fun _ => rfl) (f.gentle i) (f.support i) mem.1 joins lt⟩
    exact ⟨0, .symm (by_contra fun ne => good ((off near (frame c G) rfl ne).imp fun _ => .imp_right (·.trans_lt tiny.2))),
      (patch c i).covers_zero small (sized i).unit rfl mem.1 (fun γ a b => good ⟨γ, a, b⟩) B⟩
  choose h eq covers using each
  have narrow : |Real.log ‖detAt x‖| ≤ η := le_of_tendsto_of_frequently (Polar.continuous_det.continuousAt.norm.log (norm_ne_zero_iff.2 det)).abs <|
    ((mem_closure_iff_frequently.1 mem.2).and_eventually ((A c).isOpen.eventually_mem mem.1)).mono fun y ⟨⟨p, pV, l⟩, m⟩ => by
      rw [(atlas c).domain] at m; exact ((slender c).near.choose_spec p y l m.2.2.1 m.2.2.2 pV).1
  have sum := sum _ (frame c G)
  rw [Tests.Cusp.weight, value, spot_frameOf, one _ (by rw [abs_neg, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left narrow two_pos.le), one_mul] at sum
  exact ⟨h, by simp only [eq]; exact sum, covers⟩

theorem Planar.exists_isFibreComponentAtlas {ι} (m : Matches K ι) : ∀ᶠ y₀ in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ {φ μ}, Tests.Cusp.IsTame N φ →
    (∀ x, ∃ f, Capelli.IsOrbit ι φ x f ∧ Capelli.HasCharacter μ f) → (∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) →
    ∃ (I : Type) (_ : Fintype I) (κ : I → S.labels.Cell) (g : I → Capelli.Weights (frank n)), (∀ c, Exact.Cuspidal N μ (g c)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {j d W D δ t l} (T : Near.Copy.Tubes j N d pr W D ε δ t l) {u}, IsTrue K T u → 0 < δ → ∀ (f : Parts n δ) {χ},
        (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ min δ ε) →
        (∀ x ∈ frames n, HasSum (fun i => f.c i * push (mark N (f.h i).1) (f.w i) (span N x)) (Tests.Cusp.weight N φ χ (span N x))) →
        ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (hY : IsWhole Y) (F : Norm.Setup Y), F.z = (fun p => (pr p).chain.z) → F.H = H →
          ∀ (A : I → Norm.Atlas (frank n) F.toFibre) {τ V η} (s), (∀ c, S.labels.IsAtlas (A c) N (κ c) y₀) → (∀ c, IsSlender (A c).At F.z τ V W y₀ η) →
            IsDivisor V → IsDivisor W → (∀ σ, |σ| ≤ 2 * η → χ σ = 1) → IsFibreComponentAtlas A τ V W ((T.copies f hY s).patches (polyOf u)) fun c => g c :=
  (S.exists_orbits m).mono fun _ h N _ three _ _ tame orbits decays => let ⟨I, fin, κ, g, _, h⟩ := h N three tame orbits decays; ⟨I, fin, κ, g, h⟩

end FormsAsCovers.Infinity.True.Tubes
