import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.BoundaryNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.TranslatedBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.SquareConditions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalConstancy
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.NearlyFiniteTests

noncomputable section

namespace FormsAsCovers.Summit.Far.WingBlurStep

open Filter Topology Set Main Summit.Boundary Joint Transport
open Fibres (FactorWithLines polars polars_mem)
open Real (exp exp_pos)
open Grand (resGL)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Cover.Model (Special)
open Long (Plain fixedFactorDivisors)
open Robustness.ExactTestTheory (relabel)

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X X₀ X₁ : Summit.Model P d} {H : (convex P).Convex} {ρ : P → P}

theorem polars_le : polars P ≤ Exact.polarisations P :=
  le_countableGenerate_iff_of_countableInterFilter.2 (forall_mem_image.2 fun _ c => polars_mem (Tests.Space.mem_div (Y := convex P) c))

theorem nearlyFinite_smul {𝓖 l} {p : I → Deg H} {t} {c : ℝ} (h : Diagonal.NearlyFinite X 𝓖 l p t) (z : 0 < c) : Diagonal.NearlyFinite X 𝓖 l p (c • t ·) := by
  obtain ⟨M, M0, h⟩ := h
  refine ⟨c * M, by positivity, fun ε p => (h _ (div_pos p z)).imp fun _ => .imp_right <| .imp fun _ => .imp_right fun h _ _ _ _ dom a b => (h dom a b).imp fun T =>
    .imp_right (.imp (fun h j _ _ thick => (h j thick).imp_right fun l => ?_) (by rw [div_div]; exact id))⟩
  rwa [LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul, abs_of_pos z, ← le_div_iff₀' z, mul_div_right_comm]

variable (X₀ X₁ ρ) in
def Receives : Prop := ∃ (f : X₀.EventualHom X₁ (· ∘ ρ)) (κ : _), ∀ᶠ n in Grand.Variety.late, f.change n = κ

omit [NeZero d] in
theorem Receives.line : Receives X₀ X₁ ρ → Receives X₀.line X₁.line (Prod.map ρ id)
  | ⟨f, κ, h⟩ => ⟨f.line, (Line.rational X₀.k X₀.F ℚ).lift (Line.rational X₁.k X₁.F ℚ) κ, h.mono fun _ e => e ▸ rfl⟩

variable {G : Given} {C : Choices G} {α : Type} [Finite α] (w : FactorWithLines C.pr C.total X) (turn : (α → Special G.n) → P → P)

structure Turned : Prop where
  one : turn 1 = id
  pulls (g) : Exact.Pulls (turn g)
  inv (g p) : turn g⁻¹ (turn g p) = p
  fixed (g) {s u} : Plain w s u → u ∘ turn g = u
  factor : ∀ x ∈ w.l, ∃ i, ∀ g p, x.1 (turn g p) = Prod.map ((g i)⁻¹ • ·) id (x.1 p)

variable {w turn} {s : ℝ} {k : List (((P → C.T.P × ℝ) × ℂ) × Bool)} {U₀ : P → ℝ} (T : Turned w turn) (sound : IsSound w) (Λ : Subgroup (Special G.n))

local notation "𝓜" => comap (fun g : Special (Given.n G) => resGL (Given.n G) (Matrix.SpecialLinearGroup.toGL g)) (𝓝 1)

include T in
omit [Finite α] in
theorem Turned.moved (s) {x} (m : x ∈ w.l) {U} (u : U ∈ 𝓝 1) :
    ∀ᶠ g in Filter.pi fun _ => 𝓜 ⊓ 𝓟 Λ, ∃ γ ∈ U, γ ∈ Grand.linearGL G.n ∧ Exact.Slope.Moved (C.T.moved C.k) γ (place s x.1) (place s x.1 ∘ turn g) := by
  obtain ⟨i, e⟩ := T.factor x m
  filter_upwards [((tendsto_inf_left tendsto_comap).comp (tendsto_eval_pi (fun _ : α => 𝓜 ⊓ 𝓟 Λ) i)).eventually_mem (inv_mem_nhds_one _ u)] with g near
  refine ⟨resGL G.n (g i)⁻¹.toGL, by simpa using near, Grand.restrictScalarsGL_mem _ _, Long.pulls_factor m, fun _ c => T.pulls g (Long.pulls_factor m c), fun p => ?_, fun p => ?_⟩ <;>
    simp only [Function.comp, place, e]
  exacts [Short.takes_place _ s _, rfl]

include T sound in
set_option maxHeartbeats 800000 in
theorem Turned.eventually_finite [Countable Λ] (eq : k.map Prod.fst = w.l) : ∀ᶠ H in polars P, ∀ S : Scale X, S.H = H → ∀ ⦃Z u : Deg S.H⦄ (X') ⦃ν : S.I → ℝ⦄ ⦃c : ℝ⦄,
    IsSaturatedBaseScale w s S → IsConvex (Z.1 - S.B.1) → (∃ L, IsConvex ((L : ℝ) • Z.1 - C.fast ∘ w.σ)) → IsAmple (X.self.all.rich S.H) u → Diagonal.IsLarge u.1 → 0 ≤ Z.1 → 0 < c →
      (∀ᶠ i in S.l, c * S.N i ≤ ν i) → Diagonal.NearlyFinite (d := d) X' ((Filter.pi fun _ => 𝓜 ⊓ 𝓟 Λ).map turn) S.l (u + ν · • Z) (test w s (raw s k) (spare w s) S) := by
  obtain ⟨_, -, rigs⟩ := Short.exists_rig sound
  obtain ⟨L, rigs⟩ := rigs s
  choose ρ _ val using fun n : ℕ => rigs (n + 1) (by simp) (n + 1)⁻¹ (by positivity)
  have lines {υ} (m : υ ∈ units w s (spare w s)) : Plain w s υ := (Plain.line 1 m).congr fun _ => one_mul _
  have keeps (n g) : Exact.Pulls (turn g) ∧ (ρ n).b.Z ∘ turn g = (ρ n).b.Z := ⟨T.pulls g, T.fixed (s := s) g ((ρ n).base ▸ List.sum_induction _ (fun _ _ => .add) .zero
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ m => (Plain.wall 1 m).congr (by simp [Exact.thin]), List.forall_mem_map.2 fun _ m => (lines m).posPart⟩))⟩
  filter_upwards [eventually_countable_forall.2 fun n => Diagonal.eventually_nearlyFinite ((ρ n).lineTestList ⟨k, eq⟩) (𝓖 := (Filter.pi fun _ => 𝓜 ⊓ 𝓟 Λ).map turn)
      (Γ := turn '' univ.pi fun _ => Λ)
      (by rw [← T.one, ← Filter.map_pure]; exact map_mono (le_pi.2 fun _ => tendsto_inf.2 ⟨tendsto_comap_iff.2 (by simp [Tendsto]), by simp⟩))
      (eventually_map.2 (.of_forall (keeps n))) (fun x m => by
        obtain m | m := List.mem_append.1 m <;> obtain ⟨y, i, rfl⟩ := List.mem_pmap.1 m
        · exact Scales.settles_spare _ _ _ (eventually_map.2 (.of_forall (T.fixed · (lines (List.mem_append_right _ i)))))
        have m : y.1 ∈ w.l := eq ▸ List.mem_map_of_mem i
        obtain ⟨e₁, e₂, e₃⟩ := (ρ n).same y.2
        exact ((ρ n).serves _ m y.2).settles (by rw [e₁, e₂, e₃]; exact (C.classes.far.cauchy _).lower sound.costs)
          (by rw [e₁, e₂, e₃]; exact (C.classes.calm _).lower sound.costs) fun U u => eventually_map.2 ((T.moved Λ s m u).mono fun g ⟨γ, a, b, c⟩ =>
            ⟨T.pulls g, (keeps n g).2, γ, a, b, fun p => ⟨c.takes p, c.line p⟩⟩)) ((countable_univ_pi fun _ => (‹_› : (Λ : Set (Special G.n)).Countable)).image _),
    polars_mem (Tests.Space.mem_div (Y := convex P) (convex_add (Short.convex_sum (Short.convex_rounds w s)) L.2))]
  rintro _ key mem S rfl Z u X' ν c heavy more ⟨K, fast⟩ am large Z0 c0 le
  obtain ⟨n, -, above⟩ := (((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const two_pos).eventually (eventually_above am ⟨_, mem⟩)).exists
  have cZ : IsConvex Z.1 := convex_of (convex_add more S.B.2)
  have p : (0 : ℝ) < Short.count w := Nat.cast_pos.2 (Nat.succ_pos _)
  have walls := convex_add ((ρ n).under heavy) (convex_smul more p.le)
  replace key := nearlyFinite_smul (key n X' (H := fun _ => S.H) (p := (u + ν · • Z)) (S.lim.const_mul_atTop (div_pos c0 p)) (by
    filter_upwards [le, (S.lim.const_mul_atTop c0).eventually_ge_atTop (2 * (Short.count w + K))] with i le late
    have z := mul_pos c0 (S.pos i)
    exact ⟨large.imp fun _ ⟨p, l⟩ => ⟨p, l.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (smul_nonneg (z.le.trans le) Z0)) p.le)⟩, ((convex P).polar S.H).2,
      convex_of (convex_add (convex_add (convex_smul above (x := 2 / (n + 1)) (by positivity)) (convex_smul (convex_add walls fast) zero_le_two))
        (convex_smul cZ (sub_nonneg.2 (late.trans le)))) (by rw [val, (ρ n).base]; push_cast; match_scalars <;> field_simp <;> ring),
      convex_of (convex_add (convex_add (u := u.1) am.nef (convex_smul walls (div_pos z p).le)) (convex_smul cZ (sub_nonneg.2 le)))
        (by push_cast; match_scalars <;> field_simp <;> ring)⟩)) (inv_pos.2 (pow_pos (div_pos c0 p) ((ρ n).lineTestList ⟨k, eq⟩).length))
  rw [inf_of_le_left (le_principal_iff.2 (image_mem_map (pi_mem_pi finite_univ fun _ _ => mem_inf_of_right (mem_principal_self _))))] at key
  simp only [mul_pow, mul_smul, inv_smul_smul₀ (pow_pos (div_pos c0 p) _).ne'] at key
  rwa [(ρ n).test_eq ⟨k, eq⟩ sound S]

theorem Weighs.bears {U Z : Deg H} (h : Weighs w s U₀ U Z) {p : P → ℝ} {N : ℝ} (z : 0 ≤ N) (c : IsConvex (p - (U.1 + N • Z.1))) : (∀ υ ∈ spare w s, IsConvex (p - N • υ⁺)) ∧
    ∀ x ∈ w.l, Robustness.ExactTestTheory.Bears C.classes.far.H C.classes.far.Z (exp (s ^ 2)) p N (place s x.1) :=
  have wall (u) (m : u ∈ Short.walls w s) : IsConvex (p - N • u) := convex_of (convex_add (convex_add c h.nef) (convex_smul (h.walls u m) z))
  ⟨fun _ m => wall _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ m))), fun _ m =>
    ⟨convex_of (convex_add (convex_smul (convex_add c (convex_smul h.cvx z)) (exp_pos (s ^ 2)).le) (h.top _ (List.mem_append_left _ (List.mem_map_of_mem m)))),
      wall _ (List.mem_append_left _ (List.mem_map_of_mem m)), wall _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem m))))⟩⟩

variable (w s) in
structure Cuts (j : ℕ) (δ : ℝ) (Z : P → ℝ) (D : Set (P → ℝ)) (u : P → ℝ) : Prop where
  finite : D.Finite
  small : ∀ u ∈ D, 0 ≤ u ∧ IsConvex (δ • Z + u) ∧ Plain w s (δ • Z - u)
  mem : u ∈ D
  le : u ≤ (core w s (spare w s) j)⁺
  below : ∀ u ∈ D, u ≤ δ • Z

include sound in
theorem Cuts.areSmall {j δ D u} {Z : Deg H} {N x : ℝ} (h : Cuts w s j δ Z.1 D u) (cZ : IsConvex Z.1) (z : 0 ≤ N) (l : δ * N ≤ x) : AreSmall X₁.self ((N • ·) '' D) (x • Z) :=
  forall_mem_image.2 fun v m => let ⟨a, b, c⟩ := h.small v m; have rest := convex_smul cZ (sub_nonneg.2 l)
    isSmall (smul_nonneg z a) ⟨convex_of (convex_add rest (convex_smul b z)), convex_of (convex_add rest (convex_smul (c.low sound).1 z))⟩

omit [NeZero d] in
theorem le_whole (S : Scale X) (i) : S.N i ≤ ⌈2 * S.N i⌉₊ := (le_mul_of_one_le_left (S.pos i).le one_le_two).trans (Nat.le_ceil ..)

abbrev whole (S : Scale X) [S.l.IsCountablyGenerated] (t : S.I → Test S.H) (D : S.I → Set (P → ℝ)) : Robustness.Scale S.I S.H :=
  ⟨S.l, (⌈2 * S.N ·⌉₊), tendsto_atTop_mono (fun _ => le_whole S _) S.lim, D, t⟩

include T sound in
set_option maxHeartbeats 1600000 in
theorem Turned.exists_good [Countable Λ] (ι : Special G.n →* α → Special G.n) (some : ∀ i, (∀ g, ι g i = g) ∨ ∀ g, ι g i = 1) (norms : HasNorms w X₀) (maps : ∀ g ∈ Λ, Receives X₀ X₁ (turn (ι g))) (pr Θ)
    {bases : Set (P → ℝ)} (plain : ∀ ⦃s u⦄, Plain w s u → (∃ a > (0 : ℝ), lower w ≤ a • u) → u ∈ bases) :
    letI F : Robustness.Factor X₁ := { WingBlurStep.factor X₁ w Λ pr (turn ∘ ι) Θ (slack d) with bases }
    ∃ U₀, IsConvex U₀ ∧ ∀ (s : ℚ) k, k.map Prod.fst = w.l → ∃ b > 0, ∀ ε > 0, ∃ β ∈ F.moves, β ⊆ turn ∘ ι '' Λ ∧ ∀ᶠ H in polars P, majorant ≤ H.1 →
      (∀ g ∈ Λ, H.1 ∘ turn (ι g) ∈ Deg H) → ∀ (S : Scale X) [S.l.IsCountablyGenerated], S.H = H → IsSaturatedBaseScale w s S → ∀ Δ > 0, ∀ᶠ j in atTop, ∀ᶠ δ in 𝓝[>] 0,
      ∀ ⦃U Z : Deg S.H⦄ ⦃D u⦄, Weighs w s U₀ U Z → IsConvex (Z.1 - S.B.1) → (∃ L, IsConvex ((L : ℝ) • Z.1 - C.fast ∘ w.σ)) → (∃ a > (0 : ℝ), lower w ≤ a • Z.1) → Cuts w s j δ Z.1 D u →
        F.IsGood (whole S (test w s (raw s k) (spare w s) S) fun i => (S.N i • ·) '' D) U Z β b Δ ε := by
  refine norms.imp fun U₀ => .imp_right fun norms s k eq => ?_
  obtain ⟨b, b0, norms⟩ := norms s k eq
  have c0 : 0 < (d + 1) * cost d d := mul_pos (by positivity) (cost_twist_constant_pos d d)
  refine ⟨_, mul_pos c0 b0, fun ε ε0 => ?_⟩
  have inv (g p) : turn (ι g⁻¹) (turn (ι g) p) = p := map_inv ι g ▸ T.inv ..
  have lim : Tendsto ι (𝓜 ⊓ 𝓟 Λ) (.pi fun _ => 𝓜 ⊓ 𝓟 Λ) := tendsto_pi.2 fun i => by
    obtain e | e := some i <;> simp only [e]
    exacts [tendsto_id, tendsto_inf.2 ⟨tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_const_nhds), by simp⟩]
  let l := k.map fun x => (C.classes.far.ζ x.2, place s x.1.1)
  have each {p : _ → Prop} (h : ∀ x ∈ w.l, ∀ a, p (C.classes.far.ζ a, place s x.1)) : ∀ x ∈ l, p x := List.forall_mem_map.2 fun x m => h _ (eq ▸ List.mem_map_of_mem m) _
  have cZ := have h := C.classes.far.dominates _ (.inl rfl); convex_of (v := C.classes.far.Z) (convex_smul (convex_add h.1 h.2) one_half_pos.le)
  have lines : ∀ υ ∈ spare w s, Plain w s υ := fun _ m => (Plain.line 1 (List.mem_append_right _ m)).congr fun _ => one_mul _
  obtain ⟨B, 𝓢, often, full⟩ := Robustness.ExactTestTheory.exists_full (d := d) (k := l) C.classes.far.convex cZ (Real.one_le_exp (sq_nonneg (s : ℝ))) C.classes.far.pos
    (each fun _ m a => ⟨(C.classes.far.exact a).lower sound.costs, Long.pulls_factor m⟩) fun υ m => ((lines υ m).posPart.low sound).1
  obtain ⟨K, K0, V, near, steady⟩ := Robustness.ExactTestTheory.exists_steady (d := d) (k := l) C.classes.far.convex cZ (Real.one_le_exp (sq_nonneg (s : ℝ))) C.classes.far.pos
    (each fun _ m a => ⟨(C.classes.far.exact a).lower sound.costs, Long.pulls_factor m⟩) (fun υ m => ((lines υ m).posPart.low sound).1)
    (each fun _ _ a => (C.classes.calm a).lower sound.costs) ε0
  obtain ⟨β, mem, moved⟩ := ((lim.eventually (w.l.finite_toSet.eventually_all.2 fun _ m => T.moved Λ s m near)).and
    (mem_inf_of_right (mem_principal_self _))).exists_mem
  choose! 𝓣 many steady using fun g (m : g ∈ β) => steady (ρ := turn (ι g)) (T.fixed (ι g) <| lines · ·) (each fun x i _ => (moved g m).1 x i)
  refine ⟨turn ∘ ι '' β, image_mem_map mem, image_mono (moved · · |>.2), ?_⟩
  filter_upwards [norms, polars_le often, T.eventually_finite (s := s) sound Λ eq,
    (eventually_countable_ball (Set.Countable.mono (s₂ := (Λ : Set _)) (moved · · |>.2) ‹_›)).2 fun g m => polars_le (many g m)]
  rintro H norms often finite many large stable S count rfl heavy Δ Δ0
  obtain ⟨edge, crude⟩ := norms large
  filter_upwards [edge 1 ⟨one_pos, le_rfl⟩ _ (div_pos Δ0 c0)] with j edge
  filter_upwards [edge, Ioc_mem_nhdsGT ε0] with δ edge ⟨δ0, tiny⟩ U Z D u h more fast ⟨a, a0, above⟩ cuts
  have gap (i) := convex_smul h.cvx (sub_nonneg.2 (le_whole S i))
  have le (i) : δ * S.N i ≤ ε * ⌈2 * S.N i⌉₊ := mul_le_mul tiny (le_whole S _) (S.pos i).le ε0.le
  have deg {g} (m : g ∈ Λ) (v : Deg S.H) : v.1 ∘ turn (ι g) ∈ Deg S.H := ((maps g m).choose.isPull.deg (stable g m) v).2
  have val {g} (m : g ∈ Λ) : relabel (H := S.H) (turn (ι g)) = (⟨_, deg m ·⟩) := funext fun v => dite_eq_left (deg m v)
  have fix (g p) : Z.1 (turn (ι g) p) = Z.1 p := congrFun (T.fixed (ι g) h.plain) p
  obtain ⟨u0, plus, minus⟩ := cuts.small u cuts.mem
  have bounded {g} (m : g ∈ Λ) : Robustness.Factor.IsBounded (X := X₁) { WingBlurStep.factor X₁ w Λ pr (turn ∘ ι) Θ (slack d) with bases }
      (whole S (test w s (raw s k) (spare w s) S) fun i => (S.N i • ·) '' D) (relabel (turn (ι g)) U) Z
      (fun i => Robustness.ExactTestTheory.moved (turn (ι g)) (test w s (raw s k) (spare w s) S i)) ((d + 1) * cost d d * b) Δ := by
    obtain ⟨f, κ, same⟩ := maps g m
    simp only [Robustness.ExactTestTheory.moved, val m]
    have am (i) : IsAmple (X₀.self.all.rich S.H) (U + S.N i • Z) := IsAmple.add (h := U) (by exact h.ample) (convex_smul h.cvx (S.pos i).le)
    refine ⟨f.deep same (stable g m) (crude S.pos S.lim h).1 b0.le (.of_forall fun i =>
      ⟨am i, (gap i).congr fun p => by dsimp; rw [fix]; ring, nofun, fun _ _ _ => rfl⟩), fun W ⟨cW, W0⟩ y y0 v cv above => ?_⟩
    have z := mul_pos (boundary_margin_pos (d := d)) y0
    have mem : y • W ∈ Deg S.H := (Submodule.smul_mem_iff _ (boundary_margin_pos (d := d)).ne').1 (Fibres.deg_le (H := ⟨_, cv⟩) v.2
      ⟨1, convex_of (convex_add cv (convex_smul cW z.le)), (one_smul ℝ v.1).symm ▸ above⟩)
    refine mul_div_cancel₀ Δ c0.ne' ▸ f.deep same (stable g m) (edge (W := ⟨_, deg (inv_mem m) ⟨_, mem⟩⟩) S.pos S.lim h ⟨u0, cuts.le⟩ ⟨plus, (minus.low sound).1⟩
      (T.pulls _ (convex_smul cW y0.le)) fun _ => mul_nonneg y0.le (W0 _)) (by positivity) (.of_forall fun i =>
        ⟨((am i).smul one_pos).add (convex_smul (T.pulls _ (convex_smul cW y0.le)) boundary_margin_pos.le), (convex_add (gap i) above).congr fun p => by dsimp [WingBlurStep.factor]; rw [fix, inv]; ring,
          forall_mem_insert.2 ⟨.inl (funext fun p => congrArg (y • W) (inv g p)), forall_mem_singleton.2 (.inr ⟨u, cuts.mem, funext fun p => congrArg (S.N i * ·) ?_⟩)⟩, fun _ _ _ => rfl⟩)
    simpa [fix] using (congrFun (T.fixed (ι g) minus) p).symm
  have one : relabel (H := S.H) (turn (ι 1)) = id := by rw [map_one, T.one]; exact funext fun g => dite_eq_left g.2
  have am (i) : IsAmple (X₁.self.all.rich S.H) (U + (⌈2 * S.N i⌉₊ : ℝ) • Z) := IsAmple.add (h := U) (by exact h.ample) (convex_smul h.cvx (Nat.cast_nonneg _))
  refine {
    small := .of_forall fun i => ⟨cuts.finite.image _, cuts.areSmall sound h.cvx (S.pos i).le (le i)⟩, full := ⟨B, ?_⟩, steady := forall_mem_image.2 fun g m => ?_
    own := by simpa only [Robustness.ExactTestTheory.moved, one] using! bounded Λ.one_mem
    moved := forall_mem_image.2 fun g m => bounded (moved g m).2, whole := .of_forall fun _ => ⟨_, rfl⟩
    few := ⟨D.ncard, .of_forall fun i => ⟨(encard_image_le ..).trans cuts.finite.cast_ncard_eq.ge, forall_mem_image.2 fun v m =>
      plain (((h.plain.smul (sub_nonneg.2 (le i))).add ((cuts.small v m).2.2.smul (S.pos i).le)).congr fun _ => by dsimp; ring) (have := S.pos i; ⟨a / (ε * S.N i), by positivity,
        above.trans fun p => by
          have : 0 ≤ Z.1 p := h.nonneg p
          change a * Z.1 p ≤ _ * (ε * ⌈2 * S.N i⌉₊ * Z.1 p - S.N i * v p)
          grw [show v p ≤ δ * Z.1 p from cuts.below v m p, tiny, ← Nat.le_ceil]; apply le_of_eq; field_simp; ring⟩)⟩⟩
    finite X' _ v ν c am large z le := Exists.imp (fun _ => .imp_right fun h ε z => (h ε z).imp fun _ => .imp_left (lim ·)) <|
      finite S rfl X' heavy more fast am large h.nonneg z (le.mono fun _ => (mul_le_mul_of_nonneg_left (le_whole S _) z.le).trans) }
  all_goals simp only [Function.comp_apply, funext (FormsAsCovers.Summit.Joint.test_eq_product s eq (spare w s) S)]
  · exact full X₁ ((S.lim.eventually_ge_atTop 1).mono fun i l =>
      have k := h.bears (p := (U + (⌈2 * S.N i⌉₊ : ℝ) • Z).1) (S.pos i).le (convex_of (gap i)); ⟨often, am i, l, k.1, each fun x m _ => k.2 x m⟩)
  have label := (moved g m).2
  have top (i) : IsAmple (X₁.self.all.rich S.H) (U + relabel (turn (ι g)) U + (⌈2 * S.N i⌉₊ : ℝ) • Z) := by rw [add_right_comm, val label]; exact (am i).add (T.pulls (ι g) h.nef)
  refine (steady g m X₁ (H := fun _ => S.H) S.lim (.of_forall fun i => ⟨many g m, fun v => ⟨fun k => mem_of_eq_of_mem (funext fun p => congrArg v (inv_inv g ▸ inv g⁻¹ p).symm)
    (deg (inv_mem label) ⟨_, k⟩), (deg label ⟨v, ·⟩)⟩, top i, ?_⟩)).deep K0 (top · |>.nef) _
  have k (g) := h.bears (p := U.1 + U.1 ∘ turn (ι g) + (⌈2 * S.N i⌉₊ : ℝ) • Z.1) (S.pos i).le (convex_of (convex_add (gap i) (T.pulls (ι g) h.nef)))
  rw [val label]
  refine ⟨(k g).1, each fun x m _ => ⟨(k g).2 x m, ((k g⁻¹).2 x m).imp ?_ (.imp ?_ ?_)⟩⟩ <;> exact fun c => (T.pulls (ι g) c).congr fun p => by dsimp; rw [fix, inv]; ring

end FormsAsCovers.Summit.Far.WingBlurStep
