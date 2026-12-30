import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.Polarisation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Main Fibres Joint
open Short (Rig Pick IsMiddle IsApt IsSlow Sequence cone_congr comes_congr comes_zero walls rounds)
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {u v y Ω : P → ℝ}
  {s : ℝ}

variable (w s) in
def OnDeep (f : Line.Product ι X₀ X) (J : ℝ) (H : P → ℝ) (pick : Pick w) (y : P → ℝ) (a : ℝ) : Prop := ∃ b ≥ 0, Plain w s b ∧ b.FactorsThrough w.σ ∧ ∀ᶠ j : ℕ in atTop, ∀ U e, ∀ τ ≥ (0 : ℝ),
  IsConvex (U + τ • ((walls w s).sum + (walls w s).sum ∘ Short.middle f + (C.fast ∘ w.σ + Global.tips f)) - J • H) → OnStrip w s pick.k U y b j e a

variable (ι X₀ turn) in
set_option maxHeartbeats 3200000 in
theorem exists_onDeep (sound : IsSound w) (middle : IsMiddle w mid) (card : w.spare.length + w.l.length = Fintype.card ι) (K o : ℝ) : ∃ J > 0, ∃ c > 0, ∀ s, ∀ γ ∈ Set.Icc 1 (exp s),
    ∀ (ρ : Rig w s) pick (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) [R.along.IsPerfect] (W : Global.Walls R.along.toProduct (ρ.lineTestList pick)) {y a}, R.Serves w →
      Short.middle R.along.toProduct = mid → W.U.1 ∘ mid = W.U → IsConvex ((Fintype.card ι : ℝ) • ρ.b.Z - W.Z) → IsLevel R s y ∧ IsLevel R s (-y) → 0 ≤ a →
      ∀ᶠ H in polars P, ∀ ⦃U t r B⦄, IsFirst R.along.toProduct U H → Weighs W t H → γ ≤ t → IsLevel R s B ∧ 0 ≤ B → B ∈ Deg H →
        (∀ᶠ j : ℕ in atTop, ∃ D₀, AreGiven R B ((j : ℝ) • tips w s - y)⁺ D₀ ∧ ∀ ⦃Z D b⦄, Chosen R W B D₀ (strip w s y j) r γ t H Z D b →
          ∃ x > (0 : ℝ), ∀ E : Sequence X H.1 Z (x • (strip w s y j)⁺) ∅ K, E.IsLong (C.fast ∘ w.σ) b → ∃ i, |E.value (ρ.lineTestList pick) o i| ≤ a) →
        OnDeep w s R.along.toProduct J H pick y (c * a) := by
  obtain ⟨J, J1, onLong⟩ := exists_onLong X K o
  have J0 := one_pos.trans_le J1
  have dom {u} (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  obtain ⟨n, en⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have n0 : 0 ≤ n := en ▸ Nat.cast_nonneg _; have := Transport.cost_twist_constant_pos d |o|; have := Transport.cost_twist_constant_pos d 1
  refine ⟨J, J0, (8 * (J * (2 * n * (n + 3) + 2))) ^ Fintype.card ι * (Transport.cost d |o| * Transport.cost d 1), by positivity, ?_⟩
  rintro s γ broad ρ pick R _ W y a serves rfl flat less ⟨ly, ly'⟩ a0
  have γ0 := one_pos.trans_le broad.1
  have times {u} {t : ℝ} (m : u ∈ R.map.base.cone) (z : 0 ≤ t := by positivity) := R.map.base.cone.smul_mem z m
  have cv {u v} (m : u ∈ R.map.base.cone) (e : u = v) : IsConvex v := R.map.base.convex (e ▸ m)
  have lZ : IsLevel R s (ρ.b.Z ∘ Short.middle R.along.toProduct) := ρ.base ▸ isLevel_walls serves middle
  have low : IsLevel R s (-(placeClassProfile w s ⊓ y)) := neg_inf (placeClassProfile w s) y ▸ IsLevel.isLevel_neg_band.sup ly'; have top : IsLevel R s y⁺ := ly.sup .zero
  have mZ := ρ.mem_cone serves; have mz := (IsLevel.fast (R := R) (s := s)).mem w.grid.first.1; have mM := lZ.mem fun q => (R.mem_cone.1 mZ).2 (Short.middle R.along.toProduct q)
  have mO := (top.add low).mem (sub_nonneg.2 (inf_le_right.trans (le_posPart y)))
  have mT : Global.tips R.along.toProduct ∈ R.map.base.cone := cone_congr (Short.ends_mem R) (funext fun _ => Finset.sum_apply ..)
  have ends : tips w s ∈ R.map.base.cone := tips_mem fun υ m => let ⟨i, e⟩ := (mem_units serves).1 m
    e ▸ ⟨R.mem_cone.2 ⟨((R.lines i).1 _).sup comes_zero, posPart_nonneg _⟩, R.mem_cone.2 ⟨(comes_congr ((R.lines i).1 (-exp s))).sup comes_zero, posPart_nonneg _⟩⟩
  have caps (j : ℕ) := cap_mem (Ω := strip w s y j) ly.1 (comes_congr (low.1.add (R.mem_cone.1 (times (t := j) (add_mem mz ends))).1) (by unfold strip; module))
    ((sub_le_self _ (R.mem_cone.1 (times (add_mem mz ends))).2).trans inf_le_right)
  have has {u} (m : u ∈ R.map.base.cone) := dom (cv m rfl)
  filter_upwards [ρ.eventually_vars pick, has mZ, has mT, has mz, has mM, has mO, eventually_countable_forall.2 fun j : ℕ => (has (caps j).1).and
    (dom (((R.mem_cone.1 (times (t := j) ends)).1.add ly'.1).sup comes_zero).convex)] with H vars i₁ i₂ i₃ i₄ i₅ each _ t r B ⟨⟨_, slow⟩, _, stable⟩ weighs weight ⟨lB, B0⟩ dB main
  have mB := lB.mem B0
  obtain ⟨b, lb, eb⟩ : ∃ b, IsLevel R s b ∧ b = B + ((r + 2 : ℝ) • C.fast ∘ w.σ + (n + 1) • ρ.b.Z ∘ Short.middle R.along.toProduct + (y⁺ + -(placeClassProfile w s ⊓ y))) :=
    ⟨_, lB.add (((IsLevel.fast.smul (by positivity)).add (lZ.smul (by positivity))).add (top.add low)), rfl⟩
  have mix (x z : ℝ) (u : 0 ≤ x := by positivity) (v : 0 ≤ z := by positivity) := add_mem (times mz u) (times mM v)
  have mb : b ∈ R.map.base.cone := eb ▸ add_mem mB (add_mem (mix _ _) mO)
  refine ⟨b, (R.mem_cone.1 mb).2, lb.plain, lb.factors, main.mono fun j ⟨D₀, ⟨⟨m₀, m₁⟩, given⟩, main⟩ U e τ τ0 bound => frequently_iff.2 fun rings => ?_⟩
  obtain ⟨⟨m₂, small⟩, d₂, d₃⟩ := And.intro (caps j) (each j)
  obtain ⟨_, big, mem⟩ := exists_big_polar X rings
  refine ⟨_, mem, big, ?_⟩
  rintro S rfl fixed heavy above outer - wall
  obtain ⟨h₁, h₂⟩ := isConvex_sub_walls_and_tips sound serves card heavy
  have under {u v} (c : IsConvex u) (k : IsConvex v) (e : b = u + v) : u ∈ Deg S.B :=
    Global.mem_deg c ((convex P).polar S.B).2 ((above.add k).congr fun q => by change _ = S.B.1 q - u q; rw [e]; dsimp; ring)
  have dz := under (cv mz rfl) (cv (add_mem mB (add_mem (mix (r + 1) (n + 1)) mO)) rfl) (by rw [eb]; module)
  have rest := cv (add_mem mB (mix (r + 2) (n + 1))) rfl
  have dy := under top.1.convex (Divisors.add_mem rest low.1.convex) (by rw [eb]; module)
  have dl := neg_mem_iff.1 (under low.1.convex (Divisors.add_mem rest top.1.convex) (by rw [eb]; module))
  have dt : tips w s ∈ Deg S.B := tips_mem fun υ m =>
    have u := unit_of_mem m; have k : υ⁺ ∈ Deg S.B := Global.mem_deg (Divisors.sup_mem (Divisors.unit_mem u) IsConvex.zero) ((convex P).polar S.B).2 (heavy.line υ m)
    ⟨k, Set.mem_of_eq_of_mem (by rw [posPart_neg, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', posPart_sub_negPart])
      (sub_mem k (show υ ∈ Deg S.B from ⟨0, by simpa using IsConvex.of_unit u, by simpa using IsConvex.of_unit (neg_mem u)⟩))⟩
  have inside := given dB i₂ d₃
  replace given := given (under (cv mB rfl) (cv (add_mem (mix (r + 2) (n + 1)) mO) rfl) eb) ((Submodule.smul_mem_iff _ (exp_pos s).ne').1
    (Global.mem_deg (cv (times mT) rfl) (Submodule.smul_mem _ _ ((convex P).polar S.B).2) h₂)) wall
  have dD : D₀ + D₀ ∘ Short.middle R.along.toProduct + cap y (strip w s y j) ∈ Deg S.B :=
    have k := add_mem dy (neg_mem (sub_mem dl (Submodule.smul_mem _ (j : ℝ) (add_mem dz dt)))); add_mem (add_mem given.1 given.2) (add_mem (add_mem outer k) k)
  obtain ⟨T, ⟨(T0 : 0 < T), T1⟩, ⟨-, narrow⟩, near⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop 1)).and (((Transport.IsAmple.polar (A := X.self.all.rich S.B)).eventually ⟨_, dD⟩).and
    (Global.eventually_near R.along.toProduct (cv m₀ rfl)))).exists
  change IsConvex (T • S.B.1 - (D₀ + D₀ ∘ Short.middle R.along.toProduct + cap y (strip w s y j))) at narrow
  clear dD under caps each
  generalize cap y (strip w s y j) = D₂ at m₂ small narrow d₂
  have more {u} (m : u ∈ R.map.base.cone) := add_mem m (times (t := T⁻¹) m₂)
  have comb (x z u v : ℝ) (a : 0 ≤ x := by positivity) (b : 0 ≤ z := by positivity) (c : 0 ≤ u := by positivity) (d : 0 ≤ v := by positivity) :=
    add_mem (add_mem (times mZ a) (times mT b)) (add_mem (times m₀ c) (times m₁ d))
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = (n + 1) • ρ.b.Z + (γ + 1) • Global.tips R.along.toProduct + b + T⁻¹ • (D₀ + D₀ ∘ Short.middle R.along.toProduct + D₂) := ⟨_, rfl⟩
  have whole : Z ∈ R.map.base.cone := cone_congr (add_mem (comb (n + 1) (γ + 1) T⁻¹ T⁻¹) (more mb)) (by rw [eZ]; module)
  have isLarge : Diagonal.IsLarge H.1 := ⟨_, slow.small.1, (le_add_of_nonneg_right fun _ => (majorant_pos _).le).trans slow.large⟩
  obtain ⟨x, x0, main⟩ := main (Z := Z) (D := (γ * T)⁻¹ • D₀) (b := b) ⟨fun g eq => affords (n := n) eq ⟨broad.1, weight⟩ stable isLarge
      ⟨by
        have scale {u} {c : ℝ} (m : u ∈ Deg H) := Submodule.smul_mem _ c m
        rw [eZ, eb]; exact add_mem (add_mem (add_mem (scale i₁) (scale i₂)) (add_mem dB (add_mem (add_mem (scale i₃) (scale i₄)) i₅))) (scale (add_mem (add_mem inside.1 inside.2) d₂)),
        (R.mem_cone.1 whole).2⟩ ⟨cv (times m₀) rfl, (R.mem_cone.1 (times m₀)).2,
        fun p => sub_le_iff_le_add'.1 ((mul_sub ..).ge.trans ((inv_mul_le_iff₀ (mul_pos γ0 T0)).2
          ((le_of_abs_le (near p)).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left T0.le broad.1) (Global.tips_nonneg ..)))))⟩ flat (en ▸ less) (cv whole rfl)
      weighs.round slow.middle
      (cv (add_mem (comb n (γ + 1) T⁻¹ T⁻¹) (add_mem (more mB) (add_mem (mix 2 (n + 1)) mO))) (by rw [eZ, eb, ρ.eq.1]; module))
      (cv (add_mem (comb 1 1 0 0) (add_mem (more mB) (add_mem (mix (r + 2) 1) mO))) (by rw [eZ, eb]; ext; dsimp; field_simp; ring)),
    ⟨times m₀, _, ⟨by positivity, inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le broad.1 T1)⟩, rfl⟩, cone_congr (add_mem (mix (r + 1) (n + 1)) mO) (by rw [eb, ρ.eq.1]; module),
    cone_congr (add_mem mB (add_mem (mix (r + 2) 1) mO)) (by rw [eb, ← en]; module),
    _, T⁻¹, by positivity, Short.dominates_smul small.1 (by positivity), times m₂,
    cone_congr (comb n 1 (T⁻¹ - (γ * T)⁻¹) T⁻¹ (c := sub_nonneg.2 (inv_anti₀ T0 (le_mul_of_one_le_left T0.le broad.1)))) (by rw [eZ]; module)⟩
  rw [← en] at h₁ h₂; rw [← ρ.base] at h₁ bound
  replace h₂ {x} (l : x ≤ exp s) : IsConvex ((2 * n) • S.B.1 - x • Global.tips R.along.toProduct) := (h₂.add (cv (times mT (sub_nonneg.2 l)) rfl)).congr fun _ => by dsimp; ring
  have base : IsConvex ((2 * n * (n + 3) + 2) • S.B.1 - Z) := ((((h₁.const_mul (c := n + 1) (by positivity)).add ((h₂ broad.2).add (h₂ (broad.1.trans broad.2)))).add above).add
    (narrow.const_mul (inv_pos.2 T0).le)).congr fun _ => by rw [eZ]; dsimp; field_simp; ring
  rw [ρ.test_eq pick sound, ← (ρ.length_lineTestList pick).trans card]
  refine onLong S (t := τ * (2 * n * (n + 3) + 2)) (isLarge.isBig H.2 le_rfl) ⟨cv whole rfl, (R.mem_cone.1 whole).2⟩ ⟨cv mz rfl, w.grid.first.1⟩ lb.1.convex dz outer vars ?_ base
    (le_add_of_nonneg_of_le (by positivity) one_le_two) a0 x0 main
  exact ((fixed.add bound).add ((base.add (cv (add_mem (comb n γ T⁻¹ T⁻¹) (add_mem (more mB) (add_mem (mix (r + 1) n) mO))) rfl)).const_mul τ0)).congr fun _ => by rw [eZ, eb]; dsimp; ring

set_option maxHeartbeats 800000 in
theorem exists_onStrips (f : Line.Product ι X₀ X) [f.IsPerfect] (sound : IsSound w) (middle : IsMiddle w (Short.middle f)) (inscribes : X.NearlyContainsPolytopes) {J : ℝ} (J0 : 0 < J) {U₀}
    (c₀ : IsConvex U₀) (B : ℝ) : ∃ U, IsConvex U ∧ ∀ ⦃s pick y a⦄, (∀ ρ : Rig w s, B ≤ ρ.b.B → ∀ᶠ H in polars P, IsFirst f (U₀ + (4 : ℝ) • ρ.b.U) H → OnDeep w s f J H pick y a) →
      ∃ V ≥ 0, IsConvex V ∧ OnStrips w s pick.k U V y a := by
  have cm : IsConvex (majorant (P := P)) := Divisors.majorant_mem; have both {u} (c : IsConvex u) := c.add (middle.pulls c)
  refine ⟨_, (both (c₀.add (cm.const_mul zero_le_three))).const_mul (c := 2 * J) (by positivity), fun s pick y a main => ?_⟩
  obtain ⟨_, one, rigs⟩ := Short.exists_rig sound
  obtain ⟨F, rigs⟩ := rigs s
  have large (t : ℕ) : 1 ≤ max B (t + 1) := le_sup_of_le_right (by simp)
  choose ρ norm eU using fun t : ℕ => rigs _ (large t) (t + 1 : ℝ)⁻¹ (by positivity)
  obtain ⟨L, fixed⟩ := exists_firsts f inscribes (U := fun t => U₀ + (4 : ℝ) • (ρ t).b.U) (fun t => c₀.add ((ρ t).b.convex.1.const_mul zero_le_four)) fun t =>
    main (ρ t) (norm t ▸ le_sup_left.trans ((le_self_pow₀ (large t) (by simp)).trans (le_mul_of_one_le_right (by positivity) one)))
  have round := Short.convex_sum (Short.convex_rounds w s); have cV := (((both (round.add F.2)).const_mul (c := 8) (by simp)).add L.2).const_mul J0.le
  obtain ⟨M, size⟩ := cV.exists_size
  refine ⟨_, fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (size p)), cV.add (cm.const_mul size.nonneg), fun t => ?_⟩
  obtain ⟨H, A, τ, τ0, main, slow, least, stable, bound⟩ := fixed t
  refine (main ⟨⟨A, slow⟩, least, stable⟩).imp fun _ => .imp_right <| .imp_right <| .imp_right fun k e _ => (k.mono fun j k => k _ _ (J * (16 + τ)) (by positivity) ?_).frequently
  refine ((((bound.add ((both round).const_mul (mul_nonneg (show (0 : ℝ) ≤ 8 by simp) (sub_nonneg.2 (inv_anti₀ (by positivity) (le_max_right B (t + 1))))))).add
    (((both (Short.convex_sum (Short.convex_walls sound s))).const_mul (c := 8 + τ) (by positivity)).add ((IsConvex.const_mul w.grid.first.convex τ0).add
      ((Global.convex_tips f).const_mul (c := 16) (by simp))))).const_mul J0.le).add (cm.const_mul (c := (t + 1 : ℝ)⁻¹ * M) (by have := size.nonneg; positivity))).congr fun _ => ?_
  rw [eU]; dsimp; simp only [middle.base, Choices.fast]; ring

end FormsAsCovers.Summit.Far.Long
