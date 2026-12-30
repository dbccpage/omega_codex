import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.AlignedAtlas

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves Polytopes
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open scoped Pointwise Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} (X : Summit.Model P d) {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Polytopes.Ready L n)

structure Data extends Moving X n where
  {ι : Type}
  [finite : Fintype ι]
  [decidable : DecidableEq ι]
  o : ι
  {own : Summit.Model P₀ (d₀ + 1)}
  half : Half own X toMoving.π
  hosts : half.AveragingModelData c.M.X (c.Θ.Q χ) true
  owns (j) : ∃ D, IsConvex D ∧ hosts.Z.W j = toMoving.π D
  wide (j) : majorant ∘ pr ≤ hosts.Z.W j
  covered : Subring X.F
  covered_le : (covered : Set X.F) ⊆ range (emb half.B.L (moved own X half.change).F)
  isSub : Diagonal.True.IsSub covered
  label_base (g) : ∀ a ∈ covered, label g a = a
  lift : c.𝔾 →* labels
  res_lift (g) : resGL n (lift g).1.toGL = g
  label_emb (g) (a : Op (Sht (matrices L) n)) : label (lift g) (hosts.hom (emb _ _ a)) = hosts.hom (c.M.acts.hom g (emb _ _ a))
  label_x (g) {v : c.V} {ψ : Exponent n} : v.1 = ψ.val → label (lift g) (hosts.hom (c.M.x v)) = hosts.hom (c.M.acts.hom g (c.M.x v))
  scalar {g} {v : c.V} : g ∈ labels → v.1 ∈ thetas n → ∃ m φ, (∀ a : ℚ, (X.chart m).x (a • φ) = label g (hosts.hom (c.M.x (a • v)))) ∧
    ∀ p, X.val m p φ = (χ (g⁻¹ • pr p)).G (c.Θ.γ 0) - (χ (g⁻¹ • pr p)).G v.1
  projectionDatum : ι → P → P₀
  projections_eq : projectionDatum o = pr
  toSlowerModels (i) : total.Hom slower.model (· ∘ projectionDatum i)
  turns : (ι → Special n) → P → P
  projections_turns (g i p) : projectionDatum i (turns g p) = (g i)⁻¹ • projectionDatum i p
  turns_eq (g) : turns (Pi.mulSingle o g) = turn g
  footed : Diagonal.True.Footed c.𝓖 slower.model turns
  footed_le : footed.Γ ⊆ labels
  footed_label (g) : footed.label (Pi.mulSingle o g) = label g
  mem_cone {u} : footed.Comes u → u ∈ half.cone
  comes_legs : footed.Comes (legs χ ∘ pr)
  comes_polytope {D} : IsPolytope D → footed.Comes (half.polytope D)
  outline : Kept.Outline footed.ready.B
  grounds : Grounds footed outline
  absorbs : Absorbs c.toSetup outline.𝓡
  sub : ∀ ψ ∈ outline.E, ψ.val ∈ c.V
  hom_emb (a : Op (Sht (matrices L) n)) : hosts.hom (emb _ _ a) = footed.ready.B.T.f o a
  hom_x (ψ : outline.E) : hosts.hom (c.M.x ⟨_, sub _ ψ.2⟩) = outline.x o ψ
  charts_x (i) (ψ : outline.E) : ∀ᶠ m in atTop, HasScalar slower.model m (fun a => outline.x i (a • ψ)) fun p => -(χ (projectionDatum i p)).val ψ
  terms (g : c.𝔾) (i) : ∃ ψ ∈ outline.E, (c.γ 0).1 + ψ.val = g.1 • (c.γ i).1
  exists_hodge_enlargement : ∀ a > (1 : ℝ), ∃ s : Finset outline.E, (∀ ψ ∈ s, (c.γ 0).1 + ψ.1.val ∈ thetas n) ∧
    ∀ m, total.AtMost (legs χ) (c.Θ.Q χ m) (a • Bridge.span₀ (fun (ψ : outline.E) p => -(χ p).val ψ) s)
  lower_le : Diagonal.True.field (outline.low ∪ range (emb footed.ready.B.Ω slower.model.F)) ≤ covered
  sways : ∃ θ : c.V, Join.AbsorbsTranslations θ.1 (c.γ 0).1
  rest : P → ℝ
  other : ℕ
  rest_eq : rest = ∑ i ∈ {o}ᶜ, majorant ∘ projectionDatum i
  mem_other : ∀ i ≠ o, ∀ A, IsConvex A → A ∘ projectionDatum i ∈ half.cone
  majorant_le : majorant ≤ majorant ∘ pr + (rest + footed.size)
  effective : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • (rest + footed.size) - E)
  dim : 2 * frank n - 2 + other + footed.ready.B.e = d ∧ footed.ready.B.e ≠ 0
  orders : Order X footed.ready.B.e footed.size ∧ Order X (2 * frank n - 2 + footed.ready.B.e) (majorant ∘ pr + footed.size) ∧
    Order X (other + footed.ready.B.e) (rest + footed.size)
  second : Summit.Model P₀ (d₀ + 1)
  toSecond (i) : second.Hom X (· ∘ projectionDatum i)
  other_le : ∀ i ≠ o, (∀ ψ, outline.x i ψ ∈ covered) ∧ ∀ m, ∀ᶠ k in late, ∀ Q, (toSecond i).change.hom '' (second.chart m).variety.pad Q k ⊆ covered
  systems (i) : ∀ ε > 0, ∃ δ > 0, ∀ s : Finset outline.E, ∀ᶠ j in late, ∀ R ∈ outline.𝓡, Variety.Cover.Tiny c.𝓖.factor.H δ R →
    ∃ N, second.IsSystem ε 0 N ∧ (toSecond i).change.hom '' N = Kept.thin c.𝓖 (footed.ready.B.T.f i) (outline.x i) j s R

attribute [instance] Data.finite Data.decidable

variable {X c}

omit [NeZero (2 * frank n - 2)] in
theorem comes_of_units {ι E : Type} [Fintype ι] [AddCommGroup E] {𝓖 : Grand.Setting L n} {turn : (ι → Special n) → P → P} (R : Diagonal.True.Footed 𝓖 X turn) {v : P → Val E}
    (h : ∀ ψ, R.Comes (v · ψ)) {D} (q : IsPolytope D) : R.Comes (D ∘ v) := by
  obtain ⟨s, ne, rfl⟩ := q
  exact mem_of_eq_of_mem (s := {u | R.Comes u}) (y := s.sup' ne fun ψ p => v p ψ) (funext fun _ => by simp)
    (Finset.sup'_mem {u | R.Comes u} (fun _ a _ => Diagonal.True.Footed.Comes.sup (R := R) a) s ne _ fun ψ _ => h ψ)

theorem span_comp {E P P₀ : Type} (v : E → P₀ → ℝ) (π : P → P₀) (s) : Bridge.span₀ (v · ∘ π) s = Bridge.span₀ v s ∘ π :=
  Finset.fold_hom (op := (· ⊔ ·)) (m := fun u : P₀ → ℝ => u ∘ π) (b := 0) fun _ _ => rfl

namespace Data
variable (D : Data X c)

def bases : Set (P → ℝ) := {Z | D.footed.Comes Z ∧ ∃ a > (0 : ℝ), D.footed.size ≤ a • Z}

def small : Filter (Special n) := comap (resGL n ·.toGL) (𝓝 1) ⊓ 𝓟 D.labels

theorem chart_x (ψ : D.outline.E) : ∀ᶠ m in atTop, ∃ φ, (∀ a : ℚ, (D.slow.chart m).x (a • φ) = D.outline.x D.o (a • ψ)) ∧ (D.slow.val m · φ) = D.order ψ := by
  have := D.charts_x D.o ψ
  rwa [D.projections_eq] at this

theorem pads (m) : ∀ᶠ i in late, ∀ Q, D.footed.map.change.hom '' (D.footed.model.chart m).variety.pad Q i ⊆ Diagonal.True.field D.outline.bottom :=
  (D.grounds.base m).mono fun _ h _ => by
  rintro _ ⟨_, ⟨_, ⟨φ, -, rfl⟩, b, i, rfl⟩, rfl⟩
  exact mem_of_eq_of_mem (map_mul ..) (Subring.mul_mem _ (D.grounds.x m φ) (h b i))

theorem low_mem (b) (m : b ∈ D.outline.low) : ∃ u, D.footed.Comes u ∧ D.slow.self.embed b ∈ D.slow.self.secs u := by
  obtain ⟨m, x, _, ⟨φ, e, rfl⟩, rfl, comes⟩ := D.grounds.low b m
  exact ⟨_, comes, by rw [← e, one_smul]; exact scalar_mem (X := D.slow) φ⟩

theorem chart_le {Q} (q : IsPolytope Q) : ∃ u, D.footed.Comes u ∧ (fun p => Q ((D.slow.val D.footed.ready.B.stage p).comp D.footed.ready.B.exp)) ≤ u :=
  ⟨_, comes_of_units D.footed (v := fun p => (D.slow.val _ p).comp D.footed.ready.B.exp) D.grounds.chart q, le_rfl⟩

theorem box : D.slow.Negligible D.footed.ready.B.Z D.footed.size := let ⟨_, _, h⟩ := D.grounds.box; .of_le D.footed.ready.B.Z_nonneg h

theorem hodge (a : ℝ) (one : 1 < a) : ∃ s : Finset D.outline.E, (∀ ψ ∈ s, (c.γ 0).1 + ψ.1.val ∈ thetas n) ∧
    ∀ m, D.slow.AtMost (legs D.χ ∘ D.pr) (c.Θ.Q D.χ m ∘ D.pr) (a • Bridge.span₀ (fun ψ : D.outline.E => D.order ψ) s) := by
  obtain ⟨s, theta, most⟩ := D.exists_hodge_enlargement a one
  have eq : Bridge.span₀ (fun ψ : D.outline.E => D.order ψ) s = D.π (Bridge.span₀ (fun (ψ : D.outline.E) p => -(D.χ p).val ψ) s) :=
    span_comp (fun (ψ : D.outline.E) p => -(D.χ p).val ψ) D.pr s
  exact ⟨s, theta, fun m => by rw [eq, ← map_smul]; exact (most m).pull D.toSlow⟩

theorem rest_mem : D.rest ∈ D.half.cone := D.rest_eq ▸ sum_mem fun i m => D.mem_other i (by simpa using m) _ Divisors.majorant_mem

theorem rest_nonneg : 0 ≤ D.rest := D.rest_eq ▸ Finset.sum_nonneg fun _ _ _ => (majorant_pos _).le

theorem rest_turn (g) : D.rest ∘ D.turn g = D.rest := funext fun p => by
  simp only [D.rest_eq, Function.comp_apply, Finset.sum_apply, ← D.turns_eq, D.projections_turns]
  exact Finset.sum_congr rfl fun i m => by rw [Pi.mulSingle_eq_of_ne (by simpa using m), inv_one, one_smul]

end Data

set_option maxHeartbeats 1600000 in
abbrev _root_.FormsAsCovers.Summit.Far.Halves.Basis.data [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] {o : ι} {slower : Charts X} {D : Lower ι c slower.model} {rest}
    (B : Far.Halves.Basis c o X slower D rest) (rest_eq : rest = ∑ i ∈ {o}ᶜ, majorant ∘ D.pr i) : Data X c :=
  haveI sends {g} (m : g ∈ D.labels) := B.shift (g := Pi.mulSingle o g) fun i => by rw [Pi.mulSingle_apply]; split; exacts [m, one_mem _]
  haveI same := B.same.exists_shift
  haveI hosts : ∃ H : B.core.half.AveragingModelData c.M.X (c.Θ.Q D.χ) true, _ := B.hostsAfterLines_core 0
  haveI hom (a) : hosts.choose.hom a = B.core.change.hom (D.into a) := DFunLike.congr_fun hosts.choose_spec.1 a
  { P₀ := D.P₀, pr := D.pr o, χ := D.χ, total := D.total, shtukas := D.shtukas, slower, toSlow := D.toSlow o, toModel := B.toFast, toFast := B.faster, inscribes := D.grounds.inscribes
    turn g := D.turn (Pi.mulSingle o g), pr_action _ _ := by simp [D.pr_action], turn_one := by simp [D.turn_one], turn_mul _ _ := by rw [Pi.mulSingle_mul, D.turn_mul]
    χ_smul := D.χ_smul, convex_smul := D.convex_smul, low := D.low, labels := D.labels, countable := D.countable, label g := D.footed.label (Pi.mulSingle o g)
    label_one := by rw [Pi.mulSingle_one]; exact D.label_one
    label_mul _ _ := by rw [Pi.mulSingle_mul]; exact D.label_mul ..
    same := same.choose
    same_ring s := funext fun k => (eventually_top.1 same.choose_spec.1 k s).trans ((UltraPower.mk_surjective late (s k)).elim fun _ e => e ▸ UltraPower.map_mk ..)
    shift m := (sends m).exists_shift.choose, shift_ring m := (sends m).exists_shift.choose_spec.1, shift_const m := (sends m).exists_shift.choose_spec.2.1
    shift_smul m := (sends m).exists_shift.choose_spec.2.2, scales m := (sends m).scales
    o, half := B.core.half, hosts := hosts.choose, owns j := (hosts.choose_spec.2 j).2, wide j := (hosts.choose_spec.2 j).1
    covered := Diagonal.True.field B.covered, covered_le := B.covered_le, isSub := Diagonal.True.isSub_field _, lift := D.lift, res_lift := D.res_lift
    label_base g _ m := Diagonal.True.field_le (Diagonal.True.isSub_eq (D.footed.label (Pi.mulSingle o g)).toRingHom (.id _))
      (B.label_covered fun _ ne => Pi.mulSingle_eq_of_ne ne _) m
    label_emb g a := by rw [c.M.hom_emb, hom, hom, B.hom_emb, B.hom_emb]; exact (D.label_f ..).trans (by rw [Pi.mulSingle_eq_same, D.res_lift])
    label_x g _ _ e := by rw [hom, hom]; exact B.label_x g (Pi.mulSingle_eq_same ..) e
    scalar {g _} m theta := (B.scalar (g := Pi.mulSingle o g) (by simpa) theta).imp fun _ => .imp fun _ h => ⟨fun a => by rw [hom]; exact h.1 a, fun p => by simpa using congrFun h.2 p⟩
    projectionDatum := D.pr, projections_eq := rfl, toSlowerModels := D.toSlow, turns := D.turn, projections_turns := D.pr_action, turns_eq _ := rfl, footed := D.footed, footed_le := D.footed_le, footed_label _ := rfl
    mem_cone := cone_of_comes (X' := X) (K := B.kind) D.footed rfl B.mem_cone, comes_legs := D.comes_legs o
    comes_polytope := comes_of_units D.footed (v := fun p => (D.own.val D.below.stage (D.pr o p)).comp D.below.exp) (D.comes_chart o)
    outline := D.outline, grounds := D.grounds, absorbs := D.absorbs, sub := D.sub, hom_emb a := (hom _).trans (B.hom_emb a), hom_x ψ := (hom _).trans (B.hom_x ψ)
    charts_x := D.chart_x, terms := D.terms, exists_hodge_enlargement := D.hodge, lower_le := Diagonal.True.field_le (Diagonal.True.isSub_field _) B.lower_le, sways := D.sways
    rest, other := B.other, rest_eq, mem_other := B.mem_rest.2, majorant_le := B.sized.le, effective := B.deep, dim := B.sized.dim, orders := ⟨B.sized.base, B.sized.one, B.sized.two⟩
    second := D.second, toSecond := B.toModel, other_le := B.other_le, systems := B.systems }

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
