import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Pullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.ShtukaFibrePowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds
open Grand.Variety hiding Term
open Diagonal.True (Footed Fibred Amalgam)
open Diagonal.True.Fibred (Within slight square)
open FormsAsCovers.Cover.Model (Special)
open Exact (IsBasePolytope IsOwn)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n d d₀ o : ℕ} [HasField n] [NeZero n] {P P₀ α ι : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype α] [Fintype ι]
  {𝓖 : Grand.Setting L n} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Special n) → P → P} {c : P → Grand.Chain (Graph.base n)} {u υ : P → ℝ}

variable (𝓖 X turn c o) in
structure ModelWithoutLines extends Footed 𝓖 X turn where
  const {t} : 0 < t → ∀ a, ready.Φ.hom t (emb X.k _ a) = emb X.k _ a
  unit (f) : toFooted.Comes fun p => (c p).G f
  gauge : ∃ C ≥ 0, ∀ f p, |(c p).G f| ≤ f.gauge o * (C * toFooted.size p)
  order : Graph.base n < o
  low : ∃ u, IsBasePolytope c 0 u ∧ X.Pseudo (u - toFooted.size)

variable (𝓖 X X₀ ι turn c o) in
structure Seeded extends Footed 𝓖 X turn where
  B₀ : Fibred 𝓖 X₀ α
  Φ₀ : B₀.Flows
  along : Along ι B₀.toFibration ready.B.toFibration
  hom : Fibred.Hom (B₀ := B₀) (B := ready.B)
  hom_eq (a) : hom.hom a = along.link.old a
  const {t} : 0 < t → ∀ a, Φ₀.hom t (emb X₀.k _ a) = emb X₀.k _ a
  flow_incl {t} : 0 < t → ∀ a, ready.Φ.hom t (along.link.old a) = along.link.old (Φ₀.hom t a)
  unit (f) : toFooted.Comes fun p => (c p).G f
  lines (i) : (∀ t : ℝ, toFooted.Comes (t • along.υ i)) ∧ ∀ p, |along.υ i p| ≤ toFooted.size p
  gauge : ∃ C ≥ 0, ∀ f p, |(c p).G f| ≤ f.gauge o * (C * toFooted.size p)
  order : Graph.base n < o
  low : ∃ u, IsBasePolytope c 0 u ∧ X.Pseudo (u + (fun p => ∑ i, |along.υ i p|) - toFooted.size)

def ModelWithoutLines.seeded (R : ModelWithoutLines o 𝓖 X turn c) : Seeded o Empty 𝓖 X X turn c := have : NeZero R.ready.B.e := ⟨R.ready.B.dim⟩
  { R with
    B₀ := R.ready.B, Φ₀ := R.ready.Φ, along := .refl _, hom := ⟨.id .., fun _ _ => rfl, fun h => (image_id _).symm.subst h⟩, hom_eq _ := rfl, flow_incl _ _ := rfl, lines := nofun
    low := by simpa [← Pi.zero_def] using R.low }

namespace Seeded
variable (R : Seeded o ι 𝓖 X X₀ turn c)

def line : Seeded o (Option ι) 𝓖 X.line X₀ (fun g => Prod.map (turn g) id) (c ·.1) where
  toFooted := R.toFooted.line
  B₀ := R.B₀
  Φ₀ := R.Φ₀
  along := R.along.line
  hom := R.hom.trans R.ready.B.toLine
  hom_eq a := congrArg (Diagonal.True.old X) (R.hom_eq a)
  const := R.const
  flow_incl p a := ((R.ready.Φ.exists_line.choose_spec _ p).1 _).trans (congrArg (Diagonal.True.old X) (R.flow_incl p a))
  unit f := by simpa using (R.unit f).line 0
  lines i := by
    rw [Footed.size_line]
    obtain _ | i := i
    · exact ⟨fun t => by simpa using! (R.unit 0).line t, fun p => le_add_of_nonneg_left (R.size_nonneg p.1)⟩
    exact ⟨fun t => by simpa using! ((R.lines i).1 t).line 0, fun p => le_add_of_le_of_nonneg ((R.lines i).2 p.1) (abs_nonneg _)⟩
  gauge := R.gauge.imp fun C ⟨z, l⟩ => ⟨z, fun f p => (l f p.1).trans <| by
    have := f.gauge_nonneg o
    rw [Footed.size_line]; gcongr; simp⟩
  order := R.order
  low := let ⟨u, b, l⟩ := R.low; ⟨_, b.comp Prod.fst, (l.pull X.toLine).mono fun p => le_of_eq <| by
    rw [Footed.size_line, Pi.sub_apply, Pi.add_apply, Fintype.sum_option]
    change u p.1 + ∑ i, |R.along.υ i p.1| - R.size p.1 = u p.1 + (|p.2| + ∑ i, |R.along.υ i p.1|) - (R.size p.1 + |p.2|); ring⟩

theorem gauge_smul (g : GL (Fin (Graph.base n)) 𝔸) : ∃ C ≥ 0, ∀ f p, |(g • c p).G f| ≤ f.gauge o * (C * R.size p) := by
  obtain ⟨⟨C, C0, gauge⟩, ⟨D, A, moved⟩, I, I0, int⟩ := And.intro R.gauge (And.intro (Test.LevelSeminormBound.of_unit g⁻¹⁻¹) (Test.norm_integral_le (ι := Fin (Graph.base n)) (E := ℝ)))
  let x := g⁻¹ • Chain.origin (Graph.base n); let y := g⁻¹ • Test.mirror (Chain.origin (Graph.base n))
  have := x.gauge_nonneg o; have := y.gauge_nonneg o
  refine ⟨(|(D * A) ^ o| + x.gauge o + I * y.gauge o) * C, by positivity, fun f p => ?_⟩
  have := f.gauge_nonneg o; have : 0 ≤ R.size p := R.size_nonneg p
  replace int : |∫ x, f x| ≤ I * f.gauge o := (int f).trans (mul_le_mul_of_nonneg_left (f.gauge_mono (by simpa using R.order)) I0.le)
  grw [Chain.smul_G, abs_sub, abs_sub, abs_mul, abs_mul, gauge, gauge, gauge, (moved.gauge_le (Test.act_apply g⁻¹ f) o).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ‹_›),
    int, show |f 0| ≤ _ from f.norm_le_gauge o 0]
  exact le_of_eq (by ring)

theorem comp_mem_base_of_line_multiple {Y : Type} [Limit.Divisors Y] {c' : Y → _} {υ' u} (h : IsOwn o c' υ' u) (ρ : P → Y) (g : GL (Fin (Graph.base n)) 𝔸) (chain : ∀ p, c' (ρ p) = g • c p)
    (line : υ' ∘ ρ = 0 ∨ ∃ (t : ℝ) (i : _), υ' ∘ ρ = t • R.along.υ i) : R.Comes (u ∘ ρ) := .of_limit fun ε z => by
  generalize eq : υ' ∘ ρ = υ at line
  obtain ⟨all, t, le⟩ : (∀ t : ℝ, R.Comes (t • υ)) ∧ ∃ t, ∀ p, |υ p| ≤ t * R.size p := by
    obtain rfl | ⟨t, i, rfl⟩ := line
    · exact ⟨fun _ => by simpa using! R.unit 0, 0, by simp⟩
    exact ⟨fun s => smul_smul s t (R.along.υ i) ▸ (R.lines i).1 _, |t|, fun p => (abs_mul ..).trans_le (by grw [(R.lines i).2])⟩
  obtain ⟨C, C0, gauge⟩ := R.gauge_smul g
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (C + t)
  obtain ⟨v, built, near⟩ := h.near δ pos
  replace built : IsBasePolytope (g • c ·) υ (v ∘ ρ) := eq ▸ funext chain ▸ built.comp ρ
  have unit (f) : R.Comes fun p => (g • c p).G f := by
    simpa only [Chain.smul_G, map_sub, map_smul, smul_eq_mul] using
      R.unit (g⁻¹ • f - f 0 • g⁻¹ • Chain.origin (Graph.base n) - (∫ x, f x) • g⁻¹ • Test.mirror (Chain.origin (Graph.base n)))
  refine ⟨v ∘ ρ, built.rec unit all (fun _ _ a b => a.add b) (fun z _ a => a.smul z) fun _ _ a b => a.sup b, fun p => ?_⟩
  have : 0 ≤ R.size p := R.size_nonneg p
  exact (near (ρ p) (C * R.size p) (by positivity) (chain p ▸ (gauge · p))).trans (by grw [show υ' (ρ p) = _ from congrFun eq p, le, ← small]; linarith)

def seed₀ : R.B₀.Seed := (Regular.exists_true R.Φ₀).choose

theorem isWhole : Regular.IsWhole R.seed₀ 40⁻¹ := (Regular.exists_true R.Φ₀).choose_spec

abbrev seed : R.ready.B.Seed := R.along.seed R.seed₀

def amalgam : Amalgam R.ready.B.L X.F := (Halves.exists_pointed R.ready.B).choose

abbrev pairing : Pairing X := R.seed.pairing (square R.amalgam)

theorem keeps : Regular.Keeps R.B₀.toFibration R.ready.B.toFibration R.along.link.old := OpHom.ext R.hom_eq ▸ .of_hom R.hom

theorem isRegular : Regular.IsRegular R.seed (square R.amalgam) R.along.link.old := R.isWhole.isRegular R.keeps rfl rfl _

theorem exists_slopes : ∃ s, ∀ {A N : Type} [Ring A] [AddCommGroup N] [Module A N] [Module R.pairing.Φ N] [SMulCommClass R.pairing.Φ A N] (G : QuaternionForms.Gauge A),
    (R.pairing.product A N).IsFlat G R.map.base s := by
  obtain ⟨D, mem, le⟩ := R.flow_over_base.isBase.cube
  choose! b bases using fun D (ε : ℝ) (c : IsConvex D) (p : 0 < ε) => R.seed.exists_hasBases (square R.amalgam) c (half_pos p)
  refine ⟨fun D ε => ⟨_, R.map.base.cone.smul_mem (b D ε).cast_nonneg mem⟩, fun G => (R.seed.isPlain _).isFlat G (R.seed.finite_gen _) _ fun c p L sub f => ?_⟩
  obtain ⟨n, u, e, sum, k⟩ := bases _ _ c p L sub f
  exact ⟨n, u, e, sum, fun v m => (k v m).imp fun _ k => ⟨fun j => mem_iUnion₂.2 ⟨_, smul_le_smul_of_nonneg_left le (Nat.cast_nonneg _), k.1 j⟩, k.2⟩⟩

structure Thin (U : Set (GL (Fin n) 𝔸)) where
  rep : Diagonal.True.Rep R.ready.B.L X.F
  C : R.pairing.Contacts
  same : C.Slight = (slight R.amalgam rep).Exact
  layers : C.HasLayers (X.self.embed '' R.ready.B.core) (R.cell U)

variable {R} in
abbrev Thin.kernel {U} (T : R.Thin U) : Diagonal.Kernel R.map.base R.map.wide (R.cell U) R.ready.B.core where
  S := R.pairing
  C := T.C
  k := UltraPower X.k tripleUltrafilter
  V := R.seed.gens _
  c := R.exists_slopes.choose
  free := R.seed.isFree _
  plain := R.seed.isPlain _
  flat := R.exists_slopes.choose_spec
  freezes := R.seed.stabilises_of_eq_exact _ _ T.C T.same
  base := R.flow_over_base.isBase.tradesBase R.seed _ T.C
  layers := T.layers
  flows := (tendsto_ratCast_atTop_iff.2 tendsto_id).frequently ((eventually_gt_atTop 0).mono fun _ p => ⟨_, _,
    R.flow_over_base.isBase.flows R.seed _ p (forall_mem_image.2 fun g m => (R.ready.isLabel g (m · |>.1)).flow p) fun _ => R.ready.Φ.core_mem p,
      Fibred.Flows.isPure R.seed (square R.amalgam) (Halves.exists_pointed R.ready.B).choose_spec p⟩).frequently

theorem exists_thin {U} (u : U ∈ 𝓝 1) (A : Finset ((P → ℝ) × ℝ)) (good : ∀ a ∈ A, IsConvex a.1 ∧ 0 < a.2) : ∃ T : R.Thin U, ∀ a ∈ A, T.C.EventuallyExchanges a.1 a.2 := by
  choose m Ψ f v pos far using fun a : A => R.ready.B.exists_eventuallyExchanges (fun _ p => ⟨_, R.ready.Φ.dilates p⟩) (good a a.2).1 (good a a.2).2
  have this (a : A) (φ) : ∀ᶠ β in (𝓝 1).smallSets, ∀ r, Within (B := R.ready.B) r β → ∀ S, ∀ᶠ t in atTop, (slight S r).Moves (n := m a) φ (v a) t :=
    let ⟨t₀, _, k⟩ := R.ready.Φ.trade (m a) φ (pos a)
    k.mono fun β k r w S => (eventually_ge_atTop t₀).mono fun t l γ p => let ⟨κ, i, s, a, b⟩ := k r w t l γ p; ⟨κ, i, s, a, b S⟩
  obtain ⟨β, cell, moves⟩ := eventually_smallSets.1 (eventually_all.2 fun a => (f a).eventually_all.2 fun φ _ => this a φ)
  obtain ⟨r, within, thick⟩ := R.ready.exists_rep R.hom u cell
  obtain ⟨grows, cert⟩ := thick R.amalgam
  rw [OpHom.ext R.hom_eq] at grows
  obtain ⟨T, same⟩ := R.isWhole.exists_contacts (Z' := R.seed) R.keeps rfl rfl _ grows (by simp) (by norm_num)
  refine ⟨⟨r, T, same, R.seed.hasLayers (R.ready.isCore _) (forall_mem_image.2 fun g m => R.ready.exists_fixing (R.ready.isLabel g (m · |>.1)))
    (forall_mem_image.2 fun g m _ i => (R.ready.isCore R.amalgam).subset (.inl (Diagonal.True.map_mem_field _ ?_ i))) cert T same⟩,
      fun a m => far ⟨a, m⟩ R.seed T same fun φ i => moves β le_rfl _ φ i r within R.amalgam⟩
  have k := R.ready.isLabel g (m · |>.1)
  rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩)
  exacts [R.ready.B.small_mem ⟨a, (k.small a).symm⟩, k.factor i a ▸ R.ready.B.factor_mem _ _]

end Seeded

end FormsAsCovers.Summit.Far
