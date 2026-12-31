import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeness

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Half

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open QuaternionForms hiding ulim
open Robustness.Bridge (ulim ultralimit_le Widths LevelIndexing HasSlopes Generates fractions span₀)
open FormsAsCovers.Blur.True (Polarised)
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {P P' K I : Type} [Divisors P] [Divisors P'] [OpField K] {d d' e : ℕ} {X : Model P d} {X' : Model P' d'} {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π)
  (Y : Polarised K Unit e) (Q : ℕ → P → ℝ) {𝓔 : Set (P' → ℝ)}

local notation "𝚽" => UltraPower X'.F tripleUltrafilter
local notation "𝕂" => UltraPower X'.k tripleUltrafilter

abbrev polytope (D : Val h.B.V → ℝ) : P' → ℝ := π fun p => D ((X.val h.B.stage p).comp h.B.exp)

structure AveragingModelData (far := false) extends h.Holds Y where
  flows : h.Flows
  dim : e + h.B.e = d
  convex (j) : IsConvex (Q j)
  fits : ∀ᶠ j in atTop, flows.Fits (Q j)
  close : ∀ a > (1 : ℝ), ∀ᶠ j in atTop, ∀ m, h.Below (π (Q m)) (a • π (Q j))
  Z : Widths X' far
  holds : Z.Holds toHolds.fn Y.tower (π ∘ Q)
  generates : Generates (π ∘ Q) toHolds.fn
  narrow : ∃ C > (0 : ℝ), ∀ m, ∃ j, h.Below (Z.W m) (C • π (Q j))
  maps {D : Val h.B.V → ℝ} : IsPolytope D → Tendsto (emb h.B.Ω (moved X X' h.change).F '' ·) (h.B.chart.variety.sections D) (X'.systems (h.polytope D))
  pad {D : Val h.B.V → ℝ} {ε : ℝ} : IsPolytope D → 0 < ε →
    ∀ᶠ i in late, Z.Gen ε 0 (X'.self.embed.comp (emb h.B.Ω (moved X X' h.change).F) '' h.B.chart.variety.pad D i)
  lower (c : K) : hom (emb K Y.F c) ∈ range (emb h.B.Ω (moved X X' h.change).F)

def Common (u : P' → ℝ) : Prop := u ∈ h.cone ∧ ∃ n ψ, (X'.chart n).x ψ ∈ range (emb h.B.L (moved X X' h.change).F) ∧ (X'.val n · ψ) = u

def monomials (E : P' → ℝ) : Set 𝚽 :=
  raise '' (X'.self.secs E ∩ range (X'.self.embed.comp (emb h.B.L (moved X X' h.change).F)))

variable {h Y Q}

theorem hasSlopes_of {S : I → Loom X'} (w : ∀ i, h.IsFreeOverOtherHalf (S i)) {D E} (cv : IsConvex D) (m : E ∈ h.cone) (le : majorant ≤ π D + E)
    (mem : ∀ b ≥ (0 : ℝ), ∀ c ≥ (0 : ℝ), b • π h.B.Z + c • E ∈ 𝓔) : HasSlopes 𝕂 (S · |>.pairing) 𝓔 := ⟨(hasSlopes w).copy, (hasSlopes w).finite, fun i A _ c _ p => by
  obtain ⟨M, l⟩ := Divisors.exists_le c
  obtain ⟨b, z, k⟩ := (w i).hasBases (Divisors.smul_mem (abs_nonneg M) cv) p
  refine ⟨_, mem b z _ (abs_nonneg M), k _ (h.cone.smul_mem (abs_nonneg M) m) A ?_⟩
  rw [map_smul, ← smul_add]
  exact fun p => (le_abs_self _).trans ((l p).trans (mul_le_mul (le_abs_self M) (le p) (majorant_pos p).le (abs_nonneg M)))⟩

omit [Divisors P] in
theorem le_span₀ (s : Finset (P → ℝ)) : 0 ≤ span₀ id s ∧ ∀ u ∈ s, u ≤ span₀ id s := (Finset.fold_op_rel_iff_and (r := fun a b : P → ℝ => b ≤ a) sup_le_iff).1 le_rfl

omit [Divisors P] in
theorem span₀_indicator (s : Finset (P → ℝ)) : span₀ (indicator s id) s = span₀ id s := Finset.fold_congr fun _ m => indicator_of_mem m _

theorem map_ratio (B : Fibration X) {U V : Set B.Ω} {a : B.Ω} {ε : ℝ} : (∃ σ ∈ span X.kᵐᵒᵖ (U ∪ 1), IsUnit σ ∧ ∃ (g : 𝔖) (y : B.Ω), ‖y‖ ≤ ε ∧
    ∀ s ∈ ({a} : Set _), ev s * od σ ∈ span X.kᵐᵒᵖ ((g • ·) '' V) ⊔ ideal X.k y) → letI φ := emb B.Ω X.F
      ∃ σ β, ∃ g : 𝔖, σ ∈ span X.kᵐᵒᵖ (φ '' U ∪ {1}) ∧ IsUnit σ ∧ β ∈ span X.kᵐᵒᵖ ((g • ·) '' (φ '' V)) ∧ ‖ev (φ a) * od σ - β‖ ≤ ε := fun ⟨σ, m, u, g, y, n, k⟩ => by
  obtain ⟨β, i, near⟩ := mem_share.1 (k a rfl)
  have mem {N x} (m : x ∈ span X.kᵐᵒᵖ N) : emb B.Ω X.F x ∈ span X.kᵐᵒᵖ (emb B.Ω X.F '' N) := map_mem_span (.id _) (emb B.Ω X.F).toAddMonoidHom (by simp [B.tower]) m
  exact ⟨_, emb B.Ω X.F β, g, by simpa [image_union, -union_singleton] using mem m, u.map (emb B.Ω X.F), by simpa only [image_image, map_smul] using mem i,
    by simpa only [map_sub, map_mul, map_ev, map_oddEmbedding (emb B.Ω X.F)] using ((emb B.Ω X.F).rank_map _).trans_le ((norm_le_of_dvd near).trans n)⟩

theorem exists_fraction (S : Loom X') {E} {A B : ℕ → Set X'.F} {a : X'.F} {ε : ℝ} (z : 0 ≤ E) (x : Tendsto A late (X'.systems E)) (y : Tendsto B late (X'.systems E))
    (k : ∀ᶠ i in late, ∃ σ β, ∃ g : 𝔖, σ ∈ span X'.kᵐᵒᵖ (A i ∪ {1}) ∧ IsUnit σ ∧ β ∈ span X'.kᵐᵒᵖ ((g • ·) '' B i) ∧ ‖ev a * od σ - β‖ ≤ ε)
    (low : ∀ i, A i ⊆ S.base ∧ B i ⊆ S.base) : ∃ φ, (∃ σ ∈ within X' S.base E, IsUnit σ ∧ σ * φ ∈ within X' S.base E) ∧ ‖raise (X'.self.embed a) - φ‖ ≤ ε := by
  obtain ⟨γ, even : ev a = _⟩ := exists_move_eq TestsBoundedBy.even a
  obtain ⟨f, k⟩ := skolem.1 (k.mono fun i ⟨_, β, g, m, ⟨u, e⟩, k⟩ => show ∃ f : X'.Fˣ × X'.F × 𝔖, f.1.1 ∈ span X'.kᵐᵒᵖ (A i ∪ {1}) ∧
    f.2.1 ∈ span X'.kᵐᵒᵖ ((f.2.2 • ·) '' B i) ∧ ‖ev a * od f.1.1 - f.2.1‖ ≤ ε from ⟨(u, β, g), e ▸ ⟨m, k⟩⟩)
  have mem {z : ℕ → X'.F} (h : Tendsto ({z ·} : _ → Set _) late (X'.systems E)) (l : ∀ᶠ i in late, z i ∈ S.base) : UltraPower.mk tripleUltrafilter (γ⁻¹ • z ·.1) ∈ within X' S.base E :=
    ⟨_, ⟨by simpa using systems_copy (h.comp tendsto_stage) fun _ => γ⁻¹, (tendsto_stage.eventually l).mono fun _ => S.copy_mem _⟩, rfl⟩
  have inside {N} := span_le (s := N) (p := ⟨S.base.toAddSubmonoid, fun (c : X'.kᵐᵒᵖ) _ m => S.base.mul_mem m (S.const_mem c.unop)⟩) |>.2
  obtain ⟨u, e⟩ := (Pi.isUnit_iff.2 fun q : ℕ × ℕ × ℕ => ((f q.1).1.isUnit.map od).map (MulSemiringAction.toRingHom 𝔖 _ γ⁻¹)).map (UltraPower.mk tripleUltrafilter)
  refine ⟨u⁻¹ * UltraPower.mk tripleUltrafilter fun q => γ⁻¹ • (f q.1).2.1, ⟨u, e ▸ mem (z := fun i => od (f i).1.1) ?_ (k.mono fun i k =>
    (exists_move_eq TestsBoundedBy.odd _).elim fun g e => mem_of_eq_of_mem (s := (S.base : Set X'.F)) e (S.copy_mem g (inside (union_subset (low i).1 (by simp)) k.1))), u.isUnit,
    (u.mul_inv_cancel_left _).symm ▸ mem (systems_span (systems_copy y (f · |>.2.2)) (k.mono fun _ k => by simpa using k.2.1))
      (k.mono fun i k => inside (forall_mem_image.2 fun _ m => S.copy_mem _ ((low i).2 m)) k.2.1)⟩, ?_⟩
  · simpa using! systems_move (systems_span (systems_union x (tendsto_systems.2 fun _ p => .of_forall fun _ => isSystem_of_finite_sections (finite_singleton 1)
      (by simpa using Over.IsCleared.sections_le_of_le z (Over.emb_const_mem_sections (Y := X'.self) 1)) p.le)) (k.mono fun i k => ⟨finite_singleton _, singleton_subset_iff.2 k.1⟩)) TestsBoundedBy.odd
  rw [← u.inv_mul_cancel_left (raise _), ← mul_sub, e, show raise (X'.self.embed a) = _ from raise_mk fun _ => a, ← map_mul, ← map_sub]
  refine (rank_mul_le_right ..).trans (le_of_tendsto (UltraPower.tendsto_rank ..) ((tendsto_stage.eventually k).mono fun q k => le_of_eq_of_le ?_ k.2.2))
  change ‖γ⁻¹ • od _ * a - _‖ = _
  conv_lhs => rw [← inv_smul_eq_iff.2 even, ← smul_mul', ← smul_sub, ← (commute_evenEmbedding_oddEmbedding ..).eq]
  simp

namespace AveragingModelData

variable {far : Bool} (B : h.AveragingModelData Y Q far)

set_option maxHeartbeats 800000 in
theorem dense {S : I → Loom X'} (w : ∀ i, h.IsFreeOverOtherHalf (S i)) (has : ∀ D, IsPolytope D → 0 ≤ D → h.polytope D ∈ 𝓔) (i a) : raise (B.fn (emb K Y.F a)) ∈ closure (fractions (S · |>.pairing) 𝓔 i) := by
  obtain ⟨a, eq⟩ := B.lower a
  refine Metric.mem_closure_iff.2 fun ε p => ?_
  obtain ⟨D, q, k⟩ := h.B.ratio (finite_singleton a) _ (half_pos p)
  obtain ⟨Δ, top, z, one, two⟩ : ∃ Δ, IsPolytope Δ ∧ 0 ≤ Δ ∧ D ≤ Δ ∧ D + D ≤ Δ :=
    ⟨(D + D) ⊔ D ⊔ 0, ((q.add q).sup q).sup .zero, le_sup_right, le_sup_right.trans le_sup_left, le_sup_left.trans le_sup_left⟩
  have mono {A} (l : A ≤ Δ) : h.polytope A ≤ h.polytope Δ := h.mono fun _ => l _
  have := exists_fraction (S i) (π.map_zero.ge.trans (mono z)) (((B.maps q).comp (h.B.chart.variety.tendsto_pad D)).mono_right (systems_mono (mono one)))
    (((B.maps (q.add q)).comp (h.B.chart.variety.tendsto_pad (D + D))).mono_right (systems_mono (mono two))) (a := emb h.B.Ω (moved X X' h.change).F a) (ε := ε / 2)
  replace k := k.mono fun _ k => map_ratio h.B k
  obtain ⟨φ, m, near⟩ := this k fun _ => by constructor <;> exact ((image_subset_range ..).trans h.B.le).trans (w i).base.ge
  rw [eq] at near
  exact ⟨φ, ⟨h.polytope Δ, has Δ top z, m⟩, (dist_eq_norm ..).trans_lt (lt_of_le_of_lt near (half_lt_self p))⟩

variable [NeZero e]

def nearlyExactPairing : ℕ → Loom X' := (B.exists_isFree B.flows B.dim B.convex B.fits B.close).choose

theorem weaves : ∀ k, h.IsFreeOverOtherHalf (B.nearlyExactPairing k) := (B.exists_isFree B.flows B.dim B.convex B.fits B.close).choose_spec.1

variable {c : LevelIndexing I} {𝒰 : Ultrafilter I} {k : I → ℕ} (top : Tendsto k 𝒰 atTop)
include top

theorem isFree (runs : c.Runs 𝒰) (has : ∀ D, IsPolytope D → 0 ≤ D → h.polytope D ∈ 𝓔) : letI := B.consts
    B.Z.IsFree (S := fun i => (B.lifted (B.weaves (k i))).whole) (π ∘ Q) B.fn c 𝒰 (fun i => (B.nearlyExactPairing (k i)).gens) (fractions (fun i => (B.nearlyExactPairing (k i)).pairing) 𝓔) 1 :=
  (B.exists_isFree B.flows B.dim B.convex B.fits B.close).choose_spec.2.2 B.holds B.generates B.narrow runs top (B.dense (B.weaves <| k ·) has) fun i g _ ⟨E, m, σ, a, u, b⟩ =>
    have copy := (hasSlopes (B.weaves <| k ·)).copy i E g
    ⟨E, m, _, copy _ a, u.map (MulSemiringAction.toRingHom 𝔖 _ g), smul_mul' g σ _ ▸ copy _ b⟩

theorem rank_le {t : ℝ} (z : 0 ≤ t) {D : I → P' → ℝ} (le : ∀ s > t, ∀ᶠ i in 𝒰, ∃ m, h.Below (D i) (s • π (Q m))) :
    ulim 𝒰 (fun i => (B.nearlyExactPairing (k i)).rank h.cone (D i)) ≤ .ofReal (t ^ e) := le_of_forall_gt_imp_ge_of_dense fun _ lt => by
  obtain ⟨r, -, l, u⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨s, l : t < s, lt⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi t)
    (((continuous_pow e).tendsto t).eventually_lt_const (ENNReal.ofReal_lt_ofReal_iff'.1 l).1))).exists
  exact ultralimit_le (((le s l).and (top.eventually ((B.exists_isFree B.flows B.dim B.convex B.fits B.close).choose_spec.2.1 s (z.trans l.le) r lt))).mono
    fun _ ⟨⟨m, le⟩, up⟩ => (up m _ le).trans u.le)

theorem rows {s : Finset (P' → ℝ)} (common : ∀ u ∈ s, h.Common u) (cone : span₀ id s ∈ h.cone)
    (big : Tendsto (fun n : ℕ => X'.vol (X'.first + (n : ℝ) • span₀ id s)) atTop atTop) {ω : I → P' → ℝ} (convex : ∀ i, IsConvex (ω i)) (pos : 0 ≤ ω)
    (le : ∀ a > (1 : ℝ), ∀ᶠ i in 𝒰, ∃ m, h.Below (ω i) (a • π (Q m))) (t : ℝ) : ∃ D : I → P' → ℝ, (∀ i, IsConvex (D i)) ∧
      ulim 𝒰 (fun i => Rk (span 𝚽ᵐᵒᵖ ((B.nearlyExactPairing (k i)).lat (D i))) ⊥) ≤ .ofReal (max t 0 ^ e) ∧ ∀ (a b : ℕ) (i), ∀ᶠ n : ℕ in atTop, letI S := (B.nearlyExactPairing (k i)).pairing
        X'.self.secs (t • ω i + ((b - a) * n : ℝ) • span₀ id s) ≤
          ⨆ x ∈ {x | (∀ g : 𝔖, g • x = x) ∧ S.x x = S.y x ∧ S.ι x ∈ h.monomials (((b - a) * n : ℝ) • span₀ id s)}, (X'.self.secs (D i)).map (lmul _ x) := by
  obtain ⟨r, split⟩ := Robustness.Bridge.exists_rows (Y := X'.self) (indicator s id)
    (fun u => by by_cases m : u ∈ (s : Set _); exacts [(indicator_of_mem m id).symm ▸ h.convex (common u m).1, (indicator_of_notMem m id).symm ▸ convex_zero]) s
    (A := {x | (∀ g : 𝔖, g • x = x) ∧ x ∈ (X'.self.embed.comp (emb h.B.L (moved X X' h.change).F)).toRingHom.range ∧ x ∈ X'.self.secs (span₀ id s)})
    ⟨by simp, one_mem _, by simpa using Over.IsCleared.sections_le_of_le (le_span₀ s).1 (Over.emb_const_mem_sections (Y := X'.self) 1)⟩ (fun u m => by
      obtain ⟨-, n, ψ, ⟨a, e⟩, val⟩ := common u m
      rw [indicator_of_mem (Finset.mem_coe.2 m)]
      exact ⟨_, ⟨fun g => by rw [← map_smul, (X'.chart n).smul_x], ⟨a, congrArg X'.self.embed e⟩, Over.IsCleared.sections_le_of_le (val.trans_le ((le_span₀ s).2 _ m)) (scalar_mem ψ)⟩,
        _, Over.IsCleared.sections_le_of_le (fun p => by simp [← val]) (scalar_mem (-ψ)), by rw [← map_mul, ← AddChar.map_add_eq_mul]; simp⟩) (by rwa [span₀_indicator])
  rw [span₀_indicator] at split
  have z := le_max_right t 0
  have mem := h.cone.smul_mem (r.cast_nonneg (α := ℝ)) cone
  refine ⟨fun i => (r : ℝ) • span₀ id s + max t 0 • ω i, fun i => Divisors.add_mem (h.convex mem) (Divisors.smul_mem z (convex i)),
    (Robustness.Bridge.ultralimit_mono₂ fun _ => Loom.le_rank _ h.cone.zero_mem).trans (B.rank_le top z fun x lt => ?_), fun a b i =>
    (split _ (Divisors.smul_mem z (convex i)) b a).mono fun n l => (Over.IsCleared.sections_le_of_le (add_le_add (smul_le_smul_of_nonneg_right (le_max_left t 0) (pos i)) le_rfl)).trans
      (l.trans (biSup_mono ?_))⟩
  · obtain ⟨y, l, u⟩ := exists_between lt
    have p := z.trans_lt l
    refine (le _ ((one_lt_div p).2 u)).mono fun i => .imp fun m k => Below.trans (fun c c0 => ⟨_, h.cone.smul_mem c0.le mem, .of_nonneg ?_⟩)
      (by simpa only [smul_smul, mul_div_cancel₀ _ p.ne'] using k.smul p)
    exact (smul_nonneg (mul_pos c0 (sub_pos.2 l)).le (pos i)).trans_eq (by module)
  rintro x ⟨m, l⟩
  rw [← Nat.cast_sub l, ← Nat.cast_mul]
  generalize (b - a) * n = j at m
  induction j generalizing x with
  | zero => obtain rfl : x = 1 := m; exact ⟨by simp, by simp, 1, ⟨by simpa using Over.emb_const_mem_sections (Y := X'.self) 1, 1, map_one _⟩, rfl⟩
  | succ j ih =>
    obtain ⟨x, m, y, ⟨fix, ⟨c, e⟩, sec⟩, rfl⟩ := m
    obtain ⟨fix', same, x', ⟨mem, z, low⟩, eq⟩ := ih x m
    exact ⟨by simp [smul_mul', fix, fix'], by rw [map_mul, map_mul, same, ← e]; exact congrArg _ ((B.weaves _).agree c),
      x' * y, ⟨by simpa [add_smul] using Over.mul_mem_sections_add mem sec, z * c, (map_mul ..).trans (congrArg₂ _ low e)⟩, by simp only [map_mul]; exact congrArg (· * _) eq⟩

end AveragingModelData

end FormsAsCovers.Summit.Far.Halves.Half
