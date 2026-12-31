import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.BoundedHeightRelations

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set
open QuaternionForms hiding len
open Grand.Variety (ev od tens mul_mem_tens commute_evenEmbedding_oddEmbedding evenEmbedding_apart_oddEmbedding norm_hom)
open Submodule (subset_span span_le)
open Real (exp)
open scoped ENNReal Pointwise

variable {R ι : Type} [OpField R] {f g ρ s σ u : R} {H θ D E l t : ℝ}

def power (f : R) : ℕ → R | 0 => 1 | k + 1 => ev f * od (power f k)

theorem power_mul (f g : R) (k) : power f k * power g k = power (f * g) k := by induction k <;> simp only [power, halves_mul, one_mul, *]

theorem power_scalar (h : ∀ γ : 𝔖, γ • s = s) (k) : power s k = s ^ k := by
  induction k <;> simp [power, pow_succ', show ev s = s from h _, show od s = s from h _, *]

theorem Degrees.power {root : ℕ → R →ₒ R} (A : Degrees root) (m : f ∈ A t) : ∀ k : ℕ, power f k ∈ A (k * t)
  | 0 => A.one (by simp)
  | k + 1 => A.mono (by push_cast; linarith) (A.mul m (A.power m k))

theorem Degrees.halves {root : ℕ → R →ₒ R} (A : Degrees root) (a : f ∈ A D) (b : g ∈ A E) (l : D + E ≤ t) : ev f * od g ∈ A t :=
  A.mono l (A.mul a b)

def tolerance : ℝ := exp (-32) / 2

theorem tolerance_pos : 0 < tolerance := half_pos (Real.exp_pos _)

namespace Room

variable {M : Room R} {N : Set R} {V : Submodule M.Λ M.Amb}

theorem IsDen.one : M.IsDen 1 := ⟨1, one_mem _, one_mul _⟩

theorem IsDen.mul : M.IsDen f → M.IsDen g → M.IsDen (f * g)
  | ⟨τ, p, e⟩, ⟨_, q, k⟩ => ⟨_, M.poly.mul_mem q p, by rw [mul_assoc, ← mul_assoc τ, e, one_mul, k]⟩

theorem IsDen.copy (γ : 𝔖) : M.IsDen f → M.IsDen (γ • f) | ⟨_, p, e⟩ => ⟨_, M.copy_poly γ p, by rw [← smul_mul', e, smul_one]⟩

theorem IsDen.root {k} (ne : k ≠ 0) : M.IsDen f → M.IsDen (M.root k f) | ⟨_, p, e⟩ => ⟨_, (M.root_poly ne).2 p, by rw [← _root_.map_mul, e, map_one]⟩

theorem IsDen.power (h : M.IsDen f) : ∀ k, M.IsDen (power f k) | 0 => .one | k + 1 => (h.copy _).mul ((h.power k).copy _)

theorem Rules.injective (h : M.Rules) (m : f ∈ M.sec E) (den : M.IsDen f) (c : ∀ z ∈ N, Commute f z) (l : V ≤ M.Γ t) :
    M.G V (M.ideal N) ≤ M.G (V.map (M.act f)) (M.ideal N) := by
  have sum := M.G.map_add_comap _ (Submodule.map_le_iff_le_comap.1 (M.map_ideal m fun z k => (c z k).eq ▸ M.mul_mem (g := N) (subset_span k) (M.poly_mem m)))
  have := h.cancel (t := max t 1) m den c (by positivity)
  rw [mul_single, ← sum] at this
  rw [← sum]
  exact add_le_of_nonpos_right ((M.G.mono_left (inf_le_inf_right _ (l.trans (M.Γ_mono le_sup_left)))).trans
    (ENNReal.le_of_add_le_add_left (M.ne_top (M.mul_single.ge.trans (M.mul_le (singleton_subset_iff.2 m) _))) (this.trans (add_zero _).ge)))

theorem mul_le_sub (f g : R) : M.mul {f} t ≤ M.mul {g} t ⊔ M.mul {f - g} t := M.mul_le_iff.2 fun _ e _ x => by
  simpa [← add_smul, mem_singleton_iff.1 e] using Submodule.add_mem_sup (M.mem_mul (mem_singleton g) x) (M.mem_mul (mem_singleton (f - g)) x)

namespace Contacts

variable {C : M.Contacts}

set_option maxHeartbeats 600000 in
theorem exists_split (mf : f ∈ M.sec (1 + 1 / 8)) (mg : g ∈ M.sec (1 / 8)) (cf : Commute ρ f) (cg : Commute ρ g) (a : (f - g) * ρ ∈ M.sec E) (b : g * ρ ∈ M.sec E)
    (c : u ∈ M.sec E) (near : C.Near H θ tolerance {u}) (small : ‖(f - g) * ρ - u‖ ≤ tolerance) (pH : 0 ≤ H) (pl : 0 ≤ l) (deep : exp (-(l * θ)) ≤ tolerance) (k : ℕ) (m : ℝ) :
    ∃ b ∈ M.sec (k / 8 + m), Commute (power ρ k) b ∧ ∀ n : ℝ, ∃ U ∈ M.sec (k * E), C.Deep (k * H) l (2 * (3 ^ k * exp (-32 * n))) {U} ∧
      ‖(power f k - b) * power ρ k - U‖ ≤ 3 ^ k * exp (-32 * (m - n)) := by
  induction k generalizing m with
  | zero =>
    obtain p | p := le_total 0 m
    · exact ⟨1, M.sec.one (by simpa), .one_right _, fun n => ⟨0, zero_mem _, .zero (by positivity), by simp [power, Real.exp_nonneg]⟩⟩
    refine ⟨0, zero_mem _, .zero_right _, fun n => (le_total 0 n).elim (fun q => ⟨0, zero_mem _, .zero (by positivity), (Laurent.rank_le_one _).trans (by simp; linarith)⟩)
      fun q => ⟨1, M.sec.one (by simp), (Deep.one pl).mono (by simp) (by simp; linarith) subset_span, by simp [power, Real.exp_nonneg]⟩⟩
  | succ k ih =>
    obtain ⟨⟨b₀, m₀, c₀, h₀⟩, b₁, m₁, c₁, h₁⟩ := And.intro (ih m) (ih (m - 1))
    push_cast
    refine ⟨ev (f - g) * od b₁ + ev g * od b₀, add_mem (M.sec.halves (sub_mem mf (M.sec.mono (by norm_num) mg)) m₁ (by linarith)) (M.sec.halves mg m₀ (by linarith)),
      .add_right ?_ ?_, fun n => ?_⟩
    · simp only [commute_iff_eq, power, halves_mul, (cf.sub_right cg).eq, c₁.eq]
    · simp only [commute_iff_eq, power, halves_mul, cg.eq, c₀.eq]
    obtain ⟨⟨U₀, n₀, d₀, s₀⟩, ⟨U₁, n₁, d₁, s₁⟩, U₂, n₂, d₂, s₂⟩ := And.intro (h₀ n) (And.intro (h₁ (n - 1)) (h₁ n))
    have step (x : ℝ) : exp (-32 * x) = (tolerance + tolerance) * exp (-32 * (x - 1)) := by rw [tolerance, add_halves, ← Real.exp_add]; ring_nf
    have right {U x : R} {c} (d : C.Deep (k * H) l c {U}) (m : x ∈ M.sec E) : C.Deep (H + k * H) l c {ev x * od U} := (d.moved TestsBoundedBy.odd).mono (by linarith) le_rfl
      (singleton_subset_iff.2 ((commute_evenEmbedding_oddEmbedding x U).eq ▸ M.mul_mem (z := ev x) (subset_span (mem_image_of_mem od (mem_singleton U))) (M.copy_poly _ (M.poly_mem m))))
    refine ⟨ev u * od U₁ + ev ((f - g) * ρ - u) * od U₂ + ev (g * ρ) * od U₀, add_mem (add_mem (M.sec.halves c n₁ (by linarith)) (M.sec.halves (sub_mem a c) n₂ (by linarith)))
      (M.sec.halves b n₀ (by linarith)), (((Deep.tens near d₁).union (right d₂ (sub_mem a c))).union (right d₀ b)).mono (by linarith) (by grw [deep, step n, pow_succ]; linarith)
        (singleton_subset_iff.2 (add_mem (add_mem (subset_span (.inl (.inl (mul_mem_tens (mem_singleton u) (mem_singleton U₁))))) (subset_span (.inl (.inr rfl)))) (subset_span (.inr rfl)))), ?_⟩
    rw [show power f (k + 1) - (ev (f - g) * od b₁ + ev g * od b₀) = ev (f - g) * od (power f k - b₁) + ev g * od (power f k - b₀) by
      simp only [power, map_sub]; noncomm_ring, add_mul, power, halves_mul, halves_mul]
    generalize (power f k - b₁) * power ρ k = x, (power f k - b₀) * power ρ k = y, (f - g) * ρ = z at s₀ s₁ s₂ small
    refine le_trans (le_of_eq (congrArg _ (by simp only [map_sub]; noncomm_ring)))
      ((norm_add₃_le (a := ev u * od (x - U₁)) (b := ev (z - u) * od (x - U₂)) (c := ev (g * ρ) * od (y - U₀))).trans ?_)
    have := tolerance_pos
    simp only [(evenEmbedding_apart_oddEmbedding _ _).rank_mul, norm_hom]
    grw [Laurent.rank_le_one u, Laurent.rank_le_one (g * ρ), s₀, s₁, s₂, small, sub_sub_sub_cancel_right, sub_right_comm, step (m - n), pow_succ]
    linarith [show 0 ≤ tolerance * (3 ^ k * exp (-32 * (m - n - 1))) by positivity]

variable (C) in
def Almost (H θ ε E : ℝ) (z : R) (Z : Set R) : Prop :=
  ∃ ρ ∈ M.sec E, M.IsDen ρ ∧ (∀ f ∈ Z, Commute ρ f) ∧ ∃ u ∈ M.sec E, C.Near H θ ε {u} ∧ ‖z * ρ - u‖ ≤ ε

theorem Almost.long (h : C.Almost H θ tolerance E (s * σ - g) {σ, g}) (pos : 0 < θ) (ms : s ∈ M.sec 1) (mσ : σ ∈ M.sec (1 / 8)) (mg : g ∈ M.sec (1 / 8))
    (scalar : ∀ γ : 𝔖, γ • s = s) (root : ∀ k ≠ 0, M.root k s ^ k = s) : ∀ᶠ N : ℕ in atTop, ∀ ε > 0, ∀ᶠ m in atTop, ∃ b ∈ M.sec (3 * N / 8),
      letI z := M.root m (power σ (m * N)) * s ^ N - b; C.Almost (N * N) 1 ε (N * N) z {z} := by
  obtain ⟨ρ, mρ, den, comm, u, mu, near, small⟩ := h
  obtain ⟨l, deep, pl⟩ := (((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const pos)).eventually_le_const tolerance_pos).and (eventually_ge_atTop 0)).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (max l H) (E + 2))] with N big ε p
  simp only [max_le_iff] at big
  have central (f : R) : Commute s f := (Apart.of_fixed scalar).commute
  have cf := (central ρ).symm.mul_right (comm σ (by simp))
  filter_upwards [eventually_ne_atTop 0, (((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (r := (N : ℝ))
    (big.1.1.trans_lt' (pl.lt_of_ne fun e => by
      simp [← e, tolerance] at deep; linarith [Real.exp_le_one_iff.2 (show (-32 : ℝ) ≤ 0 by simp)])))).const_mul 2).eventually_le_const (u := ε) (by simpa))] with m ne tiny
  obtain ⟨b, mb, cb, split⟩ := exists_split (E := N) (M.mul_sec ms mσ) mg cf (comm g (by simp))
    (M.sec.mono (by linarith) (M.mul_sec (sub_mem (M.mul_sec ms mσ) (M.sec.mono (by norm_num) mg)) mρ)) (M.sec.mono (by linarith) (M.mul_sec mg mρ))
    (M.sec.mono (by linarith) mu) (near.mono big.1.2 le_rfl le_rfl) small N.cast_nonneg pl deep (m * N) (m * N / 4)
  obtain ⟨U, mU, d, small⟩ := split (m * N / 8)
  have three : (3 : ℝ) ^ (m * N) ≤ exp (m * N * 2) := by rw [← Nat.cast_mul, Real.exp_nat_mul]; gcongr; linarith [Real.add_one_le_exp 2]
  have eq : M.root m (power σ (m * N)) * s ^ N - M.root m b = M.root m (power (s * σ) (m * N) - b) := by
    rw [(central σ).eq, ← power_mul, power_scalar scalar]; simp [pow_mul, root m ne]
  refine ⟨_, (M.sec.flow ne).2 (M.sec.mono (by push_cast; linarith) mb), _, (M.sec.flow ne).2 (M.sec.mono ?_ (M.sec.power mρ (m * N))), (den.power _).root ne, ?_,
    _, (M.sec.flow ne).2 (M.sec.mono (by push_cast; linarith) mU), image_singleton (f := M.root m) ▸ Near.root ne ((d.near _).mono (by push_cast; linarith) le_rfl ?_), ?_⟩
  · push_cast; rw [mul_assoc]; gcongr; linarith
  · rintro _ rfl; rw [eq]; exact .map (.sub_right (by rw [commute_iff_eq, power_mul, power_mul, cf.eq]) cb) _
  · grw [three, ← tiny, mul_assoc, ← Real.exp_add, ← Real.exp_add, big.1.1]; exact le_of_eq (by dsimp; ring_nf)
  · grw [eq, ← _root_.map_mul, ← map_sub, show ‖M.root m _‖ = _ from norm_hom (M.root m).toRingHom _, small, three, ← Real.exp_add, ← tiny]
    exact (Real.exp_le_exp.2 (by dsimp; linarith [show (0 : ℝ) ≤ m * N by positivity])).trans (le_mul_of_one_le_left (Real.exp_nonneg _) one_le_two)

theorem least_le (H θ t) : C.least H θ t ≤ M.G (M.Γ t) ⊥ :=
  iSup₂_le fun _ p => iInf₂_le_of_le {0} ⟨finite_singleton _, by simp, C.of_norm _ (zero_mem (C.tot 0)) (by simpa)⟩ (M.G.anti_right bot_le)

theorem exists_absorbing (H t T) {ε η : ℝ} (p : 0 < ε) (q : 0 < η) : ∃ δ > 0, ∃ g, C.Rel H (1 - ε) ε g ∧ ∀ γ : 𝔖,
    M.G (M.Γ t) (M.ideal ((γ • ·) '' g)) ≤ C.least H 1 t + .ofReal η ∧
      ∀ g', C.Rel H 1 δ g' → ∀ V ≤ M.Γ T ⊓ M.ideal g', M.G V (M.ideal ((γ • ·) '' g)) ≤ .ofReal (η + η) := by
  have top (t) := ne_top_of_le_ne_top (M.ne_top le_rfl) (C.least_le H 1 t)
  have lt (t) := ENNReal.lt_add_right (top t) (ENNReal.ofReal_pos.2 q).ne'
  have near (t) {δ} (p : δ > 0) : ∃ g, C.Rel H (1 - δ) δ g ∧ M.G (M.Γ t) (M.ideal g) < C.least H 1 t + .ofReal η := by
    simpa only [iInf_lt_iff, exists_prop] using (le_iSup₂ (f := fun ε (_ : ε > 0) => ⨅ (g) (_ : C.Rel H (1 - ε) ε g), M.G (M.Γ t) (M.ideal g)) δ p).trans_lt (lt t)
  have low := (lt T).trans_eq (ENNReal.biSup_add' ⟨1, one_pos⟩ _)
  simp only [lt_iSup_iff] at low
  obtain ⟨ζ, r, low⟩ := low
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (lt_min p r) 3
  rw [lt_min_iff] at small
  obtain ⟨⟨g₁, r₁, l₁⟩, g₂, r₂, l₂⟩ := And.intro (near t z) (near T z)
  have rel := r₁.union r₂
  refine ⟨δ, z, _, rel.mono le_rfl (by linarith) (by linarith), fun γ => ⟨(M.colength_copy γ rel.1).trans (l₁.le.trans' (by gcongr; simp)), fun g' r' V l => ?_⟩⟩
  refine ENNReal.le_of_add_le_add_left (top T) ?_
  have := (M.colength_copy (t := T) γ rel.1).trans (l₂.le.trans' (by gcongr; simp))
  rw [← sup_eq_right.2 (l.trans inf_le_left), M.G.sup_left] at this
  rw [ENNReal.ofReal_add q.le q.le, ← add_assoc]
  grw [← this, add_assoc, add_comm, low]
  gcongr
  refine iInf₂_le_of_le _ (((rel.moved γ).union (r'.mono le_rfl (by linarith) le_rfl)).mono le_rfl (by linarith) (by linarith)) (M.G.anti_right ?_)
  exact sup_le (l.trans (inf_le_right.trans (M.ideal_mono subset_union_right))) (M.ideal_mono (subset_union_of_subset_left (image_congr fun _ _ => (move_perm ..).symm).le _))

variable (C) in
def MonomialsGenerate : Prop := ∃ (Z : Finset R) (σ : R), σ ∈ M.sec (1 / 8) ∧ M.IsDen σ ∧ (∀ (N : ℕ) (t : ℝ), N < t → M.G (M.Γ (t + N)) (M.mul ((· ^ N) '' Z) (t + N / 8)) = 0) ∧
  ∀ s ∈ Z, s ∈ M.sec 1 ∧ (∀ γ : 𝔖, γ • s = s) ∧ (∀ k ≠ 0, M.root k s ^ k = s) ∧ ∃ g ∈ M.sec (1 / 8), ∃ θ > 0, ∃ H E, C.Almost H θ tolerance E (s * σ - g) {σ, g}

set_option maxHeartbeats 600000 in
theorem MonomialsGenerate.exists_max (h : M.Rules) (trade : C.MonomialsGenerate) : ∃ H t₀, ∀ t, C.least H 1 t ≤ C.least H 1 t₀ := by
  obtain ⟨Z, σ, mσ, den, gen, trade⟩ := trade
  obtain ⟨N, long, pos⟩ := ((eventually_all.2 fun s : Z => let ⟨a, b, c, _, d, _, e, _, _, f⟩ := trade s s.2; f.long e a mσ d b c).and (eventually_gt_atTop 0)).exists
  have pN : (0 : ℝ) < N := by positivity
  suffices step : ∀ t > (N : ℝ), C.least (N * N) 1 (t + N) ≤ C.least (N * N) 1 (t + N / 2) by
    refine ⟨N * N, 2 * N, fun t => ?_⟩
    obtain ⟨k, l⟩ := Archimedean.arch t (half_pos pN)
    refine le_trans (b := C.least (N * N) 1 (2 * N + k * (N / 2))) (iSup₂_mono fun _ _ => iInf₂_mono fun _ _ => M.G.mono_left (M.Γ_mono (by simp at l; linarith))) ?_
    clear l
    induction k with
    | zero => simp
    | succ k ih => exact le_trans (by convert step (3 * N / 2 + k * (N / 2)) (by nlinarith) using 2 <;> push_cast <;> ring) ih
  refine fun t big => iSup₂_le fun ε p => ENNReal.le_of_forall_pos_le_add fun e q _ => ?_
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 q) (1 + Z.card * (2 + M.len (2 * N + N * N + (t + N / 8))))
  obtain ⟨δ, pδ, g, rel, best⟩ := C.exists_absorbing (N * N) (t + N / 2) (N * N + (t + N / 8)) p pη
  obtain ⟨m, long, ne⟩ := ((eventually_all.2 (long · _ (lt_min pδ pη))).and (eventually_ne_atTop 0)).exists
  choose b mb ρ mρ dρ comm u mu near close using long
  replace den := (den.power (m * N)).root ne
  replace mσ := (M.sec.flow (t := N) ne).2 (M.sec.mono (by push_cast; linarith [show (0 : ℝ) ≤ m * N by positivity]) (M.sec.power mσ (m * N)))
  generalize M.root m (power σ (m * N)) = τ at den mσ comm close
  have := rel.1.to_subtype
  obtain ⟨γ, -, fresh⟩ := (Apart.of_fixed (x := (1 : R)) (z := (τ, ρ)) smul_one).exists_copy fun z : g => z.1
  obtain ⟨low, best⟩ := best γ
  have powers (s) (m : s ∈ Z) : s ^ N ∈ M.sec (N * 1) := power_scalar (trade s m).2.1 N ▸ M.sec.power (trade s m).1 N
  have one (s : Z) : M.G (M.mul {τ * s ^ N - b s} (t + N / 8)) (M.ideal ((γ • ·) '' g)) ≤ .ofReal (η + η) + .ofReal (η * M.len (2 * N + N * N + (t + N / 8))) := by
    have mem : τ * s ^ N - b s ∈ M.sec (2 * N) :=
      sub_mem (M.sec.mono (by linarith) (M.mul_sec mσ (powers s s.2))) (M.sec.mono (by linarith) (mb s))
    have diff := sub_mem (M.mul_sec mem (mρ s)) (M.sec.mono (by linarith) (mu s))
    obtain ⟨g', r, sub⟩ := near s
    refine (h.injective (mρ s) (dρ s) (forall_mem_image.2 fun z m => ((apart_prod.1 (fresh.apply ⟨z, m⟩)).2.symm.apply s).commute) (M.mul_le (singleton_subset_iff.2 mem) _)).trans ?_
    rw [M.map_mul, image_singleton, (comm s _ rfl).eq]
    refine (M.G.mono_left (mul_le_sub _ (u s))).trans ((M.G.sup_le_add ..).trans (add_le_add (best g' (r.mono le_rfl le_rfl inf_le_left) _
      (le_inf (M.mul_le (singleton_subset_iff.2 (mu s)) _) (M.le_ideal (singleton_subset_iff.2 (mu s)) sub))) ?_))
    have := M.vol_pos; have := pN.trans big
    grw [M.G.anti_right bot_le, ← M.ofReal_size (singleton_subset_iff.2 diff), h.small diff (by positivity) (by positivity), close, min_le_right]
  have inj := h.injective (N := (γ • ·) '' g) mσ den (forall_mem_image.2 fun z m => (apart_prod.1 (fresh.apply ⟨z, m⟩)).1.symm.commute)
    (M.mul_le (Z := (· ^ N) '' (Z : Set R)) (D := N * 1) (by rintro _ ⟨s, m, rfl⟩; exact powers s m) (t + N / 8))
  rw [M.map_mul, image_image] at inj
  refine iInf₂_le_of_le ((γ • ·) '' g) (by simpa only [move_perm] using rel.moved γ) ((M.G.triangle ..).trans ((add_le_add (gen N t big).le inj).trans ?_))
  rw [zero_add]
  have split : M.mul ((fun s => τ * s ^ N) '' Z) (t + N / 8) ≤ M.Γ (t + N / 2) ⊔ ⨆ s : Z, M.mul {τ * s ^ N - b s} (t + N / 8) := by
    refine M.mul_le_iff.2 ?_
    rintro _ ⟨s, m, rfl⟩ ξ x
    dsimp only
    rw [← add_sub_cancel (b ⟨s, m⟩) (τ * s ^ N), add_smul]
    exact Submodule.add_mem_sup (M.Γ_mono (by linarith) (M.smul_mem (mb _) x)) (Submodule.mem_iSup_of_mem ⟨s, m⟩ (M.mem_mul (mem_singleton _) x))
  refine (M.G.mono_left split).trans ?_
  have := M.vol_pos; have := pN.trans big
  refine (M.G.sup_le_add ..).trans ((add_le_add low ((M.G.iSup_le_sum ..).trans (Finset.sum_le_sum fun s _ => one s))).trans ?_)
  rw [Finset.sum_const, add_assoc (C.least ..), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add pη.le (by positivity), ← ENNReal.ofReal_coe_nnreal]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_); rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]; linarith

theorem MonomialsGenerate.finite (h : M.Rules) (trade : C.MonomialsGenerate) : C.mult 1 ≠ ∞ :=
  let ⟨H, t, l⟩ := trade.exists_max h; ne_top_of_le_ne_top (M.ne_top le_rfl) (iInf_le_of_le H ((iSup_le l).trans (C.least_le H 1 t)))

theorem MonomialsGenerate.spans (h : M.Rules) (trade : C.MonomialsGenerate) : ∀ᶠ t in atTop, ∀ T, ∀ δ > 0, ∃ H N, C.Rel H (1 - δ) δ N ∧ ∀ γ : 𝔖,
    M.G (M.Γ T) (M.Γ t ⊔ M.ideal ((γ • ·) '' N)) ≤ .ofReal δ := by
  obtain ⟨H, t₀, max⟩ := trade.exists_max h
  refine (eventually_ge_atTop t₀).mono fun t le T δ p => ?_
  have top := ne_top_of_le_ne_top (M.ne_top le_rfl) (C.least_le H 1 t₀)
  have lt := ENNReal.lt_add_right top (ENNReal.ofReal_pos.2 (half_pos p)).ne'
  have low := lt.trans_eq (ENNReal.biSup_add' ⟨1, one_pos⟩ _)
  simp only [lt_iSup_iff] at low
  obtain ⟨ζ, q, low⟩ := low
  have := ((le_iSup₂ (f := fun ε (_ : ε > 0) => ⨅ (g) (_ : C.Rel H (1 - ε) ε g), M.G (M.Γ (t₀ ⊔ T)) (M.ideal g)) _ (lt_min p q)).trans (max _)).trans_lt lt
  simp only [iInf_lt_iff] at this
  obtain ⟨N, rel, up⟩ := this
  refine ⟨H, N, rel.mono le_rfl (sub_le_sub_left inf_le_left _) inf_le_left, fun γ => (M.G.anti_right (sup_le_sup_right (M.Γ_mono le) _)).trans ?_⟩
  refine ENNReal.le_of_add_le_add_left (M.ne_top le_rfl) ((M.G.sup_left ..).ge.trans ((M.G.mono_left (M.Γ_mono.le_map_sup ..)).trans ((M.colength_copy γ rel.1).trans ?_)))
  grw [up, low, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact add_le_add (iInf₂_le _ (by simpa only [move_perm] using (rel.moved γ).mono le_rfl (sub_le_sub_left inf_le_right _) inf_le_right)) le_rfl

end Contacts

end Room

end FormsAsCovers.Summit.Diagonal.Layers
