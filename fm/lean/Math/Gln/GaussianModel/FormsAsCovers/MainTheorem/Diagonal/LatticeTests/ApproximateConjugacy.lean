import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.FiniteRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.UnipotentTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.PascalMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ActionRatio
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.UltrapowerShifts

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Model.Over
open Matrix (single)
open scoped ENNReal NNReal

variable {R V P : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] [Divisors P] {d C n : ℕ} {X : Model P d} {H : (convex P).Convex} {M N : Deg H → Submodule R V}
  {m η : ℝ≥0} {δ : ℝ} {F₀ : Subring X.F} (𝕋 : Torus X F₀) {x : X.self.Fn → Module.End R V} {y : X.self.Fn →+* Module.End R V} {ω : Submodule R V → ℝ≥0∞}

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐡" => Tests.Space.polar H
local notation "𝔽" => X.self.Fn

theorem isUnipotent (θ : Twist X) (e : Matrix (Fin n) (Fin n) ℚ →+* 𝔽) (mem : ∀ c, e c ∈ secs X 0) (comm : ∀ s c, Commute (ev s) (e c))
    (h : ∀ s i j, i ≤ j → e (single i i 1) * (θ.1 s - ev s) * e (single j j 1) = 0) : θ.IsUnipotent := by
  let p (i : ℕ) : Matrix (Fin n) (Fin n) ℚ := .diagonal fun k => if k < i then 1 else 0
  refine ⟨n, fun i => e (p i), by simp [p], by simp [p], fun i j => ?_, fun _ => mem _, fun _ _ => comm .., fun i s => ?_⟩
  · rw [← map_mul]; simp only [p, Matrix.diagonal_mul_diagonal, ite_zero_mul_ite_zero, lt_min_iff, mul_one]
  rw [← map_one e, ← map_sub, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  simp only [p, ← Matrix.sum_single_eq_diagonal, map_sum, sum_mul, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split_ifs <;> simp only [sub_self, sub_zero, Matrix.single_zero, map_zero, mul_zero, zero_mul]
  exact h s _ _ (by omega)

theorem Twist.IsUnipotent.isTriangle {θ : Twist X} (hN : IsLattice y N) : θ.IsUnipotent → ∃ n p, IsTriangle n p (y.comp θ.1) (y.comp ev) N
  | ⟨n, p, zero, last, mul, mem, comm, h⟩ => ⟨n, (y <| p ·), by simp [zero], by simp [last], fun i j v => by simp [← mul], fun i s v => congr($(((comm i s).map y).eq) v),
    fun {i v} s z => by simpa [z, sub_eq_zero] using congr(y $(h i s) v), fun i a => hN _ (by simpa using mem _), (IsAction.keeps _).2 fun _ _ _ m => hN _ (θ.2 m),
    (IsAction.keeps _).2 fun _ _ _ m => hN _ (smul_mem_sections₃ _ (fn_mem m))⟩

namespace Torus

def ring : Subsemiring X.F := Submonoid.subsemiringClosure ⟨⟨.range fun p : 𝕋.W × F₀ => 𝕋.x p.1 * p.2, by
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨(p.1 + q.1, p.2 * q.2), (congrArg (· * _) (𝕋.x.map_add_eq_mul ..)).trans (((𝕋.central q.1 (X.self.embed p.2)).of_map X.self.embed.injective).mul_mul_mul_comm ..)⟩⟩,
  (0, 1), by simp⟩

theorem hasPads : HasPads 𝕋.ring := ⟨fun c => AddSubmonoid.subset_closure ⟨(0, ⟨_, 𝕋.const c⟩), by simp⟩,
  fun n _ p => (𝕋.pad n p).mono fun _ => .imp fun _ => .imp_right fun h D a m => let ⟨w, f, m, e⟩ := h D a m; ⟨_, AddSubmonoid.subset_closure ⟨(w, ⟨f, m⟩), rfl⟩, e⟩⟩

theorem exists_terms (a : 𝕋.ring) : ∃ l : List (𝕋.W × F₀), (l.map fun p => 𝕋.x p.1 * p.2).sum = a :=
  AddSubmonoid.closure_induction (motive := fun a _ => ∃ l : List (𝕋.W × F₀), (l.map fun p => 𝕋.x p.1 * p.2).sum = a) (by rintro _ ⟨p, e⟩; exact ⟨[p], by simpa⟩) ⟨[], rfl⟩
    (fun _ _ _ _ ⟨l, e⟩ ⟨k, f⟩ => ⟨l ++ k, by simp [e, f]⟩) a.2

structure Shift (A : Finset 𝕋.W) (ε : ℝ) where
  n : ℕ
  [pos : NeZero n]
  θ : Twist X
  c : 𝕋.W → X.k
  κ : Matrix (Fin n) (Fin n) ℚ →+* X.k
  ψ : Fin n → 𝕋.W
  bad : Finset (Fin n)
  rank (s : 𝔽) : ‖θ.1 s‖ = ‖s‖
  term (w) : ∀ f ∈ F₀, θ.1 (X.self.embed (𝕋.x w * f)) = X.self.embed (ev f * emb X.k X.F (c w)) * 𝕋.fn w
  few : ‖∑ i ∈ bad, κ (single i i 1)‖ ≤ ε
  good : ∀ w ∈ A, ∀ i ∉ bad, ∃ j, ψ j = w + ψ i ∧ c w * κ (single i i 1) = κ (single j i 1)
  commute (f : X.F) (a) : Commute (ev f) (emb X.k X.F (κ a))
  unipotent : θ.IsUnipotent

theorem nonempty_shift (A) {ε} (pos : 0 < ε) : Nonempty (𝕋.Shift A ε) := by
  obtain ⟨n, _, c, σ, ψ, bad, tri, few, good⟩ := exists_pascal A pos
  obtain ⟨κ⟩ := FormsAsCovers.Summit.Transport.Toeplitz.nonempty_units X.k (Fin n)
  obtain ⟨θ, rank, tri, term⟩ := 𝕋.twist κ c tri
  have odd (a : X.k) : emb X.k X.F (od a) = od (emb X.k X.F a) := op_move (emb X.k X.F) _ a
  refine ⟨n, θ, fun w => od (κ (c w)), RingHom.comp od (κ.comp σ), ψ, bad, rank, fun w f m => ?_, ?_, fun w m i k => (good w m i k).imp fun _ => .imp_right fun e => ?_,
    fun f a => odd _ ▸ commute_evenEmbedding_oddEmbedding .., isUnipotent θ (X.self.embed.toRingHom.comp (.comp od ((emb X.k X.F).toRingHom.comp κ)))
      (fun a => by simpa only [odd] using! const_mem (X := X) (od (κ a))) (fun s a => (congrArg (Commute _) (op_move X.self.embed _ (emb X.k X.F (κ a)))).mpr (commute_evenEmbedding_oddEmbedding s _)) tri⟩
  · rw [term w f m, ← (𝕋.central w _).eq, map_mul, map_mul, mul_assoc, odd]
  · grw [norm_sum_le, sum_le_card_nsmul _ _ _ fun i _ => (eq_inv_of_mul_eq_one_right (FormsAsCovers.Summit.Transport.Toeplitz.norm_single _ i)).le, Fintype.card_fin, nsmul_eq_mul, few, mul_inv_cancel_right₀ (NeZero.ne _)]
  simp only [RingHom.comp_apply, ← map_mul, e]

namespace Shift

variable {𝕋} {A : Finset 𝕋.W} {ε : ℝ} (S : 𝕋.Shift A ε)

def e : Matrix (Fin S.n) (Fin S.n) ℚ →+* 𝔽 := X.self.embed.toRingHom.comp ((emb X.k X.F).toRingHom.comp S.κ)

def list (l : List (𝕋.W × F₀)) (σ : 𝔽) : List (X.F × 𝔽) := l.map fun p => (ev p.2.1 * emb X.k X.F (S.c p.1), 𝕋.fn p.1 * σ)

theorem mem_list {l D σ} (m : σ ∈ secs X D) : ∀ p ∈ S.list l σ, p.1 ∈ F₀ ∧ ∃ D, p.2 ∈ secs X D :=
  List.forall_mem_map.2 fun p _ => ⟨mul_mem (𝕋.even p.2.2) (𝕋.const _), _, mul_mem_sections₂ (𝕋.mem _).choose_spec m⟩

theorem sum_list (l σ) : ((S.list l σ).map fun p => X.self.embed p.1 * p.2).sum = S.θ.1 (X.self.embed (l.map fun p => 𝕋.x p.1 * p.2).sum) * σ := by
  induction l with
  | nil => simp [list]
  | cons p l ih => simp only [list, List.map_cons, List.sum_cons, map_add, add_mul, ← ih, S.term _ _ p.2.2, mul_assoc]

variable (y) in
def conj (u : (Module.End R V)ˣ) : 𝔽 →+* Module.End R V := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct u)).comp (y.comp S.θ.1)

variable {u : (Module.End R V)ˣ}

theorem conj_eq (s) : S.conj y u s = u * y (S.θ.1 s) * ↑u⁻¹ := rfl

theorem conj_comp (s) : u.1 ∘ₗ y (S.θ.1 s) = S.conj y u s ∘ₗ u.1 := (u.inv_mul_cancel_right _).symm

theorem error_le (h : ActionPair m x y ω) (mem : u.1 ∈ joint x y) (mem' : ↑u⁻¹ ∈ joint x y) (on : ∀ i j, u * y (S.e (single i j 1)) = 𝕋.ratio x y (S.ψ i) * y (S.e (single i j 1)))
    (on' : ∀ i j, ↑u⁻¹ * y (S.e (single i j 1)) = 𝕋.ratio x y (-S.ψ i) * y (S.e (single i j 1))) {l : List (𝕋.W × F₀)} (sub : ∀ p ∈ l, p.1 ∈ A) {D σ} (s : σ ∈ secs X D) :
    ω (S.conj y u (X.self.embed (l.map fun p => 𝕋.x p.1 * p.2).sum) * x σ - ((S.list l σ).map fun p => y (X.self.embed p.1) * x p.2).sum).range ≤ l.length * (m * .ofReal ε) := by
  induction l with
  | nil => simp [list, h.bot]
  | cons p l ih =>
  rw [List.forall_mem_cons] at sub
  simp only [list, List.map_cons, List.sum_cons, map_add, add_mul, add_sub_add_comm, List.length_cons, Nat.cast_succ, one_mul]
  refine (h.add_le ..).trans ((add_le_add ?_ (ih sub.2)).trans_eq (add_comm ..))
  rw [h.1.mul (𝕋.mem _).choose_spec s, ← mul_assoc, ← sub_mul]
  set g := S.conj y u (X.self.embed (𝕋.x p.1 * p.2)) - y (X.self.embed (ev p.2.1 * emb X.k X.F (S.c p.1))) * x (𝕋.fn p.1)
  have eq : g * y (S.e (∑ i ∈ S.bad, single i i 1)) = g := by
    rw [map_sum, map_sum, mul_sum, sum_subset (subset_univ _) fun i _ k => ?_, ← mul_sum, ← map_sum, ← map_sum, Matrix.sum_single_one, map_one, map_one, mul_one]
    obtain ⟨j, w, e⟩ := S.good _ sub.1 i k
    replace e : y (X.self.embed (ev p.2.1 * emb X.k X.F (S.c p.1))) * y (S.e (single i i 1)) = y (S.e (single j i 1)) * y (X.self.embed (ev p.2.1)) := by
      have : ev p.2.1 * emb X.k X.F (S.c p.1) * emb X.k X.F (S.κ (single i i 1)) = _ := .trans (by rw [mul_assoc, ← map_mul, e]) (S.commute p.2 (single j i 1))
      simpa only [map_mul] using! congr(y (X.self.embed $this))
    rw [sub_mul, sub_eq_zero, conj_eq, S.term _ _ p.2.2, mul_assoc, on', (h.commute_ratio ..).eq, map_mul y, (h.commute_fn ..).right_comm, ← mul_assoc, mul_assoc u.1,
      ((𝕋.central _ _).map y).right_comm, e, ← mul_assoc, ← mul_assoc, on, mul_assoc (𝕋.ratio ..), ← map_mul, mul_assoc (𝕋.ratio ..), ← map_mul, (h.commute_ratio ..).eq,
      mul_assoc (y _), ← h.ratio_add, w, add_neg_cancel_right, Torus.ratio, ← mul_assoc, ← map_mul, mul_assoc _ (𝕋.fn _), ← 𝕋.fn_add, add_neg_cancel, 𝕋.fn_zero, mul_one]
  grw [← eq, h.mul_le (g := g) (sub_mem (mul_mem (mul_mem mem (ActionPair.right_mem _)) mem') (mul_mem (ActionPair.right_mem _) (ActionPair.left_mem (𝕋.mem _).choose_spec))), h.share, ← S.few,
    ← map_sum, ← norm_op (emb X.k X.F), ← norm_op X.self.embed, ofReal_norm]; rfl

def pair (h : ActionPair m x y ω) (mem : u.1 ∈ joint x y) (mem' : ↑u⁻¹ ∈ joint x y) (hM : IsLattice x M) (hN : IsLattice y N) (pos : 0 < η) {Z} (first : 𝔤 ((N 0).map u.1) (M 0 ⊔ Z) ≤ η)
    (k : Matches C δ η y M N) (fin : ∀ n ≤ C, 𝔤 (N (n • 𝐡 - d • 𝐡 + 𝐡)) ⊥ ≠ ∞) (meets : ∀ n ≤ C, ∀ U, ω U ≤ 1 → 𝔤 (N (n • 𝐡) ⊓ U) ⊥ ≤ η) : Pair X H C m δ R V :=
  have map s U : ω (.map (S.conj y u s) U) ≤ ω U := h.map U _ (mul_mem (mul_mem mem (ActionPair.right_mem _)) mem')
  have comap (v : (Module.End R V)ˣ) (U : Submodule R V) : U.comap v.1 ≤ U.map v⁻¹.1 := fun w m => ⟨_, m, congr($v.inv_mul w)⟩
  { x := x ∘ S.θ.1, y := S.conj y u, ω, M, N a := (N a).map u.1, pos, first, map, mono := h.mono, sup := h.sup
    left := ⟨h.1.comp (S.θ.1.comp X.self.fn) fun D => ⟨D, fun _ m => S.θ.2 m⟩, fun U m => h.map U _ (ActionPair.left_mem (S.θ.2 m)), fun U m i => h.unit U (S.θ.2 m) ((i.map _).map _),
      fun _ _ _ m => hM _ (S.θ.2 m)⟩
    right := ⟨.of ((S.conj y u).comp X.self.fn), fun U _ => map _ U, fun U _ i => (h.mono (comap (.map ((S.conj y u).comp X.self.fn) i.unit) U)).trans (map _ U),
      fun _ _ _ m _ ⟨v, o, e⟩ => ⟨_, hN _ (S.θ.2 m) v o, e ▸ congr($(S.conj_comp _) v)⟩⟩
    share s := (h.mul_le mem _ _).trans ((h.share (S.θ.1 s)).trans_eq (by rw [← ofReal_norm, S.rank, ofReal_norm]))
    margin n l := (Gauge.map_le ..).trans (k.margin n l)
    spans n l := by
      refine le_trans ?_ (((S.unipotent.isTriangle hN).choose_spec.choose_spec.missed_le (fin n l)).trans (by simpa only [missed, RingHom.comp_apply, ev_axes] using k.spans n l))
      refine le_of_eq_of_le ?_ (Gauge.map_le _ u.1 _ _)
      simp only [missed, Submodule.map_iSup, ← Submodule.map_comp, RingHom.comp_apply, S.conj_comp]
    meets n l U o := by
      grw [Submodule.map_inf_eq_map_inf_comap, Gauge.map_bot, Gauge.anti_right _ bot_le]; exact meets n l _ (((h.mono (comap u U)).trans (h.map _ _ mem')).trans o) }

end Shift

end Torus

open Filter Topology in
variable (d) in
theorem exists_hasAgreeingTests [NeZero d] (b : ℕ) : ∃ C, b ≤ C ∧ HasAgreeingTests d b C := by
  obtain ⟨K, corners⟩ := Triangular.exists_has d (after d 8 b)
  obtain ⟨C, ⟨l₀, l₁⟩, l₂, l₃⟩ := (((eventually_ge_atTop b).and (eventually_ge_atTop K)).and
    ((eventually_ge_atTop (after d 8 b + 2)).and (eventually_ge_atTop ((2 * finiteRelationsBoundCost d b + 1) * (K + 11))))).exists
  refine ⟨C, l₀, fun {P _ X H F₀ T} 𝕋 big plain δ pos m => ?_⟩
  classical
  obtain ⟨s, ζ, z, agrees⟩ := 𝕋.hasPads.exists_list (b := b) m T big plain pos (1 + m)
  generalize after d 8 b = B at *
  choose L sum using 𝕋.exists_terms
  have small (c : ℝ≥0) : ∀ᶠ ε in 𝓝[>] 0, c * ENNReal.ofReal ε ≤ ζ := nhdsWithin_le_nhds
    ((ENNReal.Tendsto.const_mul (a := c) (ENNReal.continuous_ofReal.tendsto 0) (by simp)).eventually_le_const (by simpa))
  obtain ⟨ε, (p : 0 < ε), tiny⟩ := (eventually_mem_nhdsWithin.and ((eventually_all_finset s).2 fun e _ => small ((L e.1).length * m + (L e.2.2.1).length * m + 1))).exists
  obtain ⟨S⟩ := 𝕋.nonempty_shift (s.biUnion fun e => ((L e.1 ++ L e.2.2.1).map (·.1)).toFinset) p
  have := S.pos
  obtain ⟨ε', ⟨p', le⟩, tiny'⟩ := (Eventually.and (Ioc_mem_nhdsGT p) (small (S.n ^ 3 * (1 + m + m)))).exists
  choose f mf τ mτ β mβ uτ uβ near using fun i => 𝕋.exists_units (S.ψ i) (big.smul pos) p'
  refine ⟨S.θ, s.image (fun e => S.list (L e.1) (S.θ.1 (X.self.fn e.2.1)) ++ S.list (L e.2.2.1) (-S.θ.1 (X.self.fn e.2.2.2))) ∪
    univ.image fun i => [(f i, τ i), (-1, 𝕋.fn (S.ψ i) * β i)], .ofReal ε', by simpa, S.unipotent, ?_⟩
  simp only [forall_mem_union, forall_mem_image]
  refine ⟨⟨fun e _ => List.forall_mem_append.2 ⟨S.mem_list (S.θ.2 e.2.1.2.choose_spec), S.mem_list (neg_mem (S.θ.2 e.2.2.2.2.choose_spec))⟩, fun i _ => List.forall_mem_cons.2
    ⟨⟨mf i, _, mτ i⟩, List.forall_mem_singleton.2 ⟨neg_mem F₀.one_mem, _, mul_mem_sections₂ (𝕋.mem _).choose_spec (mβ i)⟩⟩⟩, ?_⟩
  intro R V _ _ _ _ _ x y ω h M N η q hM hN k bound errors meets
  have row (t : ℝ) {a} (e : t • Tests.Space.polar H = a) (l : t ≤ C) : N a ≤ N (C • Tests.Space.polar H) := fun v m => by
    simpa only [map_one] using! hN (b := C • Tests.Space.polar H) 1 (one_mem_secs_of_nonneg (by
      rw [← e, ← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul]; exact smul_nonneg (sub_nonneg.2 l) big.nonneg)) v m
  have rows {n} (l : n ≤ C) := row n (Nat.cast_smul_eq_nsmul ..) (mod_cast l)
  have zero := row 0 (zero_smul ..) C.cast_nonneg
  have fin {a} (l : N a ≤ N (C • Tests.Space.polar H)) := ne_top_of_le_ne_top (by finiteness) ((Gauge.mono_left _ l).trans bound)
  obtain ⟨u, mem, mem', on, on'⟩ := h.exists_diagonal 𝕋 S.e S.ψ
  obtain ⟨Z, faint, first⟩ := h.exists_first 𝕋 S.e (fun i => on i i) (A := N 0) (B := M 0) (fun c => hN _ (by simpa using! const_mem (S.κ c)))
    (fun c => h.const (S.κ c) ▸ hM _ (by simpa using! const_mem (S.κ c))) (ζ := (1 + m + m) * .ofReal ε') fun i =>
      (h.exists_ratio 𝕋 big pos hM hN k (fin zero) (fun U l => by grw [zero, meets U l]) (S.ψ i) (X.self.embed (f i)) (mτ i) (mβ i) (uτ i) (uβ i)).imp fun U => .imp_left fun l => by
        have e := errors.2 (mem_univ i)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg] at e
        grw [l, e, ← ofReal_norm, near i]; exact le_of_eq (by ring)
  have large : (11 * η : ℝ≥0∞) ≤ ((K + 11) * η : ℝ≥0) := ENNReal.coe_le_coe.2 (mul_le_mul_left le_add_self η)
  have more := le_trans (le_mul_of_one_le_left' (a := (η : ℝ≥0∞)) (b := 11) (by simp)) large
  have size {a} (l : N a ≤ N (C • Tests.Space.polar H)) : η + 𝔤 (N a) ⊥ ≤ (1 + m : ℝ≥0) * (((K + 11) * η : ℝ≥0) : ℝ≥0∞) := by grw [(Gauge.mono_left _ l).trans bound, ← more]; simp [add_mul]
  have inj := ((Module.End.isUnit_iff _).1 u.isUnit).1
  have same a : 𝔤 ((N a).map u.1) ⊥ = 𝔤 (N a) ⊥ := by rw [Gauge.map_bot, LinearMap.ker_eq_bot.2 inj]
  have cost : ((2 * finiteRelationsBoundCost d b + 1 : ℕ) * ((K + 11) * η) : ℝ≥0) ≤ C * η := by rw [← mul_assoc]; gcongr; exact mod_cast l₃
  refine (agrees (S.pair h mem mem' hM hN (by positivity) (first.trans large) ⟨k.1.trans more, k.2.trans (add_le_add more le_rfl), fun n _ => (k.3 n (by omega)).trans more,
    fun n _ => (k.4 n (by omega)).trans more⟩ (fun n l => fin (row (n - d + 1) (by module) (mod_cast (by omega : (n - d + 1 : ℤ) ≤ C))))
    fun n _ U l => by grw [rows (n := n) (by omega), meets U l, more]) (fun e o => ?_) (faint.trans (by simpa [mul_assoc] using tiny')) (k.size.trans (size zero))
    ((same _).trans_le ((Gauge.triangle ..).trans ((add_le_add (k.margin _ l₂) le_rfl).trans (size (rows l₂)))))).imp
      (fun l n o => (same _).ge.trans ((l n o).trans (add_le_add (ENNReal.coe_le_coe.2 cost) le_rfl))) fun l a o t =>
    (l a (fun n _ => (o n (by omega)).trans (add_le_add more (same _).ge)) (((corners plain (S.unipotent.isTriangle hN).choose_spec.choose_spec.triangular (Test.Has.even (f := y) (t.mono l₁ le_rfl) plain)).map
      (IsAction.commutes _ _ fun _ _ _ => S.conj_comp _) (plain.acts _) (Gauge.eq_zero _ (LinearMap.ker_eq_bot.2 inj).le)).mono le_rfl (mul_le_mul_left le_self_add η))).mono le_rfl cost
  have t := S.θ.2 e.2.2.2.2.choose_spec
  have err {a} (l : L a ⊆ L e.1 ++ L e.2.2.1) {D σ} := S.error_le h mem mem' on on' (D := D) (σ := σ)
    fun _ m => mem_biUnion.2 ⟨e, o, List.mem_toFinset.2 (List.mem_map_of_mem (l m))⟩
  have all := (h.add_le ..).trans (add_le_add ((h.add_le ..).trans (add_le_add (err (List.subset_append_left ..) (S.θ.2 e.2.1.2.choose_spec))
    (err (List.subset_append_right ..) (neg_mem t)))) (errors.1 o))
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sub_add_sub_comm, sub_add_cancel, S.sum_list, S.sum_list, sum, sum, h.1.neg t, mul_neg, mul_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg, ← map_mul, ← map_mul, ← map_sub, ← ofReal_norm, S.rank, ofReal_norm, ← add_assoc] at all
  exact all.trans (add_le_add (by grw [le, ← tiny e o]; exact le_of_eq (by push_cast; ring)) le_rfl)

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
