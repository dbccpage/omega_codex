import Gln.GaussianModel.AllRanks.LefschetzLift.LargeDegreeLifts
import Gln.GaussianModel.Foundations.Laurent.Series.Completion

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology
open Chow (ch fibre)
open GaussianFoundations.TestsBoundedBy (odd)
open Submodule (span)

variable {U L ι κ : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField L] {K : ℕ → Type} [∀ n, OpField (K n)] {S : Set Site}

scoped instance instNRingForall : NRing (∀ n, K n) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g ..
  lies := Nominal.lies
  commute h := funext fun n => ((h.apart_apply_dependent n).symm.apart_apply_dependent n).symm.commute

variable (K L) in
structure Ultra extends (∀ n, K n) →ᵣ L where
  tendsto (x) : Tendsto (‖x ·‖) (hyperfilter ℕ) (𝓝 ‖toNHom x‖)

variable (K) in
theorem exists_ultra : ∃ (L : Type) (_ : OpField L), Nonempty (Ultra L K) := by
  choose r _ t using fun x : ∀ n, K n => isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map (‖x ·‖)) (s := Icc 0 1)
    (mem_map.2 (univ_mem' fun n => ⟨norm_nonneg _, rkOf_le_one (x n)⟩))
  replace t (x) : Tendsto (‖x ·‖) (hyperfilter ℕ) (𝓝 (r x)) := t x
  let P : PreField (∀ n, K n) := {
    rank := r
    one := tendsto_nhds_unique (t _) (by simp)
    add_le x y := le_of_tendsto_of_tendsto' (t _) ((t x).add (t y)) fun _ => norm_add_le ..
    mul_le_left _ _ := le_of_tendsto_of_tendsto' (t _) (t _) fun _ => rank_mul_le_left ..
    mul_le_right _ _ := le_of_tendsto_of_tendsto' (t _) (t _) fun _ => rank_mul_le_right ..
    add {e f} a b c d := tendsto_nhds_unique (t _) (((t e).add (t f)).congr fun i => (rank_add congr($a i) congr($b i) congr($c i) congr($d i)).symm)
    regular x ε p := by
      choose y e using fun n => OpField.regular (x n)
      replace e : x * y * x = x := funext e
      exact ⟨y * x * y, by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y),
        (tendsto_nhds_unique (t _) (by simp only [← mul_assoc, e]; simp)).trans_lt p⟩
    lies := Nominal.lies
    commute := NRing.commute
    tensor {e f} _ _ h := tendsto_nhds_unique (t _) (((t e).mul (t f)).congr fun n => ((h.apart_apply_dependent n).symm.apart_apply_dependent n).symm.rank_mul.symm)
    exists_fraction := by
      choose x _ e using fun n => exists_idempotent (K n) one_half_pos.le one_half_lt_one.le
      exact ⟨x, by rw [tendsto_nhds_unique (t x) (tendsto_const_nhds.congr (e · |>.symm))]; norm_num⟩
    swaps g T x c f := by
      choose θ u o e using fun n => OpField.swaps g T (x · n) c f
      exact ⟨θ, Pi.isUnit_iff.2 u, ⟨⋃ n, (o n).choose, iUnion_subset (o · |>.choose_spec.1), countable_iUnion (o · |>.choose_spec.2.1),
        fun h k => funext fun n => (o n).choose_spec.2.2 h fun _ m => k _ (mem_iUnion_of_mem n m)⟩, fun k => funext (e · k)⟩ }
  exact ⟨P.Completion, inferInstance, ⟨P.of, P.of_smul⟩, by simpa⟩

theorem eq_of_rank {N N' : Submodule Lᵐᵒᵖ (ι → L)} (a : N.FG) (b : N'.FG) (l : N ≤ N') (h : (Rk N' ⊥).toReal ≤ (Rk N ⊥).toReal) : N = N' :=
  Gauge.Closed.eq_of_le (sup_bot_eq N ▸ saturated_bot_pi.sup_of_field a) l bot_le ((ENNReal.toReal_le_toReal (Rk_ne_top b _) (Rk_ne_top a _)).1 h) (Rk_ne_top a _)

theorem of_frame {N : Submodule Lᵐᵒᵖ (ι → L)} {F : Finset ι} {w : F → ι → L} (m : ∀ k, w k ∈ N) (e : ∀ ξ ∈ N, ∀ i, ∑ k, w k i * ξ k = ξ i) :
    span Lᵐᵒᵖ (range w) = N ∧ Seen N F ∧ (Rk N ⊥).toReal = Mx.rk (.of fun (i : F) k => w k i) := by
  have a : span Lᵐᵒᵖ (range w) = N := (Submodule.span_le.2 (range_subset_iff.2 m)).antisymm fun ξ n =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => .op (ξ k), funext fun i => by simpa using e ξ n i⟩
  have b : Seen N F := fun ξ n z => funext fun i => by rw [← e ξ n]; simp [z]
  refine ⟨a, b, congrArg _ (.trans ?_ (congrArg (Rk · ⊥) (?_ : N.map (LinearMap.funLeft Lᵐᵒᵖ L (Subtype.val : F → ι)) = _)))⟩
  · rw [Gauge.map_bot, ← Gauge.self_inf _ N (LinearMap.ker _)]; exact congrArg _ (bot_unique fun ξ m => b ξ m.1 fun i k => congrFun m.2 ⟨i, k⟩).symm
  · rw [← a, Submodule.map_span, ← range_comp, Mx.img_eq_span]; rfl

namespace Ultra
variable (φ : Ultra L K)

theorem tendsto_rk {R : Type} [OpField R] [Fintype ι] [Fintype κ] (j : ∀ n, R →ₒ K n) (a : ι → κ → ∀ n, K n) :
    Tendsto (fun n => Mx.rk (.of (a · · n))) (hyperfilter ℕ) (𝓝 (Mx.rk (.of fun i k => φ.toNHom (a i k)))) := by
  obtain ⟨c, b, h⟩ := exists_rk_eq (A := ∀ n, K n) ⟨RingHom.pi fun n => (j n).toRingHom, fun g x => funext fun n => map_smul (j n) g x⟩ (.of a)
  convert (φ.tendsto b).const_mul (c : ℝ) using 2 with n
  exacts [h (Pi.evalRingHom K n), h φ.toRingHom]

theorem congr {x y} (h : ∀ᶠ n in atTop, x n = y n) : φ.toNHom x = φ.toNHom y := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (φ.tendsto _) (tendsto_nhds_of_eventually_eq (Nat.hyperfilter_le_atTop (h.mono (by simp +contextual))))

def lim (M : ∀ n, Submodule (K n)ᵐᵒᵖ (ι → K n)) : Submodule Lᵐᵒᵖ (ι → L) :=
  span _ ((fun ξ i => φ.toNHom (ξ · i)) '' {ξ : ∀ n, ι → K n | ∀ᶠ n in atTop, ξ n ∈ M n})

variable {φ} {M : ∀ n, Submodule (K n)ᵐᵒᵖ (ι → K n)}

theorem lim_le {Y} : φ.lim M ≤ Y ↔ ∀ ξ : ∀ n, ι → K n, (∀ᶠ n in atTop, ξ n ∈ M n) → (fun i => φ.toNHom (ξ · i)) ∈ Y := Submodule.span_le.trans image_subset_iff

theorem mem_lim {ξ : ∀ n, ι → K n} (h : ∀ᶠ n in atTop, ξ n ∈ M n) : (fun i => φ.toNHom (ξ · i)) ∈ φ.lim M := lim_le.1 le_rfl ξ h

variable (φ) in
theorem lim_spec {R : Type} [OpField R] [Countable ι] (j : ∀ n, R →ₒ K n) {F r} (fg : ∀ n, (M n).FG) (fix : ∀ n, Fixed {home} (M n))
    (seen : ∀ᶠ n in atTop, Seen (M n) F) (t : Tendsto (fun n => (Rk (M n) ⊥).toReal) atTop (𝓝 r)) :
    (∃ s : Finset (ι → L), span Lᵐᵒᵖ s = φ.lim M ∧ ∀ ξ ∈ s, ∀ i, Lies (range odd) (ξ i)) ∧ Seen (φ.lim M) F ∧ (Rk (φ.lim M) ⊥).toReal = r := by
  classical
  have (n : ℕ) (h : Seen (M n) F) : ∃ w : F → ι → K n, Lies (range odd) w ∧ (∀ k, w k ∈ M n) ∧ ∀ ξ ∈ M n, ∀ i, ∑ k, w k i * ξ k = ξ i := by
    obtain ⟨w, m, e⟩ := h.exists_frame (fg n)
    obtain ⟨g, f, o⟩ := exists_odd (countable_singleton home) (by simp [home]) w
    exact ⟨_, o, fun k => fix n g f _ (m k), fun ξ m i => by
      simpa [Finset.smul_sum] using congr(g • $(e _ (fix n g⁻¹ (fun t m => Equiv.Perm.inv_eq_iff_eq.2 (f t m).symm) ξ m) i))⟩
  replace (n : ℕ) : ∃ w : F → ι → K n, Lies (range odd) w ∧ (Seen (M n) F → (∀ k, w k ∈ M n) ∧ ∀ ξ ∈ M n, ∀ i, ∑ k, w k i * ξ k = ξ i) := by
    by_cases h : Seen (M n) F; exacts [by simpa only [h, true_imp_iff] using this n h, ⟨0, .of_fixed (by simp), (absurd · h)⟩]
  choose w o h using this
  obtain ⟨a, b, c⟩ := of_frame (N := φ.lim M) (w := fun k i => φ.toNHom (w · k i)) (fun k => mem_lim (seen.mono fun n s => (h n s).1 k)) fun ξ m i => by
    simpa using lim_le (Y := LinearMap.eqLocus (∑ k : F, φ.toNHom (w · k i) • (.proj k.1 : (ι → L) →ₗ[Lᵐᵒᵖ] L)) (.proj i)).2 (fun ξ m => by
      simpa using φ.congr (x := ∑ k, (w · k i) * (ξ · k)) (y := (ξ · i)) ((seen.and m).mono fun n s => by simpa using (h n s.1).2 _ s.2 i)) m
  refine ⟨⟨(range _).toFinset, (congrArg _ (coe_toFinset _)).trans a, ?_⟩, b, c.trans (tendsto_nhds_unique (φ.tendsto_rk j fun (i : F) k n => w n k i)
    ((t.congr' (seen.mono fun n s => (of_frame (h n s).1 (h n s).2).2.2)).mono_left Nat.hyperfilter_le_atTop))⟩
  simp only [mem_toFinset, forall_mem_range]
  choose T l c o using o
  exact fun k i => φ.toNHom.lies ⟨⋃ n, T n, iUnion_subset l, countable_iUnion c, fun g f => funext fun n => congr($(o n g fun _ m => f _ (mem_iUnion_of_mem n m)) k i)⟩

end Ultra

variable {R : Type} [OpField R] {ρ : ι → 𝒜.A →+* R} {P : Val U → ℝ}

theorem Source.unit_mem (N : Source S ρ) {u : U} (h : ∀ z, N.chi (z * fibre u) = 0) (p : IsPolytope P) {ξ} (m : ξ ∈ N.sec P) :
    (fun i => ρ i (𝒜.unit u) * ξ i) ∈ N.sec P := by
  have q : IsPolytope (P + Toric.seg u) := by fun_prop
  rw [eq_of_rank (N.fg p) (N.fg q) (N.exact.mono p q fun _ => by simp [Toric.seg])
    (by rw [N.rank p, N.rank q, Chow.chernCharacter_add p.toric (by fun_prop)]; simp [Chow.chernCharacter_seg, mul_add, h])]
  exact N.exact.mono (by fun_prop) q (fun _ => by simp [Toric.seg, add_comm]) (N.act_mem (isPolytope_unit u) p (𝒜.unit_mem u) m)

theorem exact_of_rank {M : (Val U → ℝ) → Submodule Lᵐᵒᵖ (ι → L)} {χ : Chow U →ₗ[ℝ] ℝ} (fg : ∀ {P}, IsPolytope P → (M P).FG)
    (rank : ∀ {P}, IsPolytope P → (Rk (M P) ⊥).toReal = χ (ch P)) (mono : ∀ {P Q}, IsPolytope P → IsPolytope Q → P ≤ Q → M P ≤ M Q)
    (sup : ∀ {P Q}, IsPolytope P → IsPolytope Q → IsPolytope (P ⊓ Q) → M (P ⊔ Q) ≤ M P ⊔ M Q) : ExactFrom M 0 := by
  refine ⟨.zero, mono, by simpa only [zero_add] using @sup, fun {P Q} p q r => ?_⟩
  have both : (M P ⊓ M Q).FG := Saturated.fg_inf (sup_bot_eq (M Q) ▸ saturated_bot_pi.sup_of_field (fg q)) (fg p)
  have e := congrArg ENNReal.toReal (Rk.sup_add_inf (X := M P) (Y := M Q) bot_le)
  rw [← (sup p q r).antisymm (sup_le (mono p (p.sup q) le_sup_left) (mono q (p.sup q) le_sup_right)),
    ENNReal.toReal_add (Rk_ne_top (fg (p.sup q)) _) (Rk_ne_top both _), ENNReal.toReal_add (Rk_ne_top (fg p) _) (Rk_ne_top (fg q) _)] at e
  have := congrArg χ (Chow.chernChar_sup_add_inf p.toric q.toric)
  simp only [map_add, zero_add] at this ⊢
  exact (eq_of_rank (fg r) both (le_inf (mono r p inf_le_left) (mono r q inf_le_right)) (by linarith [rank p, rank q, rank r, rank (p.sup q)])).ge

theorem Ultra.exists_source (φ : Ultra L K) (j : ∀ n, R →ₒ K n) (σ : ∀ n, 𝒜.A →+* K n) (χ : Chow U →ₗ[ℝ] ℝ) (M : (Val U → ℝ) → ∀ n, Submodule (K n)ᵐᵒᵖ (ℕ → K n))
    (fg : ∀ P n, (M P n).FG) (fix : ∀ P n, Fixed {home} (M P n)) (seen : ∀ {P}, IsPolytope P → ∃ F, ∀ᶠ n in atTop, Seen (M P n) F)
    (rank : ∀ {P}, IsPolytope P → Tendsto (fun n => (Rk (M P n) ⊥).toReal) atTop (𝓝 (χ (ch P))))
    (act : ∀ {D P Q a}, IsPolytope D → IsPolytope P → IsPolytope Q → D + P ≤ Q → a ∈ 𝒜.sec D → ∀ᶠ n in atTop, ∀ ξ ∈ M P n, σ n a • ξ ∈ M Q n)
    (sup : ∀ {P Q}, IsPolytope P → IsPolytope Q → IsPolytope (P ⊓ Q) → ∀ᶠ n in atTop, M (P ⊔ Q) n ≤ M P n ⊔ M Q n) :
    ∃ N : Source (range odd) fun _ : ℕ => φ.toRingHom.comp (RingHom.pi σ), N.chi = χ := by
  have spec {P} (p : IsPolytope P) := φ.lim_spec j (fg P) (fix P) (seen p).choose_spec (rank p)
  replace act {D P Q a} (d : IsPolytope D) (p : IsPolytope P) (q : IsPolytope Q) (l : D + P ≤ Q) (m : a ∈ 𝒜.sec D) :
      φ.lim (M P) ≤ (φ.lim (M Q)).comap (DistribSMul.toLinearMap _ _ (φ.toNHom (σ · a))) := Ultra.lim_le.2 fun ξ h => by
    rw [Submodule.mem_comap]
    convert φ.mem_lim (((act d p q l m).and h).mono fun n h => h.1 _ h.2) using 1
    exact funext fun _ => (map_mul φ.toNHom ..).symm
  refine ⟨⟨fun P => φ.lim (M P), fun d p m n => act d p (d.add p) le_rfl m n, exact_of_rank (fun p => (spec p).1.imp fun _ => And.left) (fun p => (spec p).2.2)
    (fun p q l ξ m => ?_) fun {P Q} p q r => Ultra.lim_le.2 fun ξ h => ?_, χ, fun p => (spec p).1, fun p => (spec p).2.2, fun p => ⟨_, (spec p).2.1⟩⟩, rfl⟩
  · simpa [← Pi.one_def] using act (isPolytope_unit 0) p q (fun G => by simpa using l G) (𝒜.unit_mem 0) m
  choose! x a y b e using fun n (h : ξ n ∈ M P n ⊔ M Q n) => Submodule.mem_sup.1 h
  replace h := ((sup p q r).and h).mono fun n h => h.1 h.2
  exact Submodule.mem_sup.2 ⟨_, φ.mem_lim (h.mono a), _, φ.mem_lim (h.mono b),
    funext fun i => (map_add φ.toNHom ..).symm.trans (φ.congr (h.mono fun n h => congrFun (e n h) i))⟩

theorem Stages.exists_source {s : ℕ} {τ : Fin s → U} {χ} (X : Stages τ S ρ χ) (φ : Ultra L fun n => (X.X n).K') :
    ∃ N : Source (range odd) fun _ : ℕ => φ.toRingHom.comp (RingHom.pi fun n => (X.X n).act), N.chi = χ := by
  choose k good using fun P => X.good (P := P)
  exact φ.exists_source (fun n => (X.X n).j) _ χ (fun P n => (X.X n).M P) (fun P n => (X.X n).fg P) (fun P n => (X.X n).fixed P)
    (fun p => ⟨_, (good _ p).mono fun n => (X.X n).seen p⟩) (fun p => (X.tendsto p).congr' ((good _ p).mono fun n g => ((X.X n).rank p g).symm))
    (fun d p q l m => ((good _ p).and (good _ q)).mono fun n h _ => (X.X n).act_mem d p q l h.1 h.2 m) fun p q r => (good _ (p.sup q)).mono fun n => (X.X n).sup p q r

end Grand.Lift
