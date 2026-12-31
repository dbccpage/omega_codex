import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.TestVectorLimit
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.An.TrivialZeros
open Filter Topology IsUltrametricDist IsLocalRing
variable {p n : ℕ} {O M C V B I J : Type} [CommRing O] [AddCommGroup M] [Module O M]

variable (p O M) in
structure PadicOrthonormalBasis where
  I : Type
  z : I → M
  l : I → M →ₗ[O] O
  near : ∀ v (e : ℕ), ∀ᶠ s in atTop, ∃ y, v - ∑ i ∈ s, l i v • z i = (p : O) ^ e • y
  null : ∀ v (e : ℕ), ∀ᶠ i in cofinite, (p : O) ^ e ∣ l i v

theorem mem_top {a : O} {v : M} : v ∈ Ideal.span {a} • (⊤ : Submodule O M) ↔ ∃ y, v = a • y := by
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, eq_comm]

theorem exists_on [IsDomain O] [IsDiscreteValuationRing O] [cO : IsAdicComplete (maximalIdeal O) O] (p0 : (p : O) ≠ 0)
    (tf : ∀ v : M, (p : O) • v = 0 → v = 0) : Nonempty (PadicOrthonormalBasis p O M) := by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible p0 ir
  rcases k.eq_zero_or_pos with rfl | k0
  · obtain ⟨u, e⟩ := hk.dvd
    exact ⟨Empty, nofun, nofun, fun v n => .of_forall fun s => ⟨u ^ n • _, by rw [smul_smul, ← mul_pow, ← e, pow_zero, one_pow, one_smul]⟩, fun _ _ => .of_forall nofun⟩
  have sm {a b : O} {e : ℕ} : a ≡ b [SMOD (maximalIdeal O ^ e • ⊤ : Submodule O O)] ↔ π ^ e ∣ a - b := by
    rw [SModEq.sub_mem, ir.maximalIdeal_eq, Ideal.span_singleton_pow]; exact mem_top
  obtain ⟨I, z, s1, i1⟩ : ∃ (I : Type) (z : I → M), (∀ r, ∃ c y, r - Finsupp.linearCombination O z c = π • y) ∧
      ∀ c y, Finsupp.linearCombination O z c = π • y → ∀ i, π ∣ c i := by
    have : (Ideal.span {π}).IsMaximal := ir.maximalIdeal_eq ▸ inferInstance
    set 𝔪 := Ideal.span {π}
    let _ := Ideal.Quotient.field 𝔪
    obtain ⟨I, b⟩ := Module.Free.exists_basis (O ⧸ 𝔪) (M ⧸ 𝔪 • (⊤ : Submodule O M))
    choose z hz using fun i => Submodule.Quotient.mk_surjective _ (b i)
    have key (c : I →₀ O) (i) : b.repr (Submodule.Quotient.mk (Finsupp.linearCombination O z c)) i = Ideal.Quotient.mk _ (c i) := by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [map_add, Submodule.Quotient.mk_add, Finsupp.add_apply, a, b]
      | single j a =>
        rw [Finsupp.linearCombination_single, ← Module.Quotient.mk_smul_mk, hz, map_smul]
        by_cases h : j = i <;> simp [h]
    refine ⟨I, z, fun r => ?_, fun c y h i => ?_⟩
    · obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective _ (map_zero _) (Ideal.Quotient.mk_surjective (I := 𝔪)) (b.repr (Submodule.Quotient.mk r))
      exact ⟨c, mem_top.1 <| (Submodule.Quotient.eq _).1 <| b.ext_elem fun i => by rw [key, ← hc]; rfl⟩
    · rw [← Ideal.Quotient.eq_zero_iff_dvd, ← key, (Submodule.Quotient.mk_eq_zero _).2 (mem_top.2 ⟨y, h⟩)]; simp
  set L := Finsupp.linearCombination O z
  have su (r : M) (e : ℕ) : ∃ c y, r - L c = π ^ e • y := by
    induction e with
    | zero => simp
    | succ e ih =>
      obtain ⟨c, x, h⟩ := ih
      obtain ⟨c', y, k⟩ := s1 x
      exact ⟨c + π ^ e • c', y, by rw [map_add, map_smul]; linear_combination (norm := module) h + π ^ e • k⟩
  have inj (e : ℕ) : ∀ c y, L c = π ^ e • y → ∀ i, π ^ e ∣ c i := by
    induction e with
    | zero => simp
    | succ e ih =>
      intro c x h i
      choose d hd using i1 c (π ^ e • x) (by rw [h]; module)
      obtain ⟨c', rfl⟩ : ∃ c', c = π • c' := ⟨∑ i ∈ c.support, .single i (d i), by
        simp only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, ← hd]; exact c.sum_single.symm⟩
      obtain ⟨u, hu⟩ := (dvd_pow_self π k0.ne').trans hk.symm.dvd
      rw [map_smul] at h
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih c' x (sub_eq_zero.1 <| tf _ (by rw [hu]; linear_combination (norm := module) u • h)) i)
  choose c y hc using su
  have ex (i r) : ∃ l, ∀ e : ℕ, π ^ e ∣ c r e i - l := by
    refine (cO.prec (f := fun e => c r e i) fun {a b} le => sm.2 ?_).imp fun _ h e => sm.1 (h e)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
    exact inj a (c r a - c r (a + b)) (π ^ b • y r (a + b) - y r a) (by rw [map_sub]; linear_combination (norm := module) hc r (a + b) - hc r a) i
  choose l hl using ex
  have lin (i) (a b : O) (v w) : l i (a • v + b • w) = a * l i v + b * l i w := sub_eq_zero.1 <| cO.haus _ fun e => sm.2 <| by
    have := inj e (c (a • v + b • w) e - a • c v e - b • c w e) (a • y v e + b • y w e - y (a • v + b • w) e) (by
      simp only [map_sub, map_smul]; linear_combination (norm := module) a • hc v e + b • hc w e - hc (a • v + b • w) e) i
    exact (((this.sub (hl i (a • v + b • w) e)).add ((hl i v e).mul_left a)).add ((hl i w e).mul_left b)).trans (dvd_of_eq (by
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring))
  have dv (e : ℕ) : (p : O) ^ e ∣ π ^ (k * e) := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hk.dvd e
  refine ⟨I, z, fun i => ⟨⟨l i, fun v w => by simpa using lin i 1 1 v w⟩, fun a v => by simpa using lin i a 0 v 0⟩, fun v e => ?_, fun v e => ?_⟩
  · filter_upwards [eventually_ge_atTop (c v (k * e)).support] with s le
    have mem {a : O} (h : π ^ (k * e) ∣ a) (w : M) : a • w ∈ Ideal.span {(p : O) ^ e} • (⊤ : Submodule O M) :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.2 ((dv e).trans h)) trivial
    have := add_mem (mem dvd_rfl (y v (k * e))) (sum_mem (t := s) fun i _ => mem (hl i v _) (z i))
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ le _ (by simp)] at this
    exact mem_top.1 (by simpa [sub_smul] using this)
  · filter_upwards [(c v (k * e)).support.eventually_cofinite_notMem] with i h
    simpa [Finsupp.notMem_support_iff.1 h] using (dv e).trans (hl i v _)

variable [NormedField C] [NormedAddCommGroup V] [IsUltrametricDist V] {j : O →+* C} {ε : ℝ}

theorem norm_hasSum {f : I → V} {a} (h : HasSum f a) (h0 : 0 ≤ ε) (k : ∀ i, ‖f i‖ ≤ ε) : ‖a‖ ≤ ε := h.tsum_eq ▸ norm_tsum_le_of_forall_le_of_nonneg h0 k

theorem hasSum_lim {L : Filter J} [L.NeBot] {f : J → I → V} {g : I → V} {a : J → V} {b} (h : ∀ n, HasSum (f n) (a n)) (t : Tendsto a L (𝓝 b))
    (u : ∀ ε > 0, ∀ᶠ n in L, ∀ i, ‖g i - f n i‖ ≤ ε) : HasSum g b := Metric.tendsto_nhds.2 fun ε h0 => by
  have e : 0 < ε / 3 := by positivity
  obtain ⟨n, x, y⟩ := ((u _ e).and (Metric.tendsto_nhds.1 t _ e)).exists
  filter_upwards [Metric.tendsto_nhds.1 (h n) _ e] with s z
  have := norm_sum_le_of_forall_le_of_nonneg (s := s) e.le fun i _ => x i
  rw [Finset.sum_sub_distrib, ← dist_eq_norm] at this
  linarith [dist_triangle4 (∑ i ∈ s, g i) (∑ i ∈ s, f n i) (a n) b]

variable (p j) in
structure Ok : Prop where
  le : ∀ a, ‖j a‖ ≤ 1
  lt : ‖(p : C)‖ < 1
  pos : 0 < ‖(p : C)‖
  sep : ∀ a : O, (∀ n : ℕ, (p : O) ^ n ∣ a) → a = 0

variable (j) in
def Frm (ℓ : C → O) : Prop := ∀ a y y', ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 → ℓ (j a * y + y') = a * ℓ y + ℓ y'

variable [NormedSpace C V] [IsUltrametricDist C] [Ring B] [Algebra O B] {ℓ : C → O} {y y' : C} {r : ℝ} {v : B}

theorem dvd_iff : (p : B) ^ n ∣ v ↔ ∃ y, v = (p : O) ^ n • y := by simp [Algebra.smul_def, dvd_def]
theorem dvd_smul {a : O} (h : (p : O) ^ n ∣ a) (v : B) : (p : B) ^ n ∣ a • v := h.elim fun b e => dvd_iff.2 ⟨b • v, by rw [e, mul_smul]⟩
theorem dvd_map (h : (p : B) ^ n ∣ v) (l : B →ₗ[O] O) : (p : O) ^ n ∣ l v := ((dvd_iff (O := O)).1 h).elim fun y e => ⟨l y, by simp [e]⟩
theorem PadicOrthonormalBasis.dvd (b : PadicOrthonormalBasis p O B) (h : ∀ l : B →ₗ[O] O, (p : O) ^ n ∣ l v) : (p : B) ^ n ∣ v := by
  obtain ⟨s, k⟩ := (b.near v n).exists
  simpa using dvd_add (dvd_iff.2 k) (s.dvd_sum fun i _ => dvd_smul (h (b.l i)) (b.z i))

theorem mul_le (h : ‖y‖ ≤ 1) (k : ‖y'‖ ≤ r) : ‖y * y'‖ ≤ r := (norm_mul_le_of_le h k).trans_eq (one_mul _)
theorem Frm.zero (h : Frm j ℓ) : ℓ 0 = 0 := by simpa using h 1 0 0 (by simp) (by simp)

theorem psum_tail (c : Diag.IsPadicallyComplete p B) {x : J → B} (h : ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ x i) {s : Finset J} (k : ∀ i ∉ s, (p : B) ^ n ∣ x i) :
    (p : B) ^ n ∣ psum p x - ∑ i ∈ s, x i := by
  obtain ⟨t, a, le⟩ := ((Diag.psum_spec c h n).and (eventually_ge_atTop s)).exists
  have := dvd_add a ((t \ s).dvd_sum fun i m => k i (Finset.mem_sdiff.1 m).2)
  rwa [Finset.sum_sdiff_eq_sub le, sub_add_sub_cancel] at this

variable (ok : Ok p j)
include ok

theorem Ok.small (f : M →ₛₗ[j] V) (le : ∀ v, ‖f v‖ ≤ r) (h : 0 < ε) : ∃ n : ℕ, ∀ y, ‖f ((p : O) ^ n • y)‖ < ε :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one ok.pos.le ok.lt).mul_const r).eventually_lt_const (u := ε) (by simpa)).exists.imp fun n k y => by
    rw [map_smulₛₗ, norm_smul, map_pow, map_natCast, norm_pow]; exact (mul_le_mul_of_nonneg_left (le y) (by positivity)).trans_lt k

theorem PadicOrthonormalBasis.hasSum (b : PadicOrthonormalBasis p O M) (f : M →ₛₗ[j] V) (le : ∀ v, ‖f v‖ ≤ r) (v) : HasSum (fun i => j (b.l i v) • f (b.z i)) (f v) :=
  Metric.tendsto_nhds.2 fun _ h => (ok.small f le h).elim fun n k => (b.near v n).mono fun s ⟨y, e⟩ => by
    have := k y; rw [← e] at this; simpa [dist_eq_norm'] using this

theorem PadicOrthonormalBasis.tendsto (b : PadicOrthonormalBasis p O M) (v) : Tendsto (fun i => j (b.l i v)) cofinite (𝓝 0) :=
  Metric.tendsto_nhds.2 fun _ h => (ok.small j.toSemilinearMap ok.le h).elim fun n k => (b.null v n).mono fun s ⟨y, e⟩ => by rw [dist_zero_right, e]; exact k y

theorem exists_frm [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] :
    ∃ (I : Type) (e : I → C) (ℓ : I → C → O), (∀ i, ‖e i‖ ≤ 1) ∧ (∀ i, Frm j (ℓ i)) ∧ ∀ y, ‖y‖ ≤ 1 → HasSum (fun i => j (ℓ i y) * e i) y := by
  let _ := j.toAlgebra
  let D : Submodule O C := ⟨⟨⟨{y | ‖y‖ ≤ 1}, fun a b => (norm_add_le_max _ _).trans (max_le a b)⟩, by simp⟩, fun a _ h => mul_le (ok.le a) h⟩
  have p0 := norm_pos_iff.1 ok.pos
  obtain ⟨b⟩ := exists_on (p := p) (O := O) (M := D) (fun h => p0 (by simpa using congrArg j h)) fun v h =>
    Subtype.ext ((mul_eq_zero.1 (show j p * v.1 = 0 from congrArg Subtype.val h)).resolve_left (by simpa))
  refine ⟨b.I, (b.z ·), fun i y => if h : ‖y‖ ≤ 1 then b.l i ⟨y, h⟩ else 0, fun i => (b.z i).2, fun i a y y' h h' => ?_, fun y h => ?_⟩
  · simp only [dif_pos h, dif_pos h']
    rw [← smul_eq_mul a, ← map_smul, ← map_add]; exact dif_pos (D.add_mem (D.smul_mem a h) h')
  · simp only [dif_pos h]; exact b.hasSum ok (⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : D →ₛₗ[j] C) (fun v => v.2) ⟨y, h⟩

theorem Frm.congr (h : Frm j ℓ) (le : ‖y'‖ ≤ 1) (k : ‖y - y'‖ ≤ ‖(p : C)‖ ^ n) : (p : O) ^ n ∣ ℓ y - ℓ y' := by
  have := h (p ^ n) ((y - y') / p ^ n) y' (by rwa [norm_div, norm_pow, div_le_one (pow_pos ok.pos n)]) le
  rw [map_pow, map_natCast, mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.1 ok.pos)), sub_add_cancel] at this
  exact ⟨_, sub_eq_of_eq_add this⟩

theorem Frm.dvd (h : Frm j ℓ) (k : ‖y‖ ≤ ‖(p : C)‖ ^ n) : (p : O) ^ n ∣ ℓ y := by simpa [h.zero] using h.congr (y := y) (y' := 0) (n := n) ok (by simp) (by simpa)

theorem Ok.ev {L : Filter J} {u : J → C} (h : Tendsto u L (𝓝 0)) (n : ℕ) : ∀ᶠ k in L, ‖u k‖ ≤ ‖(p : C)‖ ^ n :=
  h.norm.eventually_le_const (by simpa using pow_pos ok.pos n)

theorem Frm.psum (h : Frm j ℓ) (c : Diag.IsPadicallyComplete p B) {x : J → B} (null : ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ x i) (l : B →ₗ[O] O) {a : J → O} {u : J → C}
    (le : ∀ k, ‖u k‖ ≤ 1) (e : ∀ k, l (x k) = a k * ℓ (u k)) (sum : HasSum (fun k => j (a k) * u k) y) : ‖y‖ ≤ 1 ∧ l (psum p x) = ℓ y := by
  have le' (k) := mul_le (ok.le (a k)) (le k)
  have hy := norm_hasSum sum zero_le_one le'
  have fin (s : Finset J) : ℓ (∑ k ∈ s, j (a k) * u k) = l (∑ k ∈ s, x k) := by
    induction s using Finset.cons_induction with
    | empty => simp [h.zero]
    | cons k s _ ih => rw [Finset.sum_cons, Finset.sum_cons, h _ _ _ (le k) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => le' k), ih, map_add, e]
  refine ⟨hy, sub_eq_zero.1 <| ok.sep _ fun n => ?_⟩
  obtain ⟨s, A, B⟩ := ((Diag.psum_spec c null n).and (ok.ev (tendsto_sub_nhds_zero_iff.2 sum) n)).exists
  simpa only [fin, map_sub, sub_add_sub_cancel] using (dvd_map A l).add (h.congr ok hy B)

omit ok in
theorem pi_dvd {G P : Type} {t : G → P → B} (h : ∀ c β, (p : B) ^ n ∣ t c β) : ∃ y, t = (p : O) ^ n • y := by
  choose y e using fun c β => (dvd_iff (O := O)).1 (h c β)
  exact ⟨y, funext₂ e⟩

theorem hasSum_near {G P : Type} (Y : (G → P → B) →ₛₗ[j] V) (le : ∀ t, ‖Y t‖ ≤ r) {e : I → C} (he : ∀ i, ‖e i‖ ≤ 1) {L : Filter J} [L.NeBot]
    {f : J → I → G → P → B} {g : I → G → P → B} {a : J → V} {b} (h : ∀ m, HasSum (fun i => e i • Y (f m i)) (a m)) (t : Tendsto a L (𝓝 b))
    (u : ∀ n : ℕ, ∀ᶠ m in L, ∀ i c β, (p : B) ^ n ∣ g i c β - f m i c β) : HasSum (fun i => e i • Y (g i)) b :=
  hasSum_lim h t fun _ h => (ok.small Y le h).elim fun n k => (u n).mono fun m d i => by
    obtain ⟨y, hy⟩ := pi_dvd (O := O) (t := g i - f m i) (d i)
    rw [← smul_sub, ← map_sub, hy, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (he i)).trans (k y).le
end ArtinAllFields.EF.An.TrivialZeros
