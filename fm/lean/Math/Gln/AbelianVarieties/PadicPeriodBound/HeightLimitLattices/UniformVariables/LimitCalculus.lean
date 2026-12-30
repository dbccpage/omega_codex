import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Calculus

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section
variable {𝕀 : Type} {𝓕 : Filter 𝕀} {W : 𝕀 → Type} [∀ i, Fintype (W i)] {Lg : 𝕀 → ℝ}
abbrev Wt (𝓕 : Filter 𝕀) (Lg : 𝕀 → ℝ) (Γ : 𝕀 → Type) [∀ i, Fintype (Γ i)] (c : ℝ) : Prop :=
  Tendsto (fun i => Real.log (card (Γ i)) / Lg i) 𝓕 (𝓝 c)
abbrev NearlyUniformInLimit (𝓕 : Filter 𝕀) {Γ : 𝕀 → Type} [∀ i, Fintype (Γ i)] (f : ∀ i, W i → Γ i) : Prop := ∀ ε > 0, ∀ᶠ i in 𝓕, IsNearUniform ε (f i)
variable {Γ Γ' : 𝕀 → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Γ' i)] {c c' : ℝ}
theorem NearlyUniformInLimit.of_unif [∀ i, Nonempty (W i)] {f : ∀ i, W i → Γ i} (h : ∀ᶠ i in 𝓕, Unif (f i)) : NearlyUniformInLimit 𝓕 f :=
  fun _ hε => h.mono fun _ a => a.nu hε.le
theorem Wt.prod [∀ i, Nonempty (Γ i)] [∀ i, Nonempty (Γ' i)] (h : Wt 𝓕 Lg Γ c) (h' : Wt 𝓕 Lg Γ' c') :
    Wt 𝓕 Lg (fun i => Γ i × Γ' i) (c + c') := (Tendsto.add h h').congr fun i => by
  rw [card_prod, Nat.cast_mul, Real.log_mul (by exact_mod_cast card_ne_zero) (by exact_mod_cast card_ne_zero), add_div]
theorem Wt.pi {ι : Type} [Fintype ι] [DecidableEq ι] {Δ : ι → 𝕀 → Type} [∀ k i, Fintype (Δ k i)] [∀ k i, Nonempty (Δ k i)]
    {c : ι → ℝ} (h : ∀ k, Wt 𝓕 Lg (Δ k) (c k)) : Wt 𝓕 Lg (fun i => ∀ k, Δ k i) (∑ k, c k) :=
  (tendsto_finset_sum _ fun k _ => h k).congr fun i => by
    rw [card_pi, Nat.cast_prod, Real.log_prod fun _ _ => by exact_mod_cast card_ne_zero, Finset.sum_div]
theorem HasFewClasses.ker (hL : Tendsto Lg 𝓕 atTop) (h : Wt 𝓕 Lg Γ c) (f : ∀ i, W i → Γ i) : HasFewClasses 𝓕 Lg fun i => Setoid.ker (f i) :=
  ⟨c + 1, ((h.eventually_lt_const (lt_add_one c)).and (hL.eventually_gt_atTop 0)).mono fun i a =>
    ⟨_, ((div_lt_iff₀ a.2).1 a.1).le, det_top _⟩⟩
omit [∀ i, Fintype (W i)] in
theorem HasFewClasses.mono {y y' : ∀ i, Setoid (W i)} (h : HasFewClasses 𝓕 Lg y) (l : ∀ᶠ i in 𝓕, y i ≤ y' i) : HasFewClasses 𝓕 Lg y' :=
  h.imp fun _ h => (h.and l).mono fun _ ⟨⟨m, a, b⟩, d⟩ => ⟨m, a, b.mono_right d⟩
omit [∀ i, Fintype (W i)] in
theorem HasFewClasses.comap {y : ∀ i, Setoid (W i)} (h : HasFewClasses 𝓕 Lg y) {W' : 𝕀 → Type} (e : ∀ i, W' i → W i) :
    HasFewClasses 𝓕 Lg fun i => Setoid.comap (e i) (y i) :=
  h.imp fun _ h => h.mono fun i ⟨m, a, b⟩ => ⟨m, a, (b.comap (e i)).mono_left fun _ _ _ => trivial⟩
omit [∀ i, Fintype (W i)] in
theorem HasFewClasses.inf {y y' : ∀ i, Setoid (W i)} (h : HasFewClasses 𝓕 Lg y) (h' : HasFewClasses 𝓕 Lg y') : HasFewClasses 𝓕 Lg fun i => y i ⊓ y' i := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', (h.and h').mono fun i ⟨⟨m, a, b⟩, m', a', b'⟩ => ⟨m * m', ?_, b.inf b'⟩⟩
  have := Real.log_natCast_nonneg m
  have := Real.log_natCast_nonneg m'
  rcases eq_or_ne (m * m') 0 with e | e
  · rw [e]; simp only [Nat.cast_zero, Real.log_zero]; linarith
  · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast left_ne_zero_of_mul e) (by exact_mod_cast right_ne_zero_of_mul e)]
    linarith

def optionFinValueType (J : ℕ) (A B : Type) : Option (Fin J) → Type
  | none => A
  | some _ => B
instance (J : ℕ) (A B : Type) [a : Fintype A] [b : Fintype B] : ∀ o, Fintype (optionFinValueType J A B o)
  | none => a
  | some _ => b
def oF {J : ℕ} {A B : Type} (p : A × (Fin J → B)) : ∀ o, optionFinValueType J A B o
  | none => p.1
  | some a => p.2 a
theorem oF_bij {J : ℕ} {A B : Type} : Function.Bijective (oF (J := J) (A := A) (B := B)) :=
  ⟨fun _ _ e => Prod.ext (congrFun e none) (funext fun a => congrFun e (some a)),
    fun x => ⟨(x none, fun a => x (some a)), funext fun o => by cases o <;> rfl⟩⟩

namespace PtSys
variable {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {pt : (∀ i, Setoid (W i)) → Y} (P : PtSys 𝓕 Lg pt)
include P
theorem congr {y y'} (hs : HasFewClasses 𝓕 Lg y) (h : ∀ᶠ i in 𝓕, y i = y' i) : pt y = pt y' :=
  P.det y y' (fun _ => 1) hs (by simpa using tendsto_const_nhds) (h.mono fun _ e => ⟨.of_le e.le, .of_le e.ge⟩)
theorem det_const (hL : Tendsto Lg 𝓕 atTop) {y y'} (m : ℕ) (hs : HasFewClasses 𝓕 Lg y)
    (h : ∀ᶠ i in 𝓕, Det m (y i) (y' i) ∧ Det m (y' i) (y i)) : pt y = pt y' :=
  P.det y y' (fun _ => m) hs (tendsto_const_nhds.div_atTop hL) h
theorem nrm_ker (hL : Tendsto Lg 𝓕 atTop) {f : ∀ i, W i → Γ i} (hf : NearlyUniformInLimit 𝓕 f) (hc : Wt 𝓕 Lg Γ c) :
    nrm (pt fun i => Setoid.ker (f i)) ^ 2 = c := by
  rw [← coneInner_self]
  exact P.ip_le _ f c (HasFewClasses.ker hL hc f) hf hc (.of_forall fun _ => le_rfl)
theorem flat' {ι : Type} [Fintype ι] [DecidableEq ι] {Δ : ι → 𝕀 → Type} [∀ k i, Fintype (Δ k i)] (f : ∀ k i, W i → Δ k i)
    (c : ι → ℝ) (hf : NearlyUniformInLimit 𝓕 fun i ω k => f k i ω) (hc : ∀ k, Wt 𝓕 Lg (Δ k) (c k)) :
    ∃ Ψ : (ι → ℝ≥0) → Y, Ψ 0 = 0 ∧ (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (t : ℝ≥0) a, Ψ (t • a) = t • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, c k * ((a k : ℝ) - b k) ^ 2) ∧
      (∀ a b, ip (Ψ a) (Ψ b) = ∑ k, c k * (a k * b k)) ∧
      (∀ (x : ℕ → ι → ℝ≥0) n, boxSum (fun a => Ψ (x a)) n = Ψ (∑ a ∈ Finset.range n, x a)) ∧
      ∀ (J : Set ι) y, (∀ i ω ω', y i ω ω' ↔ ∀ k ∈ J, f k i ω = f k i ω') → pt y = Ψ (J.indicator 1) := by
  obtain ⟨Ψ, add, smul, dst, ind⟩ := P.flat f c (fun ε hε => (hf ε hε).mono fun _ a => a.ins) hc
  have zero : Ψ 0 = 0 := by simpa using smul 0 0
  refine ⟨Ψ, zero, add, smul, dst, fun a b => ?_, fun x n => ?_, fun J y h => ?_⟩
  · rw [ip, nrm, nrm, ← zero, dst, dst, dst, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.zero_apply, NNReal.coe_zero]; ring
  · induction n with
    | zero => simp [boxSum, zero]
    | succ n ih => rw [boxSum, ih, Finset.sum_range_succ, add]
  · rw [ind]
    refine congrArg pt (funext fun i => Setoid.ext fun ω ω' => (h i ω ω').trans ?_)
    exact ⟨fun e => funext fun k => e k k.2, fun e k hk => congrFun e ⟨k, hk⟩⟩
variable [∀ i, Nonempty (W i)]
theorem star {J : ℕ} (f : ∀ i, W i → Γ i) (g : Fin J → ∀ i, W i → Γ' i) (h : NearlyUniformInLimit 𝓕 fun i ω => (f i ω, fun a => g a i ω))
    (hc : Wt 𝓕 Lg Γ c) (hc' : Wt 𝓕 Lg Γ' c') : ∃ Ψ : (Option (Fin J) → ℝ≥0) → Y, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧
      (∀ a b, ip (Ψ a) (Ψ b) = c * (a none * b none) + ∑ k, c' * (a (some k) * b (some k))) ∧
      (∀ (x : ℕ → Option (Fin J) → ℝ≥0) n, boxSum (fun a => Ψ (x a)) n = Ψ (∑ a ∈ Finset.range n, x a)) ∧
      pt (fun i => Setoid.ker (f i)) = Ψ (Pi.single none 1) ∧
      ∀ a, pt (fun i => Setoid.ker (g a i)) = Ψ (Pi.single (some a) 1) ∧
        pt (fun i => Setoid.ker fun ω => (f i ω, g a i ω)) = Ψ (Pi.single none 1 + Pi.single (some a) 1) := by
  have hw : ∀ o, Wt 𝓕 Lg (fun i => optionFinValueType J (Γ i) (Γ' i) o) (o.elim c fun _ => c') := fun o => by
    cases o
    exacts [hc, hc']
  obtain ⟨Ψ, -, add, -, -, hip, bs, ind⟩ := P.flat' (Δ := fun o i => optionFinValueType J (Γ i) (Γ' i) o)
    (fun o i ω => oF (f i ω, fun a => g a i ω) o) _ (fun ε hε => (h ε hε).mono fun i a => (a.comp_bij (g := oF) oF_bij).ins) hw
  refine ⟨Ψ, add, fun a b => ?_, bs, (ind {none} _ fun i ω ω' => ?_).trans (congrArg Ψ ?_),
    fun a => ⟨(ind {some a} _ fun i ω ω' => ?_).trans (congrArg Ψ ?_),
      (ind {none, some a} _ fun i ω ω' => ?_).trans (congrArg Ψ ?_)⟩⟩
  · simp only [hip, Fintype.sum_option, Option.elim]
  · exact ⟨fun e k hk => by cases hk; exact e, fun e => e none rfl⟩
  · funext o; cases o <;> simp
  · exact ⟨fun e k hk => by cases hk; exact e, fun e => e (some a) rfl⟩
  · funext o; cases o <;> simp [Set.indicator, Pi.single_apply]
  · refine ⟨fun e k hk => ?_, fun e => Prod.ext (e none (.inl rfl)) (e (some a) (.inr rfl))⟩
    rcases hk with rfl | rfl
    exacts [(Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2]
  · funext o; cases o <;> simp [Set.indicator, Pi.single_apply]
theorem nrm_star {J : ℕ} (f : ∀ i, W i → Γ i) (g : Fin J → ∀ i, W i → Γ' i)
    (h : NearlyUniformInLimit 𝓕 fun i ω => (f i ω, fun a => g a i ω)) (hc : Wt 𝓕 Lg Γ c) (hc' : Wt 𝓕 Lg Γ' c') (x : ℕ → Y)
    (hx : ∀ a : Fin J, x a = pt fun i => Setoid.ker fun ω => (f i ω, g a i ω)) :
    nrm (boxSum x J) ^ 2 = J ^ 2 * c + J * c' := by
  obtain ⟨Ψ, -, hip, bs, -, e⟩ := P.star f g h hc hc'
  let v : ℕ → Option (Fin J) → ℝ≥0 := fun a o => o.elim 1 fun k => if (k : ℕ) = a then 1 else 0
  have key : ∀ n ≤ J, boxSum x n = boxSum (fun a => Ψ (v a)) n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      rw [boxSum, boxSum, ih (by omega), hx ⟨n, hn⟩, (e _).2]
      congr 2; funext o; cases o <;> simp [v, Pi.single_apply, Fin.ext_iff]
  rw [key J le_rfl, bs, ← coneInner_self, hip]
  simp [v, Finset.sum_apply]
  ring
theorem pair (f : ∀ i, W i → Γ i) (g : ∀ i, W i → Γ' i) (h : NearlyUniformInLimit 𝓕 fun i ω => (f i ω, g i ω))
    (hc : Wt 𝓕 Lg Γ c) (hc' : Wt 𝓕 Lg Γ' c') :
    (pt fun i => Setoid.ker fun ω => (f i ω, g i ω)) = (pt fun i => Setoid.ker (f i)) ⊞₂ (pt fun i => Setoid.ker (g i)) ∧
      ip (pt fun i => Setoid.ker (f i)) (pt fun i => Setoid.ker (g i)) = 0 := by
  obtain ⟨Ψ, add, hip, -, e₀, e⟩ := P.star f (fun _ : Fin 1 => g) (fun ε hε => (h ε hε).mono fun i a =>
    (a.comp_bij (g := fun p : Γ i × Γ' i => (p.1, fun _ : Fin 1 => p.2))
      ⟨fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 0),
        fun p => ⟨(p.1, p.2 0), Prod.ext rfl (funext fun k => congrArg p.2 (Subsingleton.elim _ _))⟩⟩ :)) hc hc'
  rw [e₀, (e 0).1, (e 0).2, add, hip]
  simp
omit [∀ i, Nonempty (W i)] in
theorem induct {ι : Type} [Fintype ι] [DecidableEq ι] {Δ : ι → 𝕀 → Type} [∀ k i, Fintype (Δ k i)] (f f' : ∀ k i, W i → Δ k i)
    (c : ι → ℝ) (hf : NearlyUniformInLimit 𝓕 fun i ω k => f k i ω) (hf' : NearlyUniformInLimit 𝓕 fun i ω k => f' k i ω) (hc : ∀ k, Wt 𝓕 Lg (Δ k) (c k))
    (ρ : Y → Y → Prop) (h0 : ρ 0 0) (hb : ∀ x x' y y', ρ x x' → ρ y y' → ρ (x ⊞₂ y) (x' ⊞₂ y'))
    (h : ∀ k, ρ (pt fun i => Setoid.ker (f k i)) (pt fun i => Setoid.ker (f' k i))) :
    ρ (pt fun i => Setoid.ker fun ω k => f k i ω) (pt fun i => Setoid.ker fun ω k => f' k i ω) := by
  obtain ⟨Ψ, z, add, -, -, -, -, ind⟩ := P.flat' f c hf hc
  obtain ⟨Ψ', z', add', -, -, -, -, ind'⟩ := P.flat' f' c hf' hc
  have key : ∀ s : Finset ι, ρ (Ψ (∑ k ∈ s, Set.indicator {k} 1)) (Ψ' (∑ k ∈ s, Set.indicator {k} 1)) := fun s => by
    induction s using Finset.induction_on with
    | empty => rwa [Finset.sum_empty, z, z']
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, add, add']
      refine hb _ _ _ _ ?_ ih
      rw [← ind {k} (fun i => Setoid.ker (f k i)) fun i ω ω' => by simp only [Set.mem_singleton_iff, forall_eq]; rfl,
        ← ind' {k} (fun i => Setoid.ker (f' k i)) fun i ω ω' => by simp only [Set.mem_singleton_iff, forall_eq]; rfl]
      exact h k
  have e : (∑ k : ι, Set.indicator {k} (1 : ι → ℝ≥0)) = Set.indicator Set.univ 1 := by
    funext k; simp [Finset.sum_apply, Set.indicator]
  rw [ind Set.univ _ fun i ω ω' => by simp only [Set.mem_univ, forall_true_left]; exact funext_iff,
    ind' Set.univ _ fun i ω ω' => by simp only [Set.mem_univ, forall_true_left]; exact funext_iff, ← e]
  exact key _
end PtSys
end

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd)
theorem zero_lt_levelLogScale (j) : 0 < S.LevelLogScale j := Real.log_pos (by have := S.P₀_ge j; exact_mod_cast (by omega : 1 < S.P₀ j))
theorem tendsto_logScale_atTop : Tendsto S.LevelLogScale S.U atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp S.P₀_top)).mono_left S.le
theorem fst_F : Tendsto Sigma.fst S.F S.U := tendsto_comap
theorem tendsto_logScale_index_atTop : Tendsto (fun i : S.LevelPrimeIndex => S.LevelLogScale i.1) S.F atTop := S.tendsto_logScale_atTop.comp S.fst_F
variable {S} in
theorem ev_F {p : ℕ → Prop} (h : ∀ᶠ j in (S.U : Filter ℕ), p j) : ∀ᶠ i in S.F, p i.1 := S.fst_F.eventually h
theorem M_pos (j k) : 0 < S.M j k := Nat.pos_of_dvd_of_pos (S.M_ge j k).2 (NeZero.pos _)
instance (j) : Nonempty (S.Ω j) := ⟨(0, fun c => ⟨0, S.M_pos j c.1⟩)⟩
instance (i) : Nonempty (S.RowsResiduesBoxes i) := ⟨(0, Classical.arbitrary _)⟩
abbrev W (Γ : S.LevelPrimeIndex → Type) [∀ i, Fintype (Γ i)] (c : ℝ) : Prop := Wt S.F (fun i => S.LevelLogScale i.1) Γ c
theorem wt_P : S.W (fun i => ZMod i.2.1.1) 1 := by
  have h : Tendsto (fun i : S.LevelPrimeIndex => 1 + Real.log 2 / S.LevelLogScale i.1) S.F (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop S.tendsto_logScale_index_atTop)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i => ?_) fun i => ?_
  all_goals
    obtain ⟨a, b⟩ := S.MemDyadicInterval i.1 _ i.2.2
    have p : (0 : ℝ) < S.P₀ i.1 := by have := S.P₀_ge i.1; exact_mod_cast (by omega : 0 < S.P₀ i.1)
    have a' : (S.P₀ i.1 : ℝ) < i.2.1.1 := by exact_mod_cast a
    have l := S.zero_lt_levelLogScale i.1
    simp only [ZMod.card]
  · exact (one_le_div l).2 (Real.log_le_log p a'.le)
  · rw [div_le_iff₀ l, add_mul, div_mul_cancel₀ _ l.ne', one_mul, add_comm, LevelLogScale, ← Real.log_mul two_ne_zero p.ne']
    exact Real.log_le_log (p.trans a') (by exact_mod_cast b)
theorem exists_wt (n : ℕ → ℕ) (c : ℕ) (h : ∀ᶠ j in (S.U : Filter ℕ), n j ≤ S.P₀ j ^ c) :
    ∃ w ∈ Set.Icc (0 : ℝ) c, Tendsto (fun j => Real.log (n j) / S.LevelLogScale j) S.U (𝓝 w) := by
  refine isCompact_Icc.ultrafilter_le_nhds (S.U.map fun j => Real.log (n j) / S.LevelLogScale j) ?_
  rw [le_principal_iff]
  refine mem_map.2 (h.mono fun j a => ⟨div_nonneg (Real.log_natCast_nonneg _) (S.zero_lt_levelLogScale j).le, ?_⟩)
  rw [div_le_iff₀ (S.zero_lt_levelLogScale j), LevelLogScale, ← Real.log_pow]
  rcases Nat.eq_zero_or_pos (n j) with e | e
  · rw [e, Nat.cast_zero, Real.log_zero, ← Nat.cast_pow]; exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast e) (by exact_mod_cast a)
theorem N_pol : ∃ c : ℕ, ∀ j, S.N j ≤ S.P₀ j ^ c := S.N_le.imp fun _ h j =>
  Nat.le_of_dvd (pow_pos (by have := S.P₀_ge j; omega) _) (h j).2
theorem exists_wt_fin (n : ℕ → ℕ) (h : ∀ j, n j ≤ S.N j) :
    ∃ w, 0 ≤ w ∧ Tendsto (fun j => Real.log (n j) / S.LevelLogScale j) S.U (𝓝 w) ∧ S.W (fun i => Fin (n i.1)) w := by
  obtain ⟨c, hc⟩ := S.N_pol
  obtain ⟨w, a, b⟩ := S.exists_wt n c (.of_forall fun j => (h j).trans (hc j))
  exact ⟨w, a.1, b, (b.comp S.fst_F).congr fun i => by simp⟩
theorem cl_inj (J : ℕ) : ∀ᶠ j in (S.U : Filter ℕ), ∀ k k', ∀ a < J, ∀ a' < J, S.cl k a j = S.cl k' a' j → k = k' ∧ a = a' :=
  ((S.J_top.mono_left S.le).eventually_ge_atTop J).mono fun j h k k' a ha a' ha' e => ⟨congrArg Prod.fst e, by
    have := congrArg (fun p => (p.2 : ℕ)) e
    simp only [cl, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (ha.trans_le h), Nat.mod_eq_of_lt (ha'.trans_le h)] at this⟩
variable {S}
def act (k : ∀ j, S.G j) (h : S.IntegralAffineSequences) (i : S.LevelPrimeIndex) (w : S.RowsResiduesBoxes i) : S.RowsResiduesBoxes i :=
  ((Aff.map (Int.castRingHom _) (h i.1).1).app w.1 (w.2.ξ _), w.2.mv (k i.1).1)
theorem pullback_eq_setoid_comap (k h) (Y : S.Var) : pb k h Y = fun i => Setoid.comap (act k h i) (Y i) := rfl
theorem act_mul (k k' h h') (i : S.LevelPrimeIndex) (w) : act (k * k') (h * h') i w = act k h i (act k' h' i w) :=
  Prod.ext (by
    change (Aff.map _ ((h i.1).1 * (h' i.1).1)).app _ _ = (Aff.map _ (h i.1).1).app ((Aff.map _ (h' i.1).1).app w.1 (w.2.ξ _)) (w.2.ξ _)
    rw [map_mul]
    simp [Aff.app, Matrix.add_mulVec, Matrix.mulVec_add, add_assoc]) (ResiduesAndBoxes.mv_mul _ _ _)
theorem act_one (i : S.LevelPrimeIndex) (w) : act 1 1 i w = w :=
  Prod.ext (by
    change (Aff.map _ 1).app _ _ = _
    rw [map_one]; simp [Aff.app]) (ResiduesAndBoxes.mv_one _)
theorem act_inv (k h) (i : S.LevelPrimeIndex) (w) : act k⁻¹ h⁻¹ i (act k h i w) = w := by
  rw [← act_mul, inv_mul_cancel, inv_mul_cancel, act_one]
theorem act_bij (k h) (i : S.LevelPrimeIndex) : Function.Bijective (act k h i) :=
  Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (act_inv k h i))
theorem affineSequenceMap_inv (h : S.IntegralAffineSequences) : dg h⁻¹ = (dg h)⁻¹ := funext fun j => map_inv _ (h j)
theorem affineSequenceMap_mul (h h' : S.IntegralAffineSequences) : dg (h * h') = dg h * dg h' := funext fun j => map_mul _ (h j) (h' j)
end Setup

end HeightLimitLattices
