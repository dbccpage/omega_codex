import Gln.GaussianModel.AllRanks.Chain.Radii
import Gln.GaussianModel.AllRanks.Chain.Measures

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Matrix Set

section

variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → 𝔸)}

theorem exists_real_gap (c : IsClosed (H : Set (ι → 𝔸))) (h : ¬∃ u : Euc ι, u ≠ 0 ∧ ∀ a : ℝ, vec (a • u) 0 ∈ H) (q : ℚ) :
    ∃ ε > 0, ∀ x ∈ H, finite x ∈ lattice ι q → ‖real x‖ < ε → real x = 0 := by
  contrapose! h
  have (k : ℕ) : ∃ x ∈ H, finite x ∈ lattice ι k.factorial ∧ ‖real x‖ < 1 / (k + 1) ∧ real x ≠ 0 := by
    have p : (0 : ℝ) < (q.den * k.factorial : ℕ) := by positivity
    obtain ⟨x, m, l, s, z⟩ := h (1 / (k + 1) / (q.den * k.factorial : ℕ)) (by positivity)
    refine ⟨(q.den * k.factorial) • x, H.nsmul_mem m _, ?_, ?_, ?_⟩
    · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
      exact lattice_le q.num (by push_cast; rw [← Rat.mul_den_eq_num]; ring) (smul_mem_lattice _ l)
    · rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, ← lt_div_iff₀' p]
    · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; exact smul_ne_zero p.ne' z
  choose x m l s z using this
  have p (k) := norm_pos_iff.2 (z k)
  obtain ⟨u, o, f, mono, t⟩ := (isCompact_sphere (0 : Euc ι) 1).tendsto_subseq (x := fun k => ‖real (x k)‖⁻¹ • real (x k))
    fun k => by simp [norm_smul, z k]
  refine ⟨u, ne_zero_of_mem_unit_sphere ⟨u, o⟩, fun a => ?_⟩
  have small : Tendsto (fun k => ‖real (x k)‖) atTop (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) (fun k => (s k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have A : Tendsto (fun k => ⌊a / ‖real (x k)‖⌋ * ‖real (x k)‖) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using small.const_sub a) tendsto_const_nhds
      (fun k => by have := Int.sub_floor_div_mul_lt a (p k); linarith) fun k => sub_nonneg.1 (Int.sub_floor_div_mul_nonneg a (p k))
  have B : Tendsto (fun k => ⌊a / ‖real (x k)‖⌋ • finite (x k)) atTop (𝓝 0) := fun U o => by
    obtain ⟨N, n, b⟩ := (divisible_ne_zero.and (eventually_lattice_subset o)).exists
    exact (eventually_ge_atTop N).mono fun k g => b _ (zsmul_mem (lattice_le_of_dvd (Nat.dvd_factorial (by omega) g) (l k)) _)
  refine c.mem_of_tendsto (((split ι).continuous.tendsto _).comp (((A.comp mono.tendsto_atTop).smul t).prodMk_nhds (B.comp mono.tendsto_atTop)))
    (.of_forall fun k => ?_)
  refine mem_of_eq_of_mem (ext_parts ?_ (by rw [map_zsmul]; rfl)) (H.zsmul_mem (m (f k)) ⌊a / ‖real (x (f k))‖⌋)
  change (⌊a / ‖real (x (f k))‖⌋ * ‖real (x (f k))‖) • ‖real (x (f k))‖⁻¹ • real (x (f k)) = _
  rw [map_zsmul, smul_smul, mul_inv_cancel_right₀ (p _).ne', Int.cast_smul_eq_zsmul]

theorem finite_real_image (c : IsClosed (H : Set (ι → 𝔸))) (h : ¬∃ u : Euc ι, u ≠ 0 ∧ ∀ a : ℝ, vec (a • u) 0 ∈ H) (R : ℝ) (q : ℚ) :
    (real '' (H ∩ box R q : Set (ι → 𝔸))).Finite := by
  obtain ⟨ε, p, g⟩ := exists_real_gap c h q
  obtain ⟨s, m, f, cover⟩ := finite_cover_balls_of_compact (((isCompact_box R q).inter_left c).image continuous_real) p
  refine f.subset fun u a => ?_
  obtain ⟨v, b, d⟩ := mem_iUnion₂.1 (cover a)
  obtain ⟨x, a, rfl⟩ := a
  obtain ⟨y, e, rfl⟩ := m b
  have := g (x - y) (H.sub_mem a.1 e.1) (sub_mem a.2.2 e.2.2) (by rwa [map_sub, ← dist_eq_norm])
  rwa [sub_eq_zero.1 ((map_sub real x y).symm.trans this)]

end

variable {n p : ℕ} {H H' : AddSubgroup (Fin n → 𝔸)} {y : Fin n → 𝔸f}

theorem HasRealLine.mono (h : HasRealLine H) (l : H ≤ H') : HasRealLine H' := h.imp fun _ a => ⟨a.1, fun t => l (a.2 t)⟩
theorem HasLineAt.mono (h : HasLineAt p H) (l : H ≤ H') : HasLineAt p H' := h.imp fun _ a => ⟨a.1, a.2.1, fun t => l (a.2.2 t)⟩
theorem HasLine.mono (h : HasLine H) (l : H ≤ H') : HasLine H' := h.imp (·.mono l) fun a p b => (a p b).mono l

theorem hasRealLine_top (h : n ≠ 0) : HasRealLine (⊤ : AddSubgroup (Fin n → 𝔸)) :=
  have : NeZero n := ⟨h⟩; (exists_ne 0).imp fun _ a => ⟨a, fun _ => trivial⟩

theorem isLocal_iff : IsLocal p y ↔ ∀ N : ℕ, N ≠ 0 → ∃ k : ℕ, p ^ k • y ∈ lattice (Fin n) N := by
  refine ⟨fun h N z => (h.eventually_mem ((isOpen_lattice (q := N) (mod_cast z)).mem_nhds (zero_mem _))).exists, fun h U o => ?_⟩
  obtain ⟨N, z, b⟩ := (divisible_ne_zero.and (eventually_lattice_subset o)).exists
  obtain ⟨k, m⟩ := h N z
  refine (eventually_ge_atTop k).mono fun l g => b _ ?_
  simpa only [smul_smul, pow_sub_mul_pow p g] using nsmul_mem m (p ^ (l - k))

theorem isLocal_of_forall {D : ℕ} (h : p.Prime) (z : D ≠ 0) (m : ∀ d : ℕ, ¬p ∣ d → y ∈ lattice (Fin n) (d * (D : ℚ)⁻¹)) : IsLocal p y := by
  refine isLocal_iff.2 fun N a => ?_
  obtain ⟨k, d, b, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero a z) p h.ne_one
  refine ⟨k, ?_⟩
  have := smul_mem_lattice (p ^ k : ℕ) (m d b)
  rwa [← mul_assoc, ← Nat.cast_mul, ← e, Nat.cast_mul, mul_inv_cancel_right₀ (mod_cast z), Nat.cast_smul_eq_nsmul] at this

theorem IsLocal.mem_lattice (l : IsLocal p y) (h : p.Prime) (m : y ∈ lattice (Fin n) 1) {d : ℕ} (b : ¬p ∣ d) : y ∈ lattice (Fin n) d := by
  obtain ⟨k, a⟩ := isLocal_iff.1 l d (by rintro rfl; simp at b)
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((h.coprime_iff_not_dvd.2 b).pow_left k)
  have c := smul_mem_lattice d m
  rw [mul_one, Nat.cast_smul_eq_nsmul] at c
  have := add_mem (zsmul_mem a u) (zsmul_mem c v)
  rwa [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e, one_smul] at this

theorem IsLocal.map (l : IsLocal p y) (f : (Fin n → 𝔸f) →+ Fin n → 𝔸f) (c : Continuous f) : IsLocal p (f y) := by
  simpa only [IsLocal, Function.comp_def, map_nsmul] using (c.tendsto' 0 0 f.map_zero).comp l

theorem hasLineAt_iff (h : p.Prime) :
    HasLineAt p H ↔ ∃ y, (∀ d : ℕ, ¬p ∣ d → y ∈ lattice (Fin n) d) ∧ y ∉ lattice (Fin n) p ∧ ∀ a : 𝔸f, vec 0 (a • y) ∈ H := by
  refine ⟨fun ⟨y, z, l, m⟩ => ?_, fun ⟨y, a, b, m⟩ => ⟨y, fun e => b (e ▸ zero_mem _), isLocal_of_forall h one_ne_zero (by simpa using a), m⟩⟩
  by_contra! no
  have p0 : (p : ℚ) ≠ 0 := mod_cast h.ne_zero
  have loc (r : ℚ) : IsLocal p (r • y) := l.map (DistribSMul.toAddMonoidHom _ r) (continuous_const_smul r)
  obtain ⟨D, d, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice y)).exists
  have d : (D : ℚ) ≠ 0 := mod_cast d
  have all (k : ℕ) : (((p : ℚ) ^ k)⁻¹ * D) • y ∈ lattice (Fin n) 1 := by
    induction k with
    | zero => simpa [d] using smul_mem_lattice D i
    | succ k i =>
      rw [pow_succ', mul_inv, mul_assoc, mul_smul, smul_mem_lattice_iff (inv_ne_zero p0), inv_inv, mul_one]
      by_contra b
      obtain ⟨a, e⟩ := no _ (fun _ => (loc _).mem_lattice h i) b
      exact e (by rw [smul_comm, ← smul_assoc]; exact m _)
  refine smul_ne_zero d z (funext fun j => eq_zero_of_multiples fun N a => ?_)
  obtain ⟨k, e, b, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd a p h.ne_one
  have := (loc _).mem_lattice h (all k) b
  rw [mul_smul, smul_mem_lattice_iff (by positivity), inv_inv] at this
  exact_mod_cast mem_lattice.1 this j

theorem hasLine_iInf {α : Type} [LinearOrder α] [Nonempty α] {H : α → AddSubgroup (Fin n → 𝔸)} (m : Monotone H)
    (c : ∀ s, IsClosed (H s : Set (Fin n → 𝔸))) (h : ∀ s, HasLine (H s)) : HasLine (⨅ s, H s) := by
  have key {X A : Type} [TopologicalSpace X] [T2Space X] {K : Set X} (k : IsCompact K) (f : A → X → Fin n → 𝔸) (cf : ∀ a, Continuous (f a))
      (e : ∀ s, ∃ x ∈ K, ∀ a, f a x ∈ H s) : ∃ x ∈ K, ∀ a, f a x ∈ ⨅ s, H s := by
    have cl (s) : IsClosed {x | ∀ a, f a x ∈ H s} := by simp only [ofPred_forall]; exact isClosed_iInter fun a => (c s).preimage (cf a)
    obtain ⟨x, i⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun s => K ∩ {x | ∀ a, f a x ∈ H s})
      (Monotone.directed_ge fun s t l x i => ⟨i.1, fun a => m l (i.2 a)⟩) e (fun s => k.inter_right (cl s)) fun s => k.isClosed.inter (cl s)
    rw [mem_iInter] at i
    exact ⟨x, (i (Classical.arbitrary _)).1, fun a => AddSubgroup.mem_iInf.2 fun s => (i s).2 a⟩
  by_cases! r : ∀ s, HasRealLine (H s)
  · obtain ⟨u, o, i⟩ := key (isCompact_sphere (0 : Euc (Fin n)) 1) (fun (a : ℝ) u => vec (a • u) 0) (by fun_prop) fun s =>
      have ⟨u, z, i⟩ := r s; ⟨‖u‖⁻¹ • u, by simp [norm_smul, z], fun a => by rw [smul_smul]; exact i _⟩
    exact .inl ⟨u, ne_zero_of_mem_unit_sphere ⟨u, o⟩, i⟩
  obtain ⟨t, r⟩ := r
  refine .inr fun p pp => ?_
  have k : IsCompact ({y | ∀ d : ℕ, ¬p ∣ d → y ∈ lattice (Fin n) d} \ lattice (Fin n) p) := by
    refine .diff (isCompact_lattice.of_isClosed_subset ?_ fun y a => a 1 pp.not_dvd_one) (isOpen_lattice (mod_cast pp.ne_zero))
    simp only [ofPred_forall]; exact isClosed_iInter fun d => isClosed_iInter fun _ => isCompact_lattice.isClosed
  obtain ⟨y, o, i⟩ := key k (fun (a : 𝔸f) y => vec 0 (a • y)) (by fun_prop) fun s =>
    have ⟨y, a, b, i⟩ := (hasLineAt_iff pp).1 (((h (min s t)).resolve_left (fun a => r (a.mono (m inf_le_right))) p pp).mono (m inf_le_left))
    ⟨y, ⟨a, b⟩, i⟩
  exact (hasLineAt_iff pp).2 ⟨y, o.1, o.2, i⟩

theorem mulVec_vec (A : Matrix (Fin n) (Fin n) 𝔸) (u : Euc (Fin n)) (y) :
    A *ᵥ vec u y = vec (WithLp.toLp 2 (A.map Prod.fst *ᵥ u)) (A.map Prod.snd *ᵥ y) := by
  ext i <;> simp [mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum]

theorem eq_zero_of_mulVec (g : GL (Fin n) 𝔸) {x} (e : g.1 *ᵥ x = 0) : x = 0 := by
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using congrArg (g⁻¹.1 *ᵥ ·) e

theorem HasLineAt.map (h : HasLineAt p H) (g : GL (Fin n) 𝔸) (m : ∀ x ∈ H, g.1 *ᵥ x ∈ H') : HasLineAt p H' := by
  obtain ⟨y, z, l, i⟩ := h
  refine ⟨g.1.map Prod.snd *ᵥ y, fun e => z ?_, l.map (g.1.map Prod.snd).mulVecLin.toAddMonoidHom (continuous_const.matrix_mulVec continuous_id), fun a => ?_⟩
  · exact congrArg finite (eq_zero_of_mulVec g (x := vec 0 y) (by rw [mulVec_vec, e]; simp))
  · simpa [mulVec_vec, mulVec_smul] using m _ (i a)

theorem HasLine.map (h : HasLine H) (g : GL (Fin n) 𝔸) (m : ∀ x ∈ H, g.1 *ᵥ x ∈ H') : HasLine H' := by
  obtain ⟨u, z, i⟩ | h := h
  · refine .inl ⟨WithLp.toLp 2 (g.1.map Prod.fst *ᵥ u), fun e => z ?_, fun a => ?_⟩
    · exact congrArg real (eq_zero_of_mulVec g (x := vec u 0) (by rw [mulVec_vec, e]; simp))
    · simpa [mulVec_vec, mulVec_smul] using m _ (i a)
  exact .inr fun p pp => (h p pp).map g m

end Grand.Chain
