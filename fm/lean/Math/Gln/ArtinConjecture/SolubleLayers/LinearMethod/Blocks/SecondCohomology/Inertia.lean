import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.InertiaGenerator
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.Two
open Tate FrobeniusEquationRadii HerrComplex
open Tilt (cycKer mem_cycKer)
set_option maxHeartbeats 600000
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J : Ivl} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ : weil K} {γ : inertia K}

theorem quot_one {a b : inertia K} (e : cy b = cy a) : cy (a⁻¹ * b) = 1 := by rw [map_mul, e, ← map_mul, inv_mul_cancel, map_one]

theorem exists_sum (G : Gen γ) {F : inertia K → n → Ann p R J} (cF : Continuous F) (hF : ∀ a b, cy b = 1 → F (a * b) = F a) :
    ∃ S : inertia K → n → Ann p R J, Continuous S ∧ S γ = 0 ∧ (∀ a b, cy b = 1 → S (a * b) = S a) ∧ ∀ a, S (a * γ) = S a - F a := by
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn cF.continuousOn
  obtain ⟨s, hs⟩ : ∃ s : ℕ → n → Ann p R J, ∀ k l, s (k + l) = s k + ∑ i ∈ .range l, F (γ ^ (k + i)) :=
    ⟨fun k => ∑ i ∈ .range k, F (γ ^ i), Finset.sum_range_add _⟩
  have small {ε : ℝ} (e0 : 0 < ε) : ∃ δ > 0, ∀ j k, ‖cy (γ ^ k) - 1‖ ≤ δ → ‖s (j + k) - s j‖ ≤ ε := by
    have c : IsClosed ((cy ∘ Prod.snd) '' {g : inertia K × _ | ε ≤ ‖F (g.1 * g.2) - F g.1‖}) :=
      (continuous_inertiaCyclotomic.comp continuous_snd).isClosedMap _ (isClosed_le continuous_const (by fun_prop))
    obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 c.1 1 fun ⟨g, a, b⟩ => e0.not_ge (by simpa [hF g.1 g.2 b] using a)
    obtain ⟨m, m1, m2⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (Tilt.prime_inv_pos (p := p)).le Tilt.prime_inv_lt_one).eventually (gt_mem_nhds d0)).and
      (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hR.norm_p).norm.mul_const N).eventually (ge_mem_nhds (a := ε) (by simpa)))).exists
    obtain ⟨o, o0, ho⟩ : ∃ o > 0, ∀ k, o ∣ k ↔ ‖cy (γ ^ k) - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := ⟨_, orderOf_pos (cyclotomicCharModPow m γ), fun k => by
      rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← map_one (cyclotomicCharModPow (K := K) m), cyclotomicCharModPow_eq₂, map_one]⟩
    have u0 : 0 < ‖cy (γ ^ o) - 1‖ := norm_sub_pos_iff.2 fun e => G.inf (isOfFinOrder_iff_pow_eq_one.2 ⟨o, o0, (map_pow cyc γ.1 o).symm.trans (Units.ext e)⟩)
    have q0 := zpow_pos (Tilt.p_pos (p := p)) (-m)
    refine ⟨_, mul_pos u0 q0, fun j k hk => ?_⟩
    obtain ⟨l, rfl⟩ := (ho k).2 (hk.trans (mul_le_of_le_one_left q0.le (PadicInt.norm_le_one _)))
    rw [pow_mul, map_pow (cy : inertia K →* ℤ_[p]) (γ ^ o) l, ← mul_geom_sum, norm_mul, mul_le_mul_iff_right₀ u0] at hk
    have near (l : ℕ) : ‖s (j + o * l) - s j - l • ∑ i ∈ .range o, F (γ ^ (j + i))‖ ≤ ε := by
      induction l with
      | zero => simpa using e0.le
      | succ l ih =>
        rw [mul_add_one, ← add_assoc, hs _ o, add_sub_right_comm, succ_nsmul, add_sub_add_comm, ← Finset.sum_sub_distrib]
        refine norm_add_le_of_le_of_le₃ ih (norm_sum_le_of_forall_le₄ fun i => ?_)
        rw [add_right_comm, pow_add]
        exact le_of_not_ge fun h => hd (mem_ball_iff_norm.2 (((ho _).1 ⟨l, rfl⟩).trans_lt (by simpa using m1))) ⟨(γ ^ (j + i), γ ^ (o * l)), h, rfl⟩
    refine ueq (norm_add_le_of_le_of_le₃ (near l) ?_) (sub_add_cancel ..)
    obtain ⟨t, rfl⟩ : p ^ m ∣ l := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
      exact ueq (usub hk (norm_sum_le_of_forall_le₄ (s := .range l) fun i => (pow_sub_one_le (PadicInt.norm_le_one _) i).trans ((ho o).1 dvd_rfl))) (by simp)
    have N0 := (norm_nonneg _).trans (hN 1 trivial)
    grw [mul_nsmul, IsUltrametricDist.norm_nsmul_le _ t, ← Nat.cast_smul_eq_nsmul R, norm_smul_le, norm_sum_le_of_forall_le₄ fun i => hN (γ ^ (j + i)) trivial, Nat.cast_pow, m2]
  obtain ⟨c, c1, c2⟩ := HerrComplex.exists_extend (fun k : ℕ => cy (γ ^ k)) s (fun ε e0 => by
    obtain ⟨δ, d0, h⟩ := small (half_pos e0)
    have k {i j : ℕ} (le : j ≤ i) (d : dist (cy (γ ^ i)) (cy (γ ^ j)) < δ) : dist (s i) (s j) < ε := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [dist_eq_norm, pow_add, map_mul, ← mul_sub_one, norm_mul, show ‖cy (γ ^ j)‖ = 1 from PadicInt.norm_units _, one_mul] at d
      grw [dist_eq_norm, h j k d.le]; exact half_lt_self e0
    exact ⟨δ, d0, fun i j => (le_total j i).elim k fun l => by rw [dist_comm, dist_comm (s i)]; exact k l⟩)
    continuous_inertiaCyclotomic (G.ind (isClosed_closure.preimage continuous_inertiaCyclotomic) fun k g e => subset_closure ⟨k, inertiaCyclotomic_eq_iff.2 e.symm⟩)
  refine ⟨fun a => c γ - c a, by fun_prop, sub_self _, fun a b h => ?_, G.ind (isClosed_eq (by fun_prop) (by fun_prop)) fun k a e => ?_⟩
  · revert a
    refine G.ind (isClosed_eq (by fun_prop) (by fun_prop)) fun k a e => ?_
    simp only [c2 k a (inertiaCyclotomic_eq_iff.2 e), c2 k (a * b) (by rw [map_mul, h, mul_one, inertiaCyclotomic_eq_iff.2 e])]
  · have f := hF (γ ^ k) ((γ ^ k)⁻¹ * a) (quot_one (inertiaCyclotomic_eq_iff.2 e))
    rw [mul_inv_cancel_left] at f
    simp [c2 k a (inertiaCyclotomic_eq_iff.2 e), c2 (k + 1) (a * γ) (by rw [pow_succ, map_mul, map_mul, inertiaCyclotomic_eq_iff.2 e]), hs, f, sub_sub]

theorem mem_ker {g : inertia K} (h : cyc g.1 = 1) : g.1 ∈ cycKer p ⊓ inertia K := ⟨mem_cycKer.2 ⟨deg_inertia g, h⟩, g.2⟩

variable (ρ) in
theorem exists_mean (F : inertia K → inertia K → n → Ann p R J) (cF : Continuous F.uncurry) : ∃ m : inertia K → n → Ann p R J, Continuous m ∧
    (∀ k a c x, cy k = 1 → (∀ h, cy h = 1 → F c (k * h) + x = twI J ρ k (F a h)) → m c + x = twI J ρ k (m a)) ∧
    (∀ k a b c x, cy k = 1 → (∀ h, cy h = 1 → F c (k * h) + x = twI J ρ k (F a h - F b h)) → m c + x = twI J ρ k (m a - m b)) := by
  have : CompactSpace ↥(cycKer p ⊓ inertia K) := isCompact_iff_compactSpace.1 (isCompact_cycKer.inter_right isClosed_inertia)
  obtain ⟨μ⟩ := haar R J (inf_le_left (a := cycKer p) (b := inertia K)) one_lt_two
  obtain ⟨M, hM⟩ : ∃ M : C(↥(cycKer p ⊓ inertia K), n → Ann p R J) →+ n → Ann p R J, ∀ f, M f = μ.mean f :=
    ⟨.mk' (μ.mean ·) fun f g => μ.mean_add f.2 g.2, fun _ => rfl⟩
  let f : C(inertia K, C(↥(cycKer p ⊓ inertia K), n → Ann p R J)) := .curry ⟨fun q => F q.1 ⟨q.2.1, q.2.2.2⟩, by fun_prop⟩
  have key (k) (e : cy k = 1) (f g : C(↥(cycKer p ⊓ inertia K), n → Ann p R J)) (x)
      (h : ∀ h, g (⟨k, mem_ker (Units.ext e)⟩ * h) + x = twI J ρ k (f h)) : M g + x = twI J ρ k (M f) := by
    rw [hM, hM, μ.mean_act (F' := fun h => g h + x) f.continuous (twI J ρ k) (twI J ρ k).2 _ (inertiaTwist_smul ρ k) h, μ.mean_add g.continuous continuous_const, μ.mean_const]
  exact ⟨fun a => M (f a), (AddMonoidHomClass.continuous_of_bound M 2 fun f => by rw [hM]; exact μ.norm_mean_le f.2 f.norm_coe_le_norm).comp f.2,
    fun k a c x e H => key k e _ _ x fun h => H ⟨h, h.2.2⟩ (congrArg Units.val (mem_cycKer.1 h.2.1).2),
    fun k a b c x e H => M.map_sub (f a) (f b) ▸ key k e _ _ x fun h => H ⟨h, h.2.2⟩ (congrArg Units.val (mem_cycKer.1 h.2.1).2)⟩

variable (ρ) in
structure Z2 (c : inertia K → inertia K → n → Ann p R J) : Prop where
  cont : Continuous c.uncurry
  eq : ∀ u v w, c (u * v) w + c u v = twI J ρ u (c v w) + c u (v * w)

variable (ρ) in
def B2 (c : inertia K → inertia K → n → Ann p R J) : Prop :=
  ∃ b : inertia K → n → Ann p R J, Continuous b ∧ ∀ u v, c u v = twI J ρ u (b v) - b (u * v) + b u

variable {c : inertia K → inertia K → n → Ann p R J}

theorem Z2.move (h : Z2 ρ c) (b : inertia K → n → Ann p R J) (cb : Continuous b)
    (H : ∀ c', Z2 ρ c' → (∀ u v, c' u v = c u v - (twI J ρ u (b v) - b (u * v) + b u)) → B2 ρ c') : B2 ρ c := by
  obtain ⟨a, ca, e⟩ := H (fun u v => c u v - (twI J ρ u (b v) - b (u * v) + b u))
    ⟨h.1.sub (((continuous_inertiaTwist ρ continuous_fst cb.snd').sub (cb.comp continuous_mul)).add cb.fst'), fun u v w => by
      simp only [map_sub, map_add, inertiaTwist_mul, mul_assoc]; linear_combination h.2 u v w⟩ fun _ _ => rfl
  exact ⟨fun g => a g + b g, ca.add cb, fun u v => by rw [map_add]; linear_combination e u v⟩

theorem Z2.exact (G : Gen γ) (h : Z2 ρ c) : B2 ρ c := by
  obtain ⟨m, cm, -, hm⟩ := exists_mean ρ (fun g k => twI J ρ g⁻¹ (c g k)) (continuous_inertiaTwist ρ continuous_fst.inv h.1)
  refine h.move (fun g => twI J ρ g (m g)) (continuous_inertiaTwist ρ continuous_id cm) fun c₁ h₁ e₁ => ?_
  have r₁ (g k) (e : cy k = 1) : c₁ g k = 0 := by
    have := congrArg (twI J ρ g) (hm k (g * k) k g (-twI J ρ g⁻¹ (c g k)) e fun l _ => by
      have := congrArg (twI J ρ g⁻¹) (h.2 g k l)
      simp only [map_add, map_sub, ← inertiaTwist_mul, mul_inv_rev, mul_inv_cancel_left, mul_inv_cancel, inv_mul_cancel] at this ⊢
      linear_combination -this)
    simp only [e₁, map_add, map_neg, map_sub, ← inertiaTwist_mul, mul_inv_cancel, inertiaTwist_one] at this ⊢
    linear_combination -this
  have right {c : _ → _ → n → Ann p R J} (h : Z2 ρ c) (r : ∀ g k, cy k = 1 → c g k = 0) {v w} (e : cy v = cy w) (u) : c u v = c u w := by
    simpa [r _ _ (quot_one e.symm)] using h.2 u v (v⁻¹ * w)
  obtain ⟨b, cb, hb, hb'⟩ := exists_mean ρ (fun g k => -c₁ k g) (h₁.1.comp continuous_swap).neg
  have b0 (k) (e : cy k = 1) : b k = 0 := by simpa using hb' 1 1 1 k 0 (map_one _) (by simp [r₁ _ k e])
  have b1 {v w} (e : cy v = cy w) : b v = b w := by simpa [inertiaTwist_one] using hb 1 w v 0 (map_one _) fun _ _ => by simp [inertiaTwist_one, right h₁ r₁ e]
  refine h₁.move b cb fun c₂ h₂ e₂ => ?_
  have r₂ (g k) (e : cy k = 1) : c₂ g k = 0 := by simp [e₂, r₁ g k e, b0 k e, @b1 (g * k) g (by simp [e])]
  have l₂ (g k) (e : cy k = 1) : c₂ k g = 0 := by
    rw [e₂, b0 k e, @b1 (k * g) g (by simp [e]), ← hb k g g (c₁ k g) e fun l e => by
      rw [map_neg]; linear_combination r₁ k l e - h₁.2 k l g - right h₁ r₁ (v := l * g) (w := g) (by simp [e]) k]
    abel
  obtain ⟨S, cS, S0, S1, S2⟩ := exists_sum G (F := (c₂ · γ)) (h₂.1.comp (.prodMk_left γ)) fun a k e => by
    simpa [r₂ _ k e, l₂ _ k e, right h₂ r₂ (v := k * γ) (w := γ) (by simp [e])] using h₂.2 a k γ
  refine h₂.move S cS fun c₃ h₃ e₃ => ⟨0, continuous_const, fun u => ?_⟩
  have r₃ (g k) (e : cy k = 1) : c₃ g k = 0 := by
    have : S k = 0 := by simpa [S0, l₂ γ 1 (map_one _), ← S1 1 k e] using (S2 1).symm
    simp [e₃, r₂ g k e, S1 g k e, this]
  have z (g) : c₃ g γ = 0 := by simp [e₃, S0, S2]
  simp only [Pi.zero_apply, map_zero, sub_zero, add_zero]
  refine G.ind (isClosed_eq (h₃.1.comp (.prodMk_right u)) continuous_const) fun k v e => (right h₃ r₃ (inertiaCyclotomic_eq_iff.2 e) u).trans ?_
  clear e
  induction k with
  | zero => exact r₃ _ _ (by simp)
  | succ k ih => simpa [z, ih, pow_succ] using (h₃.2 u (γ ^ k) γ).symm

end ArtinSoluble.L.Blk.Two
