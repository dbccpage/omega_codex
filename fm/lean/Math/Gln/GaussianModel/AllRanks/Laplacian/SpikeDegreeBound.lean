import Gln.GaussianModel.AllRanks.Laplacian.IntegralBounds

noncomputable section
namespace Grand.CappedLatticeSystems
open Set Filter Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {W : CappedLatticeSystems X} {f : C(X, ℝ)} {ε ε' δ η : ℝ} {Y Y' Z Z' : Set X} {u w : W.Weight}

variable (W) in
def Between (ε : ℝ) (Z Z' : Set X) (f : C(X, ℝ)) : Prop := ∃ U, W.Bound (1 + ε) f U ∧
  ∀ (g : C(X, ℝ)) s t, (∀ x ∈ Z, g x ≤ s) → (∀ x ∈ Z', t ≤ g x) → U g ≤ s - t + 2 * ε * ‖g‖

theorem Between.mono (b : W.Between ε Y Y' f) (e : ε ≤ ε') (l : Y ⊆ Z) (l' : Y' ⊆ Z') : W.Between ε' Z Z' f :=
  b.imp fun _ ⟨a, b⟩ => ⟨a.mono (by linarith) fun _ => le_rfl, fun g s t p q => (b g s t (fun x i => p x (l i)) fun x i => q x (l' i)).trans (by gcongr)⟩

theorem bound_zero : W.Bound 0 0 fun _ => 0 := by
  simpa using bound_sub (u := (0 : W.Weight)) (w := 0) (U := fun _ => 0) rfl le_rfl (by simp [Weight.upper])

theorem Bound.sum {J : Type*} {s : Finset J} {d : J → ℝ} {h : J → C(X, ℝ)} {U : J → C(X, ℝ) → ℝ} (b : ∀ j ∈ s, W.Bound (d j) (h j) (U j)) :
    W.Bound (∑ j ∈ s, d j) (∑ j ∈ s, h j) fun g => ∑ j ∈ s, U j g := by
  induction s using Finset.cons_induction with
  | empty => exact bound_zero
  | cons j s _ ih => rw [Finset.forall_mem_cons] at b; simpa only [Finset.sum_cons] using b.1.add (ih b.2)

theorem Bound.limit {I : Type*} {l : Filter I} {d V} {U : I → C(X, ℝ) → ℝ} (b : ∃ᶠ i in l, W.Bound d f (U i)) (e : ∀ g, ∀ δ > 0, ∀ᶠ i in l, U i g ≤ V g + δ) :
    W.Bound d f V :=
  IsClosed.mem_of_frequently_of_tendsto (s := {U | W.Bound d f U}) isClosed_bound (f := fun i g => max (U i g) (V g))
    (b.mono fun _ b => b.mono le_rfl fun _ => le_max_left ..) <| tendsto_pi_nhds.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ p =>
      (e g δ p).mono fun i h => by simp [Real.closedBall_eq_Icc, h, p.le]

variable [Nonempty X]

theorem Between.comp {γ γ' : C(X, X)} (b : W.Between ε Z Z' f) (r : W.Respects γ) (i : ∀ x, γ (γ' x) = x) (j : ∀ x, γ' (γ x) = x) :
    W.Between ε (γ ⁻¹' Z) (γ ⁻¹' Z') (f.comp γ) := by
  obtain ⟨U, a, b⟩ := b
  refine ⟨_, a.comp r i j, fun g s t p q => (b (g.comp γ') s t (fun x m => p (γ' x) (by simpa [i])) fun x m => q (γ' x) (by simpa [i])).trans_eq ?_⟩
  simp only [ContinuousMap.norm_eq_iSup_norm]
  congr 2; exact Function.Surjective.iSup_comp (fun x => ⟨_, j x⟩) (‖g ·‖)

variable [MeasurableSpace X] [BorelSpace X] [W.ClosedPaths]

theorem Weight.upper_le_one {g : C(X, ℝ)} {s} (D : u.deg ≤ 1 + ε) (a : 1 ≤ u.trap Z) (l : ∀ x ∈ Z, g x ≤ s) : u.upper g ≤ s + ε * ‖g‖ := by
  linarith [min_le_left s ‖g‖, u.upper_le_of_le_innerMass g.apply_le_norm (min_le_right s _)
    (a.trans (u.capturedWeight_mono fun x i => le_min (l x i) (g.apply_le_norm x))) D (norm_nonneg g)]

theorem between_sub (e : u.sys = w.sys) (D : w.deg ≤ 1 + ε) (a : 1 ≤ u.trap Z) (b : 1 ≤ w.trap Z') : W.Between ε Z Z' (u.fn - w.fn) :=
  ⟨_, bound_sub e (deg_congr e ▸ D) fun _ => le_rfl, fun g s t p q => by
    linarith [u.upper_le_one (deg_congr e ▸ D) a p, norm_neg g ▸ w.upper_le_one (g := -g) D b fun x i => neg_le_neg (q x i)]⟩

variable (W)

theorem mass_le_deg (δ0 : 0 < δ) (η0 : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ (J : Type) (s : Finset J) (m : J → ℝ) (f f' : J → C(X, ℝ)) h d,
    (∀ j ∈ s, 0 ≤ m j) → ∑ j ∈ s, m j ≤ 4 → d ≤ 4 → W.Deg h d → (∀ x, h x ∈ Icc 0 δ) →
    (∀ j ∈ s, W.Between ε {x | δ ≤ h x} {x | h x ≤ ε} (f j)) → (∀ j ∈ s, W.Between ε {x | h x ≤ ε} {x | h x ≤ ε} (f' j)) →
    (∀ x, |∑ j ∈ s, m j * (f j x - f' j x) - h x| ≤ ε) → ∑ j ∈ s, m j ≤ d + η := by
  let E (ε : ℝ) := 7 * ε + 4 * ε * (δ / 2 + ε)
  have : Continuous fun ε => 4 * (η / 8 + 1) * E ε + η * ε := by fun_prop
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds ((this.tendsto' 0 0 (by simp [E])).eventually_le_const
    (show 0 < η ^ 2 * δ / 16 by positivity))] with ε (ε0 : 0 < ε) (small : _ ≤ _) J s m f f' h d m0 m4 d4 D range a b near
  choose! U a u using a
  choose! V b v using b
  have B := (Bound.sum fun j i => ((a j i).add (b j i).neg).smul (m0 j i)).add (deg_const (W := W) (-(δ / 2)))
  set g := _ + ContinuousMap.const X (-(δ / 2))
  have P := B.path (D.sub_const (δ / 2)).neg (c := η / 8) (by positivity)
  set k := h - .const X (δ / 2)
  have gk (x) : |g x - (h x - δ / 2)| ≤ ε := by convert near x using 2; simp [g, -smul_add, ← sub_eq_add_neg]
  have key (φ : C(X, ℝ)) (σ : ℝ) (e : σ = 1 ∨ σ = -1) (l : ∀ x, |σ * φ x - (h x - δ / 2)| ≤ ε) :
      ‖φ‖ ≤ δ / 2 + ε ∧ ∑ j ∈ s, m j * (U j φ + V j (-φ)) ≤ (∑ j ∈ s, m j) * (σ * δ + E ε) := by
    have all (x) : |φ x| ≤ δ / 2 + ε ∧ (δ ≤ h x → φ x ≤ σ * δ / 2 + ε) ∧ (h x ≤ ε → -σ * δ / 2 - 2 * ε ≤ φ x ∧ φ x ≤ -σ * δ / 2 + 2 * ε) := by
      have := abs_le.1 (l x)
      obtain ⟨p, q⟩ := range x
      rw [abs_le]; rcases e with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩ <;> linarith
    have n := φ.norm_le_of_abs fun x => (all x).1
    rw [s.sum_mul]
    refine ⟨n, Finset.sum_le_sum fun j i => mul_le_mul_of_nonneg_left ?_ (m0 j i)⟩
    simp only [E]
    linarith [u j i φ _ _ (fun x => (all x).2.1) fun x p => ((all x).2.2 p).1, mul_le_mul_of_nonneg_left n ε0.le,
      congrArg (ε * ·) (norm_neg φ),
      v j i (-φ) _ _ (fun x p => neg_le_neg ((all x).2.2 p).1) fun x p => neg_le_neg ((all x).2.2 p).2]
  have p := key g 1 (by simp) (by simpa using gk)
  have q := (key (-g) (-1) (by simp) (by simpa using gk)).2
  have r := (key (-k) (-1) (by simp) (by simp [k, ε0.le])).2
  have n : ‖k‖ ≤ δ / 2 := k.norm_le_of_abs fun x => by obtain ⟨p, q⟩ := range x; simp [k, abs_le, p, q]
  have d0 := Bound.nonneg D
  have E0 : 0 ≤ E ε := by positivity
  simp only [mul_zero, zero_mul, add_zero, norm_neg] at P
  generalize ∑ j ∈ s, m j = M at *
  have : 0 ≤ 2 * (η / 8) * (M * (-1 * δ + E ε) + 2 * d * (δ / 2 + ε)) + (M * (1 * δ + E ε) + M * (-1 * δ + E ε)) +
      (η / 8) ^ 2 * (2 * 4 * (δ / 2) + 2 * 4 * (δ / 2)) := P.trans (by gcongr; exacts [p.1, p.2])
  refine le_of_mul_le_mul_left ?_ (mul_pos η0 δ0)
  linarith [mul_le_mul_of_nonneg_left m4 E0, mul_le_mul_of_nonneg_left m4 (mul_nonneg E0 η0.le), mul_le_mul_of_nonneg_left d4 (mul_pos η0 ε0).le]

theorem spikes_le_deg (δ0 : 0 < δ) (η0 : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ (J : Type) [DecidableEq J] (s : Finset J) (m : J → ℝ) (r t : J × Bool → C(X, ℝ)) d,
    (∀ j, 0 < m j) → ∑ j ∈ s, m j ≤ 4 → d ≤ 4 → W.Deg ((∑ j ∈ s, m j • t (j, true)) ⊓ .const X δ) d → (∀ q x, 0 ≤ t q x) →
    (∀ j ∈ s, ∀ e, ∀ θ ≤ δ / m j, W.Between ε {x | θ ≤ t (j, e) x} {x | ∀ j ∈ s, t (j, true) x = 0} (r (j, e) + t (j, e) ⊓ .const X θ)) →
    (∀ j x, |r (j, true) x - r (j, false) x| ≤ ε) →
    (∀ x q, q.1 ∈ s → ∑ p ∈ (s ×ˢ .univ).erase q, m p.1 * min (t q x) (t p x) ≤ ε) → ∑ j ∈ s, m j ≤ d + η := by
  obtain ⟨ε', H, p : 0 < ε'⟩ := ((W.mass_le_deg δ0 η0).and eventually_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT (half_pos δ0), Ioc_mem_nhdsGT (show 0 < ε' / 8 by positivity)] with ε ⟨ε0, εδ⟩ ⟨_, small⟩ J _ s m r t d m0 m4 d4 D t0 B near sep
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact add_nonneg (Bound.nonneg D) η0.le
  have a0 (j e x) : 0 ≤ m j * t (j, e) x := mul_nonneg (m0 j).le (t0 ..)
  have one (x) : ∃ i ∈ s, ∃ e, ∑ j ∈ s.erase i, m j * t (j, e) x + ∑ j ∈ s, m j * t (j, !e) x ≤ ε := by
    obtain ⟨⟨i, e⟩, o, l⟩ := (s ×ˢ .univ).exists_max_image (t · x) (ne.product Finset.univ_nonempty)
    have k := (Finset.mem_product.1 o).1
    have := (Finset.sum_congr rfl fun p h => by rw [min_eq_right (l p (Finset.mem_of_mem_erase h))]).ge.trans (sep x _ k)
    rw [Finset.sum_erase_eq_sub o, Finset.sum_product_right, Fintype.sum_bool] at this
    exact ⟨i, k, e, by rw [Finset.sum_erase_eq_sub k]; cases e <;> simp only [Bool.not_true, Bool.not_false] <;> linarith⟩
  have cut (e x θ) (p : 0 ≤ θ) : ∑ j ∈ s, min (m j * t (j, e) x) θ - min (∑ j ∈ s, m j * t (j, e) x) θ ∈ Icc (-ε) ε := by
    obtain ⟨i, k, e', l⟩ := one x
    have n (e) := (s.erase i).sum_nonneg fun j _ => a0 j e x
    rw [← s.add_sum_erase _ k] at l
    have : ∑ j ∈ s.erase i, m j * t (j, e) x ≤ ε := by
      cases e <;> cases e' <;> simp only [Bool.not_true, Bool.not_false] at l <;> linarith [n true, n false, a0 i true x, a0 i false x]
    have a := (s.erase i).sum_nonneg fun j _ => le_min (a0 j e x) p
    have b := (s.erase i).sum_le_sum fun j _ => min_le_left (m j * t (j, e) x) θ
    have := n e
    simp only [← s.add_sum_erase _ k, mem_Icc]; grind
  have s0 (e x) := s.sum_nonneg fun j _ => a0 j e x
  refine H J s m (fun j => r (j, true) + t (j, true) ⊓ .const X (δ / m j)) (fun j => r (j, false) + t (j, false) ⊓ .const X (2 * ε / m j)) _ d
    (fun j _ => (m0 j).le) m4 d4 D (by simp [s0, δ0.le]) (fun j i => (B j i _ _ le_rfl).mono (by linarith) (fun x l => ?_) (by simp +contextual [p.le]))
    (fun j i => (B j i _ _ (by gcongr; exacts [(m0 j).le, by linarith])).mono (by linarith) (fun x l => ?_) (by simp +contextual [p.le])) fun x => ?_
  · simpa using ((div_le_iff₀' (m0 j)).1 l).trans (s.single_le_sum (fun j _ => a0 j true x) i)
  · replace l := (div_le_iff₀' (m0 j)).1 l
    obtain ⟨k, -, _ | _, h⟩ := one x <;> simp only [Bool.not_true, Bool.not_false] at h
    · simpa using .inl (by linarith [(s.erase k).sum_nonneg fun j _ => a0 j false x])
    linarith [(s.erase k).sum_nonneg fun j _ => a0 j true x, s.single_le_sum (fun j _ => a0 j false x) i]
  have k : |∑ j ∈ s, m j * (r (j, true) x - r (j, false) x)| ≤ (∑ j ∈ s, m j) * ε := (s.abs_sum_le_sum_abs _).trans <| by
    rw [s.sum_mul]; gcongr with j; rw [abs_mul, abs_of_pos (m0 j)]; exact mul_le_mul_of_nonneg_left (near j x) (m0 j).le
  obtain ⟨a, b⟩ := cut true x δ δ0.le
  obtain ⟨c, e⟩ := cut false x (2 * ε) (by positivity)
  simp only [ContinuousMap.add_apply, ContinuousMap.inf_apply, ContinuousMap.const_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    mul_sub, mul_add, mul_min_of_nonneg _ _ (m0 _).le, mul_div_cancel₀ _ (m0 _).ne', s.sum_sub_distrib, Finset.sum_add_distrib, abs_le] at k ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right m4 ε0.le, min_le_right (∑ j ∈ s, m j * t (j, false) x) (2 * ε), le_min (s0 false x) (show 0 ≤ 2 * ε by positivity)]

end Grand.CappedLatticeSystems
