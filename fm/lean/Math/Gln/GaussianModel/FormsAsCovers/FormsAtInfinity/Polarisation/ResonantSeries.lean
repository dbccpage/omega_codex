import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.NaturalFrameTails

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Filter Topology
open Newton (Forms right rightAt rightF size d₁ d₂ tw idx onLeaf IsDegree)
open Norm (Fibre Atlas Size by₁)
open Tail (per Tails Closes)
open scoped Matrix MatrixGroups

variable {n k q : ℕ} {I : Type}

theorem words_of_word {w : I → ExteriorFockSpace (Idx n)} {l b : I → ℝ} {x : I → Point n} (b0 : ∀ i, 0 ≤ b i) (h : ∀ L, ∃ C, ∀ i, ‖Tail.word (l i) (x i) L (w i)‖ ≤ C * b i)
    (inv : ∀ i u, per false (l i) (x i) (inFrame (l i) (x i) u) = u) (d) : ∀ᶠ C in atTop, ∀ i, Words (vectors (inFrame (l i) (x i)) 1) d (w i) (C * b i) := by
  induction d generalizing w with
  | zero => exact let ⟨C, h⟩ := h []; (eventually_ge_atTop C).mono fun _ le i => (h i).trans (mul_le_mul_of_nonneg_right le (b0 i))
  | succ d ih =>
    obtain ⟨C, C0, all⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun q : Bool × Period n =>
      @ih (fun i => hook q.1 (per false (l i) (x i) (Pi.single q.2 1)) (w i)) fun L => by simpa only [hook_apply] using! h ((q.1, Pi.single q.2 1) :: L))).exists
    filter_upwards [eventually_ge_atTop (Fintype.card (Period n) * C)] with D le i q m
    convert (Words.sum .univ fun a => ((all (q.1, a) i).smul (tw q.1 (inFrame (l i) (x i) q.2 a))).mono le_rfl (mul_le_of_le_one_left (mul_nonneg C0 (b0 i))
      (le_of_eq_of_le (by cases q.1 <;> simp [tw]) ((norm_le_pi_norm _ a).trans m)))).mono le_rfl ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right le (b0 i))) using 1
    conv_lhs => rw [← inv i q.2, pi_eq_sum_univ' (inFrame _ _ q.2), map_sum]
    simp only [← hook_smul, map_smul]; simp only [hook_apply, Finset.sum_apply, map_sum, Finset.sum_smul]; exact Finset.sum_comm

theorem words_of_tails {s σ ρ : ℝ} {X : ℕ → I → Forms (k + 2)} (h : Tails q s X) (sσ : s ≤ σ) (hρ : ρ ≤ 2 * (k + 1) + 2 * (σ - s)) (H d) : ∀ᶠ C in atTop,
    ∀ j i l x, 1 ≤ l → Tail.Natural H l x → Words (vectors (inFrame l x) 1) d (X j i x) (C * ((2 ^ j) ^ σ / l ^ ρ)) := by
  obtain ⟨r, supp⟩ := h.support
  refine (words_of_word (I := ℕ × I × {a : ℝ × Point (k + 2) // 1 ≤ a.1 ∧ Tail.Natural H a.1 a.2}) (w := fun a => X a.1 a.2.1 a.2.2.1.2) (l := (·.2.2.1.1))
    (x := (·.2.2.1.2)) (b := fun a => (2 ^ a.1) ^ σ / a.2.2.1.1 ^ ρ) (fun a => by have := a.2.2.2.1; positivity) (fun L => ?_)
    (fun a u => (per_inverse (by linarith [a.2.2.2.1]) a.2.2.2.2.mem.2 u).1) d).mono fun C h j i l x a b => h (j, i, ⟨(l, x), a, b⟩)
  obtain ⟨C, le⟩ := h.le [] (by simp) L H
  refine ⟨|C| * (|H| * (1 + |H| * (|r| * (1 + |H|)))) ^ (σ - s), ?_⟩
  rintro ⟨j, i, ⟨l, x⟩, l1, nat⟩
  dsimp only at l1 nat ⊢
  have l0 : 0 < l := by linarith
  by_cases z : X j i x = 0
  · rw [z, map_zero, norm_zero]; positivity
  have H0 := (norm_nonneg _).trans (size_parts nat.size).1
  have far : l ^ 2 ≤ |H| * (1 + |H| * (|r| * (1 + |H|))) * 2 ^ j := (nat.le_of_ne (supp j i) z).trans (by
    rw [abs_of_nonneg H0, abs_mul, abs_pow, abs_two]; linarith [le_mul_of_one_le_right H0 (one_le_pow₀ (n := j) one_le_two)])
  have key : l ^ ρ ≤ l ^ (2 * (k + 1)) * ((|H| * (1 + |H| * (|r| * (1 + |H|)))) ^ (σ - s) * ((2 ^ j) ^ σ / (2 ^ j) ^ s)) := by
    grw [← Real.rpow_sub (by positivity), ← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_le_rpow (sq_nonneg l) far (sub_nonneg.2 sσ),
      ← Real.rpow_natCast_mul l0.le, ← Real.rpow_natCast, ← Real.rpow_add l0]
    exact Real.rpow_le_rpow_of_exponent_le l1 (by simpa)
  refine (le j i l x l1 nat).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
  rw [← mul_div_assoc _ _ (l ^ ρ), le_div_iff₀ (by positivity)]; grw [key]; exact le_of_eq (by field_simp)

theorem dyWedgeOperator_eq (e) (W : Forms n) (x) : Newton.dyWedgeOperator e W x = tw e (detAt x) • by₁ (covec e (slopeY x)) (W x) := by
  cases e <;> simp [Newton.dyWedgeOperator, Newton.wedgeOp, by₁_covec, slopeY, Newton.βC_apply, Finset.smul_sum, mul_smul, Matrix.mulVec, dotProduct]

def Reduces (Γ : Subgroup SL(n, ℂ)) (ht : SL(n, ℂ) → ℝ) (a : ℕ) : Prop :=
  ∃ C, ∀ g, ∃ γ ∈ Γ, ∃ R ≥ 2, (∀ i k, ‖(g * γ).1 i k‖ ≤ R) ∧ (∀ i k, ‖(g * γ).1⁻¹ i k‖ ≤ R) ∧ ht (g * γ) * R ^ a ≤ C

variable {P : Type} [Grand.Limit.Divisors P] {Y : Tests.Space P} {F : Fibre Y} {A : Atlas (k + 2) F} {L : Labels (k + 2) P} {N : ℕ} {κ : L.Cell} {y₀ u : ℝ}

set_option maxHeartbeats 400000 in
theorem Labels.IsAtlas.lengths (h : L.IsAtlas A N κ y₀) (half : u < 2⁻¹) (M : ℝ) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ a in atTop, ∀ {I : Type} {ht} {ω : ℕ → I → Forms (k + 2)},
    (∀ g, 0 < ht g) → Reduces A.Γ ht a → (∀ j i, ω j i ∈ onLeaf _ 0 ∧ IsDegree (2 * (k + 1)) (ω j i)) →
    Closes q u (fun j (i : SL(k + 2, ℂ) × I) => (ht i.1 : ℂ)⁻¹ • right i.1 (ω j i.2)) → ∃ C, ∀ x ∈ A.Ω, size x ≤ M → 1 ≤ M * ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖ →
    ∃ γ ∈ A.Γ, ∀ j i, let S d (W : Forms _) := Size (A.short (rightAt γ x)) (2 * (k + 1) + d) (W (rightAt γ x)) (C * θ ^ j)
      S 0 (ω (j + 1) i - ω j i) ∧ S 1 (d₁ (ω j i)) ∧ S 1 (d₂ (ω j i)) ∧ S 2 (d₁ (d₂ (ω j i))) := by
  obtain ⟨H, cartan⟩ := exists_cartan (k + 2) M
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (u - 2⁻¹) / 2 := ⟨_, rfl⟩
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (sub_pos.2 half) (2 * (k + 1) + 2)
  obtain ⟨D, D1, slope⟩ : ∃ D ≥ 1, ∀ l ≥ 1, ∀ x : Point (k + 2), Tail.Natural H l x → 1 ≤ M * ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖ →
      ∃ v, slopeY x ⬝ᵥ v = 1 ∧ ‖inFrame l x v‖ ≤ D := by
    obtain ⟨a, distant⟩ := exists_distant (k + 2) H M
    obtain ⟨b, natural⟩ := exists_natural_of_distant (k + 2)
    refine ⟨(2 ^ a) ^ b, one_le_pow₀ (one_le_pow₀ one_le_two), fun l l1 x nat far => ?_⟩
    obtain ⟨two, -, d⟩ := distant 2 le_rfl l l1 x 1 nat far Frame.one_le.h (by simpa using! Frame.one_le.h)
    rw [rightAt_eq, Matrix.SpecialLinearGroup.coe_one, move_one] at d
    exact exists_slope (by linarith) nat.mem.2 ((natural _ two l _ d).2.2 _ (exists_norm_eq _).choose_spec)
  refine ⟨2 ^ σ, ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩, ?_⟩
  filter_upwards [(Set.finite_le_nat 2).eventually_all.2 fun d _ => h.exists_size (2 * (k + 1) + d) ε0 H M] with a sizes I ht ω pos ⟨E, reduces⟩ leaf closes
  let Good (d : ℕ) (X : ℕ → SL(k + 2, ℂ) × I → Forms (k + 2)) := ∀ᶠ C in atTop, ∀ j i l x, 1 ≤ l → Tail.Natural H l x → 1 ≤ M * ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖ →
    Weighs l x (2 * (k + 1) + d) (X j i x) (C * ((2 ^ j) ^ σ / l ^ ((1 + ε) * (2 * (k + 1) + d : ℕ))))
  have plain {d X} (le : d ≤ 1) (t : Tails q (u - 1) X) : Good d X := by
    filter_upwards [eventually_ge_atTop 0, words_of_tails (σ := σ) (ρ := (1 + ε) * (2 * (k + 1) + d : ℕ)) t (by linarith) (by grw [le]; push_cast; linarith) H
      (2 * (k + 1) + d)] with C C0 w j i l x l1 nat _
    exact ⟨(w j i l x l1 nat).mono le_rfl (le_mul_of_one_le_left (by positivity) l1), (w j i l x l1 nat).mono (fun _ => And.left) le_rfl⟩
  have hess : Good 2 fun j i => d₁ (d₂ ((ht i.1 : ℂ)⁻¹ • right i.1 (ω j i.2))) := by
    obtain ⟨B, B0, fibre⟩ := ((eventually_ge_atTop 0).and (words_of_tails (σ := σ) (ρ := (1 + ε) * (2 * (k + 1) + 2 : ℕ)) closes.fibre (by linarith)
      (by push_cast; linarith) H (2 * (k + 1) + 2 + 2))).exists
    filter_upwards [eventually_ge_atTop (D ^ (2 * (k + 1) + 2 + 2) * (H * H) * B), words_of_tails (σ := σ) (ρ := (1 + ε) * (2 * (k + 1) + 2 : ℕ) - 1) closes.dd
      (by linarith) (by push_cast; linarith) H (2 * (k + 1) + 2)] with C le w j i l x l1 nat far
    have l0 : 0 < l := by linarith
    obtain ⟨v, one, small⟩ := slope l l1 x nat far
    have f := (fibre j i l x l1 nat).smul (tw false (detAt x) * tw true (detAt x))⁻¹
    rw [dyWedgeOperator_eq, dyWedgeOperator_eq, (by₁ _).map_smul, smul_smul (tw false _), inv_smul_smul₀ (by simpa using nat.mem.2)] at f
    refine ⟨(w j i l x l1 nat).mono le_rfl (le_of_eq (by rw [Real.rpow_sub_one l0.ne']; field_simp)), (f.kernel D1 one small).mono le_rfl ?_⟩
    have det (e) : ‖(tw e (detAt x))⁻¹‖ ≤ H := by cases e <;> simpa [tw] using (size_parts nat.size).2.2.2.1
    grw [← le, mul_inv, norm_mul_le_of_le (det _) (det _)]; linarith
  obtain ⟨C, C0, g₀, g₁, g₂, g₃⟩ := ((eventually_ge_atTop 0).and (Eventually.and (plain zero_le_one closes.step)
    (Eventually.and (plain le_rfl closes.d₁) (Eventually.and (plain le_rfl closes.d₂) hess)))).exists
  refine ⟨E * C, fun x mem sx far => ?_⟩
  obtain ⟨hp, hα, det, small⟩ := h.domain ▸ mem
  obtain ⟨l, l1, x, g, nat, rfl⟩ := cartan x ⟨hp, det⟩ sx
  obtain ⟨γ, m, R, R2, b₁, b₂, le⟩ := reduces g
  have β (g : SL(k + 2, ℂ)) : (rightAt g x).2.2 ᵥ* (Matrix.of (rightAt g x).1)⁻¹ = x.2.2 ᵥ* (Matrix.of x.1)⁻¹ := by ext; simp [← Newton.βC_apply]
  rw [β] at far
  refine ⟨γ, m, fun j i => ?_⟩
  rw [show rightAt γ (rightAt g x) = rightAt (g * γ) x by simp [rightAt_eq, move_move]]
  generalize g * γ = δ at b₁ b₂ le
  have p := pos δ
  have key {d t} {W X : Forms (k + 2)} (two : d ≤ 2) (w : Weighs l x (2 * (k + 1) + d) (X x) (C * ((2 ^ j) ^ σ / l ^ ((1 + ε) * (2 * (k + 1) + d : ℕ)))))
      (leaf : W ∈ onLeaf _ t) (deg : IsDegree (2 * (k + 1) + d) W) (e : X = (ht δ : ℂ)⁻¹ • right δ W) :
      Size (A.short (rightAt δ x)) (2 * (k + 1) + d) (W (rightAt δ x)) (E * C * (2 ^ σ) ^ j) := by
    have e : (ht δ : ℂ) • X x = rightF δ (W (rightAt δ x)) := by rw [e, Forms.smul_apply, smul_inv_smul₀ (by simpa using p.ne'), Newton.right_apply]
    replace w : Weighs l x _ ((ht δ : ℂ) • X x) _ := ⟨(w.1.smul _).mono le_rfl (mul_left_comm ..).le, w.2.smul _⟩
    refine (sizes d two R R2 l l1 x δ nat far b₁ b₂ (h.domain ▸ ⟨hp, fun z => absurd far (by simp [← β δ, z]), by simpa using det, by simpa using small⟩) _ _ ?_ (deg _)
      (fun e => ?_) (e ▸ w)).of_le ?_
    · positivity
    · have eq (a) (y : Point (k + 2)) : Newton.eulerC a y = euler y a := by cases a <;> simp [Newton.eulerC, euler]
      simpa [eq, hook_apply, Newton.eulerOp, Newton.contractOp, -Fintype.sum_sum_type] using congrArg (· (rightAt δ x)) (leaf.2 e)
    grw [← le, Real.rpow_pow_comm two_pos.le, Complex.norm_real, Real.norm_of_nonneg p.le]; exact le_of_eq (by field_simp)
  have c₁ (W : Forms (k + 2)) : right δ (d₁ W) = d₁ (right δ W) := LinearMap.congr_fun (Newton.right_ops δ Newton.d₁_mem).eq W
  have c₂ (W : Forms (k + 2)) : right δ (d₂ W) = d₂ (right δ W) := LinearMap.congr_fun (Newton.right_ops δ Newton.d₂_mem).eq W
  obtain ⟨on, deg⟩ := leaf j i
  exact ⟨key (by simp) (g₀ j (δ, i) l x l1 nat far) (sub_mem (leaf ..).1 on) (fun x s z => by simp [deg x s z, (leaf ..).2 x s z]) (by simp only [map_sub, smul_sub]),
    key (by simp) (g₁ j (δ, i) l x l1 nat far) (Newton.d₁_onLeaf on) deg.d₁ (by rw [c₁, map_smul]),
    key (by simp) (g₂ j (δ, i) l x l1 nat far) (Newton.d₂_onLeaf on) deg.d₂ (by rw [c₂, map_smul]),
    key le_rfl (g₃ j (δ, i) l x l1 nat far) (Newton.d₁_onLeaf (Newton.d₂_onLeaf on)) deg.d₂.d₁ (by simp only [c₁, c₂, map_smul])⟩

omit [Grand.Limit.Divisors P] in
theorem limit_of_steps {A : Atlas n F} {Z m η} {w : ℕ → Point n → Norm.Jet n} {C θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (each : ∀ j, A.Limit Z m (w j))
    (h : ∀ x ∈ A.points Z, Tendsto (w · x) atTop (𝓝 (η x)) ∧ ∀ j, A.JetLE x m (w (j + 1) x - w j x) (C * θ ^ j)) : A.Limit Z m η := by
  refine Atlas.limit_of_near fun ε ε0 => ?_
  obtain ⟨j, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul (C / (1 - θ))).eventually_lt_const (u := ε) (by simpa)).exists
  refine ⟨_, each j, fun x z => ?_⟩
  obtain ⟨lim, step⟩ := h x z
  have C0 : 0 ≤ C := by simpa using (step 0).val.nonneg
  have p := sub_pos.2 hθ.2; have θ0 := hθ.1
  have sum (i) : A.JetLE x m (w (i + j) x - w j x) (C / (1 - θ) * (θ ^ j - θ ^ (i + j))) := by
    induction i with
    | zero => simpa using Atlas.jetLE_zero
    | succ i ih => exact (ih.add (step (i + j))).congr (by rw [add_right_comm i]; abel) (le_of_eq (by field_simp; ring))
  have sum (i) := (sum i).congr rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  have t := (lim.comp (tendsto_add_atTop_nat j)).sub_const (w j x)
  exact ⟨size_limit t.fst_nhds (sum · |>.1) small, size_limit t.snd_nhds.fst_nhds (sum · |>.2) small,
    size_limit t.snd_nhds.snd_nhds.fst_nhds (sum · |>.3) small, size_limit t.snd_nhds.snd_nhds.snd_nhds (sum · |>.4) small⟩

end FormsAsCovers.Infinity.Polar
