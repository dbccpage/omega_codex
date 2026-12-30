import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.PiatetskiShapiroShalika

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
variable {E : Type} [Field E] {n : ℕ}

theorem exists_row_eq {ξ : Fin n → E} (ne : ξ ≠ 0) (l) : ∃ γ : GL (Fin n) E, Pi.single l 1 ᵥ* γ.1 = ξ := by
  have move (i) (η : Fin n → E) (ne : η i ≠ 0) : ∃ γ : GL (Fin n) E, Pi.single i 1 ᵥ* γ.1 = η :=
    ⟨.mkOfDetNeZero (updateRow 1 i η) (by simpa [← cramer_transpose_apply]), by simp; exact updateRow_self⟩
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨a, ea⟩ := move l 1 one_ne_zero
  obtain ⟨b, eb⟩ := move i 1 one_ne_zero
  obtain ⟨c, ec⟩ := move i ξ ne
  exact ⟨a * (b⁻¹ * c), by rw [Units.val_mul, ← vecMul_vecMul, ea, ← eb, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left, ec]⟩

section
variable {R S : Type} [CommRing R] [CommRing S] (b : Rˣ) (y : Above n → R)

def reversal : GL (Fin n) R := diagGL (fun i => b ^ i.rev.1) *
  have : (of fun i : Fin n => Pi.single i.rev (1 : R)) * (of fun i : Fin n => Pi.single i.rev 1) = 1 := by
    ext i j; rw [mul_apply, Finset.sum_eq_single i.rev] <;> simp +contextual [Pi.single_apply, one_apply, eq_comm (a := j)]
  ⟨_, _, this, this⟩

theorem reversal_apply (i j : Fin n) : reversal b i j = if j = i.rev then b.1 ^ i.rev.1 else 0 := by
  rw [reversal, Units.val_mul, coe_diagGL, diagonal_mul]; simp [Pi.single_apply, -Fin.val_rev]

def turn (p : Above n) : Above n := ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩

theorem turn_turn : Function.Involutive (turn (n := n)) := fun _ => by simp [turn]

def flip (p : Above n) : R := b.1 ^ p.height * y (turn p)

theorem flip_flip : flip b⁻¹ (flip b y) = y := funext fun p => by
  have : (turn p).height = p.height := by simp only [turn, Above.height, Fin.val_rev]; omega
  rw [flip, flip, turn_turn, this, ← mul_assoc, ← mul_pow]; simp

theorem simple_flip : simple (flip b y) = b * simple y := by
  rw [simple, simple, Finset.mul_sum]
  refine Finset.sum_bijective turn turn_turn.bijective (fun p => by simp [turn]; omega) fun p m => ?_
  simp [flip, Above.height, ← (Finset.mem_filter.1 m).2]

theorem reversal_dual : reversal b * dual (upper y) = upper (flip b (uinv y)) * reversal b := by
  ext i j
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  have (x : Fin n) : j.rev = x.rev ↔ x = j := Fin.rev_inj.trans eq_comm
  simp only [Units.val_mul, mul_apply, reversal_apply, this, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    dual_apply, ← upper_unipotentInv, Fin.rev_rev]
  obtain l | rfl | l := lt_trichotomy i j
  · simp only [upper_apply, l, Fin.rev_lt_rev, dite_true, flip, turn, Above.height, mul_right_comm _ (uinv y _), ← pow_add]
    congr 2; simp only [Fin.val_rev]; omega
  · simp
  · rw [upper_of_lt _ l, upper_of_lt _ (Fin.rev_lt_rev.2 l), mul_zero, zero_mul]

end

variable [NumberField E]

theorem rat_single (i : Fin n) : rat (Pi.single i (1 : E)) = Pi.single i 1 := by ext1 j; by_cases h : j = i <;> simp [h]

theorem eventually_cubes (x : Fin n → Adele E) : ∀ᶠ v in 𝓝 x, ∀ i, v i - x i ∈ cube E 2⁻¹ :=
  eventually_all.2 fun i => (((continuous_apply i).fun_sub continuous_const).tendsto' x 0 (sub_self _)).eventually_mem (cube_mem_nhds (by norm_num))

theorem exists_last {f : GA (n + 1) E → ℂ} (c : IsCusp f) (d : Decays f) {t : Fin (n + 1) → Adele E} (nz : t ≠ 0) {O : Set (Fin (n + 1) → Adele E)}
    (o : O ∈ 𝓝 (Pi.single (.last n) 1)) (r : ℝ) (A : ℕ) {ε : ℝ} (p : 0 < ε) : ∃ w, IsWhittaker 1 w ∧ (∀ g, w g ≠ 0 → t ᵥ* g⁻¹.1 ∈ O) ∧
      ∀ g : GA (n + 1) E, t ᵥ* g⁻¹.1 ∈ Set.range rat → |detPos g| ≤ r → ‖f g - ∑' γ, w (global γ * g)‖ ≤ ε / height g ^ A := by
  obtain rfl | ne := eq_or_ne f 0
  · exact ⟨0, ⟨continuous_zero, .zero, by simp [unipotentSum]⟩, by simp, fun g _ _ => by simpa using (div_pos p (pow_pos (height_pos g) A)).le⟩
  let row (g : GA (n + 1) E) := Pi.single (.last n) 1 ᵥ* g.1
  have mul (g h) : row (g * h) = row g ᵥ* h.1 := (vecMul_vecMul ..).symm
  have back (g) : row g ᵥ* g⁻¹.1 = Pi.single (.last n) 1 := by rw [← mul, mul_inv_cancel]; exact vecMul_one _
  have pin {R : Type} [CommRing R] (γ : GL (Fin (n + 1)) R) : γ ∈ pinned _ R n ↔ Pi.single (.last n) 1 ᵥ* γ.1 = Pi.single (.last n) 1 := by
    simp only [single_one_vecMul, funext_iff, Pi.single_apply, row_apply, eq_comm (b := Fin.last n)]
    exact ⟨fun h j => h _ le_rfl j j.le_last, fun h i l j _ => Fin.last_le_iff.1 l ▸ h j⟩
  obtain ⟨w, i, b⟩ := approx c ne d r (.last n) {Classical.epsilon (row · = t)} isCompact_singleton A ε p
  have near := i.2.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun v g => Pi.single (.last n) 1 + (t - v) ᵥ* g⁻¹.1 ∈ O ∩ {v | ∀ i, v i - (Pi.single (.last n) 1 : _ → Adele E) i ∈ cube E 2⁻¹}) fun g _ =>
      ((((continuous_const.fun_sub continuous_fst).matrix_vecMul Units.continuous_coe_inv.snd').const_add _).tendsto' (t, g) _ (by simp)).eventually_mem
        (inter_mem o (eventually_cubes _))
  obtain ⟨U, near, op, mem⟩ := mem_nhds_iff.1 near
  obtain ⟨β, one, zero, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := t)) op.isClosed_compl (by simpa)
  let θ (g) : ℂ := β (row g)
  have inv (γ) (q : γ ∈ pinned _ _ n) (g) : θ (γ * g) = θ g := by simp only [θ, mul]; simp only [row, (pin γ).1 q]
  have s (g) (h : (θ * w) g ≠ 0) := near (not_not.1 fun x => left_ne_zero_of_mul h (congrArg Complex.ofReal (zero (x := row g) x))) g
    (subset_tsupport _ (right_ne_zero_of_mul h))
  simp only [sub_vecMul, back, add_sub_cancel] at s
  refine ⟨θ * w, i.mul (Complex.continuous_ofReal.comp (β.2.comp (continuous_const.matrix_vecMul Units.continuous_val))) fun y => inv _ (upper_mem_pinned y),
    fun g h => (s g h).1, fun g ⟨ξ, e⟩ det => ?_⟩
  replace e : rat ξ ᵥ* g.1 = t := by rw [e, vecMul_vecMul, Units.inv_mul, vecMul_one]
  obtain ⟨δ, rfl⟩ := exists_row_eq (ξ := ξ) (fun z => nz (by simp [← e, z])) (.last n)
  rw [← vecMul_global, rat_single, vecMul_vecMul, ← Units.val_mul] at e
  replace det : |detPos (global δ * g)| ≤ r := by rwa [detPos_mul, detPos_global, zero_add]
  rw [← c.left δ, ← height_global_mul δ, ← (Equiv.mulRight δ).tsum_eq]
  simp only [Equiv.coe_mulRight, map_mul, mul_assoc]
  generalize global δ * g = g at e det
  replace e : row g = t := e
  rw [← tsum_subtype_eq_of_support_subset (s := (pinned (n + 1) E n : Set (GL (Fin (n + 1)) E))) fun γ h => ?_]
  · have := per_mul (w := w) (fun γ q => inv (global γ) (map_mem_pinned _ q)) g
    rw [show θ g = 1 from congrArg Complex.ofReal (one e), one_mul] at this
    have le := b g ⟨det, g * (Classical.epsilon (row · = t))⁻¹, (pin _).2 <| (mul ..).trans <|
      (congrArg (· ᵥ* _) (e.trans (Classical.epsilon_spec (p := (row · = t)) ⟨g, e⟩).symm)).trans (back _), _, rfl, (inv_mul_cancel_right ..).symm⟩
    rwa [Fin.val_last, stage_last, ← this] at le
  · have := (s _ h).2
    rw [← e, ← mul, _root_.mul_inv_rev, mul_inv_cancel_left, ← map_inv] at this
    simp only [row, ← rat_single, vecMul_global, Set.mem_ofPred_eq, rat_apply, ← map_sub] at this
    exact (Subgroup.inv_mem_iff _).1 ((pin _).2 (funext fun j => sub_eq_zero.1 (eq_zero_of_mem_cube (this j) (by norm_num))))

theorem _root_.FormsAsCovers.Boundary.exists_whittaker [NeZero n] {f : GA n E → ℂ} {a : E} (c : IsCusp f) (d : Decays f) (ne : a ≠ 0) {t : Fin n → Adele E}
    (nz : t ≠ 0) {O : Set (Fin n → Adele E)} (o : O ∈ 𝓝 (Pi.single 0 1)) (r : ℝ) (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ w, IsWhittaker a w ∧ (∀ g ∈ tsupport w, g.1 *ᵥ t ∈ O) ∧
      ∀ g : GA n E, g.1 *ᵥ t ∈ Set.range rat → |detPos g| ≤ r → height g ^ A * ‖f g - ∑' γ, w (global γ * g)‖ ≤ ε := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  obtain ⟨O', o, closed, sub⟩ := exists_mem_nhds_isClosed_subset o
  obtain ⟨B, high⟩ := height_dual (n + 1) E
  obtain ⟨ε', p', small⟩ := exists_pos_mul_lt p (B ^ A)
  let b := -Units.mk0 a ne
  let δ : GL (Fin (n + 1)) E := reversal b
  let J : GA (n + 1) E ≃ₜ GA (n + 1) E := .trans ⟨⟨dual, dual, dual_dual, dual_dual⟩, continuous_dual, continuous_dual⟩ (.mulLeft (global δ))
  have hJ (g) : J g = global δ * dual g := rfl
  have v (g) : t ᵥ* (J g)⁻¹.1 = (g.1 *ᵥ t) ᵥ* (global δ)⁻¹.1 := by
    rw [hJ, _root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, ← vecMul_transpose]; rfl
  obtain ⟨w, i, s, near⟩ := exists_last c.dual d.dual nz (O := (· ᵥ* (global δ).1) ⁻¹' O')
    ((continuous_id.matrix_vecMul continuous_const).tendsto' _ _ (by ext1; simp [δ, reversal_apply, Pi.single_apply]) o) r ((n + 1) * A) p'
  have sum (g) : unipotentSum (w ∘ J) g = unipotentSum w (J g) := by
    have := (Equiv.mk (fun y => flip b (uinv y)) (fun y => uinv (flip b⁻¹ y)) (fun y => by simp [flip_flip])
      fun y => by simpa using flip_flip b⁻¹ y).tsum_eq fun y => w (global (upper y) * J g)
    refine .trans (tsum_congr fun y => congrArg w ?_) this
    rw [hJ, hJ, map_mul dual, dual_global, ← mul_assoc, ← map_mul, reversal_dual, map_mul, mul_assoc]; rfl
  refine ⟨w ∘ J, ⟨i.1.comp J.continuous, i.2.comp_homeomorph J, fun y g => ?_⟩, fun g m => sub ?_, fun g ⟨ξ, e⟩ det => ?_⟩
  · have : global δ = reversal (b.map (algebraMap E (Adele E))) := by ext; simp [δ, reversal_apply, apply_ite (algebraMap E (Adele E))]
    rw [sum, sum, hJ, hJ, map_mul dual, ← mul_assoc, this, reversal_dual, mul_assoc, i.left, simple_flip, simple_unipotentInv]
    simp [adeleClassCharacter_apply, b]
  · refine closure_minimal (fun g h => ?_) (closed.preimage (Units.continuous_val.matrix_mulVec continuous_const)) m
    have := s _ h
    rwa [Set.mem_preimage, v, vecMul_vecMul, Units.inv_mul, vecMul_one] at this
  · have := near (J g) ⟨_, by rw [v, ← e, ← map_inv, vecMul_global]⟩ (by simpa [hJ, detPos_mul, detPos_global])
    rw [← ((Equiv.mk dual dual dual_dual dual_dual).trans (MulAut.conj δ).toEquiv).tsum_eq] at this
    replace : ‖f g - ∑' γ, w (J (global γ * g))‖ ≤ ε' / height (dual g) ^ ((n + 1) * A) := by simpa [hJ, dual_global, c.left, mul_assoc] using this
    have q := height_pos (dual g)
    replace high := high (dual g)
    rw [dual_dual] at high
    refine (mul_le_mul_of_nonneg (pow_le_pow_left₀ (height_pos g).le high A) this (pow_pos (height_pos g) A).le (by positivity)).trans (.trans (le_of_eq ?_) small.le)
    rw [mul_pow, pow_mul]; field_simp

end FormsAsCovers.Boundary.Whittaker
