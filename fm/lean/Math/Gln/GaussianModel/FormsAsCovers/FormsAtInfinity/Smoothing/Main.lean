import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SourceOrders
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.Symmetry

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Asymptotics

variable {n k K q : ℕ} {ι κ : Type} {x : Point n}

structure SmoothingParameters where
  e : ℝ
  (weak strong : List ℕ)

namespace SmoothingParameters

variable (π : SmoothingParameters) (R : ℝ) (j : ℕ)

def Psi : FormOperator n := smoother (R ^ π.e) π.weak

def link (r : ℝ) : FormOperator n := π.Psi r * homotopy (R ^ π.e) π.strong - homotopy (r ^ π.e) π.weak * smoother (R ^ π.e) π.strong

def bridge : FormOperator n := π.link R R - π.link R (2 * R)

def omega : FormOperator n := π.Psi (2 ^ j) * Z j + d₁ * d₂ * ∑ i ∈ range j, π.bridge (2 ^ i) * Z i

def inc : FormOperator n := π.Psi (2 * R) * (d₁ * S R * d₂ + (S R * d₂ - d₂ * S R) * d₁) +
  (d₁ * π.bridge R * (P R * d₂) + π.bridge R * (d₂ * (P R * d₁)) - d₂ * π.bridge R * (P R * d₁))

lemma hat_bridge : hat (π.bridge R : FormOperator n) = π.Psi R - π.Psi (2 * R) := by
  simp only [bridge, link, Psi, hat_sub, hat_mul (d₁_smoother ..) (d₂_smoother ..), hat_homotopy]; noncomm_ring

lemma omega_succ : (π.omega (j + 1) - π.omega j : FormOperator n) = π.inc (2 ^ j) := by
  have h : (π.Psi (2 ^ j) : FormOperator n) = _ := (eq_sub_iff_add_eq.1 (π.hat_bridge (2 ^ j))).symm
  rw [inc, ← Z_succ, ← d₁_Z, ← d₂_Z, omega, omega, sum_range_succ, pow_succ', h, hat]; noncomm_ring

lemma d₁_omega : (d₁ * π.omega j : FormOperator n) = π.Psi (2 ^ j) * (P (2 ^ j) * d₁) := by
  rw [← d₁_Z, omega, Psi, mul_add, (d₁_smoother ..).left_comm]; simp [← mul_assoc, d₁_d₁]

lemma d₂_omega : (d₂ * π.omega j : FormOperator n) = π.Psi (2 ^ j) * (P (2 ^ j) * d₂) := by
  rw [← d₂_Z, omega, Psi, mul_add, (d₂_smoother ..).left_comm, add_eq_left]; ext1; simp [d₂_d₁_apply]

lemma fine_bridge : Fine (-1) (π.bridge R : FormOperator n) :=
  have (r : ℝ) : Fine (-1) (π.link R r : FormOperator n) := ((Fine.smoother ..).1.mul (Fine.smoother ..).2).sub ((Fine.smoother ..).2.mul (Fine.smoother ..).1)
  (this _).sub (this _)

theorem fine : Fine 0 (π.omega j : FormOperator n) :=
  ((Fine.smoother ..).1.mul (.Z j)).add (Fine.dd.mul (e := -1) (.sum _ fun i => (π.fine_bridge _).mul (.Z i)))

def potential : FormOperator n := -(Newton.K 1 + homotopy 1 π.weak * P 1)

lemma fine_potential : Fine (-1) (π.potential : FormOperator n) := by
  rw [potential, ← zero_sub (_ + _ : FormOperator n)]; exact Fine.zero.sub ((Fine.newton 1).2.add ((Fine.smoother ..).2.mul (Fine.newton 1).1))

theorem fibre {b c} {W : Forms n} (p : d₁ W ∈ ideal n b c) (q : d₂ W ∈ ideal n b c) : π.omega j W - (W + d₁ (d₂ (π.potential W))) ∈ ideal n b c := by
  induction j with
  | zero =>
    have : (π.omega 0 : FormOperator n) = 1 + hat π.potential := by
      rw [potential, neg_add', ← zero_sub, hat_sub, hat_sub, hat_K, (hat_mul (d₁_P 1) (d₂_P 1)).1, hat_homotopy]
      simp [omega, Psi, Z, hat]; noncomm_ring
    have k := (π.fine_potential (n := n)).ideal b c
    convert sub_mem (sub_mem (d₂_ideal (k _ p)) (d₁_ideal (k _ q))) (k _ (d₂_ideal p)) using 1
    simp only [this, hat, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply]; abel
  | succ j h =>
    have k := (π.fine_bridge (n := n) (2 ^ j)).ideal b c
    have s {W} := made_ideal (n := n) (b := b) (c := c) (W := W) (S_made (2 ^ j))
    have r {W} := made_ideal (n := n) (b := b) (c := c) (W := W) (P_made (2 ^ j))
    have : π.inc (2 ^ j) W ∈ ideal n b c := add_mem ((Fine.smoother ..).1.ideal b c _ (add_mem (d₁_ideal (s q)) (sub_mem (s (d₂_ideal p)) (d₂_ideal (s p)))))
      (sub_mem (add_mem (d₁_ideal (k _ (r q))) (k _ (d₂_ideal (r p)))) (d₂_ideal (k _ (r p))))
    simpa [← omega_succ] using add_mem this h

lemma spreads : π.inc ∈ spreads n ∧ (fun R => π.Psi R * P R) ∈ spreads n := by
  have s (f : ℝ → ℝ) := smoother_spreads (n := n) fun R => f R ^ π.e
  have l (f : ℝ → ℝ) := sub_mem (mul_mem (s f π.weak).1 (s id π.strong).2) (mul_mem (s f π.weak).2 (s id π.strong).1)
  have b := sub_mem (l id) (l (2 * ·))
  have p := diff_spreads (ops_le (d₁_mem (n := n))); have q := diff_spreads (ops_le (d₂_mem (n := n)))
  have m : P ∈ mild n := pow_mem step_mild _
  have r := mild_spreads m
  have u := mild_spreads (T := S) (sub_mem (mul_mem m (mild_dilate K_mild 2)) (mul_mem K_mild (mild_dilate m 2)))
  refine ⟨?_, mul_mem (s id _).1 r⟩
  convert add_mem (mul_mem (s (2 * ·) π.weak).1 (add_mem (mul_mem (mul_mem p u) q) (mul_mem (sub_mem (mul_mem u q) (mul_mem q u)) p)))
    (sub_mem (add_mem (mul_mem (mul_mem p b) (mul_mem r q)) (mul_mem b (mul_mem q (mul_mem r p)))) (mul_mem (mul_mem q b) (mul_mem r p))) using 1
  ext1; simp only [inc, bridge, link, Psi, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id]

end SmoothingParameters

lemma cls_scaled (s : Scale ι) {e e' : ι → ℝ} {p p' l l'} (c : ℝ) (h : ∀ i, e' i = c * e i) {a t j W}
    (w : W ∈ @cls n ι (@Small.mk ι s e p l) a t j) : W ∈ @cls n ι (@Small.mk ι s e' p' l') a t j := by
  refine @cls_coind n ι (@Small.mk ι s e' p' l') a t j W (fun j W => W ∈ @cls n ι (@Small.mk ι s e p l) a t j) ?_ (fun j W w => ?_) w
  · rintro j W _ B w ((⟨c, y⟩ | ⟨o, f, c⟩ | ⟨f, ξ⟩) | ⟨f, ξ⟩) <;> let _ := @Small.mk ι s e p l
    exacts [(Gen.basic (.sym c y)).cls w, (Gen.basic (.cliff o f c)).cls w, (Gen.basic (.rough f ξ)).cls w, (Gen.tame f ξ).cls w]
  · exact ((Sym.const (c ^ (-j) : ℝ)).bdd.mul (@cls_bdd n ι (@Small.mk ι s e p l) a t j W w)).congr fun z _ => by
      change ((e' z.1 ^ (-j) : ℝ) : ℂ) * _ = _ * (((e z.1 ^ (-j) : ℝ) : ℂ) * _)
      rw [h, mul_zpow, Complex.ofReal_mul, mul_assoc]

lemma exists_lists (n : ℕ) {M : ℕ} (h : 3 ≤ M) (Q : ℕ) : ∃ L L' : List ℕ, ∀ (ι : Type) [Small ι], ∀ c ∈ Set.Ioc (0 : ℝ) 1, ∀ W ∈ cls (ι := ι) (n := n) M 1 0,
    (fun i => smoother (c * Small.eps i) L (W i)) ∈ cls 3 1 0 ⊔ cls M M Q ∧
    (fun i => smoother (c * Small.eps i) L (familyHomotopy L' W i) - homotopy (c * Small.eps i) L (smooth L' W i)) ∈ cls 3 1 0 ⊔ cls M M Q := by
  obtain ⟨L, l, p⟩ := exists_smoother n h le_rfl Q
  obtain ⟨L', -, p'⟩ := exists_smoother n h le_rfl (Q + 2 * M * L.length)
  refine ⟨L, L', fun ι s c o W w => ?_⟩
  obtain ⟨a, b⟩ := p' ι 0 W w
  obtain ⟨U, u, V, v, e⟩ := Submodule.mem_sup.1 a; obtain ⟨U', u', V', v', e'⟩ := Submodule.mem_sup.1 b
  rw [← e, ← e']
  have pos (i : ι) := mul_pos o.1 (s.pos i); have le (i : ι) := (mul_le_of_le_one_left (s.pos i).le o.2).trans (s.le i)
  let s' := @Small.mk ι s.toScale _ pos le
  have go {a t j W} (w : W ∈ @cls n ι s a t j) : W ∈ @cls n ι s' a t j := cls_scaled s.toScale c (fun _ => rfl) w
  have back : @cls n ι s' 3 1 0 ⊔ @cls n ι s' M M (0 + Q) ≤ @cls n ι s 3 1 0 ⊔ @cls n ι s M M Q := by
    rw [zero_add]; apply sup_le_sup <;> exact fun _ w => cls_scaled s.toScale c⁻¹ (fun _ => (inv_mul_cancel_left₀ o.1.ne' _).symm) w
  refine ⟨back (p ι 0 W (go w)).1, back ?_⟩
  change smooth L (U' + V') - familyHomotopy L (U + V) ∈ _
  rw [map_add, map_add]
  exact sub_mem (add_mem (p ι 0 _ (go u')).1 (Submodule.mem_sup_right (cls_mono (smooth_mem_cls_sub (go v') L) (by push_cast; linarith))))
    (Submodule.add_mem_sup (familyHomotopy_good (go u) l).2 (cls_mono (homotopy_mem_cls_sub (go v) L) (by push_cast; linarith)))

def HasDecayingDerivatives (q : ℕ) (s : ℝ) (X : ℝ → κ → Forms (k + 2)) : Prop := ∀ D : List _, D.length ≤ q → ∀ L H,
  (fun a : κ × Datum k H => word a.2.l a.2.x L (naturalDerivativeProd a.2.l D (X a.2.R a.1) a.2.x)) =O[⊤] fun a => a.2.R ^ s / a.2.l ^ (2 * (k + 1))

variable {X Y : ℝ → κ → Forms (k + 2)} {s t u : ℝ} {c : ℤ}

lemma HasDecayingDerivatives.add (a : HasDecayingDerivatives q s X) (b : HasDecayingDerivatives q s Y) : HasDecayingDerivatives q s fun R i => X R i + Y R i :=
  fun D d L H => ((a D d L H).add (b D d L H)).congr_left (by simp)

lemma HasDecayingDerivatives.sub (a : HasDecayingDerivatives q s X) (b : HasDecayingDerivatives q s Y) : HasDecayingDerivatives q s fun R i => X R i - Y R i :=
  fun D d L H => ((a D d L H).sub (b D d L H)).congr_left (by simp)

theorem exists_smoothing_hasDecayingDerivatives (k q : ℕ) {η : ℝ} (o : 0 < η) : ∃ π : SmoothingParameters, ∀ (κ : Type) u c K (X : ℝ → κ → Forms (k + 2)), Sharp u c X → (∀ R i, IsDegree K (X R i)) →
    ∀ s : ℝ, s = u + η + c + K - 2 * (k + 1) → ∀ B : FormOperator (k + 2), B = 1 ∨ B = d₁ ∨ B = d₂ → ∀ r ≥ (1 : ℝ),
      (HasDecayingDerivatives q s fun R i => B (π.Psi (r * R) (X R i))) ∧ HasDecayingDerivatives q s fun R i => B (π.link R (r * R) (X R i)) := by
  obtain ⟨N, big⟩ := exists_nat_ge (max 2 (3 * (q + 1) / η))
  obtain ⟨two, big⟩ := max_le_iff.1 big
  have p : (0 : ℝ) < N := by linarith
  have two : 2 ≤ N := by exact_mod_cast two
  obtain ⟨M, M', m⟩ := exists_lists (k + 2) (M := N + N) (by omega) ((N + N) * (q + 1))
  refine ⟨⟨-(N : ℝ)⁻¹, M, M'⟩, fun κ u c K X sh g s hs B hb r hr => ?_⟩
  simp only [HasDecayingDerivatives, ← forall_and]; intro D d L H
  let _ : Small (κ × Datum k H) := @Small.mk _ ⟨(·.2.l), (·.2.one)⟩ (·.2.R ^ (-(N : ℝ)⁻¹)) (fun a => Real.rpow_pos_of_pos a.2.R_pos _)
    fun a => Real.rpow_le_one_of_one_le_of_nonpos a.2.radius (by simp)
  have w := sh.cls g (ι := κ × Datum k H) (·.2.R) (·.1) N H (·.2.radius) (·.2.near) fun a => by
    change (a.2.R ^ (-(N : ℝ)⁻¹)) ^ N * _ ≤ 1
    rw [← Real.rpow_mul_natCast a.2.R_pos.le, neg_mul, inv_mul_cancel₀ p.ne', Real.rpow_neg_one]; exact inv_mul_le_one
  have key (Y : κ × Datum k H → Forms (k + 2)) (y : (fun a : κ × Datum k H => (((a.2.R * a.2.l) ^ (2 * (k + 1)) / (a.2.R ^ u * a.2.R ^ c * a.2.R ^ K) : ℝ) : ℂ) • Y a) ∈
      cls 3 1 0 ⊔ cls (N + N : ℕ) (N + N : ℕ) ((N + N) * (q + 1) : ℕ)) :
      (fun a : κ × Datum k H => word a.2.l a.2.x L (naturalDerivativeProd a.2.l D (B (Y a)) a.2.x)) =O[⊤] fun a => a.2.R ^ s / a.2.l ^ (2 * (k + 1)) := by
    obtain ⟨U, a, V, b, e⟩ := Submodule.mem_sup.1 y
    have gain {a t : ℤ} (o : 0 ≤ a) : (fun _ : κ × Datum k H => B) ∈ gains a t (-a) := by
      rcases hb with rfl | rfl | rfl; exacts [gains_mono gains_one, nat_d₁.gains, nat_d₂.gains]
    obtain ⟨C, h⟩ := ((cls_word (d := -(3 * (q + 1))) (gain (by omega) _ _ a) D L (by omega)).add
      (cls_word (d := -(3 * (q + 1))) (gain (by omega) _ _ b) D L (by push_cast; nlinarith))) H
    refine isBigO_top.2 ⟨C, fun a => ?_⟩
    have h := h (a, a.2.x, a.2.v) ⟨a.2.nat, a.2.le⟩
    have r := a.2.R_pos; have := one_pos.trans_le a.2.one
    simp only [← mul_add, ← map_add, ← Forms.add_apply] at h
    rw [← Pi.add_apply U, e] at h
    simp only [map_smul, Forms.smul_apply, smul_eq_mul, norm_mul, pw, Complex.norm_real] at h
    change ‖(a.2.R ^ (-(N : ℝ)⁻¹)) ^ (_ : ℤ)‖ * (_ * ‖word a.2.l a.2.x L (naturalDerivativeProd a.2.l D _ _)‖) ≤ C at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← Real.rpow_mul_intCast r.le] at h
    have h := le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (y := -η) a.2.radius (by
      rw [div_le_iff₀ o] at big; simpa [inv_mul_le_iff₀ p] using big)) (by positivity)) h
    rw [Real.norm_of_nonneg (by positivity), ← div_le_iff₀ (by positivity)]; convert h using 1
    rw [hs, show 2 * (k + 1 : ℝ) = (2 * (k + 1) : ℕ) by simp, Real.rpow_sub r, Real.rpow_neg r.le η]
    simp only [Real.rpow_add r, Real.rpow_natCast, Real.rpow_intCast, mul_pow]; field_simp
  have pr := one_pos.trans_le hr
  have e (a : κ × Datum k H) : (r * a.2.R) ^ (-(N : ℝ)⁻¹) = r ^ (-(N : ℝ)⁻¹) * Small.eps a := Real.mul_rpow pr.le a.2.R_pos.le
  refine (m _ (r ^ (-(N : ℝ)⁻¹)) ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos hr (by simp)⟩ _ w).imp (fun y => key _ ?_) fun y => key _ ?_
  · simp only [map_smul] at y; simp only [SmoothingParameters.Psi, e]; exact y
  · simp only [smooth_apply, familyHomotopy, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_smul, ← smul_sub] at y
    simp only [SmoothingParameters.link, SmoothingParameters.Psi, e]; exact y

lemma In.sharp {l d : ℤ} {V : κ → Forms (k + 2)} (v : In (xi t) l V) {T} (s : Soft c T) (o : 0 ≤ t) (h : t < u) (e : c - l ≤ d := by omega) :
    Sharp u d fun R i => T R (V i) := by
  induction v with
  | of b m => exact (b.mild.right s).sharp o h m
  | zero => simpa using Sharp.zero
  | add _ _ a b => simpa using a.add b

structure Tails (q : ℕ) (s : ℝ) (X : ℕ → κ → Forms (k + 2)) : Prop where
  support : ∃ r, ∀ j i, X j i ∈ within _ (r * 2 ^ j)
  le (D : List _) : D.length ≤ q → ∀ L H, ∃ C, ∀ j i l x, 1 ≤ l → Natural H l x →
    ‖word l x L (naturalDerivativeProd l D (X j i) x)‖ ≤ C * ((2 ^ j) ^ s / l ^ (2 * (k + 1)))

lemma Natural.le_of_ne {H l r : ℝ} (h : Natural H l x) {W : Forms n} (w : W ∈ within n r) (z : W x ≠ 0) : l ^ 2 ≤ H * (1 + H * (|r| * (1 + H))) := by
  obtain ⟨a, b, c⟩ := size_parts h.size
  have o := (norm_nonneg _).trans a; have p := norm_pos_iff.2 h.mem.1
  have y : ‖yAt x‖ ≤ H := le_trans (le_add_of_nonneg_left (by positivity)) c
  have s : Newton.rho x ≤ |r| * (1 + H) := (not_lt.1 (mt (w x h.mem) z)).trans (by gcongr; exact le_abs_self r)
  refine h.far.trans ?_; gcongr
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => le_trans ?_ (mul_le_mul b s (norm_nonneg _) o)
  rw [le_inv_mul_iff₀' p, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    simpa [mul_comm] using norm_le_pi_norm (fun a : Fin n × Fin n => x.2.1 a.1 * βC a.2 x) (i, j)

lemma HasDecayingDerivatives.tails {T} {W : κ → Forms (k + 2)} (f : HasDecayingDerivatives q s fun R i => T R (W i)) (m : T ∈ spreads _) {r} (w : ∀ i, W i ∈ within _ r) :
    Tails q s fun j i => T (2 ^ j) (W i) := by
  obtain ⟨ρ, h⟩ := m |r|
  have one (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have h (j i) := h _ (one j) _ (within_mono ((le_abs_self r).trans (le_mul_of_one_le_right (abs_nonneg r) (one j))) (w i))
  refine ⟨⟨ρ, h⟩, fun D d L H => ?_⟩
  obtain ⟨C, c0, c⟩ := (f D d L (H * (1 + H * (|ρ| * (1 + H))))).exists_nonneg
  refine ⟨C, fun j i l x o nat => ?_⟩
  by_cases z : naturalDerivativeProd l D (T (2 ^ j) (W i)) x = 0
  · rw [z, map_zero, norm_zero]; positivity
  obtain ⟨b, a⟩ := exists_adapted nat.mem
  have := (norm_nonneg _).trans (size_parts nat.size).1
  have e := nat.le_of_ne (diffOps_within (list_prod_mem (List.forall_mem_map.2 fun _ _ => wd_mem_diffOps _ _)) _ (h j i)) z
  rw [abs_mul, abs_of_pos (a := (2 : ℝ) ^ j) (by positivity)] at e
  exact (isBigOWith_top.1 c (i, ⟨l, 2 ^ j, x, 0, b, nat.mono (le_mul_of_one_le_right this (le_add_of_nonneg_right (by positivity))), a,
    by rw [norm_zero]; positivity, o, one j, by nlinarith [one j]⟩)).trans_eq (congrArg _ (Real.norm_of_nonneg (by dsimp only; positivity)))

structure Closes (q : ℕ) (u : ℝ) (ω : ℕ → κ → Forms (k + 2)) : Prop where
  step : Tails q (u - 1) fun j i => ω (j + 1) i - ω j i
  d₁ : Tails q (u - 1) fun j i => d₁ (ω j i)
  d₂ : Tails q (u - 1) fun j i => d₂ (ω j i)
  dd : Tails q (u - 1) fun j i => Newton.d₁ (Newton.d₂ (ω j i))
  fibre : Tails q (u - 2) fun j i => dyWedgeOperator false (dyWedgeOperator true (Newton.d₁ (Newton.d₂ (ω j i))))

attribute [local irreducible] Newton.P Newton.S in
theorem closes (k q : ℕ) (o : 0 ≤ t) (h : t < u) : ∃ π : SmoothingParameters, ∀ (κ : Type) (W : κ → Forms (k + 2)) r, W ∈ tame (xi t) κ → (∀ i, Capelli.Slides (W i)) →
    (∀ i, IsDegree (2 * k + 2) (W i)) → (∀ i, W i ∈ within _ r) → Closes q u fun j i => π.omega j (W i) := by
  obtain ⟨v, tv, vu⟩ := exists_between h
  refine (exists_smoothing_hasDecayingDerivatives k q (sub_pos.2 vu)).imp fun π p κ W r m s g w => ?_
  obtain ⟨a, b⟩ := source_order m s g
  have p₁ : Sharp v (-2) fun R i => P R (d₁ (W i)) := In.sharp (V := fun i => d₁ (W i)) (T := P) a soft_P o tv
  have p₂ : Sharp v (-2) fun R i => P R (d₂ (W i)) := In.sharp (V := fun i => d₂ (W i)) (T := P) b soft_P o tv
  have f₁ := p κ v _ _ _ p₁ (fun R i => (g i).d₁.P R) (u - 1) (by push_cast; ring)
  have f₂ := p κ v _ _ _ p₂ (fun R i => (g i).d₂.P R) (u - 1) (by push_cast; ring)
  have sp {B : FormOperator (k + 2)} (b : B ∈ diffOps _) := mul_mem π.spreads.2 (diff_spreads b)
  have dd (j : ℕ) (V : Forms (k + 2)) : d₁ (d₂ (π.omega j V)) = π.Psi (2 ^ j) (P (2 ^ j) (d₁ (d₂ V))) := by
    have : (d₁ * (d₂ * π.omega j) : FormOperator (k + 2)) = π.Psi (2 ^ j) * (P (2 ^ j) * (d₁ * d₂)) := by
      rw [π.d₂_omega, SmoothingParameters.Psi, (d₁_smoother ..).left_comm, (d₁_P _).left_comm]
    simpa only [Module.End.mul_apply] using congr($this V)
  have last {B : FormOperator (k + 2)} (b : B ∈ diffOps _) {s} (f : HasDecayingDerivatives q s fun R i => (1 : FormOperator (k + 2)) (π.Psi (1 * R) (P R (B (W i))))) :
      Tails q s fun j i => π.Psi (2 ^ j) (P (2 ^ j) (B (W i))) := HasDecayingDerivatives.tails (W := W) (T := (fun R => π.Psi R * P R) * fun _ => B) (by simpa using f) (sp b) w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have z := (p κ v (-1) (2 * k + 2) _ (((b.sharp (d := 0) soft_S o tv).op deg_d₁).add (((a.op (j := 3) deg_d₂).sharp soft_S o tv).add
      ((a.sharp (d := 0) soft_S o tv).op deg_d₂.neg))) (fun R i x s h => by
        simp [((g i).d₂.S R).d₁ x s h, (g i).d₁.d₂.S R x s h, ((g i).d₁.S R).d₂ x s h]) (u - 1) (by push_cast; ring) 1 (by simp) 2 one_le_two).1
    have f₃ := p κ v (-3) _ _ (p₁.op deg_d₂) (fun R i => ((g i).d₁.P R).d₂) (u - 1) (by push_cast; ring) 1 (by simp)
    have f₁ := f₁ d₂ (by simp); have f₂ := f₂ d₁ (by simp)
    simp only [← LinearMap.sub_apply, π.omega_succ]
    refine HasDecayingDerivatives.tails ?_ π.spreads.1 w
    convert z.add ((((f₂ 1 le_rfl).2.sub (f₂ 2 one_le_two).2).add ((f₃ 1 le_rfl).2.sub (f₃ 2 one_le_two).2)).sub
      ((f₁ 1 le_rfl).2.sub (f₁ 2 one_le_two).2)) using 3
    simp [SmoothingParameters.inc, SmoothingParameters.bridge, sub_eq_add_neg]
  · simp only [← Module.End.mul_apply d₁, π.d₁_omega]; exact last (ops_le d₁_mem) (f₁ 1 (by simp) 1 le_rfl).1
  · simp only [← Module.End.mul_apply d₂, π.d₂_omega]; exact last (ops_le d₂_mem) (f₂ 1 (by simp) 1 le_rfl).1
  · simp only [dd]
    exact last (ops_le (mul_mem d₁_mem d₂_mem)) (p κ v (-3) _ _ ((b.op (j := 3) deg_d₁).sharp soft_P o tv) (fun R i => (g i).d₂.d₁.P R) _
      (by push_cast; ring) 1 (by simp) 1 le_rfl).1
  have dy (e : Bool) : (dyWedgeOperator e : FormOperator (k + 2)) = mul (detCoef.bar e) * keep (true, e) :=
    FormOperator.ext fun W x _ => by simp [dyWedgeOperator, wedgeOp_apply, keep, clOp_apply, clAt, cl, kept, smul_sum, mul_smul, -Fintype.sum_sum_type]
  have det (e : Bool) := (actsWithDegree_times_of_mem_steady (n := k + 2) (steady_base isBase_detCoef)).mul e
  have mem (e : Bool) : dyWedgeOperator e ∈ ops (k + 2) := dy e ▸ mul_mem (det e).mem (deg_cov e none).mem
  have deg {K} {V : Forms (k + 2)} (g : IsDegree K V) (e) : IsDegree (K + 1) (dyWedgeOperator e V) := fun x s h => by
    rw [dyWedgeOperator, wedgeOp_apply, Finset.sum_apply]
    refine sum_eq_zero fun b _ => ?_
    by_cases y : idx e b ∈ s
    · simp [ExteriorFockSpace.wedge_apply, g x (s.erase (idx e b)) (by have := card_erase_add_one y; omega)]
    · simp [ExteriorFockSpace.wedge_apply, y]
  have six : In (xi t) 6 ((dyWedgeOperator false * dyWedgeOperator true * (d₁ * d₂) : FormOperator (k + 2)) • W) := by
    convert ((many (j := 2) (d := 2 * k + 4) (tame_op m (mul_mem d₁_mem d₂_mem)) (fun i x s h => (g i).d₂.d₁ x s (by omega)) (by omega)).leaf
      fun i => (Fine.dd.leaf 0 _ (isLeafForm_iff.1 (s i).leaf)).2).op (j := 6) ((det false).mul (w := 0) (det true)) using 1
    have c : Commute (mul (detCoef.bar true)) (keep (true, false) : FormOperator (k + 2)) := mul_wedgeOp ..
    rw [dy, dy, c.symm.mul_mul_mul_comm]; rfl
  convert last (ops_le (mul_mem (mul_mem (mem false) (mem true)) (mul_mem d₁_mem d₂_mem))) (p κ v (-6) _ _ (six.sharp soft_P o tv)
    (fun R i => (deg (deg (g i).d₂.d₁ true) false).P R) (u - 2) (by push_cast; ring) 1 (by simp) 1 le_rfl).1 using 3 with j i
  rw [dd]; exact congr($((((Fine.smoother ..).1.dy).mul_right (Fine.newton (2 ^ j)).1.dy).eq) (d₁ (d₂ (W i))))

end FormsAsCovers.Infinity.Tail
