import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.EntryTime

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Real Grand Grand.Entry Grand.Limit Grand.𝔸 Set
open FormsAsCovers.Infinity.Patch (Stencil IsFamily)
open Grand.Chain (box)
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {w : ℝ}

def UnitsTotallyBounded (D : ℕ) (T : (Fin n → 𝔸) → P → ℝ) : Prop :=
  ∀ {X : Type} {u : X → Fin n → 𝔸} {R}, (∀ x, u x ∈ box R (D : ℚ)⁻¹) → ∀ a : ℝ, IsFamily fun x p => a * T (u x) p

structure AtomFamily (c : P → Chain n) (w r : ℝ) (D M : ℕ) where
  Atom : P → Type
  pos {p} : Atom p → Fin n → 𝔸
  age {p} : Atom p → ℝ
  Z : P → ℝ
  mod : ℕ
  T : ℕ → (Fin n → 𝔸) → P → ℝ
  radius_pos : 0 < r
  mod_ne_zero : mod ≠ 0
  dvd : M ∣ mod
  tiny : Tiny c Z
  nonneg (p) : 0 ≤ Z p
  age_pos {p} (a : Atom p) : 0 < age a
  mem {p} (a : Atom p) : finite (pos a) ∈ lattice (Fin n) (D : ℚ)⁻¹
  far {p} (a : Atom p) : r < ‖real (pos a)‖
  apart {p} (a b : Atom p) : ‖real (pos a) - real (pos b)‖ ≤ r → a = b
  sub {p} {a b : Atom p} : a ≠ b → Z p < min (age a) (age b) → ∃ d : Atom p, pos d - (pos a - pos b) ∈ box 0 M ∧ min (age a) (age b) ≤ age d + Z p
  growth : ∃ (m : ℕ) (C : ℝ), ∀ p (s : Finset (Atom p)), ∑ a ∈ s, age a / (1 + ‖real (pos a)‖) ^ m ≤ C * majorant p
  sum {φ : Test (Fin n) ℝ} : (∀ x, φ x ≠ 0 → finite x ∈ lattice (Fin n) (D : ℚ)⁻¹) → (∀ x y, x - y ∈ box 0 mod → φ x = φ y) →
    Tiny c fun p => half (c p) w φ - φ 0 * cutTime (c p) w - ∑' a : Atom p, φ (pos a) * age a
  probes (k) : UnitsTotallyBounded D (T k)
  upper (k : ℕ) {p} (a : Atom p) : (k + 1) * Z p < age a → T k (pos a) p ≤ cutTime (c p) w - age a + (k + 1) * Z p
  lower (k : ℕ) {p v ρ} : finite v ∈ lattice (Fin n) (D : ℚ)⁻¹ → r < ‖real v‖ → 0 ≤ ρ → (∀ a : Atom p, pos a - v ∈ box (r / 2 ^ k) M → age a ≤ ρ) →
    cutTime (c p) w - ρ - (k + 1) * Z p ≤ T k v p
  flat : ∃ ε > 0, ∃ F, UnitsTotallyBounded D F ∧ ∀ R, ∃ Z, Tiny c Z ∧ ∀ p (a : Atom p), Z p < age a → ∀ v ∈ box R (D : ℚ)⁻¹, v - pos a ∈ box ε mod →
    F v p ≤ cutTime (c p) w - age a + Z p ∧ (v = pos a → cutTime (c p) w - age a - Z p ≤ F v p)

theorem green_test_function_inv_smul_spec (h : HasUnits c) {j : ℕ} (S : Stencil j) (f) (D k : ℕ) [NeZero D] [NeZero k] :
    UnitsTotallyBounded D fun v p => (c p).G (probe S f ((k : ℚ)⁻¹ • v)) := by
  intro X u R m a
  convert IsFamily.sum .univ fun i => (h.bumps (a * S.c i) f 1 1 (fun _ : X => 0) (R := 0) (by simp)).add
    (h.bumps (-(a * S.c i)) f 1 (D * k) (fun x => S.m i • (k : ℚ)⁻¹ • u x) (R := ‖(S.m i : ℝ)‖ * (‖(((k : ℚ)⁻¹ : ℚ) : ℝ)‖ * R)) fun x => ⟨?_, ?_⟩) using 3
  · simp only [probe, gap_eq, map_sum, map_smul, map_sub, smul_eq_mul, Finset.mul_sum]
    congr! 1; ring
  · rw [map_zsmul, finite_qsmul]
    exact zsmul_mem (by simpa using smul_mem_lattice (k : ℚ)⁻¹ (m x).2) _
  · grw [map_zsmul, norm_zsmul ℝ, real_qsmul, norm_smul, (m x).1]

theorem smul_mem_box {k : ℕ} [NeZero k] {R : ℝ} {q : ℚ} {x : Fin n → 𝔸} : (k : ℚ) • x ∈ box R q ↔ x ∈ box (R / k) ((k : ℚ)⁻¹ * q) := by
  simp only [box, mem_ofPred_eq, real_qsmul, finite_qsmul, norm_smul, Rat.cast_natCast, norm_natCast, smul_mem_lattice_iff (NeZero.ne (k : ℚ)),
    le_div_iff₀' (Nat.cast_pos.2 (NeZero.pos k) : (0 : ℝ) < k)]

section
variable {c : Chain n} {D L j : ℕ} [NeZero D] {ρ τ δ : ℝ} {a b : atomsOf c D} {u : Fin n → 𝔸}

theorem eq_of_early (hρ : 0 < ρ) (g : IsLargeOrder c) (l : τ + (D + 1) * fibre c D < stopTime c ρ) (ha : a ≠ 0 → (atomsOf c D).time a ≤ τ)
    (hb : b ≠ 0 → (atomsOf c D).time b ≤ τ) (r : ‖real (site a - site b)‖ ≤ ρ / D) : a = b := by
  by_contra z
  linarith [stopTime_le_time hρ g (sub_ne_zero.2 z) (by simpa using r), Atoms.time_sub_le _ ha hb z, z_le_fibre c D]

theorem vacant_of_near (hρ : 0 < ρ) (g : IsLargeOrder c) (z : a ≠ 0) (l : (atomsOf c D).time a + (D + 1) * fibre c D < stopTime c ρ)
    (r : δ + ‖real (u - site a)‖ ≤ ρ / D) (q) : Vacant D c ((atomsOf c D).time a) δ q u := fun b _ near => by
  have := fun h => eq_of_early (a := b) (b := a) hρ g l h (fun _ => le_rfl) (by grw [← sub_add_sub_cancel _ u, map_add, norm_add_le, near, r])
  grind

theorem Vacant.alone {k : ℕ} (V : Vacant D c (τ + fibre c D) (ρ / D / 2 ^ k) (L : ℚ)⁻¹ u) (hρ : 0 < ρ) (g : IsLargeOrder c) {S : Stencil j}
    (d : ∀ i, S.m i ∣ L) (d' : L ∣ D) (m : finite u ∈ lattice (Fin n) (D : ℚ)⁻¹) (l : τ + (D + 1 + k) * fibre c D ≤ stopTime c ρ) :
    Alone D c S ρ τ (ρ / D / 2 ^ k / 2) u := by
  have o : (1 : ℝ) ≤ D := mod_cast NeZero.one_le
  have f := fibre_nonneg c D
  have le : ρ / D / 2 ^ k ≤ ρ := (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans (div_le_self hρ.le o)
  have hδ : 0 < ρ / D / 2 ^ k / 2 := by positivity
  have l' : τ + fibre c D ≤ stopTime c ρ := by grw [← l, ← o]; nlinarith [k.cast_nonneg (α := ℝ)]
  refine ⟨g, hδ, by linarith, by linarith, ((le_cap hδ).1 (le_trans ?_ (stopTime_sub_le_cap (w := ρ) hδ (by linarith)))).2, m, fun i =>
    (V.mono (by grw [chain_zp_le_fibre]) (by linarith)).zsmul hρ g (by grw [chain_zp_le_fibre, l']) (d i) d' m⟩
  have := c.z_nonneg
  grw [show ρ / (ρ / D / 2 ^ k / 2) = D * 2 ^ (k + 1) by field_simp; ring, log_mul (by positivity) (by positivity), log_pow,
    log_le_self D.cast_nonneg, log_le_sub_one_of_pos two_pos, ← l, ← z_le_fibre]
  push_cast; linarith

end

theorem exists_atomFamily [HasField n] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) :
    ∃ ρ : ℝ, ∀ (D M : ℕ) [NeZero D] [NeZero M], Nonempty (AtomFamily c w (ρ / D) D M) := by
  obtain ⟨ρ, hρ, cut⟩ := (isCut (dim_ne_zero c) hw).le_stop
  obtain ⟨S, hS⟩ := exists_isPower (n + n + 2 + 1)
  obtain ⟨S', hS'⟩ := exists_isPower (n + n + 2 + 1 + 1)
  obtain ⟨L, _, d, d'⟩ : ∃ L : ℕ, NeZero L ∧ (∀ i, S.m i ∣ L) ∧ ∀ i, S'.m i ∣ L :=
    ⟨((∏ i, S.m i) * ∏ i, S'.m i).natAbs, ⟨by simp [Finset.prod_eq_zero_iff, Stencil.ne_zero]⟩,
      fun i => Int.dvd_natAbs.2 ((Finset.dvd_prod_of_mem _ (by simp)).mul_right _), fun i => Int.dvd_natAbs.2 ((Finset.dvd_prod_of_mem _ (by simp)).mul_left _)⟩
  refine ⟨ρ, fun D M _ _ => ?_⟩
  obtain ⟨k, _, ek⟩ : ∃ k, NeZero k ∧ k = M * L := ⟨_, inferInstance, rfl⟩
  have dL : L ∣ D * k := ek ▸ (dvd_mul_left ..).mul_left _
  have zk := NeZero.ne (k : ℚ)
  have ok : (1 : ℝ) ≤ k := mod_cast NeZero.one_le
  have oD : (1 : ℝ) ≤ D := mod_cast NeZero.one_le
  have o : (1 : ℝ) ≤ (D * k : ℕ) := mod_cast NeZero.one_le
  have g := isGauged h
  have F (p : P) := fibre_nonneg (c p) (D * k)
  obtain ⟨C₁, _, low⟩ := exists_le_time (D := D * k) S (by simp) n
  obtain ⟨C₂, _, up⟩ := exists_time_le (D := D * k) S zero_le_one
  obtain ⟨t, ht⟩ : ∃ t : P → ℝ, ∀ p, t p + ((D * k : ℕ) + 1) * fibre (c p) (D * k) = cutTime (c p) w := ⟨_, fun _ => sub_add_cancel ..⟩
  have stop (p : P) := (ht p).trans_le (cut _)
  have le (p : P) : t p ≤ cutTime (c p) w := by nlinarith [ht p, F p]
  have len {x : Fin n → 𝔸} (l : ‖real ((k : ℚ) • x)‖ ≤ ρ / D) : ‖real x‖ ≤ ρ / (D * k : ℕ) := by
    rwa [real_qsmul, norm_smul, Rat.cast_natCast, norm_natCast, ← le_div_iff₀' (by positivity), div_div, ← Nat.cast_mul] at l
  have alone {j} {S : Stencil j} (d : ∀ i, S.m i ∣ L) {p} {a : atomsOf (c p) (D * k)} (e : a ≠ 0 ∧ Atoms.time _ a < t p) (j : ℕ) {u}
      (m : finite u ∈ lattice (Fin n) (D * k : ℕ)⁻¹) (r : ρ / (D * k : ℕ) / 2 ^ j + ‖real (u - site a)‖ ≤ ρ / (D * k : ℕ))
      (l : j * fibre (c p) (D * k) ≤ t p - Atoms.time _ a) :
      Alone (D * k) (c p) S ρ (Atoms.time _ a - fibre (c p) (D * k)) (ρ / (D * k : ℕ) / 2 ^ j / 2) u :=
    ((vacant_of_near hρ (g p) e.1 (by linarith [stop p]) r _).mono (by simp) le_rfl).alone hρ (g p) d dL m (by linarith [stop p, F p])
  refine ⟨⟨fun p => {a : atomsOf (c p) (D * k) // a ≠ 0 ∧ Atoms.time _ a < t p}, fun a => (k : ℚ) • site a.1, fun {p} a => t p - Atoms.time _ a.1,
    fun p => ((D * k : ℕ) + 2 + C₁ + C₂) * fibre (c p) (D * k), k, fun j v p => (c p).G (probe S (round _ (ρ / (D * k : ℕ) / 2 ^ j / 2)) ((k : ℚ)⁻¹ • v)),
    by positivity, NeZero.ne k, ⟨L, ek⟩, (Tiny.fibre (NeZero.ne _)).mul _, fun p => mul_nonneg (by positivity) (F p), fun a => sub_pos.2 a.2.2,
    fun a => by simpa [finite_qsmul, zk] using smul_mem_lattice k (site_mem a.1), fun {p} a => lt_of_not_ge fun l => a.2.1 ?_,
    fun {p} a b l => Subtype.ext ?_, fun {p a b} z l => ?_, ?_, fun {φ} s per => ?_, fun _ => green_test_function_inv_smul_spec h S _ D k, fun j p a l => ?_, fun j p v σ m far hσ H => ?_, ?_⟩⟩
  · exact eq_of_early hρ (g p) (τ := Atoms.time _ a.1) (by linarith [stop p, a.2.2]) (fun _ => le_rfl) (by simp) (by simpa using len l)
  · exact eq_of_early hρ (g p) (τ := max (Atoms.time _ a.1) (Atoms.time _ b.1)) (by linarith [stop p, max_lt a.2.2 b.2.2]) (by simp) (by simp)
      (len (by rwa [smul_sub, map_sub]))
  · have T := Atoms.time_sub_le (atomsOf (c p) (D * k)) (fun _ => le_max_left ..) (fun _ => le_max_right ..) (Subtype.coe_ne_coe.2 z)
    have : (c p).z ≤ ((D * k : ℕ) + 2 + C₁ + C₂) * fibre (c p) (D * k) := (z_le_fibre ..).trans (le_mul_of_one_le_left (F p) (by linarith))
    rw [min_sub_sub_left] at l ⊢
    refine ⟨⟨a.1 - b.1, sub_ne_zero.2 (Subtype.coe_ne_coe.2 z), by linarith⟩, ⟨by simp [real_qsmul, smul_sub], lattice_le_of_dvd ⟨L, ek⟩ ?_⟩, by
      dsimp only; linarith⟩
    rw [← smul_sub, ← smul_sub, finite_qsmul]
    simpa [site, Window.point] using! smul_mem_lattice k ((Window.inCell_lift ((atomsOf _ _).addr (a.1 - b.1)).2).sub_mem (y' := finite (site a.1) - finite (site b.1))
      (by rw [map_sub]; exact (Window.inCell_lift _).sub (Window.inCell_lift _)))
  · obtain ⟨j, K, -, G⟩ := exists_gauged h
    obtain ⟨m, C, H⟩ := exists_growth (n := n) hρ (.of (D * k) 1) j
    refine ⟨m, C * K, fun p s => ?_⟩
    grw [mul_assoc, ← H (G p) (((le p).trans (cut _)).trans (stop_atomsOf _ (D * k)).ge) (s.map (.subtype _)), Finset.sum_map]
    refine Finset.sum_le_sum fun a _ => div_le_div₀ (Atoms.age_nonneg ..) (by simp [Atoms.age, a.2.1]) (by positivity) ?_
    grw [real_qsmul, norm_smul, Rat.cast_natCast, Real.norm_natCast, ← ok, one_mul]; rfl
  · obtain ⟨C, -, H⟩ := exists_upto_sub hρ (fits_shrink (D := D) (M := k) ⟨s _, fun r m => per _ _ ⟨by simp [r], by simpa⟩⟩ dvd_rfl)
    have Z : Tiny c fun p => cutTime (c p) w - t p := ((Tiny.fibre (NeZero.ne (D * k))).mul _).congr fun p => eq_sub_of_add_eq' (ht p)
    refine (((((Z.add tiny_z).mul C).of_le fun p => H (g p) (le p) (cut _)).sub (tiny_half_shrink h f hw zk φ)).sub (Z.mul (φ 0))).congr fun p => ?_
    rw [sum, ← tsum_subtype_eq_of_support_subset (s := {a | a ≠ 0 ∧ Atoms.time _ a < t p}) fun a m => by
      have := right_ne_zero_of_mul m; unfold Atoms.age at this; exact ⟨by grind only, by grind only [= max_def]⟩]
    simp only [Chain.shrink_apply zk, smul_zero, half, cutRadius]
    rw [tsum_congr (g := fun a => φ ((k : ℚ) • site a.1) * (t p - Atoms.time _ a.1)) fun a => by simp [Atoms.age, a.2.1, a.2.2.le, site]]
    simp only [Set.Elem, mem_ofPred_eq]; ring!
  · have := mul_nonneg j.cast_nonneg (F p)
    have key : ((D * k : ℕ) + C₂ + j) * fibre (c p) (D * k) ≤ (j + 1) * (((D * k : ℕ) + 2 + C₁ + C₂) * fibre (c p) (D * k)) := by nlinarith [F p]
    have := up (alone d a.2 j (site_mem a.1) (by simpa using div_le_self (by positivity) (one_le_pow₀ one_le_two)) (by nlinarith [F p])) a.2.1
      (by simp) (a.2.2.trans_le ((le p).trans (cut _)))
    rw [inv_smul_smul₀ zk, highDifference_eq_time]; linarith [ht p, le p, F p]
  · have := mul_nonneg j.cast_nonneg (F p)
    obtain ⟨u, rfl⟩ : ∃ u, (k : ℚ) • u = v := ⟨_, smul_inv_smul₀ zk v⟩
    rw [inv_smul_smul₀ zk, highDifference_eq_time]
    refine le_trans ?_ (low (Vacant.alone (τ := t p - σ - (j + 1) * fibre (c p) (D * k)) (fun a f r => ?_) hρ (g p) d dL
      (by simpa [finite_qsmul, smul_mem_lattice_iff zk] using m) (by linarith [stop p, F p])))
    · nlinarith [ht p, F p]
    have near : (k : ℚ) • site a - (k : ℚ) • u ∈ box (ρ / D / 2 ^ j) M := by
      rw [← smul_sub, smul_mem_box]
      exact ⟨r.trans_eq (by push_cast; ring), by simpa [ek, NeZero.ne M] using f⟩
    have z : a ≠ 0 := by
      rintro rfl
      exact far.not_ge (by simpa [site] using near.1.trans (div_le_self (by positivity) (one_le_pow₀ one_le_two)))
    refine ⟨z, le_of_not_gt fun l => ?_⟩
    have : t p - Atoms.time _ a ≤ σ := H ⟨a, z, by linarith⟩ near
    linarith
  obtain ⟨ψ, ε, hε, H⟩ := exists_flat (δ := ρ / (D * k : ℕ) / 2 ^ 1 / 2) (w := ρ) (D * k) hS hS' (by positivity) (by linarith [div_le_self hρ.le o])
  refine ⟨min ε (ρ / (D * k : ℕ) / 2) * k, by positivity,
    fun v p => 2 * (c p).G (probe S' ψ ((k : ℚ)⁻¹ • v)) - S.time (c p) (ρ / (D * k : ℕ) / 2 ^ 1 / 2) ((k : ℚ)⁻¹ • v), fun m a => ?_, fun R => ?_⟩
  · convert (green_test_function_inv_smul_spec h S' ψ D k m (a * 2)).add (green_test_function_inv_smul_spec h S (round _ (ρ / (D * k : ℕ) / 2 ^ 1 / 2)) D k m (-a)) using 3
    simp only [highDifference_eq_time]; ring
  obtain ⟨C, H⟩ := H (R / k) 1 zero_le_one
  refine ⟨_, (Tiny.fibre (NeZero.ne (D * k))).mul ((D * k : ℕ) + 2 + |C|), fun p a l v m near => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, (k : ℚ) • u = v := ⟨_, smul_inv_smul₀ zk v⟩
  rw [smul_mem_box, ← mul_inv_rev, ← Nat.cast_mul] at m
  rw [← smul_sub, smul_mem_box, inv_mul_cancel₀ zk, mul_div_cancel_right₀ _ (by positivity)] at near
  obtain ⟨r, r'⟩ := le_min_iff.1 near.1
  have := mul_le_mul_of_nonneg_right (le_abs_self C) (F p)
  have := mul_nonneg (D * k).cast_nonneg (F p)
  have al {j} {S : Stencil j} (d : ∀ i, S.m i ∣ L) := alone d a.2 1 m.2 (by linarith) (by rw [Nat.cast_one]; nlinarith [F p, abs_nonneg C])
  obtain ⟨x, y⟩ := H (alone d a.2 1 (site_mem a.1) (by simp; positivity) (by rw [Nat.cast_one]; nlinarith [F p, abs_nonneg C])) a.2.1 (by simp)
    (a.2.2.trans_le ((le p).trans (cut _))) (al d) (al d') m.1 ⟨r, near.2⟩
  simp only [inv_smul_smul₀ zk, smul_right_inj zk]
  exact ⟨by linarith [ht p, F p], fun e => by linarith [y e, ht p]⟩

end FormsAsCovers.Boundary.Half
