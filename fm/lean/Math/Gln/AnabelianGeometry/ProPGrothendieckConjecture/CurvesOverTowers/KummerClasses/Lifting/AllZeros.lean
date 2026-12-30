import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Lifting.RootsOfAllOrders

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt Topology
open scoped Pointwise
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {t b b₀ : X.Ω} {V : X.ValuationRings} {ρ ρ₀ : Qb p} {g : X.Au} {η : ℕ → Qb p} {e e₀ : X.Au → ℤ_[p]} {f : X.Au → ℤ_[l]} {τ : ℕ → X.Ω}
theorem not_smul_mem_of_norm_radius_lt_norm_sub {d d' : SheetWithZero l X} (o : IsZeroSheetForClasses A η e f d) (o' : IsZeroSheetForClasses A η e f d') {a a' : Qb p} (q : d.τ 1 = t - X.c a) (q' : d'.τ 1 = t - X.c a') (h : ‖d.ρ‖ < ‖a - a'‖) (h' : ‖d'.ρ‖ < ‖a - a'‖)
    {s} (j : s ∈ A.J) {W} (w : W ∈ d.P) (w' : s • W ∈ d'.P) : False := by
  obtain ⟨v, m, k⟩ := smul_mem_PP_of_mem_Fx_insert_Cs (l1_le o.2.2.2.1.1.2.1 j) w.1
  obtain ⟨-, m', k'⟩ := w'.1
  rw [o.2.2.2.1.1.2.2.1, mem_closedBall_zero_iff] at k
  rw [o'.2.2.2.1.1.2.2.1, mem_closedBall_zero_iff] at k'
  have := IsUltrametricDist.norm_add_le_max (X.ev (s • W) (d'.τ 1)) (-X.ev (s • W) (d.τ 1))
  rw [norm_neg, ← sub_eq_add_neg, ← place_ev_sub v m' m, show d'.τ 1 - d.τ 1 = X.c (a - a') by rw [q, q', map_sub]; ring, placeValue_const v] at this
  exact this.not_gt (max_lt (k'.trans_lt h') (k.trans_lt h))
theorem k1_ev (C : ℝ) {ε : ℝ} (o : 0 < ε) : ∀ᶠ v in atTop, ‖(p ^ v : ℤ_[p])‖ * C < ε :=
  (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (R := ℤ_[p]) (x := p) (by rw [norm_p]; exact inv_lt_one_of_one_lt₀ k1_p1)).norm.mul_const C) :
    Tendsto (fun v => ‖(p ^ v : ℤ_[p])‖ * C) atTop (𝓝 0)).eventually_lt_const o
theorem k1_t0 : Tendsto (fun v => (p ^ v : ℤ_[p])) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
  ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_p]; exact inv_lt_one_of_one_lt₀ k1_p1), .of_forall fun v => pow_ne_zero v (NeZero.ne _)⟩
variable (l2 : L2) (hn : HenselSimpleZeros) (hp : p ≠ 2) (hτ : k1_R τ)
include l2 hn hp hτ
theorem k1_f0 {c : ℤ_[p]ˣ} {φ ψ cl} (h : A.Lo (τ 1) V ρ b e 0 φ) (h0 : A.Lo (τ 1) V ρ b e₀ c ψ) (hf : A.IsKummerClassOnSheet (τ 1) V ρ b η f cl fun _ _ w => ‖w - 1‖ < 1) (a0 : φ 1 ≠ 0) (n : ℕ)
    (tv : FixesParameterAndClasses A (τ 1) V g) (gV : g • V = V) (gz : g ∈ k1_H X) : ∀ᶠ v in atTop, ∃ Φ z, IsZeroSheetForClasses A η (e + (p ^ v : ℤ_[p]) • e₀) f ⟨τ, b, V, ρ, p ^ v * c, cl, Φ, z⟩ ∧ k1_N (X.res g) c n v (φ 1) z (ser Φ z) := by
  have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1.2.2.2.1.1
  have p1 := k1_p1 (p := p)
  have a1 := norm_pos_iff.2 a0
  obtain ⟨M, k⟩ := (hn p hp φ ψ _ r0 h.1 h0.1).2.1 c a0
  filter_upwards [k1_t0.eventually k, k1_ev (p := p) (M * p ^ (n + 1)) one_pos, k1_ev (p := p) ‖ψ 1‖ a1, k1_ev (p := p) 1 (show 0 < ‖φ 1‖ * (p * ‖ρ‖) ^ 2 * ‖φ 1‖ by positivity)] with v ⟨z, z1, z2, z3, z4⟩ e1 e2 e3
  have L := (l2 p X hp A _ _ _ _ _ _ _ h).2.1 (p ^ v) _ _ _ h0
  rw [zero_add] at L
  have nv : ‖(p ^ v : ℤ_[p])‖ * p ^ v = 1 := by rw [norm_pow, norm_p, inv_pow, inv_mul_cancel₀ (by positivity)]
  have es {x : ℝ} (o : x ≤ M * ‖(p ^ v : ℤ_[p])‖ ^ 2) : x * p ^ (v + n + 1) ≤ 1 :=
    calc _ ≤ M * ‖(p ^ v : ℤ_[p])‖ ^ 2 * p ^ (v + n + 1) := by gcongr
      _ = ‖(p ^ v : ℤ_[p])‖ * (M * p ^ (n + 1)) * (‖(p ^ v : ℤ_[p])‖ * p ^ v) := by ring
      _ ≤ 1 := by rw [nv, mul_one]; exact e1.le
  have n1 : ‖(φ + zC p (p ^ v) • ψ) 1‖ = ‖φ 1‖ := by
    rw [← k1_nz, ← norm_mul] at e2
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e2.ne').trans (max_eq_left e2.le)
  generalize φ + zC p (p ^ v) • ψ = Φ at *
  have N := (l2 p X hp A _ _ _ _ _ _ _ L).2.2.2.1 g tv.1
  rw [tv.2.2.1, gV, chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 gz).2], tv.2.2.2 _ L.2.2.1, Units.val_one, one_smul] at N
  have F k : X.res g • Φ k = Φ k := (congrFun ((l2 p X hp A _ _ _ _ _ _ _ L).1 _ _ _ _ N).2 k).symm
  have Z : X.res g • z = z := (eq_of_ser_eq_of_norm_eq (k1_th L.1 r0.le) z1 (norm_padicAbsGalois_smul _ _) (by
    rw [th, Nat.cast_one, one_mul, n1]
    refine lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_ e3) a1.le
    rw [mul_one, ← norm_mul, eq_inv_of_mul_eq_one_left nv, eq_inv_of_mul_eq_one_left (norm_mul_pow_eq_one_of_norm_add_unit_le (es z3))]) (by
    rw [← k1_sr (k1_th L.1 r0.le) z1 fun k => by rw [th, padicComplex_galois_smul_mul₂, F, padicAbsGalois_smul_def, map_natCast], eq_neg_of_add_eq_zero_right z2.2.1, ← map_neg, k1_sz])).symm
  exact ⟨Φ, z, ⟨hτ.1, hτ.2, L, hf, z1, z2⟩, Z, by rw [k1_sr L.1 z1 F, Z], norm_ser_le_inv L.1 z1, es z3, es z4⟩
theorem k1_fam (l1 : L1) (z : IsCompatibleRootsOfUnity₃ l η) (sh : A.IsDiscSheet₂ (τ 1) V ρ b) (hf : A.IsPadicClass l f) {c : ℤ_[p]ˣ} {ψ a k} (h0 : A.Lo (τ 1) V ρ₀ b₀ e₀ c ψ) (av : A.HasValueAtPlace₅ (τ 1) V e a) (gd : Gd A e (τ 1) V k) (n : ℕ)
    (tv : FixesParameterAndClasses A (τ 1) V g) (gV : g • V = V) (gz : g ∈ k1_H X) : ∃ (T : Fin (k + 1) → ℕ → X.Ω) (W : Fin (k + 1) → X.ValuationRings) (cl : Fin (k + 1) → ℤ_[l]), T 0 = τ ∧ W 0 = V ∧ (∀ j ≠ 0, cl j = 0) ∧
      ∀ᶠ v in atTop, ∃ d : Fin (k + 1) → SheetWithZero l X, IsNonconjugateZeroFamily A η (e + (p ^ v : ℤ_[p]) • e₀) f d ∧ ∀ j, (d j).τ = T j ∧ (d j).V = W j ∧ (d j).cl = cl j ∧
        (j = 0 → (d j).c = p ^ v * c ∧ k1_N (X.res g) c n v a (d j).z (ser (d j).φ (d j).z)) := by
  obtain ⟨⟨_, a0, _, _, _, h', rfl⟩, x, r, W, B, G⟩ := gd
  obtain ⟨_, _, φ, h, rfl⟩ := av
  obtain ⟨-, rfl⟩ := (l2 p X hp A _ _ _ _ _ _ _ h).1 _ _ _ _ h'
  have S m : A.IsDiscSheet₂ (τ 1) V ((p ^ 2) ^ m * ρ) b := by
    induction m with
    | zero => simpa using sh
    | succ m ih => rw [pow_succ', mul_assoc]; exact (l1 p X hp A _ _ _ _ ih).1.1
  have tz : Tendsto (fun m => ‖(p ^ 2 * ((p ^ 2) ^ m * ρ) : Qb p)‖) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, norm_zero] using (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p ^ 2 : Qb p)) (by
      rw [norm_pow, norm_prime_padicAlgClosure]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ k1_p1) two_ne_zero)).mul_const ρ).const_mul (p ^ 2 : Qb p)).norm
  obtain ⟨m, sm⟩ := (eventually_all.2 fun j => tz.eventually_lt_const ((norm_nonneg _).trans_lt (G j).2.2.1)).exists
  have al := (l1 p X hp A _ _ _ _ (S m)).1
  generalize (p ^ 2 * ((p ^ 2) ^ m * ρ) : Qb p) = ρ₁ at sm al
  obtain ⟨_, _, k1⟩ := al.2 e h.2.2.1
  obtain ⟨rfl, rfl⟩ := (l2 p X hp A _ _ _ _ _ _ _ h).1 _ _ _ _ k1
  obtain ⟨_, _, k0⟩ := al.2 e₀ h0.2.2.1
  obtain ⟨rfl, rfl⟩ := (l2 p X hp A _ _ _ _ _ _ _ h0).1 _ _ _ _ k0
  obtain ⟨cl, kf⟩ := l1_ex hp z al.1 hf
  choose T T1 T2 using fun j => exists_root_system_apply_one_eq (τ 1 - X.c (x j))
  refine ⟨Fin.cons τ T, Fin.cons V W, Fin.cons cl 0, rfl, rfl, Fin.cases (fun o => (o rfl).elim) fun _ _ => rfl, ?_⟩
  have E j : ∀ᶠ v in atTop, ∃ Φ z, IsZeroSheetForClasses A η (e + (p ^ v : ℤ_[p]) • e₀) f ⟨T j, B j, W j, r j, 0, 0, Φ, z⟩ := by
    obtain ⟨w, al, -, -, φ, y, L, y1, y2⟩ := G j
    rw [← T2] at al L
    have pl := al.1.2.2.2.1.2.1.1.1
    obtain ⟨c', ψ, L'⟩ := al.2 e₀ h0.2.2.1
    obtain rfl := (l1_z X.ep L'.2).1.2 (k1_Z0 h0.2.2.1 pl w)
    obtain ⟨c', Lf⟩ := l1_ex hp z al.1 hf
    obtain rfl := (l1_z z Lf).1.2 (k1_Z0 hf pl w)
    filter_upwards [(k1_t0.mono_right nhdsWithin_le_nhds).eventually ((hn p hp φ ψ _ (norm_pos_iff.2 al.1.2.2.2.1.1) L.1 L'.1).1 y y1 y2)] with v ⟨y', u1, u2⟩
    exact ⟨_, y', (T1 j).1, (T1 j).2, by simpa only [mul_zero, add_zero] using (l2 p X hp A _ _ _ _ _ _ _ L).2.1 (p ^ v) _ _ _ L', Lf, u1.trans_le y1, u2⟩
  filter_upwards [eventually_all.2 E, k1_f0 l2 hn hp hτ k1 k0 kf a0 n tv gV gz] with v E ⟨Φ₀, z₀, o₀, N⟩
  choose Φ y o using E
  have t0 : τ 1 = τ 1 - X.c 0 := by simp
  refine ⟨Fin.cons ⟨τ, b, V, ρ₁, p ^ v * c, cl, Φ₀, z₀⟩ fun j => ⟨T j, B j, W j, r j, 0, 0, Φ j, y j⟩, ⟨z, Fin.cases ⟨o₀, Fin.cases (fun _ _ _ _ _ => rfl) fun j s m U u u' => ?_⟩
    fun i => ⟨o i, Fin.cases (fun s m U u u' => ?_) fun j s m U u u' => congrArg _ (by_contra fun ne => ?_)⟩⟩, Fin.cases ⟨rfl, rfl, rfl, fun _ => ⟨rfl, N⟩⟩ fun j => ⟨rfl, rfl, rfl, fun q => (j.succ_ne_zero q).elim⟩⟩
  · exact (not_smul_mem_of_norm_radius_lt_norm_sub o₀ (o j) t0 (T2 j) (by simpa using sm j) (by simpa using (G j).2.2.1) m u u').elim
  · exact (not_smul_mem_of_norm_radius_lt_norm_sub (o i) o₀ (T2 i) t0 (by simpa using (G i).2.2.1) (by simpa using sm i) m u u').elim
  · exact not_smul_mem_of_norm_radius_lt_norm_sub (o i) (o j) (T2 i) (T2 j) ((G i).2.2.2.1 j (Ne.symm ne)) (((G j).2.2.2.1 i ne).trans_eq (norm_sub_rev _ _)) m u u'
end ProPGrothendieck.CurvesOverTowers
