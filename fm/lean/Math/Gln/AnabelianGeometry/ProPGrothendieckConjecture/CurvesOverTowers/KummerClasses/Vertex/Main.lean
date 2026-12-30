import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.RadicalTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res PadicInt
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X}
theorem norm_eq_of_algebraMap_eq {a : Qb p} {x : ℂ_[p]} (e : algebraMap _ _ a = x) : ‖a‖ = ‖x‖ := e ▸ (norm_algebraMap' ℂ_[p] a).symm
theorem galois_smul_algebraMap (σ : padicAbsGaloisGroup p) (a : Qb p) : σ • algebraMap _ ℂ_[p] a = algebraMap _ _ (σ a) := padicAbsGalois_smul_coe σ a
theorem max_norm_galois_mul_sub_one {x D : Qb p} (σ : padicAbsGaloisGroup p) (h : ‖D - 1‖ < 1) : max ‖σ x * D - 1‖ ‖D - 1‖ = max ‖x - 1‖ ‖D - 1‖ := by
  rw [← norm_padicAbsGaloisGroup_apply σ (x - 1), map_sub, map_one]
  refine le_antisymm (max_le (norm_mul_sub_one_le_max h) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  simpa [norm_ne_zero_iff.1 ((norm_eq_one_of_norm_sub_one_lt₂ h).trans_ne one_ne_zero)] using norm_div_sub_one_le_max (x := σ x * D) h
theorem cj_inv_mul_eq_self {M : Type} [AddCommGroup M] {𝓕} {e : X.Au → M} (h : A.IsHomExtendedByZero 𝓕 e) {u g : X.Au} (j : u ∈ A.J) (c : cj M g e = e) : cj M (u⁻¹ * g) e = e := funext fun s => by
  refine (congrArg e (by group)).trans ((congrFun c (u * s * u⁻¹)).trans ?_)
  by_cases k : s ∈ A.J
  · have := h.1 _ (mul_mem (mul_mem j k) (inv_mem j)) _ j
    rw [inv_mul_cancel_right, h.1 _ j _ k, add_comm] at this
    exact (add_right_cancel this).symm
  · rw [h.2.1 s k, h.2.1 _ (by rwa [mul_mem_cancel_right (inv_mem j), mul_mem_cancel_left j])]
theorem toZModPow_class_inv_mul_eq_of_dvd {r : ℕ} [Fact r.Prime] {e : X.Au → ℤ_[r]} (h : A.IsPadicClass r e) {u v : X.Au} (j : u ∈ A.J) (k : v ∈ A.J) {a : ℤ_[r]} {m : ℕ} (d : (r : ℤ_[r]) ^ m ∣ e u - (e v - a)) : toZModPow m (e (u⁻¹ * v)) = toZModPow m a := by
  have := h.1 _ j _ (mul_mem (inv_mem j) k)
  rw [mul_inv_cancel_left] at this
  rw [this, pow_dvd_iff_toZModPow_eq_zero₂, show ∀ x y : ℤ_[r], x - (x + y - a) = a - y from fun _ _ => by ring, map_sub] at d
  exact (sub_eq_zero.1 d).symm
theorem ev_radical_div_const {y t F : X.Ω} {W : X.ValuationRings} {N k : ℕ} (N0 : N ≠ 0) (e : y ^ N = t ^ k * F) (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : t ∈ W) (m' : F ∈ W) (a : Qb p) :
    X.c a⁻¹ * y ∈ W ∧ X.ev W (X.c a⁻¹ * y) = X.ev W y / a ∧ X.ev W y ^ N = X.ev W t ^ k * X.ev W F :=
  have i := mem_place_of_pow_mem N0 (e ▸ mul_mem (pow_mem m k) m')
  ⟨mul_mem (c_mem_valuationSubring v _) i, by rw [place_ev_c_mul v _ i, inv_mul_eq_div], by rw [← place_ev_pow v i, e, place_ev_mul v (pow_mem m k) m', place_ev_pow v m]⟩
theorem apply_inv_mul_pow_eq_iff_pow_eq_one {y : X.Ω} {s : X.Au} {a ν : Qb p} (c : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (h : s y = X.c ν * y) (y0 : y ≠ 0) (a0 : a ≠ 0) (n : ℕ) : s ((X.c a⁻¹ * y) ^ n) = (X.c a⁻¹ * y) ^ n ↔ ν ^ n = 1 := by
  rw [map_pow, map_mul, mem_Fx_Cs_iff.1 c, h, mul_left_comm, mul_pow, mul_eq_right₀ (pow_ne_zero _ (mul_ne_zero (by simpa) y0)), ← map_pow, map_eq_one_iff _ X.c.injective]
theorem pow_eq_one_iff_zmod_eq_zero {r : ℕ} [Fact r.Prime] {η : ℕ → Qb p} (z : IsCompatibleRootsOfUnity₃ r η) (m a : ℕ) : η m ^ a = 1 ↔ (a : ZMod (r ^ m)) = 0 := by simpa using compatibleRoot_pow_eq_pow_iff_natCast_eq z m (a := a) (c := 0)
theorem VX_holds : VertexAtZero := by
  intro p _ X hp A l _ η e f d ne zs ⟨τm, _, lo, lr, zn, sz⟩ ω w
  obtain ⟨zp, z1, z0⟩ := isPrimitiveRoot_zeta_one X
  obtain ⟨a1, a2, a3, -⟩ := norm_root_of_unity_sub_one_bounds hp z1 z0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (2 * (X.ζ 1 - 1) ^ p) two_pos
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) two_pos
  have p1 := one_lt_prime_real₃ (p := p)
  have q := inv_prime_lt_one_real (p := p)
  have q0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have ω0 : ω ≠ 0 := fun z => sz.2.2 (by simp [← w, z])
  have T : Tendsto (fun m => ‖algebraMap _ ℂ_[p] (β * γ ^ m) / ω‖) atTop (𝓝 0) := by
    simp only [norm_div, norm_algebraMap', norm_mul, norm_pow]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg γ) ((sq_lt_one_iff₀ (norm_nonneg γ)).1 (by rwa [← norm_pow, hγ, norm_prime_padicAlgClosure]))).const_mul ‖β‖).div_const ‖ω‖
  refine ⟨⟨MulAction.stabilizer _ β ⊓ MulAction.stabilizer _ γ, (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) β).inter (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) γ)⟩, fun k => ?_⟩
  filter_upwards [T.eventually_le_const q0, (T.const_mul (p : ℝ)).eventually_lt_const ((mul_zero _).trans_lt (pow_pos (norm_pos_iff.2 ω0) 2)), eventually_ne_atTop 0] with m l1 l2 m0 χ hχ
  have hκ : 2 * algebraMap _ ℂ_[p] ((p ^ m : ℕ) * (X.ζ 1 - 1) ^ p) = (algebraMap _ ℂ_[p] (β * γ ^ m) / ω * ω) ^ 2 := by
    rw [div_mul_cancel₀ _ ω0, ← map_pow, mul_pow, pow_right_comm, hβ, hγ, mul_assoc, map_mul _ 2, map_ofNat, Nat.cast_pow, mul_comm (_ ^ m)]
  have fμ (σ : padicAbsGaloisGroup p) (a : σ β = β) (c : σ γ = γ) (o : σ • ω = ω) : σ • (algebraMap _ ℂ_[p] (β * γ ^ m) / ω) = algebraMap _ ℂ_[p] (β * γ ^ m) / ω := by
    rw [padicAbsGalois_smul_def, map_div₀, ← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def, o, galois_smul_algebraMap, map_mul σ, map_pow σ, a, c]
  generalize algebraMap _ ℂ_[p] (β * γ ^ m) / ω = μ at l1 l2 hκ fμ
  have sh := lo.2.1
  obtain ⟨y, F, ey, oy, hy, Fy⟩ := lo.2.2.2 (m + 1)
  obtain ⟨v, G, ev, ov, hv, Gv⟩ := lr.2.2 k
  simp only [← map_pow] at hy hv
  replace Fy W w : F ∈ W ∧ ‖algebraMap _ ℂ_[p] (X.ev W F) - exp (ser d.φ (algebraMap _ _ (X.ev W (d.τ 1))))‖ ≤ (p : ℝ)⁻¹ ^ (m + 1 + 1) := ⟨(Fy W w).1, by rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]; exact (Fy W w).2⟩
  have ε1 : (p : ℝ)⁻¹ ^ (m + 1 + 1) < 1 := pow_lt_one₀ q0.le q (by omega)
  have tn W (w : W ∈ d.P) : ‖algebraMap _ ℂ_[p] (X.ev W (d.τ 1))‖ ≤ ‖d.ρ‖ := by simpa [sh.2.2.1] using w.1.2.2
  have F1 W (w : W ∈ d.P) : ‖X.ev W F‖ = 1 := have a := norm_exp_eq_one_of_norm_le_inv_p hp (norm_ser_le_of_Bd lo.1 (tn W w)); (norm_eq_of_algebraMap_eq rfl).trans ((norm_eq_of_norm_sub_lt_ultrametric₂ (((Fy W w).2.trans_lt ε1).trans_eq a.symm)).trans a)
  have nz {a : Qb p} (h : ‖a‖ = 1) : a ≠ 0 := norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have ap {x : ℂ_[p]} (x0 : x ≠ 0) {δ : ℝ} (δ0 : 0 < δ) : ∃ a : Qb p, ‖algebraMap _ _ a / x - 1‖ < δ := (UniformSpace.Completion.denseRange_coe.exists_dist_lt x (mul_pos δ0 (norm_pos_iff.2 x0))).imp fun a h => by
    rwa [div_sub_one x0, norm_div, div_lt_iff₀ (norm_pos_iff.2 x0), ← dist_eq_norm']
  have nq {x : ℂ_[p]} {a : Qb p} (h : ‖algebraMap _ _ a / x - 1‖ < 1) : ‖a‖ = ‖x‖ := (norm_eq_of_algebraMap_eq rfl).trans (eq_of_div_eq_one ((norm_div _ _).symm.trans (norm_eq_one_of_norm_sub_one_lt₂ h)))
  obtain ⟨z₀, u⟩ := ap sz.1 (pow_pos q0 (m + 1 + 1))
  have n0 := nq (u.trans ε1)
  obtain ⟨U, uP, rfl⟩ := (sh.2.2.2.1.2.2.2.1 z₀ (by rwa [sh.2.2.1, mem_closedBall_zero_iff, n0])).2.1
  obtain ⟨em, Q0, Q⟩ := norm_pow_mul_div_sub_quadratic_term_lt hp lo.1 zn sz w l1 l2 hκ (N := d.c.appr (m + 1)) (by
    rw [norm_algebraMap', norm_mul, Nat.cast_pow, norm_pow, norm_pow, norm_prime_padicAlgClosure, a3, pow_succ, pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left a2 q0) (by positivity)) (by
    obtain ⟨j, hj⟩ := Ideal.mem_span_singleton.1 (appr_spec (m + 1) d.c)
    rw [norm_sub_rev, ← map_natCast (zC p), ← map_sub, hj, map_mul, map_pow, map_natCast, norm_mul, norm_pow, padicComplex_norm_prime₄, pow_succ _ (m + 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ((norm_algebraMap' ℂ_[p] (j : ℚ_[p])).trans_le j.2)) q0.le) u.le (Fy U uP).2
  have μ0 := norm_pos_iff.1 ((pow_pos q0 _).trans em)
  obtain ⟨r, hr⟩ := ap (mul_ne_zero sz.1 μ0) one_pos
  have zp' := norm_pos_iff.2 sz.1
  have r0 : r ≠ 0 := norm_pos_iff.1 (nq hr ▸ norm_pos_iff.2 (mul_ne_zero sz.1 μ0))
  have r1 : ‖r‖ < ‖d.z‖ := by rw [nq hr, norm_mul]; exact mul_lt_of_lt_one_right zp' (l1.trans_lt q)
  obtain ⟨h0, i0⟩ := Sh_recenter sh.2.2.2.1 uP r0 (r1.le.trans zn)
  have t0 := norm_pos_iff.1 (n0 ▸ zp')
  have ny W (w : W ∈ d.P) := ev_radical_div_const (NeZero.ne _) ey w.1.1 w.1.2.1 (Fy W w).1 (X.ev U y)
  have nv W (w : W ∈ d.P) := ev_radical_div_const (NeZero.ne _) ev w.1.1 w.1.2.1 (Gv W w).1 (X.ev U v)
  have y0 : X.ev U y ≠ 0 := ne_zero_pow (NeZero.ne _) ((ny U uP).2.2 ▸ mul_ne_zero (pow_ne_zero _ t0) (nz (F1 U uP)))
  have v0 : X.ev U v ≠ 0 := ne_zero_pow (NeZero.ne _) ((nv U uP).2.2 ▸ mul_ne_zero (pow_ne_zero _ t0) (nz (norm_eq_one_of_norm_sub_one_lt₂ (Gv U uP).2)))
  have fy s (j : s ∈ A.J) := apply_inv_mul_pow_eq_iff_pow_eq_one ((l1_cs A).1 j) (hy s j) (fun z => y0 (z ▸ place_ev_zero uP.1.1)) y0
  have fv s (j : s ∈ A.J) := apply_inv_mul_pow_eq_iff_pow_eq_one ((l1_cs A).1 j) (hv s j) (fun z => v0 (z ▸ place_ev_zero uP.1.1)) v0
  have dl : ¬ p ∣ l ^ k := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((Fact.out : p.Prime).dvd_of_dvd_pow d)).symm
  have cS a : algebraMap _ ℂ_[p] ((a - X.ev U (d.τ 1)) / r) = (algebraMap _ _ a - algebraMap _ _ (X.ev U (d.τ 1))) / algebraMap _ _ r := by rw [map_div₀, map_sub]
  obtain ⟨b', vx, i⟩ := exists_vertex_sheet_norm_bounds hp sh.1 sh.2.1 h0 (χ := χ) (NeZero.ne (p ^ m)) (dvd_pow_self p m0) dl (by rw [(ny U uP).2.1, div_self y0]) (by rw [(nv U uP).2.1, div_self v0])
    (fun s j => ⟨by rw [← pow_mul, fy s j, ← pow_succ', pow_right_comm, (X.ep _).1.pow_eq_one, one_pow], by rw [fv s j, pow_right_comm, (zs _).1.pow_eq_one, one_pow]⟩) (fun W w => by
      obtain ⟨w, S⟩ := (i0 W).1 w
      have t1 : ‖X.ev W (d.τ 1) / X.ev U (d.τ 1) - 1‖ < 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.2 r0)] at S
        rw [div_sub_one t0, norm_div, n0, div_lt_one zp']
        exact S.trans_lt r1
      refine ⟨fun c => by simp [sh.2.2.2.2 W w c] at t1, (ny W w).1, (nv W w).1, ?_, ?_⟩
      · rw [(nv W w).2.1, div_pow, (nv W w).2.2, (nv U uP).2.2, mul_div_mul_comm, ← div_pow]
        exact s0_m1 ((norm_pow_sub_one_le_of_lt_one t1 _).trans_lt t1) ((norm_div_sub_one_le_max (Gv U uP).2).trans_lt (max_lt (Gv W w).2 (Gv U uP).2))
      · rw [← pow_mul, ← pow_succ', (ny W w).2.1, div_pow (X.ev W y), (ny W w).2.2, (ny U uP).2.2]
        exact ((norm_eq_of_algebraMap_eq (by simp only [map_sub, map_mul, map_div₀, map_pow, map_one])).trans_lt (Q _ _ _ hr ((norm_eq_of_algebraMap_eq (cS _)).symm.trans_le S) (Fy W w).2)).trans_eq (norm_eq_of_algebraMap_eq rfl).symm) fun s j => by
    have a := fy s j 1
    have a' := fv s j 1
    rw [pow_one, pow_one, pow_eq_one_iff_zmod_eq_zero X.ep, natCast_appr_eq_toZModPow₂] at a
    rw [pow_one, pow_one, pow_eq_one_iff_zmod_eq_zero zs, natCast_appr_eq_toZModPow₂] at a'
    rw [a, a', fy s j, pow_right_comm, (X.ep m).2, pow_eq_one_iff_zmod_eq_zero X.ep, l1_ap, ZMod.natCast_val, cast_toZModPow _ _ m.le_succ]
    exact p_smul_eq_zero_iff_toZModPow_eq_zero ne (hχ s j)
  refine ⟨_, vx, fun W w => ((i0 W).1 ((i W).1.1 w).1).1, ?_⟩
  rintro g _ _ ⟨nm, ir, fζ, ce, cf⟩ ⟨fβ, fγ⟩ fω ⟨u₀, j₀, a, a', a'', ⟨gV, gτ⟩, ka, ka', ka'', rfl, rfl⟩ u₁ j₁ dv dv'
  have ce := cj_inv_mul_eq_self lo.2.2.1 j₀ ce
  have cf := cj_inv_mul_eq_self lr.2.1 j₀ cf
  have nm' : A.NormalisesGroupAndCusps (u₀⁻¹ * g) := ⟨fun s => by rw [← nm.1 s, ← mul_mem_cancel_left j₀, ← mul_mem_cancel_right (inv_mem j₀)]; simp [mul_assoc],
    fun V => by rw [mul_smul, ← nm.2 V]; exact ⟨fun c => by simpa using (A.st _ c).2 u₀ j₀, fun c => (A.st _ c).2 _ (inv_mem j₀)⟩⟩
  have rs {s} (j : s ∈ A.J) g : X.res (s * g) = X.res g := by rw [map_mul, res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j), one_mul]
  have fμ := fμ _ fβ fγ fω
  have es := toZModPow_class_inv_mul_eq_of_dvd lo.2.2.1 j₁ j₀ (sub_sub (e u₀) _ _ ▸ dv)
  have fs := toZModPow_class_inv_mul_eq_of_dvd lr.2.1 j₁ j₀ dv'
  have j := mul_mem (inv_mem j₁) j₀
  rw [show u₁⁻¹ * g = u₁⁻¹ * u₀ * (u₀⁻¹ * g) by group]
  rw [← rs (inv_mem j₀) g] at ir fζ ka ka' ka'' fμ
  clear fβ fγ fω nm
  generalize u₀⁻¹ * g = g at *
  generalize u₁⁻¹ * u₀ = s at *
  have L := l2_holds p X hp A _ _ _ _ _ _ _ lo
  have fφ := L.2.2.2.1 g nm'
  rw [gτ, gV, ce, chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, fζ], Units.val_one, one_smul] at fφ
  replace fφ k := (congrFun (L.1 _ _ _ _ fφ).2 k).symm
  have fη m : X.res g (η m) = η m := (algebraMap _ ℂ_[p]).injective ((galois_smul_algebraMap _ _).symm.trans ((smul_eq_self_of_Ka zs ka'').2 m))
  have mv {W} := mul_smul_mem_Sp_iff (W := W) hp sh j (gτ 1) gV nm'.1
  have mv' W (w : W ∈ d.P) : g • W ∈ d.P := one_mul g ▸ (mul_smul_mem_Sp_iff hp sh (one_mem _) (gτ 1) gV nm'.1).2 w
  have τe n (n0 : n ≠ 0) : d.τ n ^ n = d.τ 1 := by simpa using τm n n0 1
  have ty := exists_radical_transport_factor hp sh (NeZero.ne _) ey (τe _ (NeZero.ne _)) oy hy (gτ _) gV nm'.1 (fun μ u => by obtain ⟨i, -, rfl⟩ := (X.ep _).1.eq_pow_of_pow_eq_one u; rw [map_pow, fζ])
    (fun s _ => by rw [map_pow, fζ, show e _ = e s from congrFun ce s]) (fun W w => ⟨(Fy W w).1, nz (F1 W w), fun q h => .inl (by
      have a := (Fy W w).2
      have c := (Fy _ (mv' W w)).2
      rw [← norm_padicAbsGalois_smul (X.res g), padicAbsGalois_smul_def, map_sub, ← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def, galois_smul_exp_ser hp lo.1 (tn W w) fφ, galois_smul_algebraMap, galois_smul_algebraMap, ← (ev_smul_place_eq_res (gτ 1) w.1.1 w.1.2.1).2] at a
      rw [h, div_sub_one (nz (F1 _ (mv' W w))), norm_div, F1 _ (mv' W w), div_one, Nat.cast_pow, norm_pow, norm_prime_padicAlgClosure, ← le_div_iff₀ (by positivity), div_eq_mul_inv, ← pow_succ]
      exact (norm_eq_of_algebraMap_eq ((map_sub _ _ _).trans (sub_sub_sub_cancel_right _ _ _).symm)).trans_le (ultrametric_norm_sub_le₂ a c))⟩) s j
  have tv := exists_radical_transport_factor hp sh (NeZero.ne _) ev (τe _ (NeZero.ne _)) ov hv (gτ _) gV nm'.1 (fun μ u => by obtain ⟨i, -, rfl⟩ := (zs _).1.eq_pow_of_pow_eq_one u; rw [map_pow, fη])
    (fun s _ => by rw [map_pow, fη, show f _ = f s from congrFun cf s]) (fun W w => ⟨(Gv W w).1, nz (norm_eq_one_of_norm_sub_one_lt₂ (Gv W w).2), fun q h => .inr ⟨dl, h ▸ (norm_div_sub_one_le_max (Gv _ (mv' W w)).2).trans_lt (max_lt (by
      rw [← map_one (X.res g), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact (Gv W w).2) (Gv _ (mv' W w)).2)⟩⟩) s j
  have ky : ‖X.res g (X.ev U y) / (X.ζ (m + 1) ^ (e s).appr (m + 1) * X.ev U y) - 1‖ ≤ (p : ℝ)⁻¹ := by
    refine (norm_eq_of_algebraMap_eq ?_).trans_le (norm_smul_div_zeta_pow_sub_one_le_inv_p hp X.ep ka ka' (N := d.c.appr (m + 1)) (M := m + 1) (y := algebraMap _ _ (X.ev U y)) (by rwa [← map_pow, (ny U uP).2.2, map_mul, map_pow]))
    rw [(compatibleRoot_pow_eq_pow_iff_natCast_eq X.ep _ (c := (toZModPow (m + 1) a).val * d.c.appr (m + 1) + (toZModPow (m + 1) a').val)).2 (by push_cast; rw [natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, es, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_add, map_mul, mul_comm]), galois_smul_algebraMap]
    simp only [map_sub, map_mul, map_div₀, map_pow, map_one, PadicComplex.coe_eq]
  have kv : ‖X.res g (X.ev U v) / (η k ^ (f s).appr k * X.ev U v) - 1‖ < 1 := by
    refine (norm_eq_of_algebraMap_eq ?_).trans_lt (norm_inertia_smul_div_eta_pow_sub_one_lt_one zs ir ka'' (N := d.cl.appr k) (M := k) (y := algebraMap _ _ (X.ev U v)) (by rw [← map_pow, norm_algebraMap', (nv U uP).2.2, norm_mul, norm_pow, norm_pow, n0, s0_one (Gv U uP).2, mul_one]))
    rw [(compatibleRoot_pow_eq_pow_iff_natCast_eq zs _ (c := (toZModPow k a'').val * d.cl.appr k)).2 (by push_cast; rw [natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, fs, ZMod.natCast_zmod_val, map_mul, mul_comm]), galois_smul_algebraMap]
    simp only [map_sub, map_mul, map_div₀, map_pow, map_one, PadicComplex.coe_eq]
  have rel {ν δ x x' a : Qb p} (h : ν * δ * x' = X.res g x) (a0 : a ≠ 0) (k : ‖X.res g a / (ν * a) - 1‖ < 1) (k' : ‖δ - 1‖ < 1) : x' / a = X.res g (x / a) * (X.res g a / (ν * a) / δ) := by
    have := nz (norm_eq_one_of_norm_sub_one_lt₂ k')
    obtain ⟨c, c'⟩ := div_ne_zero_iff.1 (nz (norm_eq_one_of_norm_sub_one_lt₂ k))
    have := left_ne_zero_of_mul c'
    rw [map_div₀, ← h]; field_simp
  have st : (s * g) (d.τ 1) = d.τ 1 := by rw [AlgEquiv.mul_apply, gτ, mem_Fx_singleton_iff.1 (sh.2.1 j)]
  have Ss W (w : W ∈ d.P) := norm_smul_sub_div_le_one_iff sz.1 (u.trans em) hr ir (smul_eq_self_of_Ka zs ka'').1 fμ (algebraMap _ _ (X.ev W (d.τ 1)))
  have rt W (w : W ∈ d.P) : X.res g (X.ev W (d.τ 1)) = X.ev ((s * g) • W) (d.τ 1) := by rw [(ev_smul_place_eq_res st w.1.1 w.1.2.1).2, rs j]
  simp only [galois_smul_algebraMap, ← map_div₀, ← map_sub, norm_algebraMap'] at Ss
  have ry W (w : W ∈ d.P) : ∃ D, ‖D - 1‖ ≤ (p : ℝ)⁻¹ ∧ X.ev ((s * g) • W) (X.c (X.ev U y)⁻¹ * y) = X.res g (X.ev W (X.c (X.ev U y)⁻¹ * y)) * D := by
    obtain ⟨δ, a, c⟩ := ty W w
    have a := a.resolve_right fun a => a.1 (dvd_pow_self p m.succ_ne_zero)
    exact ⟨_, (norm_div_sub_one_le_max (lt_one_of_mul_prime_le_one a)).trans (max_le ky (by rwa [← one_div, le_div_iff₀ (by positivity)])), by rw [(ny W w).2.1, (ny _ (mv.2 w)).2.1, rel c y0 (ky.trans_lt q) (lt_one_of_mul_prime_le_one a)]⟩
  have I W : (s * g) • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) U r b' ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) U r b' := by
    rw [(i _).1, (i _).1, i0, i0, mv, and_assoc, and_assoc]
    refine and_congr_right fun w => and_congr (rt W w ▸ (Ss W w).1) (and_congr ?_ ?_)
    · obtain ⟨δ, a, c⟩ := tv W w
      have a := a.elim lt_one_of_mul_prime_le_one (·.2)
      have D := (norm_div_sub_one_le_max a).trans_lt (max_lt kv a)
      rw [(nv W w).2.1, (nv _ (mv.2 w)).2.1, rel c v0 kv a]
      exact (and_iff_left D).symm.trans (by rw [← max_lt_iff, max_norm_galois_mul_sub_one _ D, max_lt_iff, and_iff_left D])
    · obtain ⟨D, a, c⟩ := ry W w
      have a := (norm_pow_sub_one_le_of_lt_one (a.trans_lt q) p).trans a
      rw [c, mul_pow, ← map_pow, ← le_div_iff₀ (by positivity), ← le_div_iff₀ (by positivity), one_div]
      exact (and_iff_left a).symm.trans (by rw [← max_le_iff, max_norm_galois_mul_sub_one _ (a.trans_lt q), max_le_iff, and_iff_left a])
  refine ⟨Set.ext fun W => Set.mem_smul_set_iff_inv_smul_mem.trans ((I _).symm.trans (by rw [smul_inv_smul]; rfl)), fun W w => ?_⟩
  have w' := (i0 W).1 ((i W).1.1 w).1
  obtain ⟨D, a, c⟩ := ry W w'.1
  have Y1 := (i W).2 w
  refine ⟨by have := (Ss W w'.1).2 w'.2; rwa [rt W w'.1] at this, ?_⟩
  dsimp only
  rw [(ev_sub_one_div_const (mv.2 w'.1).1.1 (ny _ (mv.2 w'.1)).1 z0).2, (ev_sub_one_div_const w.1.1 (ny _ w'.1).1 z0).2, c, Nat.cast_zero, sub_zero]
  obtain ⟨Y, hY⟩ : ∃ Y, X.ev W (X.c (X.ev U y)⁻¹ * y) = (X.ζ 1 - 1) * Y + 1 := ⟨_, by rw [mul_div_cancel₀ _ z0, sub_add_cancel]⟩
  rw [hY, add_sub_cancel_right, mul_div_cancel_left₀ _ z0] at Y1 ⊢
  have A1 : ‖X.res g Y - Y‖ < 1 := (norm_eq_of_algebraMap_eq (by rw [map_sub, galois_smul_algebraMap])).trans_lt (norm_smul_sub_lt_one_of_mem_padicInertiaSubgroup ir ((norm_eq_of_algebraMap_eq rfl).symm.trans_le Y1))
  have A2 : ‖(D - 1) / (X.ζ 1 - 1)‖ < 1 := by rw [norm_div, div_lt_one (q0.trans a2)]; exact a.trans_lt a2
  refine (congrArg norm ?_).trans_lt (ultrametric_norm_add_lt₃ (ultrametric_norm_add_lt₃ A1 A2) ((norm_mul_le_of_norm_le_one ((norm_padicAbsGaloisGroup_apply (X.res g) Y).trans_le Y1)).trans_lt (a.trans_lt q)))
  rw [map_add, map_mul, map_sub, map_one, fζ]
  field_simp
  ring
theorem vertexAtZero_of (_ : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (_ : L1) (_ : L2) : VertexAtZero := VX_holds
end ProPGrothendieck.CurvesOverTowers
