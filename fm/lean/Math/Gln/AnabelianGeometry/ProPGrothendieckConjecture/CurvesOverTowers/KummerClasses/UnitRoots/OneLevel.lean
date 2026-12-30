import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SplitCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.SheetsWithZeros

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology PadicInt
open scoped Pointwise
variable {p r : ℕ} [Fact p.Prime] [Fact r.Prime] {X : ClosedCurveField p} {t b f : X.Ω} {J J' : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p} {A : CurveWithCusps X} {η : ℕ → Qb p}
theorem l1_mv {u : X.Ω} (ht : Transcendental (Qb p) t) (hu : Transcendental (Qb p) u) : ∃ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃, s t = u := by
  have cl {t : X.Ω} (ht : Transcendental (Qb p) t) : IsAlgClosure (Algebra.adjoin (Qb p) {t}) X.Ω := by
    have i : AlgebraicIndependent (Qb p) ![t] := algebraicIndependent_unique_type_iff.2 ht
    have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [X.dim])).isAlgebraic
    rw [show Set.range ![t] = {t} by simp] at b
    exact ⟨inferInstance, b⟩
  have := cl ht
  have := cl hu
  let e := Polynomial.algEquivOfTranscendental (Qb p) t ht
  let e' := Polynomial.algEquivOfTranscendental (Qb p) u hu
  let g := IsAlgClosure.equivOfEquiv X.Ω X.Ω (e.symm.toRingEquiv.trans e'.toRingEquiv)
  have h (q : Polynomial (Qb p)) : g (Polynomial.aeval t q) = Polynomial.aeval u q := by
    rw [show Polynomial.aeval t q = algebraMap _ X.Ω (e q) by simp [e], IsAlgClosure.equivOfEquiv_algebraMap]; simp [e']
  have c a : g (X.c a) = X.c a := by simpa [c_eq_algebraMap₂] using h (.C a)
  exact ⟨{ g with commutes' := fun a => by rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]; exact c _ }, mem_Fx_Cs_iff.2 c, by simpa using h .X⟩
theorem l1_gen (ht : Transcendental (Qb p) t) (v : V ∈ X.PP t {0}) {τ : X.Ω} {n : ℕ} (n0 : n ≠ 0) (e : τ ^ n = t) {μ : Qb p} (u : μ ^ n = 1) : ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V ∧ s τ = X.c μ * τ := by
  have hτ : Transcendental (Qb p) τ := fun a => ht (e ▸ a.pow n)
  have e' : (X.c μ * τ) ^ n = t := by rw [mul_pow, ← map_pow, u, map_one, one_mul, e]
  obtain ⟨s, c, k⟩ := l1_mv hτ (u := X.c μ * τ) fun a => ht (e' ▸ a.pow n)
  have g : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := mem_Fx_insert_iff.2 ⟨by rw [← e, map_pow, k, e', e], c⟩
  have z {V} (v : V ∈ X.PP t {0}) : V ∈ X.PP τ {0} := have m := mem_place_of_pow_mem n0 (e ▸ v.2.1); ⟨v.1, m, pow_eq_zero_iff n0 |>.1 (by rw [← place_ev_pow v.1 m, e]; exact v.2.2)⟩
  obtain ⟨s', g', q⟩ := exists_smul_eq_of_mem_PP_singleton hτ (z (smul_mem_PP_of_mem_Fx_insert_Cs g v)) (z v)
  obtain ⟨a, c'⟩ := mem_Fx_insert_Cs_iff.1 g'
  exact ⟨s' * s, mul_mem (mem_Fx_insert_Cs_iff.2 ⟨by rw [← e, map_pow, a], c'⟩) g, (mul_smul _ _ _).trans q, by rw [AlgEquiv.mul_apply, k, map_mul, a, c']⟩
theorem l1_res (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g' : AutomorphismCondition X (· ∈ J')) {φ : X.Au → Qb p} (e : ∀ s, s ∈ J' ↔ s ∈ J ∧ φ s = 1) (n : ∀ s ∈ J, φ s ≠ 0)
    (mu : ∀ s ∈ J, ∀ g ∈ J, φ (s * g) = φ s * φ g) : ∃ y ≠ 0, ∀ g ∈ J, g y = X.c (φ g) * y := by
  obtain ⟨i, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t J' ht (fun s m => hJ ((e s).1 m).1) g'
  have e2 := Set.ext_iff.1 e2
  obtain ⟨ι, _, ⟨i0⟩, q, σ, hq, σ1, hσ⟩ := exists_transversal_perm_action J J' ⟨mt (Subgroup.relIndex_eq_zero_of_le_right hJ) i⟩
  have li := (linearIndependent_monoidHom L X.Ω).comp (fun i => (q i : X.Ω →* X.Ω).comp (L.val : L →* X.Ω)) fun i j a => by
    have := (hσ 1 (one_mem _) i j).2 (e1 ▸ mem_Fx_iff_forall_apply_eq.2 fun x m => by
      rw [mul_one, AlgEquiv.mul_apply, show q i x = q j x from DFunLike.congr_fun a ⟨x, m⟩, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    rwa [σ1] at this
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun a => n _ (hq i0) (by simpa using Fintype.linearIndependent_iff.1 li (fun i => X.c (φ (q i))⁻¹) a i0)
  refine ⟨∑ i, X.c (φ (q i))⁻¹ * q i x, by simpa using hx, fun g m => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (σ g) fun i => X.c (φ (q i))⁻¹ * q i x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := (hσ g m i _).1 rfl
  have a1 := congrArg (q (σ g i)) ((e2 x).1 x.2 _ a)
  have a2 := mu _ (hq (σ g i)) _ ((e _).1 a).1
  rw [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply] at a1
  rw [← mul_assoc, mul_inv_cancel_left, ((e _).1 a).2, mul_one, mu _ m _ (hq i)] at a2
  rw [map_mul, (mem_Fx_insert_Cs_iff.1 (hJ m)).2, a1, ← a2, ← mul_assoc, ← map_mul, _root_.mul_inv, mul_inv_cancel_left₀ (n g m)]
theorem l1_cs (A : CurveWithCusps X) : A.J ≤ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ AutomorphismCondition X (· ∈ A.J) := A.lv.elim fun S h => ⟨h.2.1.le.trans (Fx_le_Fx_of_subset Set.subset_union_right), S, h.1, h.2.1.ge⟩
theorem l1_le (h : A.J ≤ X.PointwiseFixingSubgroup {t}) : A.J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Fx_insert_eq_inf t _ ▸ le_inf h (l1_cs A).1
theorem l1_up {H H' : Subgroup X.Au} (h : A.IsCoveringGroup H) (l : H ≤ H') (k : H' ≤ A.J) : A.IsCoveringGroup H' := ⟨k, h.2.1.imp fun _ a => ⟨a.1, fun s m => l (a.2 s m)⟩, fun V a c s j e => l (h.2.2 V a c s j e)⟩
theorem l1_rad (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hJ : A.J ≤ X.PointwiseFixingSubgroup {t}) {φ : X.Au → Qb p} (mu : ∀ s ∈ A.J, ∀ g ∈ A.J, φ (s * g) = φ s * φ g) {H} (o : A.IsCoveringGroup H) (k : ∀ s ∈ H, φ s = 1) :
    ∃ y ≠ 0, ∀ g ∈ A.J, g y = X.c (φ g) * y := by
  have i s (j : s ∈ A.J) : φ s⁻¹ * φ s = 1 := by rw [← mu _ (inv_mem j) _ j, inv_mul_cancel, k 1 (one_mem _)]
  let K : Subgroup X.Au := ⟨⟨⟨{s ∈ A.J | φ s = 1}, fun a c => ⟨mul_mem a.1 c.1, by rw [mu _ a.1 _ c.1, a.2, c.2, mul_one]⟩⟩, one_mem _, k 1 (one_mem _)⟩, fun a => ⟨inv_mem a.1, by simpa [a.2] using i _ a.1⟩⟩
  exact l1_res hp ht (l1_le hJ) (l1_up o (H' := K) (fun s m => ⟨o.1 m, k s m⟩) fun _ m => m.1).2.1 (fun _ => Iff.rfl) (fun s j => right_ne_zero_of_mul_eq_one (i s j)) mu
theorem l1_ap (a : ℤ_[r]) (m : ℕ) : a.appr m = (toZModPow m a).val := (ZMod.val_cast_of_lt (appr_lt a m)).symm
theorem compatibleRoot_pow_eq_pow_iff_natCast_eq (z : IsCompatibleRootsOfUnity₃ r η) (m : ℕ) {a c : ℕ} : η m ^ a = η m ^ c ↔ (a : ZMod (r ^ m)) = c := by
  rw [ZMod.natCast_eq_natCast_iff', pow_eq_pow_mod a (z m).1.pow_eq_one, pow_eq_pow_mod c (z m).1.pow_eq_one]
  exact ⟨(z m).1.pow_inj (Nat.mod_lt _ (NeZero.pos _)) (Nat.mod_lt _ (NeZero.pos _)), fun h => h ▸ rfl⟩
theorem natCast_appr_eq_toZModPow₂ (a : ℤ_[r]) (m : ℕ) : (a.appr m : ZMod (r ^ m)) = toZModPow m a := rfl
theorem l1_op {l : X.Au → ℤ_[r]} (h : A.IsPadicClass r l) (m : ℕ) : ∃ H, A.IsCoveringGroup H ∧ ∀ s ∈ H, toZModPow m (l s) = 0 :=
  (h.2.2 _ (closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 (NeZero.pos r)) (-m : ℤ)))).imp fun _ a => ⟨a.1, fun s k => (ker_toZModPow m).ge ((norm_le_pow_iff_mem_span_pow _ m).1 (mem_closedBall_zero_iff.1 (a.2 s k)))⟩
theorem valuation_prod_sub_const_zpow₂ (w : IsPlaceTrivialOnConstants ℚ_[p] W) (m : t ∈ W) (n : Qb p →₀ ℤ) (k : ℤ → ℤ) (k0 : k 0 = 0) : W.valuation (n.prod fun a j => (t - X.c a) ^ k j) = W.valuation (t - X.c (X.ev W t)) ^ k (n (X.ev W t)) := by
  rw [map_finsuppProd, Finsupp.prod_eq_single (X.ev W t) (fun a _ ne => by
    rw [map_zpow₀, (valuation_eq_one_iff_mem_and_ev_ne_zero w).2 ⟨sub_mem m (c_mem_valuationSubring w _), by rw [place_ev_sub w m (c_mem_valuationSubring w _), placeValue_const w]; exact sub_ne_zero.2 ne.symm⟩, one_zpow]) (by simp [k0]), map_zpow₀]
theorem multiplier_eq_pow_of_ev_eq_one {y τ : X.Ω} {N k : ℕ} (N0 : N ≠ 0) (ht : t ≠ 0) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (e : y ^ N = t ^ k * f) (e' : τ ^ N = t) (m : f ∈ V) (o : X.ev V f = 1) {s : X.Au} (c : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (q : s • V = V)
    {μ ν : Qb p} (a : s y = X.c ν * y) (a' : s τ = X.c μ * τ) : ν = μ ^ k := by
  have τ0 : τ ≠ 0 := fun z => ht (by rw [← e', z, zero_pow N0])
  have μ0 : μ ≠ 0 := fun z => τ0 (by simpa [z] using a')
  have w : (y / τ ^ k) ^ N = f := by rw [div_pow, pow_right_comm, e, e', mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]
  have wm : y / τ ^ k ∈ V := mem_place_of_pow_mem N0 (w ▸ m)
  have := ev_smul_apply_of_fixes_c v (mem_Fx_Cs_iff.1 c) wm
  rw [q, map_div₀, map_pow, a, a', mul_pow, ← div_mul_div_comm, ← map_pow, ← map_div₀, place_ev_c_mul v _ wm, mul_eq_right₀ fun z => by simp [← w, place_ev_pow v wm, z, N0] at o] at this
  exact eq_of_div_eq_one this
theorem l1_one (hp : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ r η) (h : A.IsDiscSheet₂ t V ρ b) {l : X.Au → ℤ_[r]} (hl : A.IsPadicClass r l) (m : ℕ) : ∃ (y f : X.Ω) (k : ℕ), k < r ^ m ∧ y ^ r ^ m = t ^ k * f ∧ X.ev V f = 1 ∧
    (∀ s ∈ A.J, s y = X.c (η m) ^ (l s).appr m * y) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, f ∈ W ∧ ‖X.ev W f - 1‖ < 1 := by
  obtain ⟨ht, hJ, v0, sh, cu⟩ := h
  obtain ⟨H, o, k⟩ := l1_op hl m
  have N0 := NeZero.ne (r ^ m)
  have k' s (j : s ∈ H) : η m ^ (l s).appr m = 1 := by rw [l1_ap, k s j]; simp
  obtain ⟨y, y0, hy⟩ := l1_rad hp ht hJ (φ := fun s => η m ^ (l s).appr m) (fun s a g c => by rw [← pow_add, compatibleRoot_pow_eq_pow_iff_natCast_eq z, hl.1 s a g c, Nat.cast_add, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, map_add]) o k'
  obtain ⟨c, n, u, e, sp, hu⟩ := (sheetWeierstrassFactorization_holds p X hp A.J ⟨t, b, y ^ r ^ m, V, ρ⟩ ht (l1_le hJ) (l1_cs A).2 sh fun s j => by
    show s (y ^ _) = y ^ _
    rw [map_pow, hy s j, mul_pow, ← map_pow, pow_right_comm, (z m).1.pow_eq_one]; simp).1 (pow_ne_zero _ y0)
  dsimp only at e sp
  have c0 : c ≠ 0 := fun z => pow_ne_zero _ y0 (e.trans (by simp [z]))
  have dv a (a0 : a ≠ 0) (s : n a ≠ 0) : n a % (r ^ m : ℕ) = 0 := by
    obtain ⟨W, w, rfl⟩ := (sh.2.2.2.1 a (mem_closedBall_iff_norm.2 (sp a (Finsupp.mem_support_iff.2 s)))).2.1
    obtain ⟨j, hj⟩ := exists_valuation_eq_valuation_sub_zpow hp ht (o.1.trans (l1_le hJ)) o.2.1 w.1 (fun s g q => o.2.2 W w.1.1 (mt (cu W w) a0) s (sh.2.2.2.2 s g W w (q.symm ▸ w)) q) (fun s g => by rw [hy s (o.1 g), k' s g, map_one, one_mul]) y0
    have := congrArg W.valuation e
    rw [map_pow, hj, map_mul, map_mul, valuation_c_eq_one w.1.1 c0, valuation_prod_sub_const_zpow₂ w.1.1 w.1.2.1 n (fun j => j) rfl, (valuation_eq_one_iff_mem_and_ev_ne_zero w.1.1).2 ⟨(hu W w).1, norm_ne_zero_iff.1 ((s0_one (hu W w).2.1).trans_ne one_ne_zero)⟩, one_mul, mul_one, ← zpow_natCast, ← zpow_mul] at this
    rw [← show _ = n _ from zpow_right_injective₀ (zero_lt_iff.2 (by simpa using sub_const_ne_zero_of_transcendental₂ ht _)) (valuation_sub_placeValue_lt_one w.1.1 w.1.2.1).ne this, Int.mul_emod_left]
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c N0.bot_lt
  have N1 : (0 : ℤ) < (r ^ m : ℕ) := Nat.cast_pos.2 N0.bot_lt
  set R := n.prod fun a j => (t - X.c a) ^ (j / (r ^ m : ℕ)) with hR
  have R0 : X.c d * R ≠ 0 := mul_ne_zero ((map_ne_zero _).2 fun z => c0 (by rw [z, zero_pow N0])) (Finsupp.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (sub_const_ne_zero_of_transcendental₂ ht a))
  refine ⟨y / (X.c d * R), u, (n 0 % (r ^ m : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ N1.ne')).2 (Int.emod_lt_of_pos _ N1), ?_, by simpa [SheetVertexData.S, sub_eq_zero] using (hu V sh.2.1).2.2, fun s j => ?_, fun W w => ⟨(hu W w).1, (hu W w).2.1⟩⟩
  · have : (n.prod fun a j => (t - X.c a) ^ j) = R ^ r ^ m * n.prod fun a j => (t - X.c a) ^ (j % (r ^ m : ℕ)) := by
      rw [hR, Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => by rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (sub_const_ne_zero_of_transcendental₂ ht a), Int.ediv_mul_add_emod]
    rw [div_pow, div_eq_iff (pow_ne_zero _ R0), e, this, Finsupp.prod_eq_single 0 (fun a s a0 => by rw [dv a a0 s, zpow_zero]) (by simp), ← zpow_natCast t, Int.toNat_of_nonneg (Int.emod_nonneg _ N1.ne'), map_zero, sub_zero, map_pow]
    ring
  · simp only [hR, map_div₀, map_mul, map_finsuppProd, map_zpow₀, map_sub, hy s j, (mem_Fx_insert_Cs_iff.1 (l1_le hJ j)).1, (mem_Fx_insert_Cs_iff.1 (l1_le hJ j)).2, map_pow, mul_div_assoc]
theorem l1_ex (hp : p ≠ 2) (z : IsCompatibleRootsOfUnity₃ r η) (h : A.IsDiscSheet₂ t V ρ b) {l : X.Au → ℤ_[r]} (hl : A.IsPadicClass r l) : ∃ c, A.IsKummerClassOnSheet t V ρ b η l c fun _ _ w => ‖w - 1‖ < 1 := by
  choose y f k lt e o ei u using l1_one hp z h hl
  have w := h.2.2.2.1.2.1
  have t0 : t ≠ 0 := fun z => h.1 (z ▸ isAlgebraic_zero)
  have cp m : (r : ℤ) ^ m ∣ k (m + 1) - k m := by
    obtain ⟨τ, q⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (r ^ (m + 1)))
    obtain ⟨s, g, a, c⟩ := l1_gen h.1 ⟨w.1.1, w.1.2.1, h.2.2.1⟩ (NeZero.ne _) q (z (m + 1)).1.pow_eq_one
    have j := h.2.2.2.1.2.2.2.2 s g V w (a.symm ▸ w)
    have e1 := multiplier_eq_pow_of_ev_eq_one (NeZero.ne _) t0 w.1.1 (e _) q (u _ V w).1 (o _) ((l1_cs A).1 j) a (map_pow X.c _ _ ▸ ei _ s j) c
    have e2 := multiplier_eq_pow_of_ev_eq_one (τ := τ ^ r) (μ := η m) (NeZero.ne _) t0 w.1.1 (e m) (by rw [← pow_mul, ← pow_succ', q]) (u _ V w).1 (o _) ((l1_cs A).1 j) a (map_pow X.c _ _ ▸ ei _ s j) (by rw [map_pow, c, mul_pow, ← map_pow, (z m).2])
    have e3 := congrArg (ZMod.castHom (pow_dvd_pow r m.le_succ) (ZMod (r ^ m))) ((compatibleRoot_pow_eq_pow_iff_natCast_eq z _).1 e1)
    rw [map_natCast _ (k _), natCast_appr_eq_toZModPow₂, ZMod.castHom_apply, cast_toZModPow _ _ m.le_succ, ← natCast_appr_eq_toZModPow₂, (compatibleRoot_pow_eq_pow_iff_natCast_eq z _).1 e2] at e3
    exact_mod_cast ((ZMod.natCast_eq_natCast_iff _ _ _).1 e3).dvd
  refine ⟨ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub (fun m => k m) r cp), h, hl, fun m => ⟨y m, f m, ?_, o m, ei m, u m⟩⟩
  rw [l1_ap, toZModPow_ofIntSeq_of_pow_dvd_sub (fun m => k m) r cp m, Int.cast_natCast, ZMod.val_cast_of_lt (lt m), e]
theorem l1_z (z : IsCompatibleRootsOfUnity₃ r η) {l : X.Au → ℤ_[r]} {c R} (h : A.IsKummerClassOnSheet t V ρ b η l c R) : (c = 0 ↔ A.Z0 V l) ∧ ∀ s ∈ A.J, ∀ x : ℤ_[r], s • V = V → (∀ m y, y ^ r ^ m = t → s y = X.c (η m) ^ x.appr m * y) → l s = c * x := by
  have w := h.1.2.2.2.1.2.1
  have t0 : t ≠ 0 := fun z => h.1.1 (z ▸ isAlgebraic_zero)
  choose τ q using fun m => IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (r ^ m))
  have k m {s} (j : s ∈ A.J) (a : s • V = V) {μ} (d : s (τ m) = X.c μ * τ m) : η m ^ (l s).appr m = μ ^ c.appr m := by
    obtain ⟨y, f, e, o, ei, u⟩ := h.2.2 m
    exact multiplier_eq_pow_of_ev_eq_one (NeZero.ne _) t0 w.1.1 e (q m) (u V w).1 o ((l1_cs A).1 j) a (map_pow X.c _ _ ▸ ei s j) d
  refine ⟨⟨fun c0 s j a => ext_of_toZModPow.1 fun m => ?_, fun z0 => ext_of_toZModPow.1 fun m => ?_⟩, fun s j x a d => ext_of_toZModPow.1 fun m => ?_⟩
  · obtain ⟨μ, -, d⟩ := sl_mu (NeZero.ne _) (w := τ m) (fun e => t0 (by rw [← q m, e, zero_pow (NeZero.ne _)])) (s := s) ((q m).symm ▸ mem_Fx_singleton_iff.1 (h.1.2.1 j))
    exact (compatibleRoot_pow_eq_pow_iff_natCast_eq z m).1 ((k m j a d).trans (by simp [c0, l1_ap]))
  · obtain ⟨s, g, a, d⟩ := l1_gen h.1.1 ⟨w.1.1, w.1.2.1, h.1.2.2.1⟩ (NeZero.ne _) (q m) (z m).1.pow_eq_one
    have j := h.1.2.2.2.1.2.2.2.2 s g V w (a.symm ▸ w)
    exact z0 s j a ▸ ((compatibleRoot_pow_eq_pow_iff_natCast_eq z m).1 (k m j a d)).symm
  · have := k m j a (map_pow X.c _ _ ▸ d m _ (q m))
    rwa [← pow_mul, compatibleRoot_pow_eq_pow_iff_natCast_eq z, Nat.cast_mul, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, natCast_appr_eq_toZModPow₂, ← map_mul, mul_comm] at this
end ProPGrothendieck.CurvesOverTowers
