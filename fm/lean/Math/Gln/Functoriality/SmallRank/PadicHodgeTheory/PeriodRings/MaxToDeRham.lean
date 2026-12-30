import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
section

open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable (p A) in
abbrev m0 : M0 p A →+* AmaxWithCoefficients p A := algebraMap _ _
variable (p A) in
abbrev aM : AinfWithCoefficients p A →+* AmaxWithCoefficients p A := algebraMap _ _
variable (p A) in
abbrev mB : AmaxWithCoefficients p A →+* BmaxPlusWithCoefficients p A := algebraMap _ _
variable (p A) in
abbrev pD : RP p A →+* BdRPlusWithCoefficients p A := algebraMap _ _
variable (p A) in
def TM : AmaxWithCoefficients p A := m0 p A (T0 p A)
theorem m0_a0 (r : AinfWithCoefficients p A) : m0 p A (a0 p A r) = aM p A r := rfl
theorem p_mul_TM_eq_aM_xR : p * TM p A = aM p A (xR p A) := by
  rw [TM, ← m0_a0, ← T0_spec, map_mul, map_natCast]
theorem isAdicCompletionMap_to_amax : IsAdicCompletionMap (m0 p A) (span {(p : M0 p A)}) (span {m0 p A p}) := isAdicCompletionMap_span (p : M0 p A)
theorem isAdicComplete_MA_span_p : IsAdicComplete (span {(p : AmaxWithCoefficients p A)}) (AmaxWithCoefficients p A) := by
  simpa using (isAdicCompletionMap_to_amax (p := p) (A := A)).complete
theorem M_dense (z : AmaxWithCoefficients p A) (k : ℕ) : ∃ y : M0 p A, (p : AmaxWithCoefficients p A) ^ k ∣ z - m0 p A y := by
  simpa [mem_span_singleton_pow_iff_pow_dvd] using isAdicCompletionMap_to_amax.dense z k
theorem M_mem {y : M0 p A} {k : ℕ} (h : (p : AmaxWithCoefficients p A) ^ k ∣ m0 p A y) : (p : M0 p A) ^ k ∣ y :=
  mem_span_singleton_pow_iff_pow_dvd.1 (isAdicCompletionMap_to_amax.mem y k (by simpa [mem_span_singleton_pow_iff_pow_dvd] using h))
theorem amax_eq_zero_of_p_mul_eq_zero₃ (z : AmaxWithCoefficients p A) (h : (p : AmaxWithCoefficients p A) * z = 0) : z = 0 :=
  isAdicCompletionMap_to_amax.nzd (fun x e => p0_cancel (n := 1) (by simpa using e)) z (by simpa using h)
theorem amax_p_pow_mul_cancel {n : ℕ} {x y : AmaxWithCoefficients p A} (h : (p : AmaxWithCoefficients p A) ^ n * x = p ^ n * y) : x = y := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (sub_eq_zero.1 (amax_eq_zero_of_p_mul_eq_zero₃ _ (by linear_combination h)))
theorem M_haus {z : AmaxWithCoefficients p A} (h : ∀ n, (p : AmaxWithCoefficients p A) ^ n ∣ z) : z = 0 :=
  have := isAdicComplete_MA_span_p (p := p) (A := A); haus_dvd _ h
theorem amax_to_bmaxPlus_injective : Function.Injective (mB p A) :=
  IsLocalization.injective (BmaxPlusWithCoefficients p A) (M := Submonoid.powers (p : AmaxWithCoefficients p A)) (by
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_left.2 amax_eq_zero_of_p_mul_eq_zero₃) k)
theorem isUnit_p_bmaxPlusWithCoefficients : IsUnit (p : BmaxPlusWithCoefficients p A) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p A) (p : AmaxWithCoefficients p A)
theorem exists_p_pow_mul_eq_mB (y : BmaxPlusWithCoefficients p A) : ∃ n z, (p : BmaxPlusWithCoefficients p A) ^ n * y = mB p A z := by
  obtain ⟨⟨r, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p A)) y
  exact ⟨n, r, by simpa [mul_comm] using e⟩
theorem aM_dvd (hA : Coef p A) {r : AinfWithCoefficients p A} {k : ℕ} (h : (p : AmaxWithCoefficients p A) ^ k ∣ aM p A r) : r ∈ CompletedAinfIdeal p A ^ k := by
  simpa using M0_dvd hA (n := 0) (by simp) (M_mem (y := a0 p A r) h)
theorem aM_dvd' {r : AinfWithCoefficients p A} {k : ℕ} (h : r ∈ CompletedAinfIdeal p A ^ k) : (p : AmaxWithCoefficients p A) ^ k ∣ aM p A r := by
  simpa [m0_a0] using map_dvd (m0 p A) (M0_dvd' (y := a0 p A r) (j := r) (n := 0) (by simp) (by simpa using h))
theorem aM_inj (hA : Coef p A) : Function.Injective (aM p A) :=
  have := isAdicComplete_completedAinfIdeal (p := p) (A := A)
  (injective_iff_map_eq_zero _).2 fun _ h => haus_eq (CompletedAinfIdeal p A) fun k => aM_dvd hA (h ▸ dvd_zero _)
theorem completedAinf_to_bmaxPlus_injective (hA : Coef p A) : Function.Injective (rB p A) := amax_to_bmaxPlus_injective.comp (aM_inj hA)
theorem M_dec' (f : AmaxWithCoefficients p A →+ AmaxWithCoefficients p A) (U : AmaxWithCoefficients p A) (hf : ∀ z, f (p * z) = p * f z)
    (h : ∀ y, ∃ r w, f (m0 p A y) = aM p A r + U * w) (z : AmaxWithCoefficients p A) : ∃ r w, f z = aM p A r + U * w := by
  have := isAdicComplete_span_p (p := p) (A := A)
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  refine surj_iter₂ (p : AinfWithCoefficients p A) (p : AmaxWithCoefficients p A) (aM p A).toAddMonoidHom (AddMonoidHom.mulLeft U)
    (by simp) (by simp [mul_left_comm]) (fun x => ∃ z, x = f z) ?_ _ ⟨z, rfl⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, z', e⟩ := M_dense z 1
  obtain ⟨r, w, e'⟩ := h y
  exact ⟨r, w, f z', ⟨_, rfl⟩, by rw [sub_eq_iff_eq_add'.1 e, map_add, e', pow_one, hf]; rfl⟩
theorem M_dec (z : AmaxWithCoefficients p A) : ∃ r w, z = aM p A r + TM p A * w :=
  M_dec' (AddMonoidHom.id _) _ (fun _ => rfl) (fun y => by
    obtain ⟨r, w, rfl⟩ := M0_dec y
    exact ⟨r, m0 p A w, by simp [TM, m0_a0]⟩) z
theorem amax_exists_pow_dvd_sub_image (z : AmaxWithCoefficients p A) (κ : ℕ) : ∃ y, TM p A ^ κ ∣ z - m0 p A y := by
  induction κ generalizing z with
  | zero => simp
  | succ κ ih =>
    obtain ⟨r, w, rfl⟩ := M_dec z
    obtain ⟨y, c, e⟩ := ih w
    exact ⟨a0 p A r + T0 p A * y, c, by
      rw [map_add, map_mul, m0_a0, ← TM]; linear_combination TM p A * e⟩
theorem M_decP (κ : ℕ) (z : AmaxWithCoefficients p A) : ∃ r w, p ^ κ * z = aM p A r + aM p A (xR p A) ^ κ * w := by
  obtain ⟨y, c, e⟩ := amax_exists_pow_dvd_sub_image z κ
  obtain ⟨r, w, e'⟩ := M0_decP κ y
  have := congrArg (m0 p A) e'
  simp only [map_add, map_mul, map_pow, map_natCast, m0_a0] at this
  refine ⟨r, m0 p A w + c, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e, mul_add, this, ← p_mul_TM_eq_aM_xR]; ring
theorem M_xi (hA : Coef p A) (κ : ℕ) (y : M0 p A) (h : TM p A ^ κ ∣ m0 p A y) :
    aP p A (xR p A) ^ κ ∣ y.1 := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, -, e⟩ := hn n le_rfl
  obtain ⟨s, hs⟩ := x_closed hA κ (p ^ κ * j) fun m => by
    obtain ⟨w, c, hw⟩ := M_dense z m
    obtain ⟨u, hu⟩ := M_mem (y := y - T0 p A ^ κ * w) (k := m) ⟨TM p A ^ κ * c, by
      rw [map_sub, map_mul, map_pow, ← TM, hz]; linear_combination TM p A ^ κ * hw⟩
    obtain ⟨r, v, e'⟩ := M0_decP κ u
    obtain ⟨s, hs⟩ := pow_dvd_of_pow_dvd_invP_of_coeffZero_ne_zero hA c0_xi_ne (κ := κ) (r := p ^ κ * j - p ^ (n + m) * r)
      ⟨(p ^ n * w + p ^ (n + m) * v : M0 p A), congrArg Subtype.val (show a0 p A _ =
        a0 p A (xR p A) ^ κ * (p ^ n * w + p ^ (n + m) * v) by
          simp only [map_sub, map_mul, map_pow, map_natCast, ← e, sub_eq_iff_eq_add'.1 hu]
          rw [← T0_spec] at e' ⊢
          linear_combination p ^ (n + m) * e')⟩
    exact ⟨s, p ^ n * r, by linear_combination hs⟩
  refine ((isUnit_p_completedAinfInvP.pow (κ + n)).dvd_mul_left).1 ⟨aP p A s, ?_⟩
  have e1 : (p : RP p A) ^ n * y.1 = aP p A j := by simpa using congrArg Subtype.val e
  rw [pow_add, mul_assoc, e1]
  simpa using congrArg (aP p A) hs

theorem KA_eq_span_aP_xR : ThetaKernelIdeal p A = span {aP p A (xR p A)} := by simp [ThetaKernelIdeal, ker_θ, map_span]
theorem isCpl_pD_span_xR_span_xiD : IsAdicCompletionMap (pD p A) (span {aP p A (xR p A)}) (span {xiD p A}) := by
  have h : IsAdicCompletionMap (pD p A) (ThetaKernelIdeal p A) ((ThetaKernelIdeal p A).map (pD p A)) :=
    isCpl (ThetaKernelIdeal p A) (KA_eq_span_aP_xR (p := p) (A := A) ▸ Submodule.fg_span_singleton _)
  rwa [KA_eq_span_aP_xR, map_span, Set.image_singleton] at h
theorem bdRPlus_isAdicComplete_span_xi : IsAdicComplete (span {xiD p A}) (BdRPlusWithCoefficients p A) := isCpl_pD_span_xR_span_xiD.complete
theorem D_haus {z : BdRPlusWithCoefficients p A} (h : ∀ n, xiD p A ^ n ∣ z) : z = 0 :=
  have := bdRPlus_isAdicComplete_span_xi (p := p) (A := A); haus_dvd _ h
theorem isUnit_p_bdRPlusWithCoefficients : IsUnit (p : BdRPlusWithCoefficients p A) := by simpa using isUnit_p_completedAinfInvP.map (pD p A)
theorem deRham_eq_zero_of_xi_mul_eq_zero (hA : Coef p A) (z : BdRPlusWithCoefficients p A) (h : xiD p A * z = 0) : z = 0 :=
  isCpl_pD_span_xR_span_xiD.nzd (fun x e => by
    obtain ⟨n, r, hr⟩ := exists_p_pow_mul_eq_aP x
    have : r = 0 := (Rxp hA).nzd r (completedAinf_to_invP_injective hA (by rw [map_mul, ← hr, mul_left_comm, e]; simp))
    exact completedAinfInvP_p_pow_mul_cancel (n := n) (by simp [hr, this])) z h
theorem D_mem {y : RP p A} {k : ℕ} (h : xiD p A ^ k ∣ pD p A y) : aP p A (xR p A) ^ k ∣ y :=
  mem_span_singleton_pow_iff_pow_dvd.1 (isCpl_pD_span_xR_span_xiD.mem y k (mem_span_singleton_pow_iff_pow_dvd.2 h))
theorem D_int (hA : Coef p A) {r : AinfWithCoefficients p A} {k : ℕ} (h : xiD p A ^ k ∣ coeffAinfToBdRPlus p A r) : xR p A ^ k ∣ r :=
  pow_dvd_of_pow_dvd_invP_of_coeffZero_ne_zero hA c0_xi_ne (D_mem h)
theorem D_bdd (κ : ℕ) (y : BdRPlusWithCoefficients p A) : ∃ c, IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c * y) := by
  obtain ⟨x, hx⟩ := isCpl_pD_span_xR_span_xiD.dense y κ
  obtain ⟨d, hd⟩ := mem_span_singleton_pow_iff_pow_dvd.1 hx
  obtain ⟨n, r, hr⟩ := exists_p_pow_mul_eq_aP x
  refine ⟨n, r, p ^ n * d, ?_⟩
  have := congrArg (pD p A) hr
  rw [map_mul, map_pow, map_natCast] at this
  rw [sub_eq_iff_eq_add'.1 hd, mul_add, this]
  simp [coeffAinfToBdRPlus]; ring
theorem D_sep (hA : Coef p A) (κ : ℕ) (y : BdRPlusWithCoefficients p A) (h : ∀ m, IsSmallInDeRham p A κ m y) : xiD p A ^ κ ∣ y := by
  obtain ⟨r, d, e⟩ := h 0
  obtain ⟨s, hs⟩ := x_closed hA κ r fun m => by
    obtain ⟨r', d', e'⟩ := h m
    obtain ⟨s, hs⟩ := D_int hA (r := r - p ^ m * r') (k := κ) ⟨d' - d, by
      simp only [map_sub, map_mul, map_pow, map_natCast]; linear_combination e' - e⟩
    exact ⟨s, r', by linear_combination hs⟩
  exact ⟨coeffAinfToBdRPlus p A s + d, by rw [e, hs, map_mul, map_pow, ← xiD]; ring⟩
theorem D_unit {y : BdRPlusWithCoefficients p A} (h : xiD p A ∣ y) : IsUnit (1 + y) :=
  have := bdRPlus_isAdicComplete_span_xi (p := p) (A := A); unit_one_add _ (mem_span_singleton.2 h)
theorem D_inv (κ : ℕ) (y : BdRPlusWithCoefficients p A) (hκ : 0 < κ) (h : IsSmallInDeRham p A κ 1 y) :
    ∃ y', IsSmallInDeRham p A κ 1 y' ∧ (1 + y) * (1 + y') = 1 := by
  obtain ⟨r, d, rfl⟩ := h
  have := isAdicComplete_completedAinfIdeal (p := p) (A := A)
  obtain ⟨u, hu⟩ := (unit_one_add (CompletedAinfIdeal p A) (mul_mem_right r _ p_mem_completedAinfIdeal)).exists_right_inv
  have hu' := congrArg (coeffAinfToBdRPlus p A) hu
  simp only [map_mul, map_add, map_one, map_natCast] at hu'
  obtain ⟨v, hv⟩ := (D_unit (y := xiD p A ^ κ * (d * coeffAinfToBdRPlus p A u))
    ((dvd_pow_self _ hκ.ne').mul_right _)).exists_right_inv
  refine ⟨coeffAinfToBdRPlus p A u * v - 1, ⟨-(r * u), -(d * coeffAinfToBdRPlus p A u * coeffAinfToBdRPlus p A u * v), ?_⟩, ?_⟩
  · simp only [map_neg, map_mul]
    linear_combination hu' + coeffAinfToBdRPlus p A u * hv
  · linear_combination v * hu' + hv
theorem T_D (κ : ℕ) {y : M0 p A} (h : T0 p A ^ κ ∣ y) : xiD p A ^ κ ∣ pD p A y.1 := by
  obtain ⟨z, rfl⟩ := h
  refine ((isUnit_p_bdRPlusWithCoefficients.pow κ).dvd_mul_left).1 ⟨pD p A z.1, ?_⟩
  have : (p : BdRPlusWithCoefficients p A) * pD p A (T0 p A).1 = xiD p A := by
    simpa [xiD, coeffAinfToBdRPlus] using congrArg (fun y : M0 p A => pD p A y.1) T0_spec
  simp [← this, mul_pow, mul_assoc]
theorem ex_iota (hA : Coef p A) : ∃ ι, IsIota p A ι := by
  have := bdRPlus_isAdicComplete_span_xi (p := p) (A := A)
  obtain ⟨G, hG⟩ := ext_ring (m0 p A) (TM p A) ((pD p A).comp (M0 p A).val.toRingHom) (xiD p A)
    amax_exists_pow_dvd_sub_image fun n r h => map_pow (pD p A) _ n ▸ map_dvd (pD p A) (M_xi hA n r h)
  have h1 : ∀ r, G (aM p A r) = coeffAinfToBdRPlus p A r := fun r =>
    sub_eq_zero.1 (D_haus fun n => hG n _ (a0 p A r) (by simp [m0_a0]))
  have h2 : ∀ z, IsLocalization.Away.lift (S := BmaxPlusWithCoefficients p A) (p : AmaxWithCoefficients p A) (g := G) (by simpa using isUnit_p_bdRPlusWithCoefficients)
    (mB p A z) = G z := fun z => IsLocalization.Away.lift_eq _ _ z
  refine ⟨IsLocalization.Away.lift (S := BmaxPlusWithCoefficients p A) (p : AmaxWithCoefficients p A) (g := G) (by simpa using isUnit_p_bdRPlusWithCoefficients),
    fun r => (h2 _).trans (h1 r), ?_⟩
  rintro κ _ ⟨z, rfl⟩
  obtain ⟨r, w, e⟩ := M_decP κ z
  refine ⟨r, G w, ?_⟩
  have := congrArg G e
  simp only [map_add, map_mul, map_pow, map_natCast, h1] at this
  simp only [map_mul, map_pow, map_natCast, h2, this, pow_zero, one_mul]; rfl
def io (hA : Coef p A) : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A := (ex_iota hA).choose
theorem isIota_bmaxToDeRham (hA : Coef p A) : IsIota p A (io hA) := (ex_iota hA).choose_spec
theorem coe_bmaxToDeRham_eq_iota (hA : Coef p A) : ⇑(io hA) = iota p A := by rw [iota, dif_pos (ex_iota hA)]; rfl
theorem io_rB_eq_rD (hA : Coef p A) (r) : io hA (rB p A r) = coeffAinfToBdRPlus p A r := (isIota_bmaxToDeRham hA).1 r
theorem io_mB_aM_eq_rD (hA : Coef p A) (r) : io hA (mB p A (aM p A r)) = coeffAinfToBdRPlus p A r := (isIota_bmaxToDeRham hA).1 r
theorem io_mB_m0_eq_pD (hA : Coef p A) (y : M0 p A) : io hA (mB p A (m0 p A y)) = pD p A y.1 := by
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, -, e⟩ := hn n le_rfl
  refine (isUnit_p_bdRPlusWithCoefficients.pow n).mul_left_cancel ?_
  have h1 := congrArg (fun y => io hA (mB p A (m0 p A y))) e
  have h2 := congrArg (fun y : M0 p A => pD p A y.1) e
  simp only [map_mul, map_pow, map_natCast, m0_a0, io_mB_aM_eq_rD] at h1
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, map_mul, map_pow,
    map_natCast] at h2
  rw [h1, h2]; rfl
theorem p_mul_io_mB_TM_eq_xiD (hA : Coef p A) : p * io hA (mB p A (TM p A)) = xiD p A := by
  simpa [io_mB_aM_eq_rD, xiD] using congrArg (fun y => io hA (mB p A y)) (p_mul_TM_eq_aM_xR (p := p) (A := A))
theorem xiD_pow_dvd_io_mB_iff (hA : Coef p A) (κ : ℕ) (z : AmaxWithCoefficients p A) : xiD p A ^ κ ∣ io hA (mB p A z) ↔ TM p A ^ κ ∣ z := by
  have h : ∀ z, TM p A ^ κ ∣ z → xiD p A ^ κ ∣ io hA (mB p A z) := by
    rintro _ ⟨w, rfl⟩
    refine ((isUnit_p_bdRPlusWithCoefficients.pow κ).dvd_mul_left).1 ⟨io hA (mB p A w), ?_⟩
    simp [← p_mul_io_mB_TM_eq_xiD hA, mul_pow, mul_assoc]
  refine ⟨fun e => ?_, h z⟩
  obtain ⟨y, hy⟩ := amax_exists_pow_dvd_sub_image z κ
  have h1 := dvd_sub e (h _ hy)
  rw [← map_sub, ← map_sub, sub_sub_cancel, io_mB_m0_eq_pD] at h1
  have := map_dvd (m0 p A) (M0_xi hA y κ (D_mem h1))
  rw [map_pow, ← TM] at this
  simpa using dvd_add hy this
theorem bmaxToDeRham_injective (hA : Coef p A) : Function.Injective (io hA) := by
  have key : ∀ z, io hA (mB p A z) = 0 → z = 0 := fun z hz => M_haus fun n => by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, c, hy⟩ := M_dense z 1
      obtain ⟨u, rfl⟩ := M0_sep hA y fun κ => by
        obtain ⟨w, hw⟩ := (xiD_pow_dvd_io_mB_iff hA κ z).1 (hz ▸ dvd_zero _)
        obtain ⟨v, d, hv⟩ := M_dense w 1
        exact ⟨v, by simpa using M_mem (y := y - T0 p A ^ κ * v) (k := 1) ⟨TM p A ^ κ * d - c, by
          rw [map_sub, map_mul, map_pow, ← TM]; linear_combination hw - hy + TM p A ^ κ * hv⟩⟩
      have e : z = p * (m0 p A u + c) := by
        rw [map_mul, map_natCast] at hy; linear_combination hy
      rw [e, pow_succ']
      refine mul_dvd_mul_left _ (ih _ (isUnit_p_bdRPlusWithCoefficients.mul_right_eq_zero.1 ?_))
      simpa [e] using hz
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB y
  rw [key z (by rw [← e, map_mul, hy, mul_zero]), map_zero] at e
  exact (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_right_eq_zero.1 e
theorem smD_io_mB_p_pow_mul (hA : Coef p A) (κ m : ℕ) (z : AmaxWithCoefficients p A) :
    IsSmallInDeRham p A κ m (io hA (mB p A (p ^ (κ + m) * z))) := by
  obtain ⟨r, d, e⟩ := (isIota_bmaxToDeRham hA).2 κ _ ⟨z, rfl⟩
  refine ⟨r, p ^ m * d, ?_⟩
  simp only [map_mul, map_pow, map_natCast] at e ⊢
  linear_combination p ^ m * e
theorem Mor.M_m0 {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') (y : M0 p A) :
    m.M (m0 p A y) = m0 p A' ⟨m.P y.1, m.P_mem _ y.2⟩ := compMap_of _ _ _ _ y
theorem Mor.deRhamMap_apply_localization {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') (h) (y : RP p A) :
    m.D h (pD p A y) = pD p A' (m.P y) := compMap_of _ _ _ _ y
theorem io_naturality {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (hA : Coef p A) (hA' : Coef p A')
    (m : Mor p A A') (h) (y : BmaxPlusWithCoefficients p A) : io hA' (m.B y) = m.D h (io hA y) := by
  have hx : xiD p A' ∣ m.D h (xiD p A) := by
    rw [xiD, xiD, m.morphism_map_toDeRham, m.morphism_map_ainf]
    exact map_dvd _ (map_dvd _ ((xi_dvd _).2 (h _ θ_xi)))
  have key : ∀ z, io hA' (mB p A' (m.M z)) = m.D h (io hA (mB p A z)) := fun z =>
    sub_eq_zero.1 (D_haus fun κ => D_sep hA' κ _ fun k => by
      obtain ⟨y, c, e⟩ := M_dense z (κ + k)
      obtain ⟨r, d, e1⟩ := smD_io_mB_p_pow_mul hA κ k c
      obtain ⟨r', d', e2⟩ := smD_io_mB_p_pow_mul hA' κ k (m.M c)
      obtain ⟨u, hu⟩ := pow_dvd_pow_of_dvd hx κ
      have e3 : io hA' (mB p A' (m.M (m0 p A y))) = m.D h (io hA (mB p A (m0 p A y))) := by
        rw [io_mB_m0_eq_pD, m.M_m0, io_mB_m0_eq_pD, m.deRhamMap_apply_localization]
      refine ⟨r' - m.R r, d' - u * m.D h d, ?_⟩
      rw [sub_eq_iff_eq_add'.1 e]
      simp only [map_add, e3, e1, map_mul m.M, map_pow m.M, map_natCast m.M, e2]
      simp only [map_mul, map_pow, map_natCast, map_sub, m.morphism_map_toDeRham, hu]; ring)
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB y
  refine (isUnit_p_bdRPlusWithCoefficients.pow n).mul_left_cancel ?_
  have := key z
  rw [← m.B_alg, ← e] at this
  simpa using this

end
end PadicHodge
end
section

open Ideal
open scoped Nat TensorProduct

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem cM_cc (s : Acris0 p) : cM p A (cc p s) = m0 p A ⟨iP p A s.1, iP_mem_M0_of_mem_Acris0 p A _ s.2⟩ :=
  compMap_of _ _ _ _ s
theorem cM_alg (a : Ainf p) : cM p A (algebraMap _ _ a) = aM p A (iR p A a) :=
  (cM_cc (ac p a)).trans (congrArg (m0 p A) (Subtype.ext (iP_algebraMap p A a)))
theorem Mor.M_cM {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') (h : Good m.f)
    (y : Acris p) : m.M (cM p A y) = cM p A' (extA h y) := by
  refine sub_eq_zero.1 (M_haus fun n => ?_)
  obtain ⟨s, hs⟩ := isCpl_cc_span_p.dense y n
  obtain ⟨c, hc⟩ := mem_span_singleton_pow_iff_pow_dvd.1 hs
  have e : m.M (cM p A (cc p s)) = cM p A' (extA h (cc p s)) := by
    rw [extendAcris_completionMap, cM_cc, cM_cc, m.M_m0]
    refine congrArg _ (Subtype.ext ?_)
    exact RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
      (j := m.P.comp (iP p A)) (k := (iP p A').comp (extP m.f)) (RingHom.ext fun y => by
        simp [iP_algebraMap, m.P_alg, m.morphism_map_ainf, ainfExtension_algebraMap])) s.1
  refine ⟨m.M (cM p A c) - cM p A' (extA h c), ?_⟩
  simp only [sub_eq_iff_eq_add'.1 hc, map_add, e, map_mul, map_pow, map_natCast]; ring
theorem iM_dvd {b : Ainf p} (h : b ∈ J0 p) : (p : AmaxWithCoefficients p A) ∣ aM p A (iR p A b) := by
  simpa using aM_dvd' (k := 1) (iR_mem_JR_pow (A := A) (by simpa using h))
theorem pow_mem_J {b : Ainf p} (h : nF (c0 b) < 1) : ∃ N, b ^ N ∈ J0 p :=
  (exists_pb_dvd_pow_of_nF_lt_one h).imp fun N h => (mem_J _).2 (by rwa [map_pow])
theorem tiltNorm_coeffZero_mu_lt_one : nF (c0 (mu1 p)) < 1 := by
  have := tiltNorm_sub_one_pow_eq_norm_p _ (untilt_epsilonRoot_pow_eq_one_and_ne_one (p := p)).1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2
  rw [mu1, coeffZero_teichmuller_sub_one, ← pow_lt_one_iff_of_nonneg (tiltNorm_nonneg₄ _)
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), this]
  exact norm_p_lt
theorem ex_mu_div : ∃ U : AmaxWithCoefficients p A, aM p A (iR p A (mu p)) = p * U ∧ ∃ N, (p : AmaxWithCoefficients p A) ∣ U ^ N := by
  obtain ⟨X, hX⟩ := iM_dvd (A := A) (mem_sup_right (theta_xiOf_eq_zero untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2) : xt (ep p) ∈ J0 p)
  obtain ⟨N, hN⟩ := pow_mem_J (tiltNorm_coeffZero_mu_lt_one (p := p))
  refine ⟨aM p A (iR p A (mu1 p)) * X, by rw [mu_eq, map_mul, map_mul, hX]; ring, N, ?_⟩
  rw [mul_pow, ← map_pow, ← map_pow]
  exact (iM_dvd hN).mul_right _
theorem exists_succ_mul_eq_p_pow (n : ℕ) : ∃ c : ℤ_[p], (n + 1) * c = p ^ n := by
  cases n with
  | zero => exact ⟨1, by simp⟩
  | succ n =>
    obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n + 1).succ_ne_zero p
      (Fact.out : p.Prime).ne_one
    have hv : v ≤ n + 1 := by
      have h1 := Nat.le_of_dvd (n + 1).succ_pos ⟨m, e⟩
      have := Nat.lt_pow_self (n := v) (Fact.out : p.Prime).one_lt
      omega
    obtain ⟨u, hu⟩ : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2
      (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm))
    refine ⟨u⁻¹ * p ^ (n + 1 - v), ?_⟩
    rw [← Nat.cast_succ, e]; push_cast
    rw [← hu, mul_assoc, Units.mul_inv_cancel_left, ← pow_add, Nat.add_sub_cancel' hv]
variable (p A) in
def zM : ℤ_[p] →+* AmaxWithCoefficients p A := (aM p A).comp ((iR p A).comp (algebraMap _ _))
theorem log_unit {e : Fl p} (h : e.untilt = 1) :
    ∃ u : AmaxWithCoefficients p A, IsUnit u ∧ cM p A (logT e) = aM p A (iR p A (tm e - 1)) * u := by
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  obtain ⟨U, hU, N0, hN0⟩ := ex_mu_div (p := p) (A := A)
  obtain ⟨b, hb⟩ := mu_dvd h
  set X := U * aM p A (iR p A b) with hX
  set x := aM p A (iR p A (tm e - 1)) with hx
  have h1 : x = p * X := by rw [hx, hb, map_mul, map_mul, hU, mul_assoc]
  have h2 : (p : AmaxWithCoefficients p A) ∣ X ^ N0 := by rw [mul_pow]; exact hN0.mul_right _
  choose c hc using exists_succ_mul_eq_p_pow (p := p)
  let v : ℕ → AmaxWithCoefficients p A := fun N => ∑ n ∈ Finset.range N, (-1) ^ n * zM p A (c n) * X ^ n
  have d : ∀ k M N, N0 * k ≤ M → M ≤ N → (p : AmaxWithCoefficients p A) ^ k ∣ v N - v M := fun k M N a b => by
    induction b with
    | refl => simp
    | step b ih =>
      simp only [v, Nat.succ_eq_add_one, Finset.sum_range_succ, add_sub_right_comm]
      exact dvd_add ih (Dvd.dvd.mul_left (((pow_dvd_pow_of_dvd h2 k).trans (by rw [pow_mul])).trans
        (pow_dvd_pow X (a.trans b))) _)
  obtain ⟨u, hu⟩ := prec_dvd (p : AmaxWithCoefficients p A) (fun k => v (N0 * k)) fun k => d k _ _ le_rfl (by nlinarith)
  have hu' : ∀ k N, N0 * k ≤ N → (p : AmaxWithCoefficients p A) ^ k ∣ u - v N := fun k N a => by
    simpa using dvd_sub (hu k) (d k _ _ le_rfl a)
  refine ⟨u, ?_, sub_eq_zero.1 (M_haus fun k => ?_)⟩
  · obtain ⟨w, hw⟩ := hu' 1 (N0 + 1) (by omega)
    have h3 : c 0 = 1 := by simpa using hc 0
    convert unit_of_pow (p : AmaxWithCoefficients p A) h2
      (∑ n ∈ Finset.range N0, (-1) ^ (n + 1) * zM p A (c (n + 1)) * X ^ n) w using 1
    rw [sub_eq_iff_eq_add'.1 hw, Finset.mul_sum]
    simp only [v, Finset.sum_range_succ', h3, map_one]
    rw [Finset.sum_congr rfl fun n _ => show _ = X * ((-1) ^ (n + 1) * zM p A (c (n + 1)) * X ^ n) by ring]
    ring
  · obtain ⟨s, hs, -⟩ := ex_sq (theta_teichmuller_sub_one h)
    set N := N0 * k + p ^ k
    have h3 := map_dvd (cM p A) ((isLog_logTeichmuller h).spec h (k := k) (N := N) (by omega) (hs N))
    have h4 : cM p A (cc p (s N)) = x * v N := by
      obtain ⟨f, hf⟩ := exists_pow_div_factorial (p := p) N
      have hf' := congrArg (zM p A) hf
      have h5 := congrArg (fun y => cM p A (cc p y)) (hs N)
      simp only [map_mul, map_natCast, map_pow] at h5 hf'
      rw [show cM p A (cc p (ac p _)) = _ from cM_alg _, map_truncatedLogSeries, map_truncatedLogSeries, ← hx] at h5
      refine amax_p_pow_mul_cancel (n := N) ?_
      rw [← hf', mul_right_comm, h5, mul_right_comm, TruncatedLogSeries]
      congr 1
      simp only [v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have h6 := congrArg (zM p A) (hc n)
      have h7 := congrArg (Nat.cast : ℕ → AmaxWithCoefficients p A)
        (Nat.div_mul_cancel (Nat.dvd_factorial n.succ_pos (Finset.mem_range.1 hn)))
      simp only [map_mul, map_add, map_natCast, map_pow, map_one] at h6
      push_cast at h7
      rw [← h7, pow_succ', h1, mul_pow, ← h6]; ring
    rw [map_sub, h4, map_pow, map_natCast] at h3
    convert dvd_sub h3 ((hu' k N (by omega)).mul_left x) using 1; ring
theorem log_assoc {e : Fl p} (h : e.untilt = 1) :
    Associated (mB p A (cM p A (logT e))) (rB p A (iR p A (tm e - 1))) := by
  obtain ⟨u, hu, e⟩ := log_unit (A := A) h
  rw [e, map_mul]
  exact (associated_mul_unit_left _ _ (hu.map _))
theorem t_mu : Associated (tB p A) (rB p A (iR p A (mu p))) := log_assoc untilt_epsilonRoot_pow_eq_one_and_ne_one.1
theorem isUnit_bmaxPlus_padicInt_of_ne_zero {a : ℤ_[p]} (h : a ≠ 0) : IsUnit (rB p A (iR p A (algebraMap _ _ a))) := by
  rw [PadicInt.unitCoeff_spec h]
  simp only [map_mul, map_pow, map_natCast]
  exact ((((Units.isUnit _).map _).map _).map _).mul (isUnit_p_bmaxPlusWithCoefficients.pow _)
theorem t_set (y) (hy : y ∈ muSet p) : Associated (tB p A) (rB p A (iR p A y)) := by
  obtain ⟨e, h1, h2, rfl⟩ := hy
  obtain ⟨a, ha⟩ := exists_padicInt_untilt_rt_eq_ep_pow e h1
  refine Associated.trans ?_ (log_assoc h1)
  rw [logTeichmuller_eq_padicInt_mul_t a ha, map_mul, map_mul, cM_alg]
  refine associated_unit_mul_right _ _ (isUnit_bmaxPlus_padicInt_of_ne_zero ?_)
  rintro rfl
  have := tilt_isAdicComplete_span_pb (p := p)
  exact h2 (sub_eq_zero.1 (haus_dvd (pb p) fun k => by simpa using pFlat_pow_dvd_sub_of_untilt_root_eq (ha k)))
theorem isUnit_rD_iR_of_theta_ne_zero {β : Ainf p} (h : θ p β ≠ 0) : IsUnit (coeffAinfToBdRPlus p A (iR p A β)) := by
  obtain ⟨x, hx⟩ := untilt_surj (θ p β)
  obtain ⟨n, c, hc⟩ := exists_dvd_pFlat_pow₂ (x := x) (by rintro rfl; exact h (hx.symm.trans untilt_zero))
  obtain ⟨w, hw⟩ := (xi_dvd (β * tm c - (p : Ainf p) ^ n)).2 (by
    rw [map_sub, map_mul, theta_teichmuller_eq_untilt₂, ← hx, ← map_mul, ← hc, map_pow, untilt_pb_eq_p]; simp)
  have h1 := congrArg (fun y => coeffAinfToBdRPlus p A (iR p A y)) hw
  have hu := (isUnit_p_bdRPlusWithCoefficients (p := p) (A := A)).pow n
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  simp only [map_sub, map_mul, map_pow, map_natCast] at h1
  refine isUnit_of_mul_isUnit_left (y := coeffAinfToBdRPlus p A (iR p A (tm c))) ?_
  convert hu.mul (D_unit (y := xiD p A * (v * coeffAinfToBdRPlus p A (iR p A w))) (dvd_mul_right _ _)) using 1
  rw [xiD]
  linear_combination h1 - coeffAinfToBdRPlus p A (iR p A (xi p)) * coeffAinfToBdRPlus p A (iR p A w) * hv
theorem isUnit_mu_bdRPlusWithCoefficients : IsUnit (coeffAinfToBdRPlus p A (iR p A (mu1 p))) := isUnit_rD_iR_of_theta_ne_zero (by
  rw [mu1, map_sub, theta_teichmuller_eq_untilt₂, map_one]; exact sub_ne_zero.2 untilt_epsilonRoot_pow_eq_one_and_ne_one.2)
theorem associated_io_tB_xiD (hA : Coef p A) : Associated (io hA (tB p A)) (xiD p A) := by
  refine (t_mu.map (io hA)).trans ?_
  rw [io_rB_eq_rD]
  refine ((mu_assoc.map (iR p A)).map (coeffAinfToBdRPlus p A)).trans ?_
  rw [map_mul, map_mul]
  exact associated_unit_mul_left _ _ isUnit_mu_bdRPlusWithCoefficients
theorem eq_zero_of_t_mul_eq_zero₂ (hA : Coef p A) (y : BmaxPlusWithCoefficients p A) (h : tB p A * y = 0) : y = 0 := by
  obtain ⟨u, hu⟩ := (associated_io_tB_xiD hA).symm
  refine bmaxToDeRham_injective hA ?_
  rw [map_zero]
  refine u.isUnit.mul_right_eq_zero.1 (deRham_eq_zero_of_xi_mul_eq_zero hA _ ?_)
  rw [← mul_assoc, hu, ← map_mul, h, map_zero]
theorem t_phi : (mφ p A).B (tB p A) = p * tB p A := by
  rw [tB, Mor.B_alg, Mor.M_cM _ good_φ]
  exact (congrArg (fun y => mB p A (cM p A y)) extA_frobenius_tC_eq_p_mul).trans (by simp)
theorem t_σ (g : Γ p) : (mσ A g).B (tB p A) = rB p A (iR p A (algebraMap ℤ_[p] _
    (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ))) * tB p A := by
  rw [tB, Mor.B_alg, Mor.M_cM _ (good_σ g)]
  exact (congrArg (fun y => mB p A (cM p A y)) (extA_galois_tC_eq_cyclotomicCharacter_mul g)).trans (by
    simp only [map_mul, cM_alg]; rfl)
theorem R_cont (r : AinfWithCoefficients p A) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, (mσ A g).R r - r ∈ CompletedAinfIdeal p A ^ k := by
  obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r k
  suffices ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, (mσ A g).R (algebraMap _ _ x) - algebraMap _ _ x ∈ CompletedAinfIdeal p A ^ k by
    obtain ⟨U, h1, h2⟩ := this
    refine ⟨U, h1, fun g hg => ?_⟩
    convert sub_mem (add_mem (h2 g hg) ((mσ A g).R_mem hx)) hx using 1
    rw [map_sub]; ring
  clear hx
  induction x with
  | add x y a b =>
    obtain ⟨U, h1, h2⟩ := a
    obtain ⟨V, h3, h4⟩ := b
    refine ⟨U ⊓ V, h1.inter h3, fun g hg => ?_⟩
    convert add_mem (h2 g hg.1) (h4 g hg.2) using 1
    simp only [map_add]; ring
  | tmul a b =>
    obtain ⟨U, h1, h2⟩ := A_cont b k
    refine ⟨U, h1, fun g hg => ?_⟩
    convert mul_mem_left _ (aR p A a) (iR_mem_JR_pow (h2 g hg)) using 1
    rw [Mor.R_tmul, alg_tmul, alg_tmul, map_sub, mul_sub]; rfl
theorem M_cont (z : AmaxWithCoefficients p A) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, (p : AmaxWithCoefficients p A) ^ k ∣ (mσ A g).M z - z := by
  obtain ⟨y, hy⟩ := M_dense z k
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, -, e⟩ := hn n le_rfl
  obtain ⟨U, h1, h2⟩ := R_cont j (n + k)
  refine ⟨U, h1, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := aM_dvd' (h2 g hg)
  have e1 : (p : AmaxWithCoefficients p A) ^ n * m0 p A y = aM p A j := by simpa [m0_a0] using congrArg (m0 p A) e
  have e2 : (mσ A g).M (m0 p A y) - m0 p A y = p ^ k * c := amax_p_pow_mul_cancel (n := n) (by
    rw [map_sub, ← Mor.M_alg, ← e1] at hc
    simp only [map_mul, map_pow, map_natCast] at hc
    linear_combination hc)
  have := map_dvd (mσ A g).M hy
  simp only [map_sub, map_pow, map_natCast] at this
  convert dvd_sub (dvd_add this ⟨c, e2⟩) hy using 1; ring
theorem mu_c0 : c0 (mu p) ≠ 0 := by rw [mu, coeffZero_teichmuller_sub_one]; exact eps_ne
theorem fs3 (hA : Coef p A) (j : ℕ) : ∃ c, ∀ a m,
    IsPowMultipleOfAmax p A (m + c) (tB p A ^ j * rB p A (aR p A a)) → (p : A) ^ m ∣ a := by
  have := A_complete (p := p)
  obtain ⟨c, hc⟩ : ∃ c, mu p ^ j ∉ J0 p ^ c := not_forall.1 fun h =>
    pow_ne_zero j (mu_c0 (p := p)) (by rw [← map_pow, haus_eq _ h, map_zero])
  obtain ⟨I, e, G, hG, h'⟩ := coord_ex hA
  obtain ⟨u, hu, ht⟩ := log_unit (A := A) (untilt_epsilonRoot_pow_eq_one_and_ne_one (p := p)).1
  refine ⟨c, fun a m ⟨z, hz⟩ => h' m a fun i w hw =>
    p_pow_dvd_of_mul_mem_ainfIdeal_pow (c := c) (fun h => hc (pow_le_pow_right c.le_succ h)) m w ?_⟩
  rw [← hw, ← hG.lin]
  refine (hG.mem _ _).1 (aM_dvd hA (((hu.pow j).dvd_mul_left).1 ⟨z, amax_to_bmaxPlus_injective ?_⟩)) i
  simp only [map_mul, map_pow, map_natCast]
  rw [← hz, tB, tC, ht, map_mul, mu, rB, RingHom.comp_apply]; ring

theorem max : T.Max p := fun A _ _ hA =>
  { tf := amax_eq_zero_of_p_mul_eq_zero₃
    complete := isAdicComplete_MA_span_p
    dense := M_dense
    inj := completedAinf_to_bmaxPlus_injective hA
    small := fun x hx => by
      obtain ⟨N, hN⟩ := pow_mem_J (b := tm x) (by rwa [coeffZero_teichmuller])
      obtain ⟨z, hz⟩ := iM_dvd (A := A) hN
      exact ⟨N, z, by simpa [rB] using congrArg (mB p A) hz⟩
    frobenius_xi_eq_p_mul_unit := by
      have := isAdicComplete_MA_span_p (p := p) (A := A)
      obtain ⟨U, hU⟩ := iM_dvd (A := A) (tm_pb_mem_J0 (p := p))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
      obtain ⟨u, hu⟩ := unit_one_add (span {(p : AmaxWithCoefficients p A)})
        (mem_span_singleton.2 (dvd_mul_right _ (-(p ^ k * U ^ p))))
      refine ⟨u, ?_⟩
      rw [hu, xi, map_sub, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow]
      simp only [map_sub, map_natCast, map_pow, hU, mul_pow]
      rw [show (p : AmaxWithCoefficients p A) ^ p = p ^ (2 + k) from congrArg _ hk]; ring
    t_nzd := mem_nonZeroDivisors_iff_left.2 (eq_zero_of_t_mul_eq_zero₂ hA)
    t_phi := t_phi
    t_σ := t_σ
    t_mu := t_mu
    t_set := t_set
    cont := M_cont
    fs3 := fs3 hA }
theorem drs : T.DRs p := fun A _ _ hA =>
  { iota := ⟨io hA, isIota_bmaxToDeRham hA, coe_bmaxToDeRham_eq_iota hA⟩
    iota_inj := coe_bmaxToDeRham_eq_iota hA ▸ bmaxToDeRham_injective hA
    iota_σ := fun g y => coe_bmaxToDeRham_eq_iota hA ▸ io_naturality hA hA (mσ A g) _ y
    iota_t := coe_bmaxToDeRham_eq_iota hA ▸ associated_io_tB_xiD hA
    p_unit := isUnit_p_bdRPlusWithCoefficients
    mu1 := isUnit_mu_bdRPlusWithCoefficients
    nzd := mem_nonZeroDivisors_iff_left.2 (deRham_eq_zero_of_xi_mul_eq_zero hA)
    complete := bdRPlus_isAdicComplete_span_xi
    bdd := D_bdd
    sep := D_sep hA
    inv := D_inv
    int := fun r h => by simpa using D_int hA (k := 1) (by simpa using h) }
theorem nat : T.Nat p where
  iota_x A A' _ _ _ _ x hA hA' y := by
    rw [← coe_bmaxToDeRham_eq_iota hA, ← coe_bmaxToDeRham_eq_iota hA']; exact io_naturality hA hA' (mx x) _ y
  fin := nat_fin

end
end PadicHodge
end
section

open Ideal
open scoped TensorProduct

namespace PadicHodge
noncomputable section
section
variable {S : Type} [CommRing S]
theorem surj_ker (π U : S) [IsAdicComplete (span {π}) S] (f : S →+ S) (hf : ∀ x, f (π * x) = π * f x)
    (Q : S → Prop) (h : ∀ y, Q y → ∃ z w y', f z = 0 ∧ Q y' ∧ y = z + U * w + π * y') (y : S) (hy : Q y) :
    ∃ z w, f z = 0 ∧ y = z + U * w := by
  choose! Z W Y h0 h1 h2 using h
  have hf2 : ∀ n x, f (π ^ n * x) = π ^ n * f x := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hf, ih, mul_assoc]
  have hS : ∀ n, Q (Y^[n] y) := fun n => by
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1 _ ih
  have e : ∀ n, y = ∑ i ∈ Finset.range n, π ^ i * Z (Y^[i] y) +
      U * ∑ i ∈ Finset.range n, π ^ i * W (Y^[i] y) + π ^ n * Y^[n] y := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Function.iterate_succ_apply']
      linear_combination ih + π ^ n * h2 _ (hS n)
  obtain ⟨L, hL⟩ := sum_lim π fun i => Z (Y^[i] y)
  obtain ⟨L', hL'⟩ := sum_lim π fun i => W (Y^[i] y)
  refine ⟨L, L', haus_dvd π fun n => ?_, sub_eq_zero.1 (haus_dvd π fun n => ?_)⟩
  · obtain ⟨c, hc⟩ := hL n
    exact ⟨f c, by rw [hc, map_add, map_sum, hf2]; simp [hf2, h0 _ (hS _)]⟩
  · obtain ⟨c, hc⟩ := hL n
    obtain ⟨c', hc'⟩ := hL' n
    exact ⟨Y^[n] y - c - U * c', by linear_combination e n - hc - U * hc'⟩
theorem one_add_pow_sq (y : S) (n : ℕ) : ∃ c, (1 + y) ^ n = 1 + n * y + y ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨n + c + y * c, by rw [pow_succ, hc]; push_cast; ring⟩
theorem pow_p_step (p k : ℕ) (a : S) : ∃ c, (1 + (p : S) ^ (k + 1) * a) ^ p = 1 + p ^ (k + 2) * (a + p ^ k * c) := by
  obtain ⟨c, hc⟩ := one_add_pow_sq ((p : S) ^ (k + 1) * a) p
  exact ⟨a ^ 2 * c, by rw [hc]; ring⟩
end

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem φM_i (b : Ainf p) : (mφ p A).M (aM p A (iR p A b)) = aM p A (iR p A (φA b)) := by
  rw [Mor.M_alg, Mor.morphism_map_ainf]; rfl
theorem step2 {U : AmaxWithCoefficients p A} (hU : aM p A (iR p A (mu p)) = p * U) (z : AmaxWithCoefficients p A) :
    ∃ r w, (mφ p A).M z = aM p A r + U * w := by
  refine M_dec' (mφ p A).M.toAddMonoidHom U (by simp) (fun ⟨y, hy⟩ => ?_) z
  change ∃ r w, (mφ p A).M _ = _
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e⟩ := id hy
    rw [J0_eq, mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, e'⟩ := step_div (x := mu p) (a := tm (pb p) ^ p) (by
      have hp := (Fact.out : p.Prime)
      rw [mu, coeffZero_teichmuller_sub_one, map_pow, coeffZero_teichmuller, ← one_pow p, ← sub_pow_char]
      refine pow_dvd_pow_of_dvd ?_ _
      rw [tilt_dvd_iff_nF_le, tiltNorm_pFlat₄, ← tiltNorm_sub_one_pow_eq_norm_p _ untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2]
      exact pow_le_of_le_one (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _) (Nat.sub_ne_zero_of_lt hp.one_lt))
    have e1 : (p : AmaxWithCoefficients p A) * m0 p A ⟨y, Algebra.subset_adjoin hy⟩ =
        aM p A (iR p A (a * p + b * tm (pb p))) := by
      rw [← map_natCast (m0 p A), ← map_mul]; exact congrArg _ (Subtype.ext e)
    have e2 := congrArg (mφ p A).M e1
    rw [φM_i, map_mul, map_natCast, map_add φA, map_mul φA, map_mul φA, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow, e'] at e2
    refine ⟨iR p A (φA a + φA b * d), aM p A (iR p A (φA b * c)), amax_p_pow_mul_cancel (n := 1) ?_⟩
    simp only [map_add, map_mul, map_natCast, hU] at e2 ⊢
    linear_combination e2
  | algebraMap r => exact ⟨(mφ p A).R r, 0, by rw [mul_zero, add_zero]; exact Mor.M_alg (mφ p A) r⟩
  | add x y hx hy a b =>
    obtain ⟨r, w, a⟩ := a
    obtain ⟨s, v, b⟩ := b
    refine ⟨r + s, w + v, ?_⟩
    change (mφ p A).M (m0 p A ((⟨x, hx⟩ : M0 p A) + ⟨y, hy⟩)) = _
    simp only [map_add, a, b]; ring
  | mul x y hx hy a b =>
    obtain ⟨r, w, a⟩ := a
    obtain ⟨s, v, b⟩ := b
    refine ⟨r * s, w * aM p A s + aM p A r * v + U * w * v, ?_⟩
    change (mφ p A).M (m0 p A ((⟨x, hx⟩ : M0 p A) * ⟨y, hy⟩)) = _
    simp only [map_mul, a, b]; ring
theorem φR_i (m : ℕ) (b : Ainf p) : ((mφ p A).R ^ m) (iR p A b) = iR p A (Φ m b) := by
  rw [← Φ_eq, RingHom.coe_pow]
  exact (Function.Semiconj.iterate_right (fun b => ((mφ p A).morphism_map_ainf b).symm) m b).symm
theorem φM_a (m : ℕ) (r : AinfWithCoefficients p A) : ((mφ p A).M ^ m) (aM p A r) = aM p A (((mφ p A).R ^ m) r) := by
  rw [RingHom.coe_pow, RingHom.coe_pow]
  exact (Function.Semiconj.iterate_right (fun b => ((mφ p A).M_alg b).symm) m r).symm
theorem φB_m (m : ℕ) (r : AmaxWithCoefficients p A) : (mφ p A).B^[m] (mB p A r) = mB p A (((mφ p A).M ^ m) r) := by
  rw [RingHom.coe_pow]
  exact (Function.Semiconj.iterate_right (fun b => ((mφ p A).B_alg b).symm) m r).symm
theorem step1R (hA : Coef p A) (r : AinfWithCoefficients p A) (h : ∀ m, xR p A ∣ ((mφ p A).R ^ m) r) : iR p A (mu p) ∣ r := by
  obtain ⟨I, e, G, hG, -⟩ := coord_ex hA
  refine (hG.dvd (mul_J mu_c0) r).2 fun i => step1 _ fun m => (xi_dvd _).1 ?_
  have := (hG.dvd (mul_J c0_xi_ne) _).1 (h m) i
  rw [RingHom.coe_pow] at this
  rwa [← Φ_eq, ← Function.Semiconj.iterate_right (f := fun r => G r i) (ga := (mφ p A).R) (gb := φA)
    (fun r => hG.mor (mφ p A) rfl r i) m r]
theorem fs4 (hA : Coef p A) (x : BmaxPlusWithCoefficients p A) (h : ∀ m, xiD p A ∣ io hA (((mφ p A).B)^[m + 1] x)) :
    tB p A ∣ (mφ p A).B x := by
  obtain ⟨U, hU, -⟩ := ex_mu_div (p := p) (A := A)
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB x
  obtain ⟨r, w, e1⟩ := step2 hU z
  have e2 : (p : BmaxPlusWithCoefficients p A) ^ (n + 1) * (mφ p A).B x =
      mB p A (aM p A (p * r) + aM p A (iR p A (mu p)) * w) := by
    have := congrArg (mφ p A).B e
    rw [Mor.B_alg, e1] at this
    simp only [map_add, map_mul, map_pow, map_natCast, hU] at this ⊢
    linear_combination p * this
  obtain ⟨s, hs⟩ := step1R hA (p * r) fun m => by
    have h1 := congrArg (fun y => io hA ((mφ p A).B^[m] y)) e2
    simp only [φB_m] at h1
    rw [← RingHom.coe_pow, map_mul, map_mul, RingHom.coe_pow, ← Function.iterate_succ_apply,
      map_add, map_mul _ _ w, φM_a, φM_a, φR_i, map_add, map_add, io_mB_aM_eq_rD, map_mul (mB p A),
      map_mul (io hA) (mB p A _), io_mB_aM_eq_rD] at h1
    have h2 : xiD p A ∣ coeffAinfToBdRPlus p A (iR p A (Φ m (mu p))) := map_dvd _ (map_dvd _ ((xi_dvd _).2 (by
      rw [mu, map_sub, iterFrobenius_teichmuller, map_one, theta_teichmuller_sub_one (by rw [map_pow, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, one_pow])])))
    exact pow_one (xR p A) ▸ D_int hA (k := 1) (r := ((mφ p A).R ^ m) (p * r)) (by
      rw [pow_one, eq_sub_of_add_eq h1.symm]; exact dvd_sub ((h m).mul_left _) (h2.mul_right _))
  refine t_mu.dvd.trans (((isUnit_p_bmaxPlusWithCoefficients.pow (n + 1)).dvd_mul_left).1 ?_)
  rw [e2, hs, map_mul, ← mul_add, map_mul]
  exact dvd_mul_right _ _
theorem mem_range_of_frobenius_fixed (hA : Coef p A) (z : AmaxWithCoefficients p A) (h : (mφ p A).M z = z) : ∃ a, z = aM p A (aR p A a) := by
  have := isAdicComplete_completedAinfIdeal (p := p) (A := A)
  obtain ⟨V, hV⟩ := iM_dvd (A := A) (tm_pb_mem_J0 (p := p))
  obtain ⟨r', w', e'⟩ : ∃ r' w', z = aM p A r' + V * w' :=
    M_dec' (AddMonoidHom.id _) V (fun _ => rfl) (fun y => by
      obtain ⟨n, hn⟩ := M0_rep y
      obtain ⟨j, hj, e⟩ := hn (n + 1) n.le_succ
      have hJ : CompletedAinfIdeal p A = span {(p : AinfWithCoefficients p A)} ⊔ span {iR p A (tm (pb p))} := by
        simp [CompletedAinfIdeal, ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat, Ideal.map_sup, map_span]
      rw [hJ] at hj
      obtain ⟨r, u, hu, rfl⟩ := sup_pow_dec hj
      rw [← hJ] at hu
      obtain ⟨w, hw⟩ := ex_div hu
      refine ⟨r, m0 p A w, amax_p_pow_mul_cancel (n := n + 1) ?_⟩
      have e1 := congrArg (m0 p A) e
      have e2 := congrArg (m0 p A) hw
      simp only [map_add, map_mul, map_pow, map_natCast, m0_a0, hV] at e1 e2
      rw [AddMonoidHom.id_apply, e1, ← e2]; ring) z
  have H : ∀ m, ∃ r, (p : AmaxWithCoefficients p A) ^ m ∣ z - aM p A r := fun m => by
    have h1 : ((mφ p A).M ^ m) z = z := by rw [RingHom.coe_pow]; exact Function.iterate_fixed h m
    have h2 := congrArg ((mφ p A).M ^ m) hV
    rw [φM_a, φR_i, iterFrobenius_teichmuller, tiltTeichmuller_pow, map_mul, map_natCast] at h2
    obtain ⟨c, hc⟩ := aM_dvd' (iR_mem_JR_pow (A := A) (pow_le_pow_right
      (Nat.lt_pow_self (n := m) (Fact.out : p.Prime).one_lt) (pow_mem_pow (tm_pb_mem_J0 (p := p)) (p ^ m))))
    have h3 : ((mφ p A).M ^ m) V = p ^ m * c := amax_p_pow_mul_cancel (n := 1) (by
      rw [pow_one, ← h2, hc, pow_succ]; ring)
    refine ⟨((mφ p A).R ^ m) r', c * ((mφ p A).M ^ m) w', ?_⟩
    rw [← φM_a, ← mul_assoc, ← h3, ← map_mul, sub_eq_iff_eq_add', ← map_add, ← e', h1]
  choose r hr using H
  obtain ⟨L, hL⟩ := prec_seq (CompletedAinfIdeal p A) r fun k => aM_dvd hA (by
    convert dvd_sub (hr k) ((pow_dvd_pow _ k.le_succ).trans (hr (k + 1))) using 1
    rw [map_sub]; ring)
  have e : z = aM p A L := sub_eq_zero.1 (M_haus fun k => by
    convert dvd_sub (hr k) (aM_dvd' (hL k)) using 1
    rw [map_sub]; ring)
  rw [e, Mor.M_alg] at h
  obtain ⟨I, e0, G, hG, -⟩ := coord_ex hA
  obtain ⟨a, rfl⟩ := (hG.coef L).1 fun i => ai.fix _
    ((hG.mor (mφ p A) rfl L i).symm.trans (by rw [aM_inj hA h]))
  exact ⟨a, e⟩
theorem xiD_pow_dvd_of_pow_succ_dvd_mul (hA : Coef p A) (j : ℕ) {x : BdRPlusWithCoefficients p A} (h : xiD p A ^ (j + 1) ∣ xiD p A * x) :
    xiD p A ^ j ∣ x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, sub_eq_zero.1 (deRham_eq_zero_of_xi_mul_eq_zero hA _ (by linear_combination hc))⟩
theorem fs2 (hA : Coef p A) (j : ℕ) (x : BmaxPlusWithCoefficients p A) (h : (mφ p A).B x = (p : BmaxPlusWithCoefficients p A) ^ j * x)
    (h' : xiD p A ^ j ∣ io hA x) : ∃ a c, (p : BmaxPlusWithCoefficients p A) ^ c * x = tB p A ^ j * rB p A (aR p A a) := by
  induction j generalizing x with
  | zero =>
    obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB x
    obtain ⟨a, rfl⟩ := mem_range_of_frobenius_fixed hA z (amax_to_bmaxPlus_injective (by
      rw [← Mor.B_alg, ← e, map_mul, h]; simp))
    exact ⟨a, n, by rw [e, pow_zero, one_mul]; rfl⟩
  | succ j ih =>
    have h1 : ∀ m, ∃ k, (mφ p A).B^[m] x = p ^ k * x := fun m => by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + (j + 1), by
          rw [Function.iterate_succ_apply', hk, map_mul, h, map_pow, map_natCast]; ring⟩
    have h2 := fs4 hA x fun m => by
      obtain ⟨k, hk⟩ := h1 (m + 1)
      rw [hk, map_mul]
      exact ((dvd_pow_self _ j.succ_ne_zero).trans h').mul_left _
    rw [h, (isUnit_p_bmaxPlusWithCoefficients.pow _).dvd_mul_left] at h2
    obtain ⟨y, rfl⟩ := h2
    obtain ⟨u, hu⟩ := (associated_io_tB_xiD hA).symm
    obtain ⟨a, c, e⟩ := ih y (sub_eq_zero.1 (isUnit_p_bmaxPlusWithCoefficients.mul_right_eq_zero.1 (eq_zero_of_t_mul_eq_zero₂ hA _ (by
      rw [map_mul, t_phi] at h; linear_combination h)))) (by
      rw [map_mul, ← hu, mul_assoc] at h'
      exact u.isUnit.dvd_mul_left.1 (xiD_pow_dvd_of_pow_succ_dvd_mul hA j h'))
    exact ⟨a, c, by linear_combination tB p A * e⟩

end
end PadicHodge
end
section

open Ideal
open scoped TensorProduct

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem ex_ell (hA : Coef p A) (b : Ainf p) : ∃ l : AmaxWithCoefficients p A, (mφ p A).M l = p * l ∧
    ∃ r w, l = p * aM p A (iR p A b) + p ^ 2 * aM p A r + TM p A * w := by
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  obtain ⟨x, hx⟩ := untilt_surj (p := p) (1 + (p : PadicComplexIntegers₃ p) ^ 2 * θ p b)
  have h1 : ∀ n, ∃ g w : Ainf p, tm x ^ p ^ n = 1 + (p : Ainf p) ^ (n + 2) * (b + p * g) + xi p * w := fun n => by
    have : ∃ γ : PadicComplexIntegers₃ p, (1 + (p : PadicComplexIntegers₃ p) ^ 2 * θ p b) ^ p ^ n = 1 + (p : PadicComplexIntegers₃ p) ^ (n + 2) * (θ p b + p * γ) := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨γ, h⟩ := ih
        obtain ⟨c, hc⟩ := pow_p_step p (n + 1) (θ p b + p * γ)
        exact ⟨γ + p ^ n * c, by rw [pow_succ p n, pow_mul, h, hc]; ring⟩
    obtain ⟨γ, h⟩ := this
    obtain ⟨g, rfl⟩ := θ_surj γ
    obtain ⟨w, hw⟩ := (xi_dvd (tm x ^ p ^ n - (1 + (p : Ainf p) ^ (n + 2) * (b + (p : Ainf p) * g)))).2 (by
      simp only [map_sub, map_pow, theta_teichmuller_eq_untilt₂, hx, h, map_add, map_mul, map_one, map_natCast, sub_self])
    exact ⟨g, w, by linear_combination hw⟩
  set u := aM p A (iR p A (tm x)) with hu
  have h2 : ∀ n, ∃ a : AmaxWithCoefficients p A, u ^ p ^ n = 1 + p ^ (n + 1) * a := fun n => by
    induction n with
    | zero =>
      obtain ⟨g, w, e⟩ := h1 0
      have := congrArg (fun y => aM p A (iR p A y)) e
      simp only [map_add, map_mul, map_pow, map_natCast, map_one, ← p_mul_TM_eq_aM_xR] at this
      exact ⟨p * (aM p A (iR p A b) + p * aM p A (iR p A g)) + TM p A * aM p A (iR p A w), by
        rw [this]; ring⟩
    | succ n ih =>
      obtain ⟨a, h⟩ := ih
      obtain ⟨c, hc⟩ := pow_p_step p n a
      exact ⟨_, by rw [pow_succ p n, pow_mul, h, hc]⟩
  choose a ha using h2
  obtain ⟨l, hl⟩ := prec_dvd (p : AmaxWithCoefficients p A) a fun n => by
    obtain ⟨c, hc⟩ := pow_p_step p n (a n)
    rw [← ha, ← pow_mul, ← pow_succ, ha] at hc
    exact ⟨c, amax_p_pow_mul_cancel (n := n + 2) (by linear_combination hc)⟩
  refine ⟨l, sub_eq_zero.1 (M_haus fun n => ?_), ?_⟩
  · have h3 := congrArg (mφ p A).M (ha n)
    rw [map_pow, hu, φM_i, frobenius_teichmuller_ainf₂, tiltTeichmuller_pow, map_pow, map_pow, ← hu, ← pow_mul, ← pow_succ', ha] at h3
    simp only [map_add, map_mul, map_pow, map_natCast, map_one] at h3
    have h4 : (mφ p A).M (a n) = p * a (n + 1) := amax_p_pow_mul_cancel (n := n + 1) (by linear_combination -h3)
    have h5 := map_dvd (mφ p A).M (hl n)
    rw [map_pow, map_natCast, map_sub, h4] at h5
    convert dvd_sub h5 (((pow_dvd_pow _ n.le_succ).trans (hl (n + 1))).mul_left p) using 1; ring
  · obtain ⟨c, hc⟩ := hl 2
    obtain ⟨s, v, rfl⟩ := M_dec c
    obtain ⟨g, w, e⟩ := h1 2
    have h3 := congrArg (fun y => aM p A (iR p A y)) e
    simp only [map_add, map_mul, map_pow, map_natCast, map_one, ← hu, ha] at h3
    obtain ⟨w', hw⟩ := (xiD_pow_dvd_io_mB_iff hA 1 (a 2 - p * aM p A (iR p A (b + p * g)))).1 (by
      refine ((isUnit_p_bdRPlusWithCoefficients.pow 3).dvd_mul_left).1 ⟨io hA (mB p A (aM p A (iR p A w))), ?_⟩
      have h4 : (p : AmaxWithCoefficients p A) ^ 3 * (a 2 - p * aM p A (iR p A (b + p * g))) =
          aM p A (xR p A) * aM p A (iR p A w) := by
        simp only [map_add, map_mul, map_natCast]; linear_combination h3
      have h5 := congrArg (fun y => io hA (mB p A y)) h4
      simp only [map_mul, map_pow, map_natCast] at h5
      rw [h5, io_mB_aM_eq_rD, pow_one]; rfl)
    refine ⟨s + iR p A g, w' + p ^ 2 * v, ?_⟩
    simp only [map_add, map_mul, map_natCast] at hw ⊢
    linear_combination hc + hw
theorem φM_a' (a : A) : (mφ p A).M (aM p A (aR p A a)) = aM p A (aR p A a) := by
  rw [Mor.M_alg, Mor.morphism_map_coeff]; rfl
theorem approx_θ (hA : Coef p A) (h : ℕ) (r : AinfWithCoefficients p A) : ∃ z w r', (mφ p A).M z = p ^ (h + 1) * z ∧
    p ^ (h + 1) * aM p A r = z + TM p A * w + p * (p ^ (h + 1) * aM p A r') := by
  obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r 1
  suffices ∃ z w r', (mφ p A).M z = p ^ (h + 1) * z ∧
      p ^ (h + 1) * aM p A (algebraMap _ _ x) = z + TM p A * w + p * (p ^ (h + 1) * aM p A r') by
    obtain ⟨z, w, r', h1, h2⟩ := this
    rw [pow_one, JR_eq_span_p_sup_span_xi, ← span_insert, mem_span_pair] at hx
    obtain ⟨c, d, e⟩ := hx
    refine ⟨z, w + p ^ (h + 2) * aM p A d, r' + c, h1, ?_⟩
    have := congrArg (aM p A) e
    simp only [map_add, map_mul, map_sub, map_natCast, ← p_mul_TM_eq_aM_xR] at this ⊢
    linear_combination h2 - p ^ (h + 1) * this
  clear hx
  induction x with
  | add x y a b =>
    obtain ⟨z, w, r, h1, h2⟩ := a
    obtain ⟨z', w', r', h3, h4⟩ := b
    refine ⟨z + z', w + w', r + r', by rw [map_add, h1, h3, mul_add], ?_⟩
    simp only [map_add]
    linear_combination h2 + h4
  | tmul a b =>
    obtain ⟨l, h1, s, v, h2⟩ := ex_ell hA (1 : Ainf p)
    rw [alg_tmul, map_mul]
    induction h with
    | zero =>
      obtain ⟨l', h3, s', v', h4⟩ := ex_ell hA b
      refine ⟨aM p A (aR p A a) * l', -(aM p A (aR p A a) * v'), -(aR p A a * s'), ?_, ?_⟩
      · rw [map_mul, φM_a', h3]; ring
      · simp only [map_neg, map_mul]; rw [h4]; ring
    | succ h ih =>
      obtain ⟨z, w, r, h3, h4⟩ := ih
      refine ⟨z * l, w * l - p ^ (h + 1) * (aM p A (aR p A a) * aM p A (iR p A b) - p * aM p A r) * v,
        r - s * (aR p A a * iR p A b - p * r), by rw [map_mul, h1, h3]; ring, ?_⟩
      simp only [map_one, map_sub, map_mul, map_natCast] at h2 ⊢
      linear_combination l * h4 -
        p ^ (h + 1) * (aM p A (aR p A a) * aM p A (iR p A b) - p * aM p A r) * h2
theorem surj_θ (hA : Coef p A) (h : ℕ) (r : AinfWithCoefficients p A) : ∃ z w, (mφ p A).M z = p ^ (h + 1) * z ∧
    p ^ (h + 1) * aM p A r = z + TM p A * w := by
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  obtain ⟨z, w, h1, h2⟩ := surj_ker (p : AmaxWithCoefficients p A) (TM p A)
    ((mφ p A).M.toAddMonoidHom - AddMonoidHom.mulLeft ((p : AmaxWithCoefficients p A) ^ (h + 1)))
    (fun x => by simp; ring) (fun y => ∃ r, y = p ^ (h + 1) * aM p A r) (by
      rintro _ ⟨r, rfl⟩
      obtain ⟨z, w, r', h1, h2⟩ := approx_θ hA h r
      exact ⟨z, w, _, by simp [h1], ⟨r', rfl⟩, h2⟩) _ ⟨r, rfl⟩
  exact ⟨z, w, by simpa [sub_eq_zero] using h1, h2⟩
theorem exists_frobenius_eigenvector_amax_xi_pow_dvd_sub (hA : Coef p A) (h : ℕ) : ∃ c, ∀ r, ∃ z, (mφ p A).M z = p ^ h * z ∧
    xiD p A ^ h ∣ io hA (mB p A z) - p ^ c * coeffAinfToBdRPlus p A r := by
  induction h with
  | zero => exact ⟨0, fun r => ⟨0, by simp, by simp⟩⟩
  | succ h ih =>
    obtain ⟨c, ih⟩ := ih
    obtain ⟨v, hv⟩ := associated_io_tB_xiD hA
    obtain ⟨a, s, d, e⟩ := D_bdd h (v : BdRPlusWithCoefficients p A)
    refine ⟨c + a + h + 1 + (h + 1), fun r => ?_⟩
    obtain ⟨z, w, h1, h2⟩ := surj_θ hA h r
    obtain ⟨r1, d1, e1⟩ := (isIota_bmaxToDeRham hA).2 h _ ⟨w, rfl⟩
    obtain ⟨z2, h3, d2, h4⟩ := ih (s * r1)
    have ht : (mφ p A).M (cM p A (tC p)) = p * cM p A (tC p) := amax_to_bmaxPlus_injective (by
      rw [← Mor.B_alg, map_mul, map_natCast]; exact t_phi)
    obtain ⟨u, hu⟩ := (associated_io_tB_xiD hA).symm
    refine ⟨p ^ (c + a + h + 1) * z + cM p A (tC p) * z2, ?_,
      u * (d2 - p ^ c * (d * (coeffAinfToBdRPlus p A r1 + xiD p A ^ h * d1) + coeffAinfToBdRPlus p A s * d1)), ?_⟩
    · simp only [map_add, map_mul, map_pow, map_natCast, ht, h1, h3]; ring
    · have h5 := congrArg (fun y => io hA (mB p A y)) h2
      have h6 := p_mul_io_mB_TM_eq_xiD hA
      simp only [map_add, map_mul, map_pow, map_natCast, io_mB_aM_eq_rD, pow_zero, one_mul] at h5 h4 e e1 ⊢
      rw [← tB]
      set t := io hA (tB p A)
      set W := io hA (mB p A w)
      linear_combination (-(p : BdRPlusWithCoefficients p A) ^ (c + a + h + 1)) * h5 - p ^ (c + a + h) * W * h6 + t * h4
        + p ^ (c + a + h) * W * hv - p ^ c * t * (p ^ h * W) * e
        - p ^ c * t * (coeffAinfToBdRPlus p A s + xiD p A ^ h * d) * e1
        - xiD p A ^ h * (d2 - p ^ c * (d * (coeffAinfToBdRPlus p A r1 + xiD p A ^ h * d1) + coeffAinfToBdRPlus p A s * d1)) * hu

theorem fs : T.FundamentalExactSequenceAllCoeffs p := fun A _ _ hA =>
  { fs1 := fun h => by
      obtain ⟨c, H⟩ := exists_frobenius_eigenvector_amax_xi_pow_dvd_sub hA h
      refine ⟨c, fun r => ?_⟩
      obtain ⟨z, h1, h2⟩ := H r
      obtain ⟨x, hx⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A)).pow c).dvd (a := mB p A z)
      refine ⟨x, ⟨z, by simp [hx]⟩, (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel ?_, ?_⟩
      · have := congrArg (mB p A) h1
        rw [← Mor.B_alg, map_mul, hx] at this
        simp only [map_mul, map_pow, map_natCast] at this
        linear_combination this
      · rw [hx, map_mul, map_pow, map_natCast, ← mul_sub, (isUnit_p_bdRPlusWithCoefficients.pow c).dvd_mul_left, coe_bmaxToDeRham_eq_iota] at h2
        exact h2
    fs2 := coe_bmaxToDeRham_eq_iota hA ▸ fs2 hA
    fs4 := coe_bmaxToDeRham_eq_iota hA ▸ fs4 hA }

end
end PadicHodge
end
