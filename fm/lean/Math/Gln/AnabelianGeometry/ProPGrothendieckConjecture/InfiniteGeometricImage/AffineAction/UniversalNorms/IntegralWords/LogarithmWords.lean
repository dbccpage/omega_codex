import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.IntegralWords.TrivialModPrime

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U V O : Subgroup Y.Q} {κ : MulAut Y.Q}

theorem pullback_sub_one_eq_prime_smul {a a' : Y.Q → ℤ_[p]} (e : a ∘ κ - a = (p : ℤ_[p]) • a') : (pb κ - 1) (zC p ∘ a) = (p : ℂ_[p]) • (zC p ∘ a') := funext fun z => by
  have := congrArg (zC p) (congrFun e z)
  simpa using this

theorem isNormPair_pb_sub_one_pow (hI : IsIntersectionPairingFamily I) (cU : IsOpenCharacteristicSubgroup U) (cV : IsOpenCharacteristicSubgroup V) (le : V ≤ U) (cκ : Continuous κ) (hκ : HasMultiplier₂ κ 1) (T : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ κ = f)
    {a b : Y.Q → ℤ_[p]} (h : isNormPair U V a b) (i : ℕ) : ∃ a' b', isNormPair U V a' b' ∧ ((pb κ - 1) ^ i) (zC p ∘ a) = (p : ℂ_[p]) ^ i • (zC p ∘ a') ∧
      ((pb κ - 1) ^ i) (zC p ∘ b) = (p : ℂ_[p]) ^ i • (zC p ∘ b') := by
  induction i with
  | zero => exact ⟨a, b, h, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨a', b', h', ea, eb⟩ := ih
    obtain ⟨a'', ha'', e1⟩ := comp_sub_eq_prime_smul cV cκ T h'.1
    have h2 := isNormPair_sub cV.1 (isNormPair_comp hI cU cV le cκ hκ h') h'
    rw [e1] at h2
    obtain ⟨b'', h3, e2⟩ := isNormPair_of_smul hI cU cV le _ ha'' h2
    exact ⟨a'', b'', h3, by rw [pow_succ', Module.End.mul_apply, ea, map_smul, pullback_sub_one_eq_prime_smul e1, smul_smul, ← pow_succ],
      by rw [pow_succ', Module.End.mul_apply, eb, map_smul, pullback_sub_one_eq_prime_smul e2, smul_smul, ← pow_succ]⟩

theorem exists_padicInt_log_coeff_mul_prime_pow (i : ℕ) : ∃ c : ℤ_[p], zC p c = ((-1) ^ i / (i + 1) : ℂ_[p]) * (p : ℂ_[p]) ^ (i + 1) := by
  obtain ⟨v, u, hu, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i + 1) (by omega) p hp.out.ne_one
  have uu : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hu ?_)
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (u : ℤ)).1 (by simpa using h)
    exact_mod_cast this
  obtain ⟨w, hw⟩ := uu.exists_right_inv
  have vle : v ≤ i + 1 := by
    have h1 : p ^ v ≤ i + 1 := e ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hu (h ▸ dvd_zero p))
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le vle
  refine ⟨(-1) ^ i * ((p : ℤ_[p]) ^ r * w), ?_⟩
  have i0 : ((i : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have e' : ((i : ℂ_[p]) + 1) = (p : ℂ_[p]) ^ v * (u : ℂ_[p]) := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ_[p]) e
  have hw' : (u : ℂ_[p]) * zC p w = 1 := by
    have := congrArg (zC p) hw
    simpa using this
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [div_mul_eq_mul_div, eq_div_iff i0, hr, pow_add, e']
  linear_combination ((-1) ^ i * (p : ℂ_[p]) ^ r * (p : ℂ_[p]) ^ v) * hw'

theorem eqOnHomology_pow_zero_of_le {A : Module.End ℂ_[p] (Y.Q → ℂ_[p])} {m n : ℕ} (h : EqOnHomology O (A ^ m) 0) (le : m ≤ n) : EqOnHomology O (A ^ n) 0 := fun l hl => by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm, pow_add, Module.End.mul_apply, h l hl]; simp

theorem isNormPair_lg_via_log (hI : IsIntersectionPairingFamily I) (cU : IsOpenCharacteristicSubgroup U) (cV : IsOpenCharacteristicSubgroup V) (le : V ≤ U) (cκ : Continuous κ) (hκ : HasMultiplier₂ κ 1) (T : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ κ = f)
    {m : ℕ} (zV : EqOnHomology V ((pb κ - 1) ^ m) 0) (zU : EqOnHomology U ((pb κ - 1) ^ m) 0) {a b : Y.Q → ℤ_[p]} (h : isNormPair U V a b) :
    ∃ a' b', isNormPair U V a' b' ∧ zC p ∘ a' = lg κ (zC p ∘ a) ∧ zC p ∘ b' = lg κ (zC p ∘ b) := by
  choose α β hh ea eb using isNormPair_pb_sub_one_pow hI cU cV le cκ hκ T h
  choose c hc using exists_padicInt_log_coeff_mul_prime_pow (p := p)
  refine ⟨∑ i ∈ Finset.range m, c i • α (i + 1), ∑ i ∈ Finset.range m, c i • β (i + 1),
    isNormPair_sum cV.1 _ c (a := fun i => α (i + 1)) (b := fun i => β (i + 1)) (fun i => hh (i + 1)), ?_, ?_⟩
  · have := P.log_pow_form_eq_smul (⟨m, zV, rfl⟩ : IsUnipotentLogarithm V κ _) 1 (isForm_padicComplex_comp h.1)
    simp only [pow_one, one_smul] at this
    rw [this]
    funext z
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ea, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_sum, smul_eq_mul, map_mul, hc]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have := P.log_pow_form_eq_smul (⟨m, zU, rfl⟩ : IsUnipotentLogarithm U κ _) 1 (isForm_padicComplex_comp h.2.1)
    simp only [pow_one, one_smul] at this
    rw [this]
    funext z
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, eb, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_sum, smul_eq_mul, map_mul, hc]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_pb_sub_one_pow_Eo_zero {t : MulAut Y.Q} (ct : Continuous t) (cO : IsOpenCharacteristicSubgroup O) (vu : ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm O (t ^ n) N) (e : ℕ) (T : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom O f → f ∘ ⇑(t ^ e) = f) :
    ∃ m, EqOnHomology O ((pb (t ^ e) - 1) ^ m) 0 := by
  obtain ⟨n, n0, N, m, z, -⟩ := vu
  refine eqOnHomology_unipotent_of_pow (continuous_coe_pow ct e) cO n0 (m := m) (fun l hl => ?_) T
  have e1 : pb ((t ^ e) ^ n) - 1 = (∑ i ∈ Finset.range e, pb (t ^ n) ^ i) * (pb (t ^ n) - 1) := by
    rw [geom_sum_mul, pb_pow₂, ← pow_mul, ← pow_mul, mul_comm]
  have cm : Commute (∑ i ∈ Finset.range e, pb (t ^ n) ^ i) (pb (t ^ n) - 1) :=
    Commute.sum_left _ _ _ fun i _ => ((Commute.refl _).pow_left i).sub_right (Commute.one_right _)
  rw [e1, cm.mul_pow, Module.End.mul_apply, z l hl]; simp

theorem lg_pow_prime_pow {s : MulAut Y.Q} (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (o : IsOpen (O : Set Y.Q)) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom O l) (e : ℕ) : lg (s ^ p ^ e) l = ((p : ℂ_[p]) ^ e) • lg s l := funext fun y => by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  simp only [Pi.smul_apply, smul_eq_mul]
  refine Tendsto.limUnder_eq ((((tendsto_add_atTop_iff_nat e).2 ((F.continuous_log_and_tendsto_difference_quotient h o a).2 y)).const_mul ((p : ℂ_[p]) ^ e)).congr fun k => ?_)
  have e1 : (s ^ p ^ e) ^ p ^ k = s ^ p ^ (k + e) := by rw [← pow_mul, ← pow_add, add_comm]
  rw [e1, pow_add]; field_simp

theorem lg_smul₂ {s : MulAut Y.Q} (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (o : IsOpen (O : Set Y.Q)) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom O l) (c : ℂ_[p]) : lg s (c • l) = c • lg s l := by
  have := F.lg_add_smul_of_form h o (l := 0) (Ho_of_mem_span (zero_mem _)) a c
  simpa [F.log_zero_form] using this

theorem Ho_foldr_lg {D : Subgroup (MulAut Y.Q)} (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (o : IsOpen (O : Set Y.Q)) {f : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O f) (w : List D) : IsZeroExtendedHom O (w.foldr (lg ·.1) f) := by
  induction w with
  | nil => exact h
  | cons t w ih => exact F.log_form_isForm (hD t.1 t.2).1 o ih

theorem isNormPair_foldr_lg {D : Subgroup (MulAut Y.Q)} (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (hI : IsIntersectionPairingFamily I) (cU : IsOpenCharacteristicSubgroup U) (cV : IsOpenCharacteristicSubgroup V) (le : V ≤ U) (e : ℕ)
    (T : ∀ t ∈ D, ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ ⇑(t ^ p ^ e) = f) (zV : ∀ t ∈ D, ∃ m, EqOnHomology V ((pb (t ^ p ^ e) - 1) ^ m) 0)
    (zU : ∀ t ∈ D, ∃ m, EqOnHomology U ((pb (t ^ p ^ e) - 1) ^ m) 0) {a b : Y.Q → ℤ_[p]} (h : isNormPair U V a b) (w : List D) :
    ∃ a' b', isNormPair U V a' b' ∧ zC p ∘ a' = ((p : ℂ_[p]) ^ e) ^ w.length • w.foldr (lg ·.1) (zC p ∘ a) ∧
      zC p ∘ b' = ((p : ℂ_[p]) ^ e) ^ w.length • w.foldr (lg ·.1) (zC p ∘ b) := by
  induction w with
  | nil => exact ⟨a, b, h, by simp, by simp⟩
  | cons t w ih =>
    obtain ⟨a1, b1, h1, ea, eb⟩ := ih
    obtain ⟨m1, z1⟩ := zV t.1 t.2
    obtain ⟨m2, z2⟩ := zU t.1 t.2
    have st := (hD t.1 t.2).1
    obtain ⟨a2, b2, h2, ea2, eb2⟩ := isNormPair_lg_via_log hI cU cV le (continuous_coe_pow st.1 _) (by simpa using hasMultiplier_pow (hD t.1 t.2).2 (p ^ e)) (T t.1 t.2)
      (eqOnHomology_pow_zero_of_le z1 (le_max_left m1 m2)) (eqOnHomology_pow_zero_of_le z2 (le_max_right m1 m2)) h1
    exact ⟨a2, b2, h2, by rw [ea2, lg_pow_prime_pow st cV.1 (isForm_padicComplex_comp h1.1), ea, lg_smul₂ st cV.1 (Ho_foldr_lg hD cV.1 (isForm_padicComplex_comp h.1) w), smul_smul, List.length_cons, pow_succ', List.foldr_cons],
      by rw [eb2, lg_pow_prime_pow st cU.1 (isForm_padicComplex_comp h1.2.1), eb, lg_smul₂ st cU.1 (Ho_foldr_lg hD cU.1 (isForm_padicComplex_comp h.2.1) w), smul_smul, List.length_cons, pow_succ', List.foldr_cons]⟩
end ProPGrothendieck.SO.A
