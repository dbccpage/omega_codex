import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.RegularityReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnipotentResidualBasis.Reg
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem mA_eq_zero_iff {x : Ainf p} : mA p x = 0 ↔ x = 0 :=
  ⟨fun h => iR_padicInt_bijective.1 (by
    have := (isCpl_algebraMap_JA_JR (p := p) (A := ℤ_[p])).complete
    rw [map_zero]
    exact haus_eq (CompletedAinfIdeal p ℤ_[p]) fun k => iR_mem_JR_pow (mem_J0_pow_of_prime_pow_dvd_mA (h ▸ dvd_zero _))), fun h => by rw [h, map_zero]⟩
theorem mB_injective : Function.Injective (mB p ℤ_[p]) :=
  IsLocalization.injective (BmaxPlusWithCoefficients p ℤ_[p]) (M := Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))
    ((Submonoid.powers_le).2 (mem_nonZeroDivisors_iff_right.2 fun z h => amax_eq_zero_of_p_mul_eq_zero₃ z (by rwa [mul_comm])))
instance instIsDomainMAPadicInt : IsDomain (AmaxWithCoefficients p ℤ_[p]) := mB_injective.isDomain _
theorem mA_tm_ne_zero {d : Fl p} (h : d ≠ 0) : mA p (tm d) ≠ 0 := fun e =>
  h (by rw [← coeffZero_teichmuller d, mA_eq_zero_iff.1 e, map_zero])

def W (z : AmaxWithCoefficients p ℤ_[p]) (y : ℤ) : Prop := ∃ (d : Fl p) (k : ℕ) (w : AmaxWithCoefficients p ℤ_[p]) (P : (kr p)[X]),
  d ≠ 0 ∧ P ≠ 0 ∧ Red w P ∧ mA p (tm d) * z = (p : AmaxWithCoefficients p ℤ_[p]) ^ k * w ∧ y = (P.natDegree : ℤ) - k

theorem W.mul {a b y y'} (h : W (p := p) a y) (h' : W b y') : W (a * b) (y + y') := by
  obtain ⟨d, k, w, P, hd, hP, hr, e, rfl⟩ := h
  obtain ⟨d', k', w', P', hd', hP', hr', e', rfl⟩ := h'
  refine ⟨d * d', k + k', w * w', P * P', mul_ne_zero hd hd', mul_ne_zero hP hP', hr.mul hr', ?_, ?_⟩
  · rw [tiltTeichmuller_mul, map_mul]; linear_combination b * mA p (tm d') * e + (p : AmaxWithCoefficients p ℤ_[p]) ^ k * w * e'
  · rw [natDegree_mul hP hP']; push_cast; ring
theorem W_one : W (1 : AmaxWithCoefficients p ℤ_[p]) 0 := ⟨1, 0, 1, 1, one_ne_zero, one_ne_zero, red_one, by simp [tiltTeichmuller_one], by simp⟩
theorem W_p : W (p : AmaxWithCoefficients p ℤ_[p]) (-1) := ⟨1, 1, 1, 1, one_ne_zero, one_ne_zero, red_one, by simp [tiltTeichmuller_one], by simp⟩
theorem W.pow {a y} (h : W (p := p) a y) : ∀ n : ℕ, W (a ^ n) (n * y)
  | 0 => by simpa using W_one
  | n + 1 => by rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact (h.pow n).mul h

theorem W_ex_red {z : AmaxWithCoefficients p ℤ_[p]} (hz : ¬ (p : AmaxWithCoefficients p ℤ_[p]) ∣ z) : ∃ y, W z y := by
  classical
  obtain ⟨P, hP⟩ := red_ex z
  by_cases h0 : P ≠ 0
  · exact ⟨_, 1, 0, z, P, one_ne_zero, h0, hP, by simp [tiltTeichmuller_one], rfl⟩
  rw [not_not] at h0; subst h0
  obtain ⟨f, hf, w, hw⟩ := hP
  obtain ⟨i0, hi0, hmax⟩ := (Finset.range (f.natDegree + 1)).exists_max_image (fun i => nF (c0 (f.coeff i)))
    ⟨0, by simp⟩
  set d := c0 (f.coeff i0)
  have hall : ∀ i, ∃ u, c0 (f.coeff i) = d * u := fun i => (tilt_dvd_iff_nF_le d _).2 (by
    rcases le_or_gt i f.natDegree with hi | hi
    · exact hmax i (Finset.mem_range_succ_iff.2 hi)
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, tiltNorm_zero]; exact tiltNorm_nonneg₄ _)
  choose u hu using hall
  rcases le_or_gt (nF d) (nF (pb p)) with hle | hlt
  · refine absurd ?_ hz
    have : (p : AmaxWithCoefficients p ℤ_[p]) ∣ ev f := by
      rw [coe_eval₂RingHom, eval₂_eq_sum_range]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (iM_dvd ((mem_J _).2 (by
        rw [hu i]; exact dvd_mul_of_dvd_left ((tilt_dvd_iff_nF_le _ _).2 hle) _))) _
    rw [show z = ev f + (z - ev f) by ring]
    exact dvd_add this ⟨w, hw⟩
  obtain ⟨e, he⟩ := (tilt_dvd_iff_nF_le d (pb p)).2 hlt.le
  have hd0 : d ≠ 0 := fun h => by rw [h, tiltNorm_zero] at hlt; exact absurd hlt (not_lt.2 (tiltNorm_nonneg₄ _))
  have he0 : e ≠ 0 := fun h => pFlat_ne_zero₇ (p := p) (by rw [he, h, mul_zero])
  have hu0 : IsUnit (u i0) := IsUnit.of_mul_eq_one (1 : Fl p) (by
    have := hu i0
    rw [mul_one]; exact (mul_left_cancel₀ hd0 (by rw [mul_one]; exact this)).symm)
  have heu : ¬ IsUnit e := fun h => by
    rw [integerTilt_isUnit_iff_tiltNorm_eq_one] at h
    rw [he, tiltNorm_mul₂, h, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hy : ∀ i, ∃ y, f.coeff i = tm d * tm (u i) + (p : Ainf p) * y := fun i =>
    by
      obtain ⟨y, hy⟩ := split_p (f.coeff i)
      rw [hu i, tiltTeichmuller_mul] at hy
      exact ⟨y, hy⟩
  choose y hy using hy
  have hsum : mA p (tm e) * z = (p : AmaxWithCoefficients p ℤ_[p]) * (ev (∑ i ∈ Finset.range (f.natDegree + 1),
      (C (tm (u i)) * X + C (tm e * y i)) * X ^ i) + mA p (tm e) * w) := by
    have h1 : mA p (tm e) * ev f = (p : AmaxWithCoefficients p ℤ_[p]) * ev (∑ i ∈ Finset.range (f.natDegree + 1),
        (C (tm (u i)) * X + C (tm e * y i)) * X ^ i) := by
      conv_lhs => rw [coe_eval₂RingHom, eval₂_eq_sum_range]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hT := mA_tm_pb_eq_prime_mul_Tp (p := p)
      rw [he, tiltTeichmuller_mul, map_mul] at hT
      rw [hy i]
      simp only [map_mul, map_add, map_natCast, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X]
      linear_combination (mA p (tm (u i)) * TeichmullerPFlatDivP p ^ i) * hT
    linear_combination mA p (tm e) * hw + h1
  have he1 : rho p (tm e) = 0 := by
    rw [RingHom.comp_apply, coeffZero_teichmuller]; exact (IsLocalRing.residue_eq_zero_iff _).2 heu
  set Q : (kr p)[X] := ∑ i ∈ Finset.range (f.natDegree + 1), (C (rho p (tm (u i))) * X) * X ^ i
  have hQ : Red (ev (∑ i ∈ Finset.range (f.natDegree + 1),
      (C (tm (u i)) * X + C (tm e * y i)) * X ^ i) + mA p (tm e) * w) Q := by
    obtain ⟨R, hR⟩ := red_ex w
    set S := ∑ i ∈ Finset.range (f.natDegree + 1), (C (tm (u i)) * X + C (tm e * y i)) * X ^ i
    have hS : Red (ev S) (S.map (rho p)) := ⟨S, rfl, by simp⟩
    have := hS.add ((reduction_ainf_const (tm e)).mul hR)
    have hSQ : S.map (rho p) + C (rho p (tm e)) * R = Q := by
      simp [S, Q, Polynomial.map_sum, he1, -RingHom.coe_comp]
    rwa [hSQ] at this
  have hQ0 : Q ≠ 0 := fun h => by
    have := congrArg (fun q => coeff q (i0 + 1)) h
    simp only [Q, mul_assoc, ← pow_succ', finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero,
      Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi0, if_true] at this
    rw [RingHom.comp_apply, coeffZero_teichmuller] at this
    exact (IsLocalRing.residue_eq_zero_iff _).1 this hu0
  exact ⟨(Q.natDegree : ℤ) - (1 : ℕ), e, 1, _, Q, he0, hQ0, hQ, by rw [pow_one]; exact hsum, rfl⟩

theorem W_ex {z : AmaxWithCoefficients p ℤ_[p]} (hz : z ≠ 0) : ∃ y, W z y := by
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  have hn : ∃ n, ¬ (p : AmaxWithCoefficients p ℤ_[p]) ^ n ∣ z := by
    by_contra h; push Not at h; exact hz (haus_dvd _ h)
  have h1 := Nat.find_spec hn
  rcases hk : Nat.find hn with _ | k
  · rw [hk] at h1; simp at h1
  rw [hk] at h1
  have h2 := Nat.find_min hn (m := k) (by omega)
  rw [not_not] at h2
  obtain ⟨z', rfl⟩ := h2
  obtain ⟨y, hy⟩ := W_ex_red (z := z') fun h => h1 (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  exact ⟨_, (W_p.pow k).mul hy⟩

def Rel {R : Type} [CommRing R] (φ : ℤ_[p] →+* R) (a b : R) : Prop :=
  ∃ (m : ℕ) (c : ℕ → ℤ_[p]), 0 < m ∧ a ^ m = ∑ i ∈ Finset.range m, φ (c i) * a ^ i * b ^ (m - i)
theorem Rel.map {R S : Type} [CommRing R] [CommRing S] {φ : ℤ_[p] →+* R} {a b : R} (h : Rel φ a b)
    (f : R →+* S) : Rel (f.comp φ) (f a) (f b) := by
  obtain ⟨m, c, hm, e⟩ := h
  exact ⟨m, c, hm, by simpa [map_sum] using congrArg f e⟩
theorem Rel.smul {R : Type} [CommRing R] {φ : ℤ_[p] →+* R} {a b : R} (h : Rel φ a b) (s : R) :
    Rel φ (s * a) (s * b) := by
  obtain ⟨m, c, hm, e⟩ := h
  refine ⟨m, c, hm, ?_⟩
  rw [mul_pow, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_lhs => rw [← Nat.add_sub_of_le (Finset.mem_range.1 hi).le, pow_add]
  simp only [mul_pow, Nat.add_sub_cancel_left]; ring
theorem Rel.cancel {R : Type} [CommRing R] [IsDomain R] {φ : ℤ_[p] →+* R} {s a b : R} (hs : s ≠ 0)
    (h : Rel φ (s * a) (s * b)) : Rel φ a b := by
  obtain ⟨m, c, hm, e⟩ := h
  refine ⟨m, c, hm, mul_left_cancel₀ (pow_ne_zero m hs) ?_⟩
  rw [← mul_pow, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_rhs => rw [← Nat.add_sub_of_le (Finset.mem_range.1 hi).le, pow_add]
  simp only [mul_pow, Nat.add_sub_cancel_left]; ring
variable (p) in
abbrev zm : ℤ_[p] →+* AmaxWithCoefficients p ℤ_[p] := (mA p).comp (algebraMap ℤ_[p] (Ainf p))
variable (p) in
abbrev zk : ℤ_[p] →+* (kr p)[X] := (C).comp ((rho p).comp (algebraMap ℤ_[p] (Ainf p)))
theorem Rel.red {a b : AmaxWithCoefficients p ℤ_[p]} {A B : (kr p)[X]} (h : Rel (zm p) a b) (ha : Red a A) (hb : Red b B) :
    Rel (zk p) A B := by
  obtain ⟨m, c, hm, e⟩ := h
  have := red_sum (Finset.range m) fun i _ =>
    ((reduction_ainf_const (algebraMap ℤ_[p] (Ainf p) (c i))).mul (ha.pow i)).mul (hb.pow (m - i))
  exact ⟨m, c, hm, (ha.pow m).uniq (by rw [e]; exact this)⟩
theorem Rel.zero {R : Type} [CommRing R] [IsDomain R] {φ : ℤ_[p] →+* R} {a : R} (h : Rel φ a 0) : a = 0 := by
  obtain ⟨m, c, hm, e⟩ := h
  rw [Finset.sum_eq_zero fun i hi => by rw [zero_pow (by have := Finset.mem_range.1 hi; omega), mul_zero]] at e
  exact eq_zero_of_pow_eq_zero e
theorem Rel.deg {A B : (kr p)[X]} (h : Rel (zk p) A B) : A.natDegree ≤ B.natDegree := by
  obtain ⟨m, c, hm, e⟩ := h
  by_contra hlt; push Not at hlt
  have : (A ^ m).natDegree ≤ m * A.natDegree - 1 := by
    rw [e]
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    refine natDegree_mul_le.trans ?_
    refine (Nat.add_le_add (natDegree_C_mul_le _ _) natDegree_pow_le).trans ?_
    refine (Nat.add_le_add_right natDegree_pow_le _).trans ?_
    obtain ⟨j, rfl⟩ : ∃ j, m = i + (j + 1) := ⟨m - i - 1, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have : (j + 1) * B.natDegree < (j + 1) * A.natDegree := Nat.mul_lt_mul_of_pos_left hlt j.succ_pos
    simp only [add_mul, one_mul] at this ⊢
    omega
  rw [natDegree_pow] at this
  have : 0 < m * A.natDegree := Nat.mul_pos hm (by omega)
  omega

theorem balanced {a b : AmaxWithCoefficients p ℤ_[p]} {ya yb : ℤ} (hab : Rel (zm p) a b) (hba : Rel (zm p) b a)
    (ha : W a ya) (hb : W b yb) : ya = yb := by
  obtain ⟨da, ka, wa, Pa, hda, hPa, hra, ea, rfl⟩ := ha
  obtain ⟨db, kb, wb, Pb, hdb, hPb, hrb, eb, rfl⟩ := hb
  wlog hk : kb ≤ ka generalizing a b da ka wa Pa db kb wb Pb
  · exact (this hba hab db kb wb Pb hdb hPb hrb eb da ka wa Pa hda hPa hra ea (le_of_not_ge hk)).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hT : mA p (tm (pb p ^ j)) = (p : AmaxWithCoefficients p ℤ_[p]) ^ j * TeichmullerPFlatDivP p ^ j := by rw [tiltTeichmuller_pow, map_pow, mA_tm_pb_eq_prime_mul_Tp, mul_pow]
  have key : ∀ {x y}, Rel (zm p) x y → Rel (zm p) (mA p (tm da) * mA p (tm db) * (TeichmullerPFlatDivP p ^ j * x))
      (mA p (tm da) * mA p (tm db) * (TeichmullerPFlatDivP p ^ j * y)) := fun h => (h.smul _).smul _
  have e1 : mA p (tm da) * mA p (tm db) * (TeichmullerPFlatDivP p ^ j * a) =
      (p : AmaxWithCoefficients p ℤ_[p]) ^ kb * (mA p (tm (db * pb p ^ j)) * wa) := by
    rw [tiltTeichmuller_mul, map_mul, hT]; linear_combination (mA p (tm db) * TeichmullerPFlatDivP p ^ j) * ea
  have e2 : mA p (tm da) * mA p (tm db) * (TeichmullerPFlatDivP p ^ j * b) =
      (p : AmaxWithCoefficients p ℤ_[p]) ^ kb * (mA p (tm da) * (TeichmullerPFlatDivP p ^ j * wb)) := by
    linear_combination (mA p (tm da) * TeichmullerPFlatDivP p ^ j) * eb
  have hp0 : (p : AmaxWithCoefficients p ℤ_[p]) ^ kb ≠ 0 := pow_ne_zero _ fun h => one_ne_zero (amax_eq_zero_of_p_mul_eq_zero₃ (1 : AmaxWithCoefficients p ℤ_[p]) (by simp [h]))
  have r1 : Rel (zm p) (mA p (tm (db * pb p ^ j)) * wa) (mA p (tm da) * (TeichmullerPFlatDivP p ^ j * wb)) :=
    Rel.cancel hp0 (by rw [← e1, ← e2]; exact key hab)
  have r2 : Rel (zm p) (mA p (tm da) * (TeichmullerPFlatDivP p ^ j * wb)) (mA p (tm (db * pb p ^ j)) * wa) :=
    Rel.cancel hp0 (by rw [← e1, ← e2]; exact key hba)
  have hrb' := (red_T.pow j).mul hrb
  have hB0 : (X : (kr p)[X]) ^ j * Pb ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hPb
  have hB : ((X : (kr p)[X]) ^ j * Pb).natDegree = j + Pb.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hPb, natDegree_X_pow]
  suffices Pa.natDegree = ((X : (kr p)[X]) ^ j * Pb).natDegree by rw [this, hB]; push_cast; ring
  rcases le_total (nF (db * pb p ^ j)) (nF da) with h | h
  · obtain ⟨g, hg⟩ := (tilt_dvd_iff_nF_le _ _).2 h
    rw [hg, tiltTeichmuller_mul, map_mul, mul_assoc] at r1 r2
    have hA := (reduction_ainf_const (tm g)).mul hra
    have s1 := ((r1.cancel (mA_tm_ne_zero hda))).red hA hrb'
    have s2 := ((r2.cancel (mA_tm_ne_zero hda))).red hrb' hA
    have hA0 : C (rho p (tm g)) * Pa ≠ 0 := fun h0 => hB0 (Rel.zero (h0 ▸ s2))
    rw [← le_antisymm s1.deg s2.deg, natDegree_mul (left_ne_zero_of_mul hA0) hPa, natDegree_C, zero_add]
  · obtain ⟨g, hg⟩ := (tilt_dvd_iff_nF_le _ _).2 h
    have hne : db * pb p ^ j ≠ 0 := mul_ne_zero hdb (pow_ne_zero _ pFlat_ne_zero₇)
    rw [hg, tiltTeichmuller_mul (db * pb p ^ j) g, map_mul (mA p) (tm (db * pb p ^ j)) (tm g), mul_assoc] at r1 r2
    have hB' := (reduction_ainf_const (tm g)).mul hrb'
    have s1 := ((r1.cancel (mA_tm_ne_zero hne))).red hra hB'
    have s2 := ((r2.cancel (mA_tm_ne_zero hne))).red hB' hra
    have hA0 : C (rho p (tm g)) * (X ^ j * Pb) ≠ 0 := fun h0 => hPa (Rel.zero (h0 ▸ s1))
    rw [le_antisymm s1.deg s2.deg, natDegree_mul (left_ne_zero_of_mul hA0) hB0, natDegree_C, zero_add]

end ArtinAllFieldsProofs.UnipotentResidualBasis.Reg
