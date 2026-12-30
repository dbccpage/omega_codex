import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PureCaseMemberCount

theorem powerSum_add₄ (s t : Multiset ℂ) (m : ℕ) : pw (s + t) m = pw s m + pw t m := by simp [pw]

theorem pw_zero_multiset (m : ℕ) : pw 0 m = 0 := by simp [pw]

theorem powerSum_scale (c : ℂ) (t : Multiset ℂ) (m : ℕ) : pw (sc c t) m = c ^ m * pw t m := by
  simp only [pw, sc, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp [mul_pow]

theorem nrm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (U : Multiset ℂ) (m : ℕ) :
    ‖pw (sc (a : ℂ) U + 0 + sc (b : ℂ) U) m‖ = (a ^ m + b ^ m) * ‖pw U m‖ := by
  rw [powerSum_add₄, powerSum_add₄, powerSum_scale, powerSum_scale, pw_zero_multiset, add_zero, ← add_mul, norm_mul]
  have : (a : ℂ) ^ m + (b : ℂ) ^ m = ((a ^ m + b ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem lev_sh (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hxy : y ≠ x) (U : Multiset ℂ) (hU : IsUnitaryMultiset U) :
    lev (sc (x : ℂ) U + 0 + sc (y : ℂ) U) x = U := by
  have h1 : (sc (x : ℂ) U).filter (fun a => ‖a‖ = x) = sc (x : ℂ) U := by
    rw [Multiset.filter_eq_self]
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ha
    rw [norm_mul, hU u hu, Complex.norm_real, Real.norm_of_nonneg hx.le, mul_one]
  have h2 : (sc (y : ℂ) U).filter (fun a => ‖a‖ = x) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ha
    rw [norm_mul, hU u hu, Complex.norm_real, Real.norm_of_nonneg hy, mul_one]
    exact hxy
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold lev
  rw [add_zero, Multiset.filter_add, h1, h2, add_zero]
  simp only [sc, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id U]
  apply Multiset.map_congr rfl
  intro u _
  simp [hx']

theorem conjMultiset_add (s t : Multiset ℂ) : cj (s + t) = cj s + cj t := by simp [cj]

theorem lev_cj_eq_cj_lev (t : Multiset ℂ) (r : ℝ) : lev (cj t) r = cj (lev t r) := by
  unfold lev cj
  rw [Multiset.filter_map, Multiset.map_map, Multiset.map_map]
  have : ((fun a : ℂ => ‖a‖ = r) ∘ (starRingEnd ℂ)) = fun a : ℂ => ‖a‖ = r := by
    funext a; simp
  simp only [this]
  apply Multiset.map_congr rfl
  intro a _
  simp

theorem conjMultiset_tensor (s t : Multiset ℂ) : cj (tens s t) = tens (cj s) (cj t) := by
  unfold tens cj
  rw [Multiset.map_bind, Multiset.bind_map]
  congr 1
  funext a
  simp [Multiset.map_map]

theorem sd_two (A : Sys) (ρ ρ' : A.C) : A.sd {ρ, ρ'} =
    (if A.du ρ = ρ then 1 else 0) + (if A.du ρ' = ρ' then 1 else 0) := by
  simp only [Sys.sd, Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp

theorem comb (A : Sys) (M : Multiset A.C) (a : A.C → ℕ) (hc : M.card ≤ 2)
    (ha : ∀ ρ, a ρ ≤ 1 ∧ (a ρ = 1 → A.du ρ = ρ))
    (hb : A.ip M M = A.ip M (M.map A.du))
    (he : A.ip M M + 2 * (M.map a).sum = 4 + A.sd M) :
    ∃ ρ ρ', M = {ρ, ρ'} ∧ A.du ρ = ρ ∧ A.du ρ' = ρ' ∧ A.ip M M = 2 := by
  have hc' : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hc' with h | h | h
  · rw [Multiset.card_eq_zero] at h
    subst h
    simp [Sys.ip, Sys.sd] at he
  · obtain ⟨ρ, rfl⟩ := Multiset.card_eq_one.1 h
    have h1 := (ha ρ).1
    simp [Sys.ip, Sys.sd] at he
    omega
  · obtain ⟨ρ, ρ', rfl⟩ := Multiset.card_eq_two.1 h
    have hz : ∀ x, A.du x ≠ x → a x = 0 := by
      intro x hx
      have h1 := ha x
      by_contra hne
      exact hx (h1.2 (by omega))
    have h1 := (ha ρ).1
    have h2 := (ha ρ').1
    by_cases hr : ρ = ρ'
    · subst hr
      by_cases d : A.du ρ = ρ
      · rw [sd_two, if_pos d] at he
        simp [Sys.ip, Multiset.insert_eq_cons] at he
        omega
      · have := hz ρ d
        exfalso
        have d' : ρ ≠ A.du ρ := fun h => d h.symm
        simp [Sys.ip, Multiset.insert_eq_cons, Multiset.count_cons, d'] at hb
    · have hr' : ρ' ≠ ρ := fun h => hr h.symm
      have hip : A.ip {ρ, ρ'} {ρ, ρ'} = 2 := by
        simp [Sys.ip, Multiset.insert_eq_cons, Multiset.count_cons, hr, hr']
      rw [hip] at he
      by_cases d1 : A.du ρ = ρ <;> by_cases d2 : A.du ρ' = ρ'
      · exact ⟨ρ, ρ', rfl, d1, d2, hip⟩
      · have := hz ρ' d2
        rw [sd_two, if_pos d1, if_neg d2] at he
        simp [Multiset.insert_eq_cons] at he
        omega
      · have := hz ρ d1
        rw [sd_two, if_neg d1, if_pos d2] at he
        simp [Multiset.insert_eq_cons] at he
        omega
      · have := hz ρ d1
        have := hz ρ' d2
        rw [sd_two, if_neg d1, if_neg d2] at he
        simp [Multiset.insert_eq_cons] at he
        omega

end PureCaseMemberCount
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PureCaseMemberCount

section
variable {P : Type} {q : P → ℝ} (h1 : MeanC) (pl : PlaceNormCondition q)
include h1 pl

theorem mCongr {φ ψ : P → ℝ} {s m : ℝ} (h : Mean q φ s m) (e : ∀ᶠ v in cofinite, φ v = ψ v) :
    Mean q ψ s m := (h1 P q pl φ ψ s m 0).1 h e
theorem mAdd {φ ψ : P → ℝ} {s m m' : ℝ} (h : Mean q φ s m) (h' : Mean q ψ s m') :
    Mean q (fun v => φ v + ψ v) s (m + m') := (h1 P q pl φ ψ s m m').2.1 h h'
theorem mMul {φ : P → ℝ} {s m : ℝ} (c : ℝ) (h : Mean q φ s m) :
    Mean q (fun v => c * φ v) s (c * m) := (h1 P q pl φ φ s m 0).2.2.1 c h
theorem mLe {φ ψ : P → ℝ} {s m m' : ℝ} (h : Mean q φ s m) (h' : Mean q ψ s m')
    (e : ∀ᶠ v in cofinite, φ v ≤ ψ v) : m ≤ m' := (h1 P q pl φ ψ s m m').2.2.2.1 h h' e
theorem mShift {φ : P → ℝ} {s m : ℝ} (x : ℝ) (h : Mean q φ s m) :
    Mean q (fun v => q v ^ x * φ v) (s + x) m := (h1 P q pl φ φ s m 0).2.2.2.2.1 x h
theorem mRatio {φ ψ r : P → ℝ} {s m : ℝ} (h : Mean q φ s m) (p : ∀ᶠ v in cofinite, 0 ≤ φ v)
    (t : Tendsto r cofinite (𝓝 1)) (e : ∀ᶠ v in cofinite, ψ v = r v * φ v) : Mean q ψ s m :=
  mCongr h1 pl ((h1 P q pl φ r s m 0).2.2.2.2.2.1 h p t) (e.mono fun _ h => h.symm)
theorem mSum {φ : P → ℝ} {s : ℝ} (h : Summable fun v => φ v * q v ^ (-s)) : Mean q φ s 0 :=
  (h1 P q pl φ φ s 0 0).2.2.2.2.2.2.1 h
theorem qTop : Tendsto q cofinite atTop := (h1 P q pl q q 0 0 0).2.2.2.2.2.2.2
end

theorem ratio {P : Type} {c : P → ℝ} (hc : Tendsto c cofinite (𝓝 0)) (k : ℕ) :
    Tendsto (fun v => 1 / (1 + c v) ^ k) cofinite (𝓝 1) := by
  have : Tendsto (fun v => 1 / (1 + c v) ^ k) cofinite (𝓝 (1 / (1 + 0) ^ k)) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add hc).pow k) (by simp)
  simpa using this

variable (A : Sys)

theorem J_nn {φ : A.P → ℝ} (h : ∀ v, 0 ≤ φ v) (v : A.P) : 0 ≤ A.J φ v := by
  unfold Sys.J; split_ifs <;> simp [h]

theorem mean_eq_two_of_squeeze (h1 : MeanC) (X G F D : A.P → ℝ) (m : ℝ) (hX : ∀ v, 0 ≤ X v)
    (hG : Mean A.q (A.J fun v => X v * G v) 1 (1 / 2))
    (hF : Mean A.q (A.J fun v => X v * F v) 1 m)
    (hD : Mean A.q (A.J fun v => X v * D v) 1 0)
    (h : ∀ ε > 0, ∃ K : ℝ, ∀ᶠ v in cofinite, |F v - 4 * G v| ≤ ε * G v + K * D v) : m = 2 := by
  have T : ∀ c k : ℝ, Mean A.q (fun v => c * A.J (fun v => X v * G v) v +
      k * A.J (fun v => X v * D v) v) 1 (c * (1 / 2) + k * 0) := fun c k =>
    mAdd h1 A.plc (mMul h1 A.plc c hG) (mMul h1 A.plc k hD)
  apply eq_of_abs_sub_le_all
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  have up := mLe h1 A.plc hF (T (4 + ε) K) (hK.mono fun v hv => by
    have := (abs_le.1 hv).2
    have := mul_le_mul_of_nonneg_left this (hX v)
    unfold Sys.J
    split_ifs
    · nlinarith
    · simp)
  have lo := mLe h1 A.plc (T (4 - ε) (-K)) hF (hK.mono fun v hv => by
    have := (abs_le.1 hv).1
    have := mul_le_mul_of_nonneg_left this (hX v)
    unfold Sys.J
    split_ifs
    · nlinarith
    · simp)
  rw [abs_le]
  constructor <;> linarith

theorem notDiv (h1 : MeanC) (X G D : A.P → ℝ) (ε : ℝ) (hε : 0 < ε) (hX : ∀ v, 1 ≤ X v)
    (hD0 : ∀ v, 0 ≤ D v)
    (hJ : Mean A.q (A.J fun _ => 1) 1 (1 / 2)) (hG : Mean A.q (A.J G) 1 0)
    (hD : Mean A.q (A.J fun v => X v * D v) 1 0)
    (h : ∀ᶠ v in cofinite, ε ≤ G v + D v) : False := by
  have := mLe h1 A.plc (mMul h1 A.plc ε hJ) (mAdd h1 A.plc hG hD) (h.mono fun v hv => by
    unfold Sys.J
    split_ifs
    · have := mul_le_mul_of_nonneg_right (hX v) (hD0 v)
      linarith
    · simp)
  linarith

end PureCaseMemberCount
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace PureCaseMemberCount

theorem sq_mul_sq_eq_of_mul_eq_one (a b g : ℝ) (hab : a * b = 1) (hb : 0 < b) :
    a ^ 2 * g ^ 2 = 1 / (1 + b ^ 2) ^ 2 * ((a + b) * g) ^ 2 := by
  have h : a = 1 / b := by field_simp; linarith
  subst h
  field_simp

theorem sq_mul_pow_four_eq_of_mul_eq_one (a b g : ℝ) (hab : a * b = 1) (hb : 0 < b) :
    a ^ 2 * g ^ 4 = 1 / (1 + b ^ 2) ^ 4 * (b ^ 2 * ((a + b) * g) ^ 4) := by
  have h : a = 1 / b := by field_simp; linarith
  subst h
  field_simp

theorem sq_mul_sq_eq_sq_add_sq_of_mul_eq_one (a b g : ℝ) (hab : a * b = 1) (hb : 0 < b) :
    a ^ 2 * g ^ 2 = 1 / (1 + (b ^ 2) ^ 2) ^ 2 * (b ^ 2 * ((a ^ 2 + b ^ 2) * g) ^ 2) := by
  have h : a = 1 / b := by field_simp; linarith
  subst h
  field_simp

theorem sq_eq_of_mul_eq_one (a b g : ℝ) (hab : a * b = 1) (hb : 0 < b) :
    g ^ 2 = 1 / (1 + b ^ 2) ^ 2 * (b ^ 2 * ((a + b) * g) ^ 2) := by
  have h : a = 1 / b := by field_simp; linarith
  subst h
  field_simp

variable (A : Sys)

theorem means (h1 : MeanC) (π : A.C) (e : ℝ) (he : 0 < e) (U : A.P → Multiset ℂ)
    (hU : ∀ᶠ v in cofinite, A.Sh π e (U v) 0 v) (b c : ℝ)
    (H1 : Mean A.q (A.J fun v => ‖pw (A.sa π v) 1‖ ^ 2) 1 (1 / 2))
    (H1s : SummableCondition A.q (A.J fun v => ‖pw (A.sa π v) 1‖ ^ 2) 1)
    (H2 : Mean A.q (A.J fun v => ‖pw (A.sa π v) 1‖ ^ 4) (1 + 2 * e) b)
    (H3 : Mean A.q (A.J fun v => ‖pw (A.sa π v) 2‖ ^ 2) (1 + 2 * e) c) :
    Mean A.q (A.J fun v => A.q v ^ (2 * e) * ‖pw (U v) 1‖ ^ 2) 1 (1 / 2) ∧
    Mean A.q (A.J fun v => A.q v ^ (2 * e) * ‖pw (U v) 1‖ ^ 4) 1 b ∧
    Mean A.q (A.J fun v => A.q v ^ (2 * e) * ‖pw (U v) 2‖ ^ 2) 1 c ∧
    Mean A.q (A.J fun v => ‖pw (U v) 1‖ ^ 2) 1 0 := by
  have pl := A.plc
  have hq0 : ∀ v, 0 < A.q v := fun v => by linarith [pl.1 v]
  have ha0 : ∀ v, 0 < A.q v ^ e := fun v => Real.rpow_pos_of_pos (hq0 v) _
  have hb0 : ∀ v, 0 < A.q v ^ (-e) := fun v => Real.rpow_pos_of_pos (hq0 v) _
  have hab : ∀ v, A.q v ^ e * A.q v ^ (-e) = 1 := fun v => by
    rw [← Real.rpow_add (hq0 v)]; simp
  have hX : ∀ v, A.q v ^ (2 * e) = (A.q v ^ e) ^ 2 := fun v => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hq0 v).le]; congr 1; push_cast; ring
  have hY : ∀ v, A.q v ^ (-(2 * e)) = (A.q v ^ (-e)) ^ 2 := fun v => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hq0 v).le]; congr 1; push_cast; ring
  have hb : Tendsto (fun v => A.q v ^ (-e)) cofinite (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp (qTop h1 pl)
  have hb2 : Tendsto (fun v => (A.q v ^ (-e)) ^ 2) cofinite (𝓝 0) := by simpa using hb.pow 2
  have hb4 : Tendsto (fun v => ((A.q v ^ (-e)) ^ 2) ^ 2) cofinite (𝓝 0) := by simpa using hb2.pow 2
  have N : ∀ᶠ v in cofinite, ‖pw (A.sa π v) 1‖ = (A.q v ^ e + A.q v ^ (-e)) * ‖pw (U v) 1‖ ∧
      ‖pw (A.sa π v) 2‖ = ((A.q v ^ e) ^ 2 + (A.q v ^ (-e)) ^ 2) * ‖pw (U v) 2‖ :=
    hU.mono fun v h => by
      rw [h.2.2.2]
      have n1 := nrm _ _ (ha0 v).le (hb0 v).le (U v) 1
      rw [pow_one, pow_one] at n1
      exact ⟨n1, nrm _ _ (ha0 v).le (hb0 v).le (U v) 2⟩
  have e1 : 1 + 2 * e + -(2 * e) = 1 := by ring
  have S2 := mShift h1 pl (-(2 * e)) H2
  have S3 := mShift h1 pl (-(2 * e)) H3
  rw [e1] at S2 S3
  have S4 : Mean A.q (fun v => A.q v ^ (-(2 * e)) * A.J (fun v => ‖pw (A.sa π v) 1‖ ^ 2) v) 1 0 := by
    apply mSum h1 pl
    refine (H1s (1 + 2 * e) (by linarith)).congr fun v => ?_
    rw [show -(1 + 2 * e) = -(2 * e) + -1 by ring, Real.rpow_add (hq0 v)]
    ring
  have nn : ∀ (k : ℕ) (m : ℕ) (v : A.P), 0 ≤ A.q v ^ (-(2 * e)) * A.J (fun v => ‖pw (A.sa π v) m‖ ^ k) v :=
    fun k m v => mul_nonneg (hY v ▸ by positivity) (J_nn A (fun v => by positivity) v)
  refine ⟨mRatio h1 pl H1 (Eventually.of_forall (J_nn A fun v => by positivity)) (ratio hb2 2) ?_,
    mRatio h1 pl S2 (Eventually.of_forall (nn 4 1)) (ratio hb2 4) ?_,
    mRatio h1 pl S3 (Eventually.of_forall (nn 2 2)) (ratio hb4 2) ?_,
    mRatio h1 pl S4 (Eventually.of_forall (nn 2 1)) (ratio hb2 2) ?_⟩
  · refine N.mono fun v h => ?_
    unfold Sys.J
    split_ifs
    · beta_reduce; rw [h.1, hX v]; exact sq_mul_sq_eq_of_mul_eq_one _ _ _ (hab v) (hb0 v)
    · simp
  · refine N.mono fun v h => ?_
    unfold Sys.J
    split_ifs
    · beta_reduce; rw [h.1, hX v, hY v]; exact sq_mul_pow_four_eq_of_mul_eq_one _ _ _ (hab v) (hb0 v)
    · simp
  · refine N.mono fun v h => ?_
    unfold Sys.J
    split_ifs
    · beta_reduce; rw [h.2, hX v, hY v]; exact sq_mul_sq_eq_sq_add_sq_of_mul_eq_one _ _ _ (hab v) (hb0 v)
    · simp
  · refine N.mono fun v h => ?_
    unfold Sys.J
    split_ifs
    · beta_reduce; rw [h.1, hY v]; exact sq_eq_of_mul_eq_one _ _ _ (hab v) (hb0 v)
    · simp

theorem bd_sh (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (U : Multiset ℂ) (hU : IsUnitaryMultiset U) (a : ℂ)
    (ha : a ∈ sc (x : ℂ) U + 0 + sc (y : ℂ) U) : ‖a‖ ≤ x := by
  rw [add_zero, Multiset.mem_add] at ha
  have hx : 0 ≤ x := hy.trans hyx
  rcases ha with ha | ha
  · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ha
    rw [norm_mul, hU u hu, Complex.norm_real, Real.norm_of_nonneg hx, mul_one]
  · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 ha
    rw [norm_mul, hU u hu, Complex.norm_real, Real.norm_of_nonneg hy, mul_one]
    exact hyx

theorem step (h1 : MeanC) (h2 : MeanA) (h3 : MeanB) (d : Div3) (p4 : P4) (s : Str6)
    (π : A.C) (e : ℝ) (hP : A.Pure π e) :
    ∃ (U V : A.P → Multiset ℂ) (ρ ρ' : A.C), A.du ρ = ρ ∧ A.du ρ' = ρ' ∧ A.Pure ρ e ∧
      (∀ᶠ v in cofinite, A.Sh π e (U v) 0 v ∧ (V v).card = 3 ∧
        V v + (lev (A.sa ρ v) (A.q v ^ e) + lev (A.sa ρ' v) (A.q v ^ e)) = tens (U v) (cj (U v))) ∧
      Mean A.q (A.J fun v => A.q v ^ (2 * e) * ‖pw (U v) 1‖ ^ 2) 1 (1 / 2) ∧
      Mean A.q (A.J fun v => A.q v ^ (2 * e) * ‖pw (U v) 1‖ ^ 4) 1 1 ∧
      Mean A.q (A.J fun v => A.q v ^ (2 * e) * dd (V v)) 1 0 := by
  have he : 0 < e := hP.1
  obtain ⟨he4, Y, n, r, U, V, hY, hle, hr, hsum, hM, hev, hsm⟩ := s A π e hP
  have pl := A.plc
  have hq1 : ∀ v, 1 ≤ A.q v := fun v => by linarith [pl.1 v]
  have hlt : e < 1 / 3 := by linarith
  have hBd : Bd A.q (A.sa π) e := hev.mono fun v h a ha => by
    rw [h.1.2.2.2] at ha
    exact bd_sh _ _ (by have := hq1 v; positivity)
      (Real.rpow_le_rpow_of_exponent_le (hq1 v) (by linarith)) _ h.1.2.1 a ha
  have hsu : A.localParameterMultiset {π} = A.sa π := funext fun v => by simp [Sys.localParameterMultiset]
  obtain ⟨hA1, hJ, hA3⟩ := h2 A
  have H1 := hA1 {π} e hlt (by rw [hsu]; exact hBd)
  have hone : ((A.ip {π} {π} : ℕ) : ℝ) / 2 = 1 / 2 := by simp [Sys.ip]
  rw [hsu, hone] at H1
  obtain ⟨hb, H2, a, ha, H3⟩ := h3 A π Y e hlt hBd hY hle
  obtain ⟨M1, M2, M3, M4⟩ := means A h1 π e he U (hev.mono fun v h => h.1) _ _ H1 (hA3 π).1 H2 H3
  have M5 : Mean A.q (A.J fun v => A.q v ^ (2 * e) * dd (V v)) 1 0 := mSum h1 pl hsm
  have hX1 : ∀ v, 1 ≤ A.q v ^ (2 * e) := fun v => Real.one_le_rpow (hq1 v) (by linarith)
  have h3r : 3 ∣ r := by
    by_contra hnd
    obtain ⟨ε, hε, hd⟩ := d
    refine notDiv A h1 (fun v => A.q v ^ (2 * e)) (fun v => ‖pw (U v) 1‖ ^ 2) (fun v => dd (V v))
      ε hε hX1 (fun v => by unfold dd; positivity) hJ M4 M5 ?_
    refine hev.mono fun v h => ?_
    by_contra hlt2
    apply hnd
    obtain ⟨hs, hc, heq⟩ := h
    rw [← hc]
    refine hd (U v) (V v) hs.1 hs.2.1 (by rw [← heq]; exact Multiset.le_add_right _ _) ?_
    have : ‖pw (V v) 1‖ ^ 2 ≤ dd (V v) := by
      unfold dd; nlinarith [sq_nonneg ‖pw (V v) 2‖]
    push Not at hlt2
    linarith
  have hs3 : 3 * (A.mem Y e).card ≤ ((A.mem Y e).map n).sum := by
    have := Multiset.card_nsmul_le_sum (s := (A.mem Y e).map n) (a := 3) (fun x hx => by
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      exact (hM ρ hρ).1)
    simpa [mul_comm] using this
  have hc : (A.mem Y e).card ≤ 2 := by omega
  have hm := mean_eq_two_of_squeeze A h1 (fun v => A.q v ^ (2 * e)) (fun v => ‖pw (U v) 1‖ ^ 2)
    (fun v => ‖pw (U v) 1‖ ^ 4 + ‖pw (U v) 2‖ ^ 2) (fun v => dd (V v)) _
    (fun v => by linarith [hX1 v]) M1
    (mCongr h1 pl (mAdd h1 pl M2 M3) (Eventually.of_forall fun v => by
      unfold Sys.J
      split_ifs
      · ring
      · simp)) M5
    (fun ε hε => by
      obtain ⟨K, hK⟩ := p4 ε hε
      refine ⟨K, hev.mono fun v h => ?_⟩
      obtain ⟨hs, hcv, heq⟩ := h
      refine hK (U v) (V v) hs.1 hs.2.1 (by rw [← heq]; exact Multiset.le_add_right _ _) ?_
      rw [hcv]
      omega)
  have hnat : A.ip (A.mem Y e) (A.mem Y e) + 2 * ((A.mem Y e).map a).sum = 4 + A.sd (A.mem Y e) := by
    have : ((A.ip (A.mem Y e) (A.mem Y e) : ℕ) : ℝ) + 2 * (((A.mem Y e).map a).sum : ℕ) =
        4 + (A.sd (A.mem Y e) : ℕ) := by linarith
    exact_mod_cast this
  obtain ⟨ρ, ρ', hMe, d1, d2, hip⟩ := comb A _ a hc ha hb hnat
  have i1 : ρ ∈ A.mem Y e := by simp [hMe]
  have i2 : ρ' ∈ A.mem Y e := by simp [hMe]
  have n1 := (hM ρ i1).1
  have n2 := (hM ρ' i2).1
  have hsn : ((A.mem Y e).map n).sum = n ρ + n ρ' := by
    rw [hMe]; simp [Multiset.insert_eq_cons]
  have r3 : 3 ≤ r := by omega
  have hb1 : ((A.ip (A.mem Y e) (A.mem Y e) : ℕ) : ℝ) / 2 = 1 := by rw [hip]; norm_num
  rw [hb1] at M2
  refine ⟨U, V, ρ, ρ', d1, d2, (hM ρ i1).2 (by omega), hev.mono fun v h => ⟨h.1, by omega, ?_⟩,
    M1, M2, M5⟩
  have h3 := h.2.2
  rw [hMe] at h3
  simpa only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] using h3

end PureCaseMemberCount
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6

theorem noPure (h1 : MeanC) (h2 : MeanA) (h3 : MeanB) (d : Div3) (p4 : P4) (p5 : P5) (s : Str6) :
    NoPure := by
  intro A π e hP
  obtain ⟨_, _, ρ, _, dρ, _, pρ, _⟩ := PureCaseMemberCount.step A h1 h2 h3 d p4 s π e hP
  obtain ⟨U, V, ρ₁, ρ₂, d1, d2, _, hE, M1, M2, M5⟩ := PureCaseMemberCount.step A h1 h2 h3 d p4 s ρ e pρ
  have he : 0 < e := hP.1
  have pl := A.plc
  have hq1 : ∀ v, 1 < A.q v := fun v => by linarith [pl.1 v]
  have hs : ∀ σ, A.du σ = σ → ∀ᶠ v in cofinite, cj (A.sa σ v) = A.sa σ v := fun σ h =>
    (A.loc σ).mono fun v hv => by
      have := hv.2.2.2
      rw [h] at this
      exact this.symm
  have hX : ∀ v, 0 ≤ A.q v ^ (2 * e) := fun v => by have := hq1 v; positivity
  have : (1 : ℝ) = 2 := PureCaseMemberCount.mean_eq_two_of_squeeze A h1 (fun v => A.q v ^ (2 * e)) (fun v => ‖pw (U v) 1‖ ^ 2)
    (fun v => ‖pw (U v) 1‖ ^ 4) (fun v => dd (V v)) 1 hX M1 M2 M5 (fun ε hε => by
      obtain ⟨K, hK⟩ := p5 ε hε
      refine ⟨K, ((hE.and (hs ρ dρ)).and ((hs ρ₁ d1).and (hs ρ₂ d2))).mono ?_⟩
      rintro v ⟨⟨⟨hS, hc, heq⟩, c0⟩, c1, c2⟩
      have hle : V v ≤ tens (U v) (cj (U v)) := by rw [← heq]; exact Multiset.le_add_right _ _
      have hl : lev (A.sa ρ v) (A.q v ^ e) = U v := by
        rw [hS.2.2.2]
        exact PureCaseMemberCount.lev_sh _ _ (by have := hq1 v; positivity) (by have := hq1 v; positivity)
          (Real.rpow_lt_rpow_of_exponent_lt (hq1 v) (by linarith)).ne _ hS.2.1
      have hU : cj (U v) = U v := by rw [← hl, ← PureCaseMemberCount.lev_cj_eq_cj_lev, c0]
      have hV : cj (V v) = V v := by
        have h4 := congrArg cj heq
        rw [PureCaseMemberCount.conjMultiset_add, PureCaseMemberCount.conjMultiset_add, ← PureCaseMemberCount.lev_cj_eq_cj_lev, ← PureCaseMemberCount.lev_cj_eq_cj_lev, c1, c2,
          PureCaseMemberCount.conjMultiset_tensor] at h4
        simp only [hU] at h4 heq
        exact add_right_cancel (h4.trans heq.symm)
      exact hK (U v) (V v) hS.1 hS.2.1 hle hc hU hV)
  norm_num at this

theorem abstractTemperednessRankSix_of (h : Shape) (n : NoPure) : AbstractTemperednessRankSix := fun A ρ hr =>
  ((h A ρ).1 hr).resolve_right fun ⟨e, he⟩ => n A ρ e he

end CyclicBaseChange.RamanujanGL6

end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace SatakePowerSumMeans

theorem tens_zero_left (t : Multiset ℂ) : tens 0 t = 0 := by simp [tens]
theorem tens_zero_right (s : Multiset ℂ) : tens s 0 = 0 := by simp [tens]
theorem tens_cons (a : ℂ) (s t : Multiset ℂ) : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by
  simp [tens]
theorem tens_cons_right (a : ℂ) (s t : Multiset ℂ) : tens s (a ::ₘ t) = s.map (· * a) + tens s t := by
  simp only [tens, Multiset.map_cons]
  rw [Multiset.bind_cons]
theorem tens_comm (s t : Multiset ℂ) : tens s t = tens t s := by
  induction s using Multiset.induction_on with
  | empty => rw [tens_zero_left, tens_zero_right]
  | cons a s ih =>
    rw [tens_cons, tens_cons_right, ih]
    congr 1
    exact Multiset.map_congr rfl fun b _ => mul_comm _ _
theorem cj_cons_eq_conj_cons (a : ℂ) (t : Multiset ℂ) : cj (a ::ₘ t) = conj a ::ₘ cj t := by simp [cj]
theorem conjMultiset_add₂ (s t : Multiset ℂ) : cj (s + t) = cj s + cj t := by simp [cj]
theorem conjMultiset_conjMultiset (t : Multiset ℂ) : cj (cj t) = t := by
  simp [cj, Multiset.map_map, Function.comp_def]
theorem conjMultiset_tensor₂ (s t : Multiset ℂ) : cj (tens s t) = tens (cj s) (cj t) := by
  induction s using Multiset.induction_on with
  | empty => simp [cj, tens]
  | cons a s ih =>
    rw [cj_cons_eq_conj_cons, tens_cons, tens_cons, conjMultiset_add₂, ih]
    congr 1
    simp only [cj, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun b _ => by simp
theorem conjMultiset_tensor_conj_self (t : Multiset ℂ) : cj (tens t (cj t)) = tens t (cj t) := by
  rw [conjMultiset_tensor₂, conjMultiset_conjMultiset, tens_comm]

theorem e2_zero : e2 0 = 0 := by
  show ((0 : Multiset ℂ).powersetCard (1 + 1)).map Multiset.prod = 0
  rw [Multiset.powersetCard_zero_right]
  simp
theorem e2_cons (a : ℂ) (s : Multiset ℂ) : e2 (a ::ₘ s) = e2 s + s.map (a * ·) := by
  show ((a ::ₘ s).powersetCard (1 + 1)).map Multiset.prod = (s.powersetCard (1 + 1)).map Multiset.prod + _
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.powersetCard_one, Multiset.map_map,
    Multiset.map_map]
  simp [Function.comp_def]

theorem powerSum_zero₂ (m : ℕ) : pw 0 m = 0 := by simp [pw]
theorem powerSum_add₅ (s t : Multiset ℂ) (m : ℕ) : pw (s + t) m = pw s m + pw t m := by simp [pw]
theorem powerSum_cons₃ (a : ℂ) (t : Multiset ℂ) (m : ℕ) : pw (a ::ₘ t) m = a ^ m + pw t m := by simp [pw]
theorem powerSum_scale₂ (c : ℂ) (t : Multiset ℂ) (m : ℕ) : pw (sc c t) m = c ^ m * pw t m := by
  induction t using Multiset.induction_on with
  | empty => simp [pw, sc]
  | cons a t ih =>
    have : sc c (a ::ₘ t) = (c * a) ::ₘ sc c t := by simp [sc]
    rw [this, powerSum_cons₃, powerSum_cons₃, ih, mul_pow]
    ring
theorem powerSum_tensor₃ (s t : Multiset ℂ) (m : ℕ) : pw (tens s t) m = pw s m * pw t m := by
  induction s using Multiset.induction_on with
  | empty => simp [pw, tens]
  | cons a s ih =>
    have : t.map (a * ·) = sc a t := rfl
    rw [tens_cons, powerSum_add₅, ih, powerSum_cons₃, this, powerSum_scale₂]
    ring
theorem powerSum_conjMultiset (t : Multiset ℂ) (m : ℕ) : pw (cj t) m = conj (pw t m) := by
  induction t using Multiset.induction_on with
  | empty => simp [pw, cj]
  | cons a t ih => rw [cj_cons_eq_conj_cons, powerSum_cons₃, powerSum_cons₃, ih]; simp
theorem powerSum_tensor_conj_self (t : Multiset ℂ) (m : ℕ) : pw (tens t (cj t)) m = ((‖pw t m‖ ^ 2 : ℝ) : ℂ) := by
  rw [powerSum_tensor₃, powerSum_conjMultiset, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem powerSum_map_sq₂ (t : Multiset ℂ) (m : ℕ) : pw (t.map (· ^ 2)) m = pw t (2 * m) := by
  simp [pw, Multiset.map_map, Function.comp_def, ← pow_mul]
theorem powerSum_sq_eq_add_exteriorSquare (t : Multiset ℂ) (m : ℕ) : pw t m ^ 2 = pw t (2 * m) + 2 * pw (e2 t) m := by
  induction t using Multiset.induction_on with
  | empty => simp [pw, e2_zero]
  | cons a t ih =>
    have : t.map (a * ·) = sc a t := rfl
    rw [e2_cons, powerSum_add₅, powerSum_cons₃, powerSum_cons₃, this, powerSum_scale₂, add_sq, ih, pow_mul' a]
    ring
theorem powerSum_asai (η : ℂ) (t : Multiset ℂ) (m : ℕ) :
    2 * pw (s2 η t) m = 2 * pw t (2 * m) + (1 + η ^ m) * (pw t m ^ 2 - pw t (2 * m)) := by
  simp only [s2, powerSum_add₅, powerSum_scale₂, powerSum_map_sq₂, powerSum_sq_eq_add_exteriorSquare]
  ring

theorem card_tens (s t : Multiset ℂ) : (tens s t).card = s.card * t.card := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih => rw [tens_cons, Multiset.card_add, ih]; simp; ring
theorem card_sc (c : ℂ) (t : Multiset ℂ) : (sc c t).card = t.card := by simp [sc]
theorem card_conjMultiset (t : Multiset ℂ) : (cj t).card = t.card := by simp [cj]
theorem card_e2 (t : Multiset ℂ) : (e2 t).card = t.card.choose 2 := by
  simp [e2, Multiset.card_powersetCard]

theorem mem_tens {s t : Multiset ℂ} {α : ℂ} (h : α ∈ tens s t) : ∃ a ∈ s, ∃ b ∈ t, α = a * b := by
  obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨a, ha, b, hb, rfl⟩
theorem mem_e2 {t : Multiset ℂ} {α : ℂ} (h : α ∈ e2 t) : ∃ a ∈ t, ∃ b ∈ t, α = a * b := by
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 h
  obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.1 hs
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
  refine ⟨x, Multiset.mem_of_le hle (by simp), y, Multiset.mem_of_le hle (by simp), by simp⟩
theorem bd_tens {s t : Multiset ℂ} {B C : ℝ} (hs : ∀ a ∈ s, ‖a‖ ≤ B) (ht : ∀ a ∈ t, ‖a‖ ≤ C) :
    ∀ α ∈ tens s t, ‖α‖ ≤ B * C := by
  intro α h
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_tens h
  rw [norm_mul]
  exact mul_le_mul (hs a ha) (ht b hb) (norm_nonneg _) ((norm_nonneg _).trans (hs a ha))
theorem bd_e2 {t : Multiset ℂ} {B : ℝ} (ht : ∀ a ∈ t, ‖a‖ ≤ B) : ∀ α ∈ e2 t, ‖α‖ ≤ B * B := by
  intro α h
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_e2 h
  rw [norm_mul]
  exact mul_le_mul (ht a ha) (ht b hb) (norm_nonneg _) ((norm_nonneg _).trans (ht a ha))
theorem norm_le_of_mem_conjMultiset {t : Multiset ℂ} {B : ℝ} (ht : ∀ a ∈ t, ‖a‖ ≤ B) : ∀ α ∈ cj t, ‖α‖ ≤ B := by
  intro α h
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h
  simpa using ht a ha
theorem bd_sc {t : Multiset ℂ} {B : ℝ} {c : ℂ} (hc : ‖c‖ = 1) (ht : ∀ a ∈ t, ‖a‖ ≤ B) :
    ∀ α ∈ sc c t, ‖α‖ ≤ B := by
  intro α h
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h
  simpa [hc] using ht a ha
theorem bd_s2 {t : Multiset ℂ} {B : ℝ} {c : ℂ} (hc : ‖c‖ = 1) (ht : ∀ a ∈ t, ‖a‖ ≤ B) :
    ∀ α ∈ s2 c t, ‖α‖ ≤ B * B := by
  intro α h
  simp only [s2, Multiset.mem_add] at h
  rcases h with (h | h) | h
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h
    rw [norm_pow, sq]
    exact mul_le_mul (ht a ha) (ht a ha) (norm_nonneg _) ((norm_nonneg _).trans (ht a ha))
  · exact bd_e2 ht α h
  · exact bd_sc hc (bd_e2 ht) α h

end SatakePowerSumMeans
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace SatakePowerSumMeans

def cc (A : Sys) (y : A.P → ℕ → ℝ) (v : A.P) (j : ℕ) : ℝ := if A.η v = -1 ∧ Odd j then y v j else 0

def Res (A : Sys) (y : A.P → ℕ → ℝ) (s₀ θ μ : ℝ) : Prop :=
  (∀ j : ℕ, 0 < j → (∀ s : ℝ, s₀ < s → Summable fun v => cc A y v j * A.q v ^ (-(j * s))) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] s₀,
      ∑' v, cc A y v j * A.q v ^ (-(j * s)) ≤ j * (μ + ε) * Real.log (s - s₀)⁻¹) ∧
  (θ - s₀ < -1 / 3 → Mean A.q (fun v => cc A y v 1) s₀ μ)

theorem cc_one (A : Sys) (y : A.P → ℕ → ℝ) (v : A.P) : cc A y v 1 = A.J (fun v => y v 1) v := by
  simp [cc, Sys.J]
theorem cc_three (A : Sys) (y : A.P → ℕ → ℝ) (v : A.P) : cc A y v 3 = A.J (fun v => y v 3) v := by
  have : Odd 3 := by decide
  simp [cc, Sys.J, this]

theorem core (h1 : OrdC) (h3 : LandauLemmaDifference) (A : Sys) (T X : A.P → Multiset ℂ) (x y : A.P → ℕ → ℝ)
    (s₀ θ : ℝ) (m m' N : ℕ)
    (hv : ∀ᶠ v in cofinite, (T v).card ≤ N ∧ (X v).card ≤ N ∧ (∀ α ∈ T v, ‖α‖ ≤ A.q v ^ θ) ∧
      (∀ α ∈ X v, ‖α‖ ≤ A.q v ^ θ) ∧ ∀ j, 0 < j →
        pw (T v) j = ((if A.η v = -1 ∧ Odd j then y v j else x v j : ℝ) : ℂ) ∧
        pw (X v) j = x v j ∧ 0 ≤ x v j ∧ 0 ≤ y v j)
    (hT : Ord A.q T s₀ m) (hX : Ord A.q X s₀ m')
    (hE : Ord A.q (fun v => sc (A.η v) (X v)) s₀ 0) :
    Res A y s₀ θ ((m : ℝ) - 1 / 2 * m') := by
  have hO := h1 A.P A.q A.plc X (fun v => sc (A.η v) (X v)) s₀ m' 0
  have hT' : Ord A.q (fun v => X v + sc (A.η v) (X v)) s₀ (m' + 0) := hO.2.2.1 hX hE
  have key := h3 A.P A.q T (fun v => X v + sc (A.η v) (X v))
    (fun v j => if A.η v = -1 ∧ Odd j then y v j else x v j)
    (fun v j => if A.η v = -1 ∧ Odd j then 0 else 2 * x v j)
    (cc A y) s₀ (1 / 2) θ m (m' + 0) (2 * N) A.plc (by norm_num) ?_ hT hT'
  · exact key
  · filter_upwards [hv, A.eta] with v hv he
    obtain ⟨c1, c2, b1, b2, hj⟩ := hv
    have hn : ‖A.η v‖ = 1 := by rcases he with h | h <;> simp [h]
    refine ⟨by omega, by rw [Multiset.card_add, card_sc]; omega, ?_, ?_⟩
    · intro α h
      rcases Multiset.mem_add.1 h with h | h
      · exact b1 α h
      · rcases Multiset.mem_add.1 h with h | h
        · exact b2 α h
        · exact bd_sc hn b2 α h
    · intro j hj0
      obtain ⟨p1, p2, p3, p4⟩ := hj j hj0
      refine ⟨p1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [powerSum_add₅, powerSum_scale₂, p2]
        by_cases hc : A.η v = -1 ∧ Odd j
        · rw [if_pos hc, hc.1, hc.2.neg_one_pow]; simp
        · have h1 : A.η v ^ j = 1 := by
            rcases he with h | h
            · simp [h]
            · have : Even j := by
                by_contra hne
                exact hc ⟨h, Nat.not_even_iff_odd.1 hne⟩
              rw [h, this.neg_one_pow]
          rw [if_neg hc, h1]; push_cast; ring
      · show 0 ≤ if A.η v = -1 ∧ Odd j then (0 : ℝ) else 2 * x v j
        split_ifs
        · exact le_rfl
        · linarith
      · show 0 ≤ cc A y v j
        unfold cc
        split_ifs
        · exact p4
        · exact le_rfl
      · show (if A.η v = -1 ∧ Odd j then y v j else x v j) =
          1 / 2 * (if A.η v = -1 ∧ Odd j then (0 : ℝ) else 2 * x v j) + cc A y v j
        unfold cc
        by_cases hc : A.η v = -1 ∧ Odd j
        · rw [if_pos hc, if_pos hc, if_pos hc]; ring
        · rw [if_neg hc, if_neg hc, if_neg hc]; ring
      · intro hev
        show cc A y v j = 0
        unfold cc
        rw [if_neg]
        intro h
        exact Nat.not_even_iff_odd.2 h.2 hev

theorem exists_card_shiftedParameters_le (A : Sys) (Y : Multiset (A.C × ℝ)) : ∃ N : ℕ, ∀ᶠ v in cofinite, (A.saI Y v).card ≤ N := by
  induction Y using Multiset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun v => by simp [Sys.saI]⟩
  | cons p Y ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨A.rk p.1 + N, ?_⟩
    filter_upwards [hN, A.loc p.1] with v h1 h2
    have : A.saI (p ::ₘ Y) v = sc (A.q v ^ p.2 : ℝ) (A.sa p.1 v) + A.saI Y v := by simp [Sys.saI]
    rw [this, Multiset.card_add, card_sc, h2.1]
    omega

theorem q_pos (A : Sys) (v : A.P) : 0 < A.q v := lt_of_lt_of_le two_pos (A.plc.1 v)

theorem coreY (h1 : OrdC) (h2 : OrdI) (h3 : LandauLemmaDifference) (A : Sys) (Y : Multiset (A.C × ℝ)) (e f : ℝ)
    (hY : ∀ p ∈ Y, p.2 ≤ e) (hB : Bd A.q (A.saI Y) f) (x : A.P → ℕ → ℝ)
    (hx : ∀ᶠ v in cofinite, ∀ j, 0 < j → x v j = ‖pw (A.saI Y v) j‖ ^ 2) :
    Res A x (1 + 2 * e) (2 * f) ((A.ip (A.mem Y e) (A.mem Y e) : ℝ) - 1 / 2 * A.ip (A.mem Y e) (A.mem Y e)) := by
  obtain ⟨a, -, ho⟩ := h2 A
  obtain ⟨o1, -, o3, -⟩ := ho Y e hY
  obtain ⟨N, hN⟩ := exists_card_shiftedParameters_le A Y
  have hB' : ∀ᶠ v in cofinite, ∀ a ∈ A.saI Y v, ‖a‖ ≤ A.q v ^ f := hB
  refine core h1 h3 A _ _ x x _ (2 * f) _ _ (N * N) ?_ o1 o1 o3
  filter_upwards [hN, hB', hx] with v n b hxv
  have hb : ∀ α ∈ tens (A.saI Y v) (cj (A.saI Y v)), ‖α‖ ≤ A.q v ^ (2 * f) := by
    have := bd_tens b (norm_le_of_mem_conjMultiset b)
    rwa [← Real.rpow_add (q_pos A v), ← two_mul] at this
  have hc : (tens (A.saI Y v) (cj (A.saI Y v))).card ≤ N * N := by
    rw [card_tens, card_conjMultiset]
    exact Nat.mul_le_mul n n
  refine ⟨hc, hc, hb, hb, fun j hj => ?_⟩
  have hp : pw (tens (A.saI Y v) (cj (A.saI Y v))) j = x v j := by rw [hxv j hj, powerSum_tensor_conj_self]
  have h0 : 0 ≤ x v j := by rw [hxv j hj]; positivity
  exact ⟨by rw [ite_self]; exact hp, hp, h0, h0⟩

theorem bdY (A : Sys) {ρ : A.C} {Y : Multiset (A.C × ℝ)} {f : ℝ} (hI : A.IsShiftedDecomposition ρ Y) (hB : Bd A.q (A.sa ρ) f) :
    Bd A.q (A.saI Y) (2 * f) := by
  have hB' : ∀ᶠ v in cofinite, ∀ a ∈ A.sa ρ v, ‖a‖ ≤ A.q v ^ f := hB
  have hI' : ∀ᶠ v in cofinite, A.saI Y v = tens (A.sa ρ v) (cj (A.sa ρ v)) := hI
  show ∀ᶠ v in cofinite, ∀ a ∈ A.saI Y v, ‖a‖ ≤ A.q v ^ (2 * f)
  filter_upwards [hI', hB'] with v hy b
  have := bd_tens b (norm_le_of_mem_conjMultiset b)
  rw [← Real.rpow_add (q_pos A v), ← two_mul] at this
  rwa [hy]

theorem coreS (h1 : OrdC) (h3 : LandauLemmaDifference) (A : Sys) (ρ : A.C) (Y : Multiset (A.C × ℝ)) (s₀ f : ℝ) (c i : ℕ)
    (hI : A.IsShiftedDecomposition ρ Y) (hB : Bd A.q (A.sa ρ) f)
    (o0 : Ord A.q (fun v => s2 (A.η v) (A.saI Y v)) s₀ c)
    (o1 : Ord A.q (fun v => tens (A.saI Y v) (cj (A.saI Y v))) s₀ i)
    (o3 : Ord A.q (fun v => sc (A.η v) (tens (A.saI Y v) (cj (A.saI Y v)))) s₀ 0) :
    Res A (fun v j => ‖pw (A.sa ρ v) (2 * j)‖ ^ 2) s₀ (4 * f) ((c : ℝ) - 1 / 2 * i) := by
  have hB' : ∀ᶠ v in cofinite, ∀ a ∈ A.sa ρ v, ‖a‖ ≤ A.q v ^ f := hB
  have hI' : ∀ᶠ v in cofinite, A.saI Y v = tens (A.sa ρ v) (cj (A.sa ρ v)) := hI
  set n := A.rk ρ * A.rk ρ with hn
  refine core h1 h3 A _ _ (fun v j => ‖pw (A.sa ρ v) j‖ ^ 4) _ s₀ (4 * f) c i
    (n * n + n + 2 * n.choose 2) ?_ o0 o1 o3
  filter_upwards [hI', hB', A.eta, A.loc ρ] with v hy b he hl
  have hnorm : ‖A.η v‖ = 1 := by rcases he with h | h <;> simp [h]
  have hq := q_pos A v
  rw [hy]
  set t := A.sa ρ v with ht
  have hcy : (tens t (cj t)).card = n := by rw [card_tens, card_conjMultiset, hl.1]
  have b2 := bd_tens b (norm_le_of_mem_conjMultiset b)
  have e4 : A.q v ^ f * A.q v ^ f * (A.q v ^ f * A.q v ^ f) = A.q v ^ (4 * f) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 1
    ring
  have hs := bd_s2 hnorm b2
  have hX := bd_tens b2 (norm_le_of_mem_conjMultiset b2)
  rw [e4] at hs hX
  refine ⟨?_, ?_, hs, hX, fun j hj => ?_⟩
  · simp only [s2, Multiset.card_add, Multiset.card_map, card_sc, card_e2, hcy]
    nlinarith [Nat.zero_le (n * n)]
  · rw [card_tens, card_conjMultiset, hcy]
    nlinarith [Nat.zero_le n, Nat.zero_le (n.choose 2)]
  · have hnj : ‖pw (tens t (cj t)) j‖ = ‖pw t j‖ ^ 2 := by
      rw [powerSum_tensor_conj_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine ⟨?_, ?_, by positivity, by positivity⟩
    · have h := powerSum_asai (A.η v) (tens t (cj t)) j
      rw [powerSum_tensor_conj_self, powerSum_tensor_conj_self] at h
      by_cases hc : A.η v = -1 ∧ Odd j
      · rw [if_pos hc]
        rw [hc.1, hc.2.neg_one_pow] at h
        rw [hc.1]
        push_cast at h ⊢
        linear_combination (1 / 2) * h
      · have h1 : A.η v ^ j = 1 := by
          rcases he with h | h
          · simp [h]
          · have : Even j := by
              by_contra hne
              exact hc ⟨h, Nat.not_even_iff_odd.1 hne⟩
            rw [h, this.neg_one_pow]
        rw [if_neg hc]
        rw [h1] at h
        push_cast at h ⊢
        linear_combination (1 / 2) * h
    · rw [powerSum_tensor_conj_self, hnj]
      push_cast
      ring

end SatakePowerSumMeans
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace SatakePowerSumMeans

theorem localParameterMultiset_eq_shiftedParameters (A : Sys) (Z : Multiset A.C) (v : A.P) :
    A.localParameterMultiset Z v = A.saI (Z.map fun ρ => (ρ, (0 : ℝ))) v := by
  induction Z using Multiset.induction_on with
  | empty => simp [Sys.localParameterMultiset, Sys.saI]
  | cons a Z ih =>
    simp only [Sys.localParameterMultiset, Sys.saI, Multiset.map_cons, Multiset.cons_bind] at ih ⊢
    rw [ih]
    simp [sc]

theorem mem_zero (A : Sys) (Z : Multiset A.C) : A.mem (Z.map fun ρ => (ρ, (0 : ℝ))) 0 = Z := by
  unfold Sys.mem
  rw [Multiset.filter_eq_self.2]
  · simp [Multiset.map_map, Function.comp_def]
  · intro p hp
    obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp
    rfl

theorem resZ (h1 : OrdC) (h2 : OrdI) (h3 : LandauLemmaDifference) (A : Sys) (Z : Multiset A.C) (f : ℝ)
    (hB : Bd A.q (A.localParameterMultiset Z) f) (x : A.P → ℕ → ℝ)
    (hx : ∀ᶠ v in cofinite, ∀ j, 0 < j → x v j = ‖pw (A.localParameterMultiset Z v) j‖ ^ 2) :
    Res A x 1 (2 * f) ((A.ip Z Z : ℝ) / 2) := by
  have hu : A.localParameterMultiset Z = A.saI (Z.map fun ρ => (ρ, (0 : ℝ))) := funext (localParameterMultiset_eq_shiftedParameters A Z)
  rw [hu] at hB hx
  have r := coreY h1 h2 h3 A (Z.map fun ρ => (ρ, (0 : ℝ))) 0 f (by
    intro p hp
    obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp
    exact le_rfl) hB x hx
  have e : (1 : ℝ) + 2 * 0 = 1 := by norm_num
  rw [e, mem_zero] at r
  convert r using 1
  ring

theorem bd_half (A : Sys) (ρ : A.C) : Bd A.q (A.localParameterMultiset {ρ}) (1 / 2) := by
  show ∀ᶠ v in cofinite, ∀ a ∈ A.localParameterMultiset {ρ} v, ‖a‖ ≤ A.q v ^ ((1 : ℝ) / 2)
  filter_upwards [A.loc ρ] with v hl a ha
  have ha' : a ∈ A.sa ρ v := by simpa [Sys.localParameterMultiset] using ha
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (hl.2.1 a ha').2.le

theorem multisetInner_singleton_self (A : Sys) (ρ : A.C) : A.ip {ρ} {ρ} = 1 := by simp [Sys.ip]

end SatakePowerSumMeans
open SatakePowerSumMeans

theorem meanA (h1 : OrdC) (h2 : OrdI) (h3 : LandauLemmaDifference) : MeanA := by
  intro A
  refine ⟨?_, ?_, fun ρ => ?_⟩
  · intro Z e he hB
    have r := resZ h1 h2 h3 A Z e hB (fun v j => ‖pw (A.localParameterMultiset Z v) j‖ ^ 2)
      (Eventually.of_forall fun _ _ _ => rfl)
    have m := r.2 (by linarith)
    rw [funext (cc_one A _)] at m
    exact m
  · have hB : Bd A.q (A.localParameterMultiset {A.o}) 0 := by
      show ∀ᶠ v in cofinite, ∀ a ∈ A.localParameterMultiset {A.o} v, ‖a‖ ≤ A.q v ^ (0 : ℝ)
      filter_upwards [A.one] with v hv a ha
      have : a = 1 := by simpa [Sys.localParameterMultiset, hv] using ha
      simp [this]
    have r := resZ h1 h2 h3 A {A.o} 0 hB (fun _ _ => 1) (by
      filter_upwards [A.one] with v hv j _
      simp [Sys.localParameterMultiset, hv, pw])
    have m := r.2 (by norm_num)
    rw [funext (cc_one A _), multisetInner_singleton_self] at m
    simpa using m
  · have r := resZ h1 h2 h3 A {ρ} (1 / 2) (bd_half A ρ) (fun v j => ‖pw (A.sa ρ v) j‖ ^ 2)
      (Eventually.of_forall fun v j _ => by simp [Sys.localParameterMultiset])
    rw [multisetInner_singleton_self] at r
    have c3 := r.1 3 (by norm_num)
    simp only [cc_three] at c3
    refine ⟨fun s hs => ?_, fun f hf hB => ?_, fun s hs => ?_, fun ε hε => ?_⟩
    · have := (r.1 1 one_pos).1 s hs
      simp only [cc_one, Nat.cast_one, one_mul] at this
      exact this
    · obtain ⟨Y, hI, hY⟩ := A.ten ρ
      have hYf : ∀ p ∈ Y, p.2 ≤ f := fun p hp => (le_abs_self _).trans ((hY f hf).1 hB p hp)
      obtain ⟨a, -, ho⟩ := h2 A
      obtain ⟨o1, -, o3, c, o4, -⟩ := ho Y f hYf
      have r2 := coreS h1 h3 A ρ Y _ f c _ hI hB o4 o1 o3
      intro s hs
      have := (r2.1 1 one_pos).1 s hs
      simp only [cc_one, Nat.cast_one, one_mul, mul_one] at this
      exact this
    · have := c3.1 s hs
      simpa using this
    · have := c3.2 ε hε
      norm_num at this ⊢
      exact this

theorem meanB (h1 : OrdC) (h2 : OrdI) (h3 : LandauLemmaDifference) : MeanB := by
  intro A π Y e he hB hI hY
  obtain ⟨a, ha, ho⟩ := h2 A
  obtain ⟨o1, o2, o3, c, o4, hc⟩ := ho Y e hY
  have hI' : ∀ᶠ v in cofinite, A.saI Y v = tens (A.sa π v) (cj (A.sa π v)) := hI
  have hO := h1 A.P A.q A.plc (fun v => tens (A.saI Y v) (cj (A.saI Y v)))
    (fun v => tens (A.saI Y v) (A.saI Y v)) (1 + 2 * e)
    (A.ip (A.mem Y e) (A.mem Y e)) (A.ip (A.mem Y e) ((A.mem Y e).map A.du))
  have hip : A.ip (A.mem Y e) (A.mem Y e) = A.ip (A.mem Y e) ((A.mem Y e).map A.du) := by
    refine hO.2.2.2.2.1 ?_ ?_
    · exact o1
    · have := (h1 A.P A.q A.plc (fun v => tens (A.saI Y v) (A.saI Y v))
        (fun v => tens (A.saI Y v) (cj (A.saI Y v))) (1 + 2 * e)
        (A.ip (A.mem Y e) ((A.mem Y e).map A.du)) 0).1 o2 (by
          filter_upwards [hI'] with v hv
          rw [hv, conjMultiset_tensor_conj_self])
      exact this
  refine ⟨hip, ?_, a, ha, ?_⟩
  · have r := coreY h1 h2 h3 A Y e (2 * e) hY (bdY A hI hB) (fun v j => ‖pw (A.sa π v) j‖ ^ 4) (by
      filter_upwards [hI'] with v hv j _
      rw [hv, powerSum_tensor_conj_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring)
    have m := r.2 (by linarith)
    rw [funext (cc_one A _)] at m
    convert m using 1
    ring
  · have r := coreS h1 h3 A π Y _ e c _ hI hB o4 o1 o3
    have m := r.2 (by linarith)
    rw [funext (cc_one A _)] at m
    have hc' : 2 * (c : ℝ) + A.sd (A.mem Y e) =
        2 * (((A.mem Y e).map a).sum : ℕ) + A.ip (A.mem Y e) ((A.mem Y e).map A.du) := by
      exact_mod_cast hc
    have hip' : (A.ip (A.mem Y e) (A.mem Y e) : ℝ) = A.ip (A.mem Y e) ((A.mem Y e).map A.du) := by
      exact_mod_cast hip
    convert m using 1
    rw [hip']
    linarith

end CyclicBaseChange.RamanujanGL6
end
end
