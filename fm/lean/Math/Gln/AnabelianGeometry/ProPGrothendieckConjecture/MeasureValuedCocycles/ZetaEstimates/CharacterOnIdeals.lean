import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped nonZeroDivisors Classical
variable {K : Type} [Field K] [NumberField K]

theorem eq_fib (f : 𝓞 K → ℝ) (s : ℝ) (hs : s ≠ 0) (h0 : f 0 = 0)
    (hu : ∀ a, a ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => f (u * a)) ((Ideal.absNorm (Ideal.span {a}) : ℝ) ^ (-s))) (I : Ideal (𝓞 K)) :
    HasSum (fun x : {a : 𝓞 K // Ideal.span {a} = I} => f x.1) (if I.IsPrincipal then (Ideal.absNorm I : ℝ) ^ (-s) else 0) := by
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    rw [Ideal.submodule_span_eq] at ha
    subst ha
    by_cases a0 : a = 0
    · subst a0
      have e : (fun x : {a : 𝓞 K // Ideal.span {a} = Ideal.span {(0 : 𝓞 K)}} => f x.1) = fun _ => 0 := by
        funext x
        have := x.2
        rw [Ideal.span_singleton_eq_span_singleton, associated_zero_iff_eq_zero] at this
        rw [this, h0]
      rw [e]
      have : ((Ideal.absNorm (Ideal.span {(0 : 𝓞 K)}) : ℕ) : ℝ) ^ (-s) = 0 := by
        simp [Real.zero_rpow (neg_ne_zero.2 hs)]
      rw [this]; exact hasSum_zero
    · let e : (𝓞 K)ˣ → {b : 𝓞 K // Ideal.span {b} = Ideal.span {a}} := fun u => ⟨u * a, Ideal.span_singleton_mul_left_unit u.isUnit a⟩
      have he : Function.Bijective e := by
        refine ⟨fun u v h => Units.ext (mul_right_cancel₀ a0 (congrArg Subtype.val h)), fun x => ?_⟩
        obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 x.2).symm
        exact ⟨u, Subtype.ext (by simp only [e]; rw [mul_comm, hu])⟩
      exact (Equiv.ofBijective e he).hasSum_iff.1 (hu a a0)
  · have : IsEmpty {a : 𝓞 K // Ideal.span {a} = I} := ⟨fun x => h ⟨x.1, x.2.symm⟩⟩
    exact hasSum_empty

theorem eq_sum (f : 𝓞 K → ℝ) (s : ℝ) (hs : s ≠ 0) (hp : ∀ a, 0 ≤ f a) (h0 : f 0 = 0)
    (hu : ∀ a, a ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => f (u * a)) ((Ideal.absNorm (Ideal.span {a}) : ℝ) ^ (-s)))
    (hz : Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s))) : Summable f := by
  rw [← (Equiv.sigmaFiberEquiv (fun a : 𝓞 K => Ideal.span {a})).summable_iff]
  refine (summable_sigma_of_nonneg (fun x => hp _)).2 ⟨fun I => (eq_fib f s hs h0 hu I).summable, ?_⟩
  have e : ∀ I : Ideal (𝓞 K), ∑' x : {a : 𝓞 K // Ideal.span {a} = I}, (f ∘ (Equiv.sigmaFiberEquiv (fun a : 𝓞 K => Ideal.span {a}))) ⟨I, x⟩ =
      if I.IsPrincipal then (Ideal.absNorm I : ℝ) ^ (-s) else 0 := fun I => (eq_fib f s hs h0 hu I).tsum_eq
  refine Summable.congr ?_ fun I => (e I).symm
  refine Summable.of_nonneg_of_le (fun I => ?_) (fun I => ?_) hz
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · positivity

omit [NumberField K] in
theorem eq_sum' {ι : Type} (f : ι → ℝ) (hf : Summable f) (Y : ι → ℂ) (hY : ∀ a, ‖Y a‖ ≤ 1) : Summable fun a => Y a * (f a : ℂ) := by
  refine Summable.of_norm_bounded hf.abs fun a => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hY a)

theorem tsum_span_eq_tsum_principal (f : 𝓞 K → ℝ) (s : ℝ) (hs : s ≠ 0) (hf : Summable f) (h0 : f 0 = 0)
    (hu : ∀ a, a ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => f (u * a)) ((Ideal.absNorm (Ideal.span {a}) : ℝ) ^ (-s)))
    (φ : Ideal (𝓞 K) → ℂ) (hφ : ∀ I, ‖φ I‖ ≤ 1) :
    ∑' a, φ (Ideal.span {a}) * (f a : ℂ) = ∑' I, φ I * ((if I.IsPrincipal then (Ideal.absNorm I : ℝ) ^ (-s) else 0 : ℝ) : ℂ) := by
  have h := (eq_sum' f hf (fun a => φ (Ideal.span {a})) fun a => hφ _).hasSum
  rw [← (Equiv.sigmaFiberEquiv (fun a : 𝓞 K => Ideal.span {a})).hasSum_iff] at h
  refine (HasSum.sigma h fun I => ?_).tsum_eq.symm
  have := ((Complex.hasSum_ofReal.2 (eq_fib f s hs h0 hu I))).mul_left (φ I)
  have e : (fun x : {a : 𝓞 K // Ideal.span {a} = I} => φ I * (f x.1 : ℂ)) = fun x => φ (Ideal.span {x.1}) * (f x.1 : ℂ) := by
    funext x; rw [x.2]
  rw [e] at this
  exact this

theorem eq_dil (B : Ideal (𝓞 K)) (hB : B ≠ ⊥) (ψ : Ideal (𝓞 K) → ℂ) (h : ∀ I, ψ I ≠ 0 → B ∣ I) : ∑' I, ψ I = ∑' I, ψ (B * I) := by
  refine (Function.Injective.tsum_eq (g := fun I => B * I) (fun I J e => mul_left_cancel₀ hB e) fun I hI => ?_).symm
  obtain ⟨c, hc⟩ := h I hI
  exact ⟨c, hc.symm⟩

theorem eq_reps (m : ℕ) (A J : Ideal (𝓞 K)) (hA : A ≠ ⊥) (hJ : IsNonzeroCoprimeIdeal m J) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → 𝓞 K), Fintype.card Q = Ideal.absNorm J ∧
    (∀ q, (m : 𝓞 K) ∣ r q) ∧ ∀ a, (if a ∈ A then (1 : ℂ) else 0) = ∑ q, if a - r q ∈ A * J then 1 else 0 := by
  let H := (A * J).toAddSubgroup.addSubgroupOf A.toAddSubgroup
  have hc : Nat.card (A.toAddSubgroup ⧸ H) = Ideal.absNorm J := by
    have h1 := AddSubgroup.relIndex_mul_index (H := (A * J).toAddSubgroup) (K := A.toAddSubgroup) (fun x hx => Ideal.mul_le_left hx)
    have h2 : ∀ I : Ideal (𝓞 K), I.toAddSubgroup.index = Ideal.absNorm I := fun I => rfl
    rw [h2, h2, map_mul, mul_comm] at h1
    exact mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.2 hA) h1
  have : Finite (A.toAddSubgroup ⧸ H) := Nat.finite_of_card_ne_zero (hc ▸ Ideal.absNorm_eq_zero_iff.not.2 hJ.1)
  obtain ⟨j, hj, t, ht, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hJ.2)
  rw [Ideal.mem_span_singleton] at ht
  refine ⟨A.toAddSubgroup ⧸ H, Fintype.ofFinite _, fun q => q.out.1 * t, ?_, fun q => ht.mul_left _, fun a => ?_⟩
  · rw [← hc, @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  have k : ∀ q : A.toAddSubgroup ⧸ H, a - q.out.1 * t ∈ A * J ↔ - q.out.1 + a ∈ A * J := by
    intro q
    have : q.out.1 * j ∈ A * J := Ideal.mul_mem_mul q.out.2 hj
    have e2 : a - q.out.1 * t = (- q.out.1 + a) + q.out.1 * j := by
      have : t = 1 - j := by rw [← e]; ring
      rw [this]; ring
    rw [e2, Ideal.add_mem_iff_left _ this]
  simp only [k]
  split_ifs with h
  · have k2 : ∀ q : A.toAddSubgroup ⧸ H, - q.out.1 + a ∈ A * J ↔ q = QuotientAddGroup.mk ⟨a, h⟩ := by
      intro q
      conv_rhs => rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq]
      rfl
    simp [k2]
  · refine (Finset.sum_eq_zero fun q _ => if_neg fun hq => h ?_).symm
    have := A.add_mem q.out.2 (Ideal.mul_le_left hq)
    simpa using this

theorem eq_shift (m : ℕ) (A J : Ideal (𝓞 K)) (hA : A ≠ ⊥) (hJ : IsNonzeroCoprimeIdeal m J) (f : ℝ → 𝓞 K → ℝ) (hf : ∀ s, 1 < s → s < 2 → Summable (f s))
    (hb : ∀ h : 𝓞 K, ∃ b : 𝓞 K → ℝ, Summable b ∧ ∀ s, 1 < s → s < 2 → ∀ a, |f s (a + h) - f s a| ≤ b a)
    (Y : 𝓞 K → ℂ) (hY : ∀ a, ‖Y a‖ ≤ 1) (hp : ∀ a h, (m : 𝓞 K) ∣ h → Y (a + h) = Y a) :
    ∃ C, ∀ s, 1 < s → s < 2 → ‖∑' a, (if a ∈ A then Y a else 0) * (f s a : ℂ) -
      (Ideal.absNorm J : ℂ) * ∑' a, (if a ∈ A * J then Y a else 0) * (f s a : ℂ)‖ ≤ C := by
  obtain ⟨Q, _, r, hc, hr, he⟩ := eq_reps m A J hA hJ
  choose b hb1 hb2 using hb
  have hn : ∀ (P : Prop) a, ‖if P then Y a else 0‖ ≤ 1 := fun P a => by
    split_ifs
    · exact hY a
    · simp
  refine ⟨∑ q, ∑' a, b (r q) a, fun s h1 h2 => ?_⟩
  have e1 : ∀ a, (if a ∈ A then Y a else 0) * (f s a : ℂ) = ∑ q, (if a - r q ∈ A * J then Y a else 0) * (f s a : ℂ) := by
    intro a
    have := congrArg (· * (Y a * (f s a : ℂ))) (he a)
    simpa [Finset.sum_mul, ite_mul, -Finset.sum_boole] using this
  simp only [e1]
  rw [Summable.tsum_finsetSum fun q _ => eq_sum' _ (hf s h1 h2) _ fun a => hn _ a, ← hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [← (Equiv.addRight (r q)).tsum_eq]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, hp _ _ (hr q)]
  rw [← Summable.tsum_sub (eq_sum' (fun a => f s (a + r q)) ((Equiv.addRight (r q)).summable_iff.2 (hf s h1 h2)) _ fun a => hn _ a) (eq_sum' _ (hf s h1 h2) _ fun a => hn _ a)]
  refine tsum_of_norm_bounded (hb1 _).hasSum fun a => ?_
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hn _ a)).trans (hb2 _ s h1 h2 a)

def eq_c (m : ℕ) (d : Ideal (𝓞 K) → Circle) (I : Ideal (𝓞 K)) : ℂ := if IsNonzeroCoprimeIdeal m I then ((om d I : Circle) : ℂ) else 0
def eq_k (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) := if h : I ≠ ⊥ then ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ else 1
def eq_U (m : ℕ) (d : Ideal (𝓞 K) → Circle) (s : ℝ) (c : ClassGroup (𝓞 K)) : ℂ :=
  ∑' I : Ideal (𝓞 K), (if c * eq_k I = 1 then eq_c m d I else 0) * (((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ)
variable {m : ℕ} {d : Ideal (𝓞 K) → Circle}

theorem eq_c_norm (I : Ideal (𝓞 K)) : ‖eq_c m d I‖ ≤ 1 := by
  unfold eq_c; split_ifs
  · exact (Circle.norm_coe _).le
  · simp

theorem eq_c_mul (I J : Ideal (𝓞 K)) : eq_c m d (I * J) = eq_c m d I * eq_c m d J := by
  unfold eq_c
  by_cases h : IsNonzeroCoprimeIdeal m I <;> by_cases h' : IsNonzeroCoprimeIdeal m J <;> simp [idealCoprime_mul_iff, h, h']
  rw [idealExtension_mul₂ d h.1 h'.1]; simp

theorem eq_k_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : eq_k (I * J) = eq_k I * eq_k J := by
  have : I * J ≠ ⊥ := mul_ne_zero hI hJ
  unfold eq_k
  rw [dif_pos hI, dif_pos hJ, dif_pos this, ← map_mul]; rfl

theorem eq_k_one {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : eq_k I = 1 ↔ I.IsPrincipal := by
  unfold eq_k
  rw [dif_pos hI, ClassGroup.mk0_eq_one_iff]

theorem eq_k_pow {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (n : ℕ) : eq_k (I ^ n) = eq_k I ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, eq_k_one top_ne_bot]; exact top_isPrincipal
  | succ n ih => rw [pow_succ, pow_succ, eq_k_mul (pow_ne_zero n hI) hI, ih]

theorem eq_inv {I : Ideal (𝓞 K)} (hI : IsNonzeroCoprimeIdeal m I) {c : ClassGroup (𝓞 K)} (h : c * eq_k I = 1) : ∃ A, IsNonzeroCoprimeIdeal m A ∧ eq_k A = c := by
  refine ⟨I ^ (orderOf (eq_k I) - 1), idealCoprime_pow hI _, ?_⟩
  rw [eq_k_pow hI.1, eq_inv_of_mul_eq_one_left h]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]

theorem eq_per (hm : m ≠ 0) (hr : IsTrivialOnRay m d) {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) (h : (m : 𝓞 K) ∣ b - a) :
    eq_c m d (Ideal.span {a}) = eq_c m d (Ideal.span {b}) := by
  have k : ∀ {a b : 𝓞 K}, a ≠ 0 → b ≠ 0 → (m : 𝓞 K) ∣ b - a → IsNonzeroCoprimeIdeal m (Ideal.span {a}) →
      eq_c m d (Ideal.span {a}) = eq_c m d (Ideal.span {b}) := by
    intro a b ha hb h hc
    obtain ⟨j, hj, t, ht, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hc.2)
    rw [Ideal.mem_span_singleton] at ht hj
    obtain ⟨c, rfl⟩ := hj
    obtain ⟨c, c0, hc⟩ : ∃ c, c ≠ 0 ∧ (m : 𝓞 K) ∣ a * c - 1 := by
      have h1 : (m : 𝓞 K) ∣ a * c - 1 := by
        rw [← e]; simpa using ht
      by_cases c0 : c = 0
      · refine ⟨m, by exact_mod_cast hm, ?_⟩
        have := dvd_add h1 (dvd_mul_left (m : 𝓞 K) a)
        rw [c0] at this
        convert this using 1; ring
      · exact ⟨c, c0, h1⟩
    have o : ∀ x : 𝓞 K, x ≠ 0 → (m : 𝓞 K) ∣ x * c - 1 → eq_c m d (Ideal.span {x}) * eq_c m d (Ideal.span {c}) = 1 := by
      intro x hx h
      rw [← eq_c_mul, Ideal.span_singleton_mul_span_singleton, eq_c, if_pos (idealCoprime_span_of_dvd_sub_one (mul_ne_zero hx c0) h), hr _ (mul_ne_zero hx c0) h]; simp
    have o1 := o a ha hc
    have o2 := o b hb (by convert dvd_add hc (h.mul_right c) using 1; ring)
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one o1) (o1.trans o2.symm)
  by_cases h1 : IsNonzeroCoprimeIdeal m (Ideal.span {a})
  · exact k ha hb h h1
  by_cases h2 : IsNonzeroCoprimeIdeal m (Ideal.span {b})
  · exact (k hb ha (dvd_sub_comm.1 h) h2).symm
  simp [eq_c, h1, h2]

theorem eq_S (f : 𝓞 K → ℝ) (s : ℝ) (hs : s ≠ 0) (hf : Summable f) (h0 : f 0 = 0)
    (hu : ∀ a, a ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => f (u * a)) ((Ideal.absNorm (Ideal.span {a}) : ℝ) ^ (-s))) (B : Ideal (𝓞 K)) (hB : B ≠ ⊥) :
    ∑' a, (if a ∈ B then eq_c m d (Ideal.span {if a = 0 then (m : 𝓞 K) else a}) else 0) * (f a : ℂ) =
      eq_c m d B * (((Ideal.absNorm B : ℝ) ^ (-s) : ℝ) : ℂ) * eq_U m d s (eq_k B) := by
  have h := tsum_span_eq_tsum_principal f s hs hf h0 hu (fun I => if B ∣ I then eq_c m d I else 0) fun I => by
    split_ifs
    · exact eq_c_norm _
    · simp
  rw [eq_dil B hB (fun I => (if B ∣ I then eq_c m d I else 0) * _) (fun I hI => by
    by_contra e
    simp [e] at hI)] at h
  rw [eq_U, ← tsum_mul_left]
  refine (tsum_congr fun a => ?_).trans (h.trans (tsum_congr fun I => ?_))
  · by_cases a0 : a = 0
    · simp [a0, h0]
    · simp [a0]
  · by_cases hI : I = ⊥
    · simp [hI, eq_c, IsNonzeroCoprimeIdeal]
    rw [if_pos (dvd_mul_right _ _), ← eq_k_mul hB hI, eq_k_one (mul_ne_zero hB hI), eq_c_mul, map_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    split_ifs
    · push_cast; ring
    · simp

theorem eq_L (s : ℝ) (hz : Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s))) : ∑ c, eq_U m d s c = IdealLSeries m d s := by
  unfold eq_U IdealLSeries
  rw [← Summable.tsum_finsetSum fun c _ => eq_sum' _ hz _ fun I => by
    split_ifs
    · exact eq_c_norm _
    · simp]
  refine tsum_congr fun I => ?_
  simp only [mul_eq_one_iff_eq_inv, Finset.sum_ite_eq', Finset.mem_univ, if_true, eq_c, ite_mul, zero_mul]

theorem character_on_ideals_of_lemmas : ExistsNonnegWeightOnIntegers → DedekindZetaPoleEstimate → NontrivialRayCharacterEstimate := by
  intro hSH hZE K _ _ m d hm hr ⟨J, hJ, hJ1⟩
  obtain ⟨f, hp, h0, hu, hb⟩ := hSH K
  obtain ⟨_, _, -, hz⟩ := hZE K
  have hf : ∀ s, 1 < s → s < 2 → Summable (f s) := fun s h1 h2 => eq_sum (f s) s (by linarith) (hp s) (h0 s) (hu s) (hz s h1 h2).1
  have n1 : ∀ A : Ideal (𝓞 K), A ≠ ⊥ → (1 : ℝ) ≤ Ideal.absNorm A := fun A hA => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hA)
  have key : ∀ c, ∃ C, ∀ s, 1 < s → s < 2 →
      ‖eq_U m d s c - eq_c m d J * (((Ideal.absNorm J : ℝ) ^ (1 - s) : ℝ) : ℂ) * eq_U m d s (c * eq_k J)‖ ≤ C := by
    intro c
    by_cases hA : ∃ A, IsNonzeroCoprimeIdeal m A ∧ eq_k A = c
    · obtain ⟨A, hA, rfl⟩ := hA
      obtain ⟨C, hC⟩ := eq_shift m A J hA.1 hJ f hf hb (fun a => eq_c m d (Ideal.span {if a = 0 then (m : 𝓞 K) else a}))
        (fun a => eq_c_norm _) (fun a h hh => by
          have m0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm
          have z : ∀ a : 𝓞 K, (if a = 0 then (m : 𝓞 K) else a) ≠ 0 ∧ (m : 𝓞 K) ∣ (if a = 0 then (m : 𝓞 K) else a) - a := fun a => by
            split_ifs with e
            · simp [e, hm]
            · simp [e]
          refine eq_per hm hr (z _).1 (z _).1 ?_
          convert dvd_sub (dvd_sub (z a).2 (z (a + h)).2) hh using 1; ring)
      refine ⟨(Ideal.absNorm A : ℝ) ^ (2 : ℝ) * C, fun s h1 h2 => ?_⟩
      have h := hC s h1 h2
      have a1 := n1 A hA.1
      have j1 := n1 J hJ.1
      rw [eq_S (f s) s (by linarith) (hf s h1 h2) (h0 s) (hu s) A hA.1,
        eq_S (f s) s (by linarith) (hf s h1 h2) (h0 s) (hu s) _ (mul_ne_zero hA.1 hJ.1), eq_k_mul hA.1 hJ.1, eq_c_mul, map_mul, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)] at h
      set X := eq_U m d s (eq_k A) - eq_c m d J * (((Ideal.absNorm J : ℝ) ^ (1 - s) : ℝ) : ℂ) * eq_U m d s (eq_k A * eq_k J) with hX
      have h' : ‖eq_c m d A * (((Ideal.absNorm A : ℝ) ^ (-s) : ℝ) : ℂ) * X‖ ≤ C := by
        convert h using 2
        rw [hX, sub_eq_add_neg 1 s, Real.rpow_add (by linarith), Real.rpow_one]
        push_cast; ring
      rw [norm_mul, norm_mul, eq_c, if_pos hA, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity)] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le a1 h2.le) ((norm_nonneg _).trans h))
    · refine ⟨0, fun s _ _ => ?_⟩
      have z1 : eq_U m d s c = 0 := by
        refine (tsum_congr fun I => ?_).trans tsum_zero
        split_ifs with e
        · rw [eq_c, if_neg fun hI => hA (eq_inv hI e), zero_mul]
        · simp
      have z2 : eq_U m d s (c * eq_k J) = 0 := by
        refine (tsum_congr fun I => ?_).trans tsum_zero
        split_ifs with e
        · rw [eq_c, if_neg fun hI => hA (eq_inv (idealCoprime_mul_iff.2 ⟨hJ, hI⟩) (by rw [eq_k_mul hJ.1 hI.1, ← mul_assoc, e])), zero_mul]
        · simp
      simp [z1, z2]
  choose C hC using key
  have r1 : (eq_c m d J).re < 1 := by
    rw [eq_c, if_pos hJ]
    have n := Circle.norm_coe (om d J)
    refine lt_of_le_of_ne (n ▸ Complex.re_le_norm _) fun e => hJ1 (Circle.ext ?_)
    have := Circle.normSq_coe (om d J)
    rw [Complex.normSq_apply, e] at this
    refine Complex.ext (by simpa using e) ?_
    simpa using this
  refine ⟨(∑ c, C c) / min 1 (1 - (eq_c m d J).re), fun s h1 h2 => ?_⟩
  have h := norm_sum_le_of_le Finset.univ fun c _ => hC c s h1 h2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.sum_equiv (Equiv.mulRight (eq_k J)) (fun c => eq_U m d s (c * eq_k J)) (eq_U m d s) (fun _ => rfl),
    eq_L s (hz s h1 h2).1, ← one_sub_mul, norm_mul] at h
  rw [le_div_iff₀' (lt_min one_pos (by linarith))]
  refine (mul_le_mul_of_nonneg_right (le_trans ?_ (Complex.re_le_norm _)) (norm_nonneg _)).trans h
  have t0 : 0 ≤ (Ideal.absNorm J : ℝ) ^ (1 - s) := by positivity
  have t1 : (Ideal.absNorm J : ℝ) ^ (1 - s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (n1 J hJ.1) (by linarith)
  rw [Complex.sub_re, Complex.one_re, Complex.re_mul_ofReal]
  rcases le_total 0 (eq_c m d J).re with e | e
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)
end ProPGrothendieck.MeasureValuedCocycles
