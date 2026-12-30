import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochainStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Polynomial

section ultra

variable {R : Type*} [NormedRing R] [IsUltrametricDist R]

theorem norm_add_le_of_le_of_le_ultrametric {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x + y‖ ≤ e :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_neg_le_of_norm_le {x : R} {e : ℝ} (hx : ‖x‖ ≤ e) : ‖-x‖ ≤ e := by rwa [norm_neg]

theorem norm_sub_le_of_le_of_le_ultrametric {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x - y‖ ≤ e := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_of_le_ultrametric hx (norm_neg_le_of_norm_le hy)

theorem norm_sum_le_of_forall_le_ultrametric₂ {ι : Type*} (s : Finset ι) (f : ι → R) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ s, ‖f i‖ ≤ e) : ‖∑ i ∈ s, f i‖ ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_le_of_le_of_le_ultrametric (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_mul_le_of_le_one_of_le₂ {x y : R} {e : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ e) (he : 0 ≤ e) :
    ‖x * y‖ ≤ e :=
  (norm_mul_le x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])

theorem norm_mul_le_of_le_of_le_one₂ {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ 1) (he : 0 ≤ e) :
    ‖x * y‖ ≤ e :=
  (norm_mul_le x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])

theorem norm_mul_le_one_of_le_one {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  norm_mul_le_of_le_one_of_le₂ hx hy zero_le_one

end ultra

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem gaussFieldSetting_norm_prime_pow (S : gaussFieldSetting p CC) (k : ℕ) :
    ‖(p : CC) ^ k‖ = (p : ℝ) ^ (-(k : ℝ)) := by
  rw [norm_pow, S.norm_p, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]

theorem prime_rpow_neg_nonneg (k : ℕ) : (0 : ℝ) ≤ (p : ℝ) ^ (-(k : ℝ)) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem norm_p_pow_le_one (S : gaussFieldSetting p CC) (k : ℕ) : ‖(p : CC) ^ k‖ ≤ 1 := by
  rw [norm_pow, S.norm_p]
  apply pow_le_one₀ (inv_nonneg.2 (Nat.cast_nonneg _))
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

variable [IsUltrametricDist CC]

theorem norm_natCast_le_one_ultrametric₂ (n : ℕ) : ‖(n : CC)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one CC n

theorem norm_intCast_le_one_ultrametric₂ (n : ℤ) : ‖(n : CC)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one CC n

theorem gaussFieldSetting_norm_zp_le_one (S : gaussFieldSetting p CC) (a : ℤ_[p]) : ‖S.zp a‖ ≤ 1 := by
  have hcl : IsClosed {b : ℤ_[p] | ‖S.zp b‖ ≤ 1} :=
    isClosed_le (continuous_norm.comp S.zp_cont) continuous_const
  refine PadicInt.denseRange_natCast.induction_on a hcl ?_
  intro n
  simp only [map_natCast]
  exact norm_natCast_le_one_ultrametric₂ n

theorem norm_prime_pow_mul_le_rpow_neg (S : gaussFieldSetting p CC) (k : ℕ) {t : CC} (ht : ‖t‖ ≤ 1) :
    ‖(p : CC) ^ k * t‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
  rw [norm_mul, gaussFieldSetting_norm_prime_pow S k]
  exact mul_le_of_le_one_right (prime_rpow_neg_nonneg k) ht

theorem norm_zp_sub_toZModPow_val_le (S : gaussFieldSetting p CC) (k : ℕ) (a : ℤ_[p]) :
    ‖S.zp a - ((PadicInt.toZModPow k a).val : CC)‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero (p ^ k) := ⟨hp.ne'⟩
  have hmem : a - ((PadicInt.toZModPow k a).val : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have h2 : S.zp a - ((PadicInt.toZModPow k a).val : CC) = (p : CC) ^ k * S.zp t := by
    have := congrArg S.zp ht
    rw [map_sub, map_natCast, map_mul, map_pow, map_natCast] at this
    exact this
  rw [h2]
  exact norm_prime_pow_mul_le_rpow_neg S k (gaussFieldSetting_norm_zp_le_one S t)

theorem nat_congr (S : gaussFieldSetting p CC) (k : ℕ) {X Y : ℕ}
    (h : (X : ZMod (p ^ k)) = (Y : ZMod (p ^ k))) :
    ‖(X : CC) - (Y : CC)‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
  have h1 : ((p ^ k : ℕ) : ℤ) ∣ (X : ℤ) - (Y : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  obtain ⟨t, ht⟩ := h1
  have h2 : (X : CC) - (Y : CC) = (p : CC) ^ k * (t : CC) := by
    have := congrArg (fun z : ℤ => (z : CC)) ht
    push_cast at this
    exact this
  rw [h2]
  exact norm_prime_pow_mul_le_rpow_neg S k (norm_intCast_le_one_ultrametric₂ t)

theorem isometricAutFixing_nat {K : Subfield CC} (σ : isometricAutFixing K) (n : ℕ) : σ.1 (n : CC) = n := map_natCast _ n

theorem isometricAutFixing_cont {K : Subfield CC} (σ : isometricAutFixing K) : Continuous σ.1 := by
  have : Isometry σ.1 := by
    refine AddMonoidHomClass.isometry_of_norm σ.1 ?_
    intro a; exact isometricAutFixing_norm σ a
  exact this.continuous

theorem isometricAutFixing_apply_zp (S : gaussFieldSetting p CC) (σ : isometricAutFixing S.FF) (a : ℤ_[p]) :
    σ.1 (S.zp a) = S.zp a := by
  have hcl : IsClosed {b : ℤ_[p] | σ.1 (S.zp b) = S.zp b} :=
    isClosed_eq ((isometricAutFixing_cont σ).comp S.zp_cont) S.zp_cont
  refine PadicInt.denseRange_natCast.induction_on a hcl ?_
  intro n
  simp only [map_natCast]

theorem compatiblePowRoots_pow_prime_pow {a : CC} {r : ℕ → CC} (h : isCompatiblePowRoots p a r) (n : ℕ) :
    r n ^ (p ^ n) = a := by
  induction n with
  | zero => simpa using h.1
  | succ n ih => rw [pow_succ', pow_mul, h.2 n, ih]

theorem isCompatiblePowRoots_ne_zero {a : CC} {r : ℕ → CC} (h : isCompatiblePowRoots p a r) (ha : a ≠ 0) (n : ℕ) :
    r n ≠ 0 := by
  intro h0
  apply ha
  rw [← compatiblePowRoots_pow_prime_pow h n, h0, zero_pow (pow_pos (Fact.out : p.Prime).pos n).ne']

theorem isAlgebraicOverSubfield_compatiblePowRoots {K : Subfield CC} {a : CC} (ha : a ∈ K) {r : ℕ → CC}
    (h : isCompatiblePowRoots p a r) (n : ℕ) : isAlgebraicOverSubfield K (r n) := by
  refine ⟨X ^ (p ^ n) - C a, X_pow_sub_C_ne_zero (pow_pos (Fact.out : p.Prime).pos n) a, ?_, ?_⟩
  · intro m
    rw [coeff_sub, coeff_X_pow, coeff_C]
    apply K.sub_mem
    · split_ifs
      · exact K.one_mem
      · exact K.zero_mem
    · split_ifs
      · exact ha
      · exact K.zero_mem
  · simp [compatiblePowRoots_pow_prime_pow h n]


section link

variable (S : gaussFieldSetting p CC) {h k : ℕ}

def scaledPadicCochain (c : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (i : Fin h) (σ : isometricAutFixing S.FF) : CC :=
  (p : CC) ^ c * S.zp (P i σ)

def scaledKummerCombination (c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC)
    (i : Fin h) (σ : isometricAutFixing S.FF) : CC :=
  (p : CC) ^ c * ∑ j, β i j * S.zp (κ j σ)

def scaledPrimitive (_S : gaussFieldSetting p CC) (c : ℕ) (u : Fin h → CC) (i : Fin h) : CC :=
  (p : CC) ^ c * u i

def strictLowerLift (ψ : Fin h → Fin h → ZMod (p ^ k)) (i l : Fin h) : CC :=
  if l < i then ((ψ i l).val : CC) else 0

def cupCorrectionCochain (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (β : Fin h → Fin S.g → CC) (u : Fin h → CC) (ψ : Fin h → Fin h → ZMod (p ^ k))
    (σ : isometricAutFixing S.FF) : CC :=
  (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l *
    (scaledPrimitive S c u i * scaledPadicCochain S c P l σ - scaledKummerCombination S c κ β i σ * σ.1 (scaledPrimitive S c u l))

def correctedCochain (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (β : Fin h → Fin S.g → CC) (u : Fin h → CC) (ψ : Fin h → Fin h → ZMod (p ^ k))
    (n : isometricAutFixing S.FF → ZMod (p ^ k)) (σ : isometricAutFixing S.FF) : CC :=
  (p : CC) ^ (2 * c) * ((n σ).val : CC) - cupCorrectionCochain S m c κ P β u ψ σ

variable {S}

theorem strictLowerLift_fix (ψ : Fin h → Fin h → ZMod (p ^ k)) (σ : isometricAutFixing S.FF) (i l : Fin h) :
    σ.1 (strictLowerLift ψ i l) = strictLowerLift ψ i l := by
  unfold strictLowerLift; split_ifs
  · exact isometricAutFixing_nat σ _
  · exact map_zero _

theorem strictLowerLift_le (ψ : Fin h → Fin h → ZMod (p ^ k)) (i l : Fin h) :
    ‖(strictLowerLift ψ i l : CC)‖ ≤ 1 := by
  unfold strictLowerLift; split_ifs
  · exact norm_natCast_le_one_ultrametric₂ _
  · simp

theorem scaledPadicCochain_fix (c : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (σ τ : isometricAutFixing S.FF) (i : Fin h) :
    σ.1 (scaledPadicCochain S c P i τ) = scaledPadicCochain S c P i τ := by
  unfold scaledPadicCochain
  rw [map_mul, map_pow, isometricAutFixing_nat, isometricAutFixing_apply_zp]

theorem scaledKummerCombination_fix (c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC)
    (hβ : ∀ i j, β i j ∈ S.FF) (σ τ : isometricAutFixing S.FF) (i : Fin h) :
    σ.1 (scaledKummerCombination S c κ β i τ) = scaledKummerCombination S c κ β i τ := by
  unfold scaledKummerCombination
  rw [map_mul, map_pow, isometricAutFixing_nat, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, isometricAutFixing_apply_zp, isometricAutFixing_fix σ (hβ i j)]

theorem scaledPadicCochain_le (c : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (i : Fin h) (σ : isometricAutFixing S.FF) :
    ‖scaledPadicCochain S c P i σ‖ ≤ 1 :=
  norm_mul_le_one_of_le_one (norm_p_pow_le_one S c) (gaussFieldSetting_norm_zp_le_one S _)

theorem scaledKummerCombination_le (c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC)
    (hβ : ∀ i j, ‖(p : CC) ^ c * β i j‖ ≤ 1) (i : Fin h) (σ : isometricAutFixing S.FF) :
    ‖scaledKummerCombination S c κ β i σ‖ ≤ 1 := by
  unfold scaledKummerCombination
  rw [Finset.mul_sum]
  apply norm_sum_le_of_forall_le_ultrametric₂ _ _ zero_le_one
  intro j _
  rw [← mul_assoc]
  exact norm_mul_le_one_of_le_one (hβ i j) (gaussFieldSetting_norm_zp_le_one S _)

theorem scaledPadicCochain_eq_kummer_add_coboundary (c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (hdec : ∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i))
    (i : Fin h) (σ : isometricAutFixing S.FF) :
    scaledPadicCochain S c P i σ = scaledKummerCombination S c κ β i σ + (σ.1 (scaledPrimitive S c u i) - scaledPrimitive S c u i) := by
  unfold scaledPadicCochain scaledKummerCombination scaledPrimitive
  rw [hdec i σ, map_mul, map_pow, isometricAutFixing_nat]
  ring

theorem scaledPadicCochain_add (c : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (hadd : ∀ i (σ τ : isometricAutFixing S.FF), P i (σ * τ) = P i σ + P i τ) (i : Fin h)
    (σ τ : isometricAutFixing S.FF) :
    scaledPadicCochain S c P i (σ * τ) = scaledPadicCochain S c P i σ + scaledPadicCochain S c P i τ := by
  unfold scaledPadicCochain
  rw [hadd, map_add]
  ring

theorem scaledPrimitive_shift (c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (hβ : ∀ i j, β i j ∈ S.FF)
    (hdec : ∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i))
    (i : Fin h) (σ τ : isometricAutFixing S.FF) :
    σ.1 (τ.1 (scaledPrimitive S c u i)) = σ.1 (scaledPrimitive S c u i) + (τ.1 (scaledPrimitive S c u i) - scaledPrimitive S c u i) := by
  have e := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i τ
  have e2 : τ.1 (scaledPrimitive S c u i) - scaledPrimitive S c u i = scaledPadicCochain S c P i τ - scaledKummerCombination S c κ β i τ := by
    rw [e]; ring
  have e3 : σ.1 (τ.1 (scaledPrimitive S c u i) - scaledPrimitive S c u i) = τ.1 (scaledPrimitive S c u i) - scaledPrimitive S c u i := by
    rw [e2, map_sub, scaledPadicCochain_fix, scaledKummerCombination_fix c κ β hβ]
  rw [map_sub] at e3
  linear_combination e3

theorem scaledKummerCombination_add (c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (hβ : ∀ i j, β i j ∈ S.FF)
    (hadd : ∀ i (σ τ : isometricAutFixing S.FF), P i (σ * τ) = P i σ + P i τ)
    (hdec : ∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i))
    (i : Fin h) (σ τ : isometricAutFixing S.FF) :
    scaledKummerCombination S c κ β i (σ * τ) = scaledKummerCombination S c κ β i σ + scaledKummerCombination S c κ β i τ := by
  have e1 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i (σ * τ)
  have e2 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i σ
  have e3 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i τ
  have e4 := scaledPadicCochain_add c P hadd i σ τ
  have e5 := scaledPrimitive_shift c κ P β u hβ hdec i σ τ
  rw [isometricAutFixing_mul_apply] at e1
  linear_combination -e1 + e2 + e3 + e4 - e5

end link

section link2

variable {S : gaussFieldSetting p CC} {h k : ℕ}

theorem sum_sum_sum_sum_comm_pairs {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → CC) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem cupCorrectionCochain_coboundary_eq (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (ψ : Fin h → Fin h → ZMod (p ^ k))
    (hβ : ∀ i j, β i j ∈ S.FF)
    (hadd : ∀ i (σ τ : isometricAutFixing S.FF), P i (σ * τ) = P i σ + P i τ)
    (hdec : ∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i))
    (σ τ : isometricAutFixing S.FF) :
    σ.1 (cupCorrectionCochain S m c κ P β u ψ τ) - cupCorrectionCochain S m c κ P β u ψ (σ * τ) +
        cupCorrectionCochain S m c κ P β u ψ σ =
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledPadicCochain S c P i σ * scaledPadicCochain S c P l τ -
        scaledKummerCombination S c κ β i σ * scaledKummerCombination S c κ β l τ) := by
  have e1 : σ.1 (cupCorrectionCochain S m c κ P β u ψ τ) = (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l *
      (σ.1 (scaledPrimitive S c u i) * scaledPadicCochain S c P l τ -
        scaledKummerCombination S c κ β i τ * σ.1 (τ.1 (scaledPrimitive S c u l))) := by
    unfold cupCorrectionCochain
    rw [map_mul, isometricAutFixing_nat, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, strictLowerLift_fix, map_sub, map_mul, map_mul, scaledPadicCochain_fix, scaledKummerCombination_fix c κ β hβ]
  rw [e1]
  unfold cupCorrectionCochain
  rw [← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have a1 := scaledPadicCochain_add c P hadd l σ τ
  have b1 := scaledKummerCombination_add c κ P β u hβ hadd hdec i σ τ
  have s1 := scaledPrimitive_shift c κ P β u hβ hdec l σ τ
  have ab1 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i σ
  have ab2 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec l τ
  rw [isometricAutFixing_mul_apply, a1, b1, s1, ab1, ab2]
  ring

theorem sum_scaledKummerCombination_mul_eq (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC)
    (ψ : Fin h → Fin h → ZMod (p ^ k)) (σ τ : isometricAutFixing S.FF) :
    (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledKummerCombination S c κ β i σ * scaledKummerCombination S c κ β l τ) =
      ∑ j, ∑ j', cupCoefficientMatrix S m c ψ β j j' * S.zp (κ j σ) * S.zp (κ j' τ) := by
  have hite : ∀ i l j j', (if l < i then ((ψ i l).val : CC) * β i j * β l j' else 0) =
      strictLowerLift ψ i l * β i j * β l j' := by
    intro i l j j'; unfold strictLowerLift; split_ifs <;> ring
  have L : (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledKummerCombination S c κ β i σ * scaledKummerCombination S c κ β l τ) =
      ∑ i, ∑ l, ∑ j', ∑ j, (m : CC) * (p : CC) ^ (2 * c) * strictLowerLift ψ i l * β i j * β l j' *
        S.zp (κ j σ) * S.zp (κ j' τ) := by
    unfold scaledKummerCombination
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have L2 : ∑ i, ∑ l, ∑ j', ∑ j, (m : CC) * (p : CC) ^ (2 * c) * strictLowerLift ψ i l * β i j *
        β l j' * S.zp (κ j σ) * S.zp (κ j' τ) =
      ∑ i, ∑ l, ∑ j, ∑ j', (m : CC) * (p : CC) ^ (2 * c) * strictLowerLift ψ i l * β i j * β l j' *
        S.zp (κ j σ) * S.zp (κ j' τ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have R : ∑ j, ∑ j', cupCoefficientMatrix S m c ψ β j j' * S.zp (κ j σ) * S.zp (κ j' τ) =
      ∑ j, ∑ j', ∑ i, ∑ l, (m : CC) * (p : CC) ^ (2 * c) * strictLowerLift ψ i l * β i j * β l j' *
        S.zp (κ j σ) * S.zp (κ j' τ) := by
    unfold cupCoefficientMatrix
    simp only [hite, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [L, L2, R]
  exact sum_sum_sum_sum_comm_pairs (fun i l j j' => (m : CC) * (p : CC) ^ (2 * c) * strictLowerLift ψ i l * β i j *
    β l j' * S.zp (κ j σ) * S.zp (κ j' τ))

end link2

section link3

variable {S : gaussFieldSetting p CC} {h k : ℕ}

theorem prime_rpow_neg_pos (k : ℕ) : (0 : ℝ) < (p : ℝ) ^ (-(k : ℝ)) :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem scaledPrimitive_le (c : ℕ) (u : Fin h → CC) (hu : ∀ i, ‖(p : CC) ^ c * u i‖ ≤ 1) (i : Fin h) :
    ‖scaledPrimitive S c u i‖ ≤ 1 := hu i

theorem norm_coboundary_sub_cup_le (m c : ℕ) (P : Fin h → isometricAutFixing S.FF → ℤ_[p])
    (ψ : Fin h → Fin h → ZMod (p ^ k)) (n : isometricAutFixing S.FF → ZMod (p ^ k))
    (hn : ∀ σ τ : isometricAutFixing S.FF, n τ - n (σ * τ) + n σ =
        (m : ZMod (p ^ k)) * ∑ i, ∑ l, if l < i then
          ψ i l * PadicInt.toZModPow k (P i σ) * PadicInt.toZModPow k (P l τ) else 0)
    (σ τ : isometricAutFixing S.FF) :
    ‖(p : CC) ^ (2 * c) * (((n τ).val : CC) - ((n (σ * τ)).val : CC) + ((n σ).val : CC)) -
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledPadicCochain S c P i σ * scaledPadicCochain S c P l τ)‖ ≤
      (p : ℝ) ^ (-(k : ℝ)) := by
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero (p ^ k) := ⟨hp.ne'⟩
  have e0 := prime_rpow_neg_nonneg (p := p) k
  have hXY : (((n τ).val + (n σ).val : ℕ) : ZMod (p ^ k)) =
      (((n (σ * τ)).val + m * ∑ i, ∑ l, if l < i then (ψ i l).val *
        (PadicInt.toZModPow k (P i σ)).val * (PadicInt.toZModPow k (P l τ)).val else 0 : ℕ) :
          ZMod (p ^ k)) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      ZMod.natCast_zmod_val]
    linear_combination hn σ τ
  have c1 := nat_congr S k hXY
  have c2 : ‖(m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l *
        (((PadicInt.toZModPow k (P i σ)).val : CC) * ((PadicInt.toZModPow k (P l τ)).val : CC)) -
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (S.zp (P i σ) * S.zp (P l τ))‖ ≤
      (p : ℝ) ^ (-(k : ℝ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply norm_mul_le_of_le_one_of_le₂ (norm_natCast_le_one_ultrametric₂ m) _ e0
    apply norm_sum_le_of_forall_le_ultrametric₂ _ _ e0
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply norm_sum_le_of_forall_le_ultrametric₂ _ _ e0
    intro l _
    rw [← mul_sub]
    apply norm_mul_le_of_le_one_of_le₂ (strictLowerLift_le ψ i l) _ e0
    have h1 := norm_zp_sub_toZModPow_val_le S k (P i σ)
    have h2 := norm_zp_sub_toZModPow_val_le S k (P l τ)
    have e : ((PadicInt.toZModPow k (P i σ)).val : CC) * ((PadicInt.toZModPow k (P l τ)).val : CC)
        - S.zp (P i σ) * S.zp (P l τ) =
        -((S.zp (P i σ) - ((PadicInt.toZModPow k (P i σ)).val : CC)) *
          ((PadicInt.toZModPow k (P l τ)).val : CC)) -
        S.zp (P i σ) * (S.zp (P l τ) - ((PadicInt.toZModPow k (P l τ)).val : CC)) := by ring
    rw [e]
    exact norm_sub_le_of_le_of_le_ultrametric (norm_neg_le_of_norm_le (norm_mul_le_of_le_of_le_one₂ h1 (norm_natCast_le_one_ultrametric₂ _) e0))
      (norm_mul_le_of_le_one_of_le₂ (gaussFieldSetting_norm_zp_le_one S _) h2 e0)
  have hR : (((m * ∑ i, ∑ l, if l < i then (ψ i l).val *
        (PadicInt.toZModPow k (P i σ)).val * (PadicInt.toZModPow k (P l τ)).val else 0 : ℕ)) : CC) =
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l *
        (((PadicInt.toZModPow k (P i σ)).val : CC) * ((PadicInt.toZModPow k (P l τ)).val : CC)) := by
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    unfold strictLowerLift
    split_ifs <;> ring
  have hAA : (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledPadicCochain S c P i σ * scaledPadicCochain S c P l τ) =
      (p : CC) ^ (2 * c) * ((m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (S.zp (P i σ) * S.zp (P l τ))) := by
    unfold scaledPadicCochain
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hAA]
  simp only [Nat.cast_add] at c1
  rw [hR] at c1
  have e : (p : CC) ^ (2 * c) * (((n τ).val : CC) - ((n (σ * τ)).val : CC) + ((n σ).val : CC)) -
      (p : CC) ^ (2 * c) * ((m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (S.zp (P i σ) * S.zp (P l τ))) =
      (p : CC) ^ (2 * c) * ((((n τ).val : CC) + ((n σ).val : CC) - (((n (σ * τ)).val : CC) +
        (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l *
          (((PadicInt.toZModPow k (P i σ)).val : CC) * ((PadicInt.toZModPow k (P l τ)).val : CC)))) +
        ((m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l *
          (((PadicInt.toZModPow k (P i σ)).val : CC) * ((PadicInt.toZModPow k (P l τ)).val : CC)) -
        (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (S.zp (P i σ) * S.zp (P l τ)))) := by ring
  rw [e]
  exact norm_mul_le_of_le_one_of_le₂ (norm_p_pow_le_one S _) (norm_add_le_of_le_of_le_ultrametric c1 c2) e0

end link3

section link4

variable {S : gaussFieldSetting p CC} {h k : ℕ}

theorem correctedCochain_le (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (ψ : Fin h → Fin h → ZMod (p ^ k)) (n : isometricAutFixing S.FF → ZMod (p ^ k))
    (hβ : ∀ i j, ‖(p : CC) ^ c * β i j‖ ≤ 1) (hu : ∀ i, ‖(p : CC) ^ c * u i‖ ≤ 1)
    (σ : isometricAutFixing S.FF) : ‖correctedCochain S m c κ P β u ψ n σ‖ ≤ 1 := by
  unfold correctedCochain cupCorrectionCochain
  apply norm_sub_le_of_le_of_le_ultrametric (norm_mul_le_one_of_le_one (norm_p_pow_le_one S _) (norm_natCast_le_one_ultrametric₂ _))
  apply norm_mul_le_one_of_le_one (norm_natCast_le_one_ultrametric₂ _)
  apply norm_sum_le_of_forall_le_ultrametric₂ _ _ zero_le_one
  intro i _
  apply norm_sum_le_of_forall_le_ultrametric₂ _ _ zero_le_one
  intro l _
  apply norm_mul_le_one_of_le_one (strictLowerLift_le ψ i l)
  apply norm_sub_le_of_le_of_le_ultrametric (norm_mul_le_one_of_le_one (scaledPrimitive_le c u hu i) (scaledPadicCochain_le c P l σ))
  apply norm_mul_le_one_of_le_one (scaledKummerCombination_le c κ β hβ i σ)
  rw [isometricAutFixing_norm]
  exact scaledPrimitive_le c u hu l

theorem correctedCochain_fac (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (ψ : Fin h → Fin h → ZMod (p ^ k)) (n : isometricAutFixing S.FF → ZMod (p ^ k))
    (hβ : ∀ i j, ‖(p : CC) ^ c * β i j‖ ≤ 1) (hu : ∀ i, ‖(p : CC) ^ c * u i‖ ≤ 1)
    (hdec : ∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i))
    (hPf : ∀ i, factorsThroughFiniteQuotient S.FF (fun σ => PadicInt.toZModPow k (P i σ)))
    (hnf : factorsThroughFiniteQuotient S.FF n) :
    factorsModPower S.FF p k (correctedCochain S m c κ P β u ψ n) := by
  classical
  have e0 := prime_rpow_neg_nonneg (p := p) k
  choose TP hTP using hPf
  obtain ⟨Tn, hTn1, hTn2⟩ := hnf
  have happrox : ∀ i, ∃ a, isAlgebraicOverSubfield S.FF a ∧ ‖scaledPrimitive S c u i - a‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
    intro i
    have hmem : scaledPrimitive S c u i ∈ closure {s | isAlgebraicOverSubfield S.FF s} := by
      rw [S.dense]; trivial
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hmem _ (prime_rpow_neg_pos (p := p) k)
    exact ⟨b, hb, by rw [← dist_eq_norm]; exact hd.le⟩
  choose a ha using happrox
  refine ⟨Tn ∪ Finset.univ.biUnion TP ∪ Finset.univ.image a, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · rcases Finset.mem_union.1 hs with hs | hs
      · exact hTn1 s hs
      · obtain ⟨i, _, hs⟩ := Finset.mem_biUnion.1 hs
        exact (hTP i).1 s hs
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
      exact (ha i).1
  · intro σ τ hst
    have hn' : n σ = n τ := hTn2 σ τ fun s hs =>
      hst s (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
    have hP' : ∀ i, PadicInt.toZModPow k (P i σ) = PadicInt.toZModPow k (P i τ) := fun i =>
      (hTP i).2 σ τ fun s hs => hst s (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩)))
    have ha' : ∀ i, σ.1 (a i) = τ.1 (a i) := fun i =>
      hst _ (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have hA : ∀ i, ‖scaledPadicCochain S c P i σ - scaledPadicCochain S c P i τ‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
      intro i
      unfold scaledPadicCochain
      rw [← mul_sub]
      apply norm_mul_le_of_le_one_of_le₂ (norm_p_pow_le_one S c) _ e0
      have h1 := norm_zp_sub_toZModPow_val_le S k (P i σ)
      have h2 := norm_zp_sub_toZModPow_val_le S k (P i τ)
      rw [hP' i] at h1
      have e : S.zp (P i σ) - S.zp (P i τ) =
          (S.zp (P i σ) - ((PadicInt.toZModPow k (P i τ)).val : CC)) -
          (S.zp (P i τ) - ((PadicInt.toZModPow k (P i τ)).val : CC)) := by ring
      rw [e]
      exact norm_sub_le_of_le_of_le_ultrametric h1 h2
    have hU : ∀ i, ‖σ.1 (scaledPrimitive S c u i) - τ.1 (scaledPrimitive S c u i)‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
      intro i
      have e : σ.1 (scaledPrimitive S c u i) - τ.1 (scaledPrimitive S c u i) =
          σ.1 (scaledPrimitive S c u i - a i) - τ.1 (scaledPrimitive S c u i - a i) := by
        rw [map_sub, map_sub, ha' i]; ring
      rw [e]
      apply norm_sub_le_of_le_of_le_ultrametric
      · rw [isometricAutFixing_norm]; exact (ha i).2
      · rw [isometricAutFixing_norm]; exact (ha i).2
    have hB : ∀ i, ‖scaledKummerCombination S c κ β i σ - scaledKummerCombination S c κ β i τ‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
      intro i
      have e1 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i σ
      have e2 := scaledPadicCochain_eq_kummer_add_coboundary c κ P β u hdec i τ
      have e : scaledKummerCombination S c κ β i σ - scaledKummerCombination S c κ β i τ =
          (scaledPadicCochain S c P i σ - scaledPadicCochain S c P i τ) -
          (σ.1 (scaledPrimitive S c u i) - τ.1 (scaledPrimitive S c u i)) := by
        rw [e1, e2]; ring
      rw [e]
      exact norm_sub_le_of_le_of_le_ultrametric (hA i) (hU i)
    unfold correctedCochain
    rw [hn']
    have e : (p : CC) ^ (2 * c) * ((n τ).val : CC) - cupCorrectionCochain S m c κ P β u ψ σ -
        ((p : CC) ^ (2 * c) * ((n τ).val : CC) - cupCorrectionCochain S m c κ P β u ψ τ) =
        -(cupCorrectionCochain S m c κ P β u ψ σ - cupCorrectionCochain S m c κ P β u ψ τ) := by ring
    rw [e]
    apply norm_neg_le_of_norm_le
    unfold cupCorrectionCochain
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply norm_mul_le_of_le_one_of_le₂ (norm_natCast_le_one_ultrametric₂ m) _ e0
    apply norm_sum_le_of_forall_le_ultrametric₂ _ _ e0
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply norm_sum_le_of_forall_le_ultrametric₂ _ _ e0
    intro l _
    rw [← mul_sub]
    apply norm_mul_le_of_le_one_of_le₂ (strictLowerLift_le ψ i l) _ e0
    have e' : scaledPrimitive S c u i * scaledPadicCochain S c P l σ - scaledKummerCombination S c κ β i σ * σ.1 (scaledPrimitive S c u l) -
        (scaledPrimitive S c u i * scaledPadicCochain S c P l τ - scaledKummerCombination S c κ β i τ * τ.1 (scaledPrimitive S c u l)) =
        scaledPrimitive S c u i * (scaledPadicCochain S c P l σ - scaledPadicCochain S c P l τ) -
        ((scaledKummerCombination S c κ β i σ - scaledKummerCombination S c κ β i τ) * σ.1 (scaledPrimitive S c u l) +
          scaledKummerCombination S c κ β i τ * (σ.1 (scaledPrimitive S c u l) - τ.1 (scaledPrimitive S c u l))) := by ring
    rw [e']
    refine norm_sub_le_of_le_of_le_ultrametric (norm_mul_le_of_le_one_of_le₂ (scaledPrimitive_le c u hu i) (hA l) e0)
      (norm_add_le_of_le_of_le_ultrametric (norm_mul_le_of_le_of_le_one₂ (hB i) ?_ e0) (norm_mul_le_of_le_one_of_le₂ (scaledKummerCombination_le c κ β hβ i τ) (hU l) e0))
    rw [isometricAutFixing_norm]
    exact scaledPrimitive_le c u hu l

theorem cupCoefficientMatrix_mem (m c : ℕ) (ψ : Fin h → Fin h → ZMod (p ^ k)) (β : Fin h → Fin S.g → CC)
    (hβ : ∀ i j, β i j ∈ S.FF) (j j' : Fin S.g) : cupCoefficientMatrix S m c ψ β j j' ∈ S.FF := by
  unfold cupCoefficientMatrix
  refine mul_mem (mul_mem (natCast_mem _ _) (pow_mem (natCast_mem _ _) _)) ?_
  refine sum_mem fun i _ => sum_mem fun l _ => ?_
  split_ifs
  · exact mul_mem (mul_mem (natCast_mem _ _) (hβ i j)) (hβ l j')
  · exact zero_mem _

theorem cupCoefficientMatrix_le (m c : ℕ) (ψ : Fin h → Fin h → ZMod (p ^ k)) (β : Fin h → Fin S.g → CC)
    (hβ : ∀ i j, ‖(p : CC) ^ c * β i j‖ ≤ 1) (j j' : Fin S.g) :
    ‖cupCoefficientMatrix S m c ψ β j j'‖ ≤ 1 := by
  unfold cupCoefficientMatrix
  rw [mul_assoc]
  apply norm_mul_le_one_of_le_one (norm_natCast_le_one_ultrametric₂ m)
  rw [Finset.mul_sum]
  apply norm_sum_le_of_forall_le_ultrametric₂ _ _ zero_le_one
  intro i _
  rw [Finset.mul_sum]
  apply norm_sum_le_of_forall_le_ultrametric₂ _ _ zero_le_one
  intro l _
  split_ifs
  · have e : (p : CC) ^ (2 * c) * (((ψ i l).val : CC) * β i j * β l j') =
        ((ψ i l).val : CC) * (((p : CC) ^ c * β i j) * ((p : CC) ^ c * β l j')) := by ring
    rw [e]
    exact norm_mul_le_one_of_le_one (norm_natCast_le_one_ultrametric₂ _) (norm_mul_le_one_of_le_one (hβ i j) (hβ l j'))
  · simp

theorem correctedCochain_d (m c : ℕ) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (β : Fin h → Fin S.g → CC) (u : Fin h → CC)
    (ψ : Fin h → Fin h → ZMod (p ^ k)) (n : isometricAutFixing S.FF → ZMod (p ^ k))
    (hβ : ∀ i j, β i j ∈ S.FF)
    (hadd : ∀ i (σ τ : isometricAutFixing S.FF), P i (σ * τ) = P i σ + P i τ)
    (hdec : ∀ i (σ : isometricAutFixing S.FF), S.zp (P i σ) = ∑ j, β i j * S.zp (κ j σ) + (σ.1 (u i) - u i))
    (hn : ∀ σ τ : isometricAutFixing S.FF, n τ - n (σ * τ) + n σ =
        (m : ZMod (p ^ k)) * ∑ i, ∑ l, if l < i then
          ψ i l * PadicInt.toZModPow k (P i σ) * PadicInt.toZModPow k (P l τ) else 0)
    (σ τ : isometricAutFixing S.FF) :
    ‖σ.1 (correctedCochain S m c κ P β u ψ n τ) - correctedCochain S m c κ P β u ψ n (σ * τ) +
        correctedCochain S m c κ P β u ψ n σ -
        ∑ j, ∑ l, cupCoefficientMatrix S m c ψ β j l * S.zp (κ j σ) * S.zp (κ l τ)‖ ≤
      (p : ℝ) ^ (-(k : ℝ)) := by
  have hd := cupCorrectionCochain_coboundary_eq m c κ P β u ψ hβ hadd hdec σ τ
  have hb := sum_scaledKummerCombination_mul_eq (S := S) m c κ β ψ σ τ
  have hc := norm_coboundary_sub_cup_le (S := S) m c P ψ n hn σ τ
  have hsplit : (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledPadicCochain S c P i σ * scaledPadicCochain S c P l τ -
        scaledKummerCombination S c κ β i σ * scaledKummerCombination S c κ β l τ) =
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledPadicCochain S c P i σ * scaledPadicCochain S c P l τ) -
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledKummerCombination S c κ β i σ * scaledKummerCombination S c κ β l τ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have key : σ.1 (correctedCochain S m c κ P β u ψ n τ) - correctedCochain S m c κ P β u ψ n (σ * τ) +
        correctedCochain S m c κ P β u ψ n σ -
        ∑ j, ∑ l, cupCoefficientMatrix S m c ψ β j l * S.zp (κ j σ) * S.zp (κ l τ) =
      (p : CC) ^ (2 * c) * (((n τ).val : CC) - ((n (σ * τ)).val : CC) + ((n σ).val : CC)) -
      (m : CC) * ∑ i, ∑ l, strictLowerLift ψ i l * (scaledPadicCochain S c P i σ * scaledPadicCochain S c P l τ) := by
    unfold correctedCochain
    rw [map_sub, map_mul, map_pow, isometricAutFixing_nat, isometricAutFixing_nat, ← hb]
    linear_combination (-1 : CC) * hd - hsplit
  rw [key]
  exact hc

theorem cupCoefficientBoundAt_thm (S : gaussFieldSetting p CC) :
    cupCoefficientBoundAt S := by
  intro hH6
  obtain ⟨m0, hm0, H⟩ := hH6
  refine ⟨m0, hm0, ?_⟩
  intro ε r κ hK h k m c P β u ψ n hadd hPf hβ hu hdec hnf hn j j'
  exact H ε r κ hK k (cupCoefficientMatrix S m c ψ β) (correctedCochain S m c κ P β u ψ n)
    (fun j l => ⟨cupCoefficientMatrix_mem m c ψ β (fun i j => (hβ i j).1) j l,
      cupCoefficientMatrix_le m c ψ β (fun i j => (hβ i j).2) j l⟩)
    (correctedCochain_le m c κ P β u ψ n (fun i j => (hβ i j).2) hu)
    (correctedCochain_fac m c κ P β u ψ n (fun i j => (hβ i j).2) hu hdec hPf hnf)
    (correctedCochain_d m c κ P β u ψ n (fun i j => (hβ i j).1) hadd hdec hn) j j'

end link4

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem cupCoefficientBound_thm : cupCoefficientBound.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact cupCoefficientBoundAt_thm S

section link5

variable {S : gaussFieldSetting p CC}

theorem kummer_fac [CharZero CC] {ε r : ℕ → CC} {f : CC} {κ : isometricAutFixing S.FF → ℤ_[p]}
    (hε : isCompatibleRootsOfUnity p ε) (hf : f ∈ S.FF) (hf0 : f ≠ 0) (hr : isCompatiblePowRoots p f r)
    (hκ : isKummerMap S.FF ε r κ) (k : ℕ) :
    factorsThroughFiniteQuotient S.FF (fun σ => PadicInt.toZModPow k (κ σ)) := by
  classical
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero (p ^ k) := ⟨hp.ne'⟩
  refine ⟨{r k}, ?_, ?_⟩
  · intro s hs
    rw [Finset.mem_singleton] at hs
    rw [hs]
    exact isAlgebraicOverSubfield_compatiblePowRoots hf hr k
  · intro σ τ hst
    have h1 := hst (r k) (Finset.mem_singleton_self _)
    rw [hκ σ k, hκ τ k] at h1
    have h2 := mul_right_cancel₀ (isCompatiblePowRoots_ne_zero hr hf0 k) h1
    have h3 := (isCompatibleRootsOfUnity_isPrimitiveRoot hε k).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
    exact ZMod.val_injective _ h3

theorem cupCoefficientBoundKummerAt_thm [CharZero CC] (S : gaussFieldSetting p CC) : cupCoefficientBoundKummerAt S := by
  intro hH6
  obtain ⟨m0, hm0, H⟩ := cupCoefficientBoundAt_thm S hH6
  refine ⟨m0, hm0, ?_⟩
  intro ε r κ hK h k m c f rf P β u ψ n hf hrf hβ hu hdec hnf hn
  refine H ε r κ hK h k m c P β u ψ n ?_ ?_ hβ hu hdec hnf hn
  · intro i σ τ
    exact kummer_add S hK.1 (isCompatiblePowRoots_ne_zero (hrf i).1 (hf i).2) (hrf i).2 σ τ
  · intro i
    exact kummer_fac hK.1 (hf i).1 (hf i).2 (hrf i).1 (hrf i).2 k

end link5

theorem cupCoefficientBoundKummer_thm : cupCoefficientBoundKummer.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact cupCoefficientBoundKummerAt_thm S

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
