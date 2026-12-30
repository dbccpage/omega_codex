import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C
namespace TransvectionFrobeniusFixed
variable {n : ℕ} {K : Type} [Field K]

lemma fix_transvection {q : ℕ} (hq : 0 < q) {i j : Fin n} (h : i ≠ j) :
    Fix q (transvection i j (1 : K)) := by
  intro a b
  have h01 : transvection i j (1 : K) a b = 0 ∨ transvection i j (1 : K) a b = 1 := by
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h2 : i = a ∧ j = b
    · have h1 : a ≠ b := by
        rintro rfl
        exact h (h2.1.trans h2.2.symm)
      rw [if_pos h2, if_neg h1]
      simp
    · rw [if_neg h2]
      by_cases h1 : a = b <;> simp [h1]
  rcases h01 with h0 | h0 <;> rw [h0]
  · exact zero_pow hq.ne'
  · exact one_pow q

end TransvectionFrobeniusFixed

theorem nrm : NormaliserOfSpecialLinear := by
  intro p _ K _ _ _ n f Y hf hn hY
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  generalize hqd : p ^ f = q at hq hY ⊢
  let F : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K := (iterateFrobenius K p f).mapMatrix
  have hFe : ∀ M i j, F M i j = M i j ^ q := by
    intro M i j
    simp [F, RingHom.mapMatrix_apply, iterateFrobenius_def, hqd]
  have hF : ∀ M, Fix q M → F M = M := by
    intro M h
    ext i j
    rw [hFe]
    exact h i j
  obtain ⟨V, W, hVW, hWV⟩ : ∃ V W : Matrix (Fin n) (Fin n) K, V = Y.val ∧ W = Y⁻¹.val := ⟨_, _, rfl, rfl⟩
  have hVWm : V * W = 1 := by rw [hVW, hWV]; exact Y.mul_inv
  have hWVm : W * V = 1 := by rw [hVW, hWV]; exact Y.inv_mul
  have hFW : F W * F V = 1 := by rw [← map_mul, hWVm, map_one]
  have comm : ∀ i j : Fin n, i ≠ j → Commute (single i j (1 : K)) (W * F V) := by
    intro i j h
    have hdet : (transvection i j (1 : K)).det ≠ 0 := by
      rw [det_transvection_of_ne _ _ h]; exact one_ne_zero
    let A : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ hdet
    have hA : A.val = transvection i j (1 : K) := rfl
    have hfix := TransvectionFrobeniusFixed.fix_transvection (K := K) (q := q) (by omega) h
    have key := hF _ (hY A (by rw [hA]; exact hfix) (by rw [hA, det_transvection_of_ne _ _ h]))
    rw [← hVW, ← hWV, hA, map_mul, map_mul, hF _ hfix] at key
    have hc : transvection i j (1 : K) * (W * F V) = (W * F V) * transvection i j (1 : K) := by
      generalize transvection i j (1 : K) = T at key
      calc T * (W * F V) = W * (V * T * W) * F V := by
            simp only [← mul_assoc]; rw [hWVm, one_mul]
        _ = W * (F V * T * F W) * F V := by rw [key]
        _ = (W * F V) * T * (F W * F V) := by simp only [mul_assoc]
        _ = (W * F V) * T := by rw [hFW, mul_one]
    have hc' : single i j (1 : K) * (W * F V) = (W * F V) * single i j (1 : K) := by
      simpa [transvection, add_mul, mul_add] using hc
    exact hc'
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := W * F V) (fun i j h => comm i j h)
  have hFV : F V = c • V := by
    calc F V = V * (W * F V) := by rw [← mul_assoc, hVWm, one_mul]
      _ = c • V := by
        rw [← hc]
        ext a b
        simp [scalar_apply, mul_diagonal, mul_comm]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hFV
    rw [hFV, mul_zero] at hFW
    exact zero_ne_one hFW
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹) (n := q - 1) (by omega)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hμ
    exact inv_ne_zero hc0 hμ.symm
  have hμq : μ ^ q * c = μ := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hμ
    rw [pow_succ, hμ]
    field_simp
  refine ⟨Units.mk0 μ hμ0, fun i j => ?_⟩
  have he : Y.val i j ^ q = c * Y.val i j := by
    rw [← hVW, ← hFe, hFV, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.smul_apply, smul_eq_mul, Units.val_mk0, mul_pow, he, ← mul_assoc, hμq]

end DworkFamily.C
end
end
section
open Matrix
open scoped Classical
noncomputable section
namespace DworkFamily.C
namespace TransvectionTraceFixed
variable {n : ℕ} {K : Type} [Field K]

lemma trace_transvection {i j : Fin n} (h : i ≠ j) : trace (transvection i j (1 : K)) = (n : K) := by
  have h0 : trace (single i j (1 : K)) = 0 := by
    simp [trace, h]
  simp [transvection, trace_add, h0]

lemma fix_trace (p : ℕ) [Fact p.Prime] [CharP K p] (f : ℕ) {M : Matrix (Fin n) (Fin n) K}
    (h : Fix (p ^ f) M) : trace M ^ (p ^ f) = trace M := by
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have e : ∀ x : K, iterateFrobenius K p f x = x ^ (p ^ f) := fun x => by
    simp [iterateFrobenius_def]
  simp only [trace, diag_apply]
  rw [← e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e]; exact h i i

theorem core (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
    (Y : GL (Fin n) K) (hf : 0 < f) (hn : 2 ≤ n)
    (hY : ∀ i j : Fin n, i ≠ j → Fix (p ^ f) (Y.val * transvection i j (1 : K) * Y⁻¹.val)) :
    ∃ μ : Kˣ, Fix (p ^ f) ((μ : K) • Y.val) := by
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  generalize hqd : p ^ f = q at hq hY ⊢
  let F : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) K := (iterateFrobenius K p f).mapMatrix
  have hFe : ∀ M i j, F M i j = M i j ^ q := by
    intro M i j
    simp [F, RingHom.mapMatrix_apply, iterateFrobenius_def, hqd]
  have hF : ∀ M, Fix q M → F M = M := by
    intro M h
    ext i j
    rw [hFe]
    exact h i j
  obtain ⟨V, W, hVW, hWV⟩ : ∃ V W : Matrix (Fin n) (Fin n) K, V = Y.val ∧ W = Y⁻¹.val := ⟨_, _, rfl, rfl⟩
  have hVWm : V * W = 1 := by rw [hVW, hWV]; exact Y.mul_inv
  have hWVm : W * V = 1 := by rw [hVW, hWV]; exact Y.inv_mul
  have hFW : F W * F V = 1 := by rw [← map_mul, hWVm, map_one]
  have comm : ∀ i j : Fin n, i ≠ j → Commute (single i j (1 : K)) (W * F V) := by
    intro i j h
    have hfix := TransvectionFrobeniusFixed.fix_transvection (K := K) (q := q) (by omega) h
    have key := hF _ (hY i j h)
    rw [← hVW, ← hWV, map_mul, map_mul, hF _ hfix] at key
    have hc : transvection i j (1 : K) * (W * F V) = (W * F V) * transvection i j (1 : K) := by
      generalize transvection i j (1 : K) = T at key
      calc T * (W * F V) = W * (V * T * W) * F V := by
            simp only [← mul_assoc]; rw [hWVm, one_mul]
        _ = W * (F V * T * F W) * F V := by rw [key]
        _ = (W * F V) * T * (F W * F V) := by simp only [mul_assoc]
        _ = (W * F V) * T := by rw [hFW, mul_one]
    have hc' : single i j (1 : K) * (W * F V) = (W * F V) * single i j (1 : K) := by
      simpa [transvection, add_mul, mul_add] using hc
    exact hc'
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := W * F V) (fun i j h => comm i j h)
  have hFV : F V = c • V := by
    calc F V = V * (W * F V) := by rw [← mul_assoc, hVWm, one_mul]
      _ = c • V := by
        rw [← hc]
        ext a b
        simp [scalar_apply, mul_diagonal, mul_comm]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hFV
    rw [hFV, mul_zero] at hFW
    exact zero_ne_one hFW
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹) (n := q - 1) (by omega)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hμ
    exact inv_ne_zero hc0 hμ.symm
  have hμq : μ ^ q * c = μ := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hμ
    rw [pow_succ, hμ]
    field_simp
  refine ⟨Units.mk0 μ hμ0, fun i j => ?_⟩
  have he : Y.val i j ^ q = c * Y.val i j := by
    rw [← hVW, ← hFe, hFV, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.smul_apply, smul_eq_mul, Units.val_mk0, mul_pow, he, ← mul_assoc, hμq]

end TransvectionTraceFixed

theorem projective_normaliser_SL : ProjectiveNormaliserSL := by
  intro p _ K _ _ _ n f Y hf hn hpn hY
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hq : 0 < p ^ f := pow_pos (Fact.out : p.Prime).pos f
  refine TransvectionTraceFixed.core p K n f Y hf hn fun i j h => ?_
  have hdet : (transvection i j (1 : K)).det ≠ 0 := by
    rw [det_transvection_of_ne _ _ h]; exact one_ne_zero
  let A : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hA : A.val = transvection i j (1 : K) := rfl
  have hfix := TransvectionFrobeniusFixed.fix_transvection (K := K) (q := p ^ f) hq h
  obtain ⟨μ, hμ⟩ := hY A (by rw [hA]; exact hfix) (by rw [hA, det_transvection_of_ne _ _ h])
  rw [hA] at hμ
  have htr : trace (Y.val * transvection i j (1 : K) * Y⁻¹.val) = (n : K) := by
    rw [trace_mul_comm, ← mul_assoc, Y.inv_mul, one_mul, TransvectionTraceFixed.trace_transvection h]
  have hn0 : (n : K) ≠ 0 := fun h0 => hpn ((CharP.cast_eq_zero_iff K p n).1 h0)
  have hnq : (n : K) ^ (p ^ f) = n := by
    have := map_natCast (iterateFrobenius K p f) n
    rwa [iterateFrobenius_def] at this
  have hμ0 : (μ : K) ≠ 0 := μ.ne_zero
  have hμq : (μ : K) ^ (p ^ f) = μ := by
    have ht := TransvectionTraceFixed.fix_trace p f hμ
    rw [trace_smul, htr, smul_eq_mul, mul_pow, hnq] at ht
    exact mul_right_cancel₀ hn0 ht
  intro a b
  have hab := hμ a b
  rw [Matrix.smul_apply, smul_eq_mul, mul_pow, hμq] at hab
  exact mul_left_cancel₀ hμ0 hab

end DworkFamily.C
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R.D
open PolarisedDeformation
section lin
variable {n : ℕ} {K : Type} [Field K]

lemma innerAut_apply_eq_conj (X : GL (Fin n) K) (M : Mat n K) : C.inn X.val M = X.val * M * (X⁻¹).val := by
  rw [C.inn, Matrix.coe_units_inv]

lemma inv_val_of (X : GL (Fin n) K) (B : Mat n K) (h : X.val * B = 1) : (X⁻¹).val = B := by
  rw [Matrix.coe_units_inv]; exact Matrix.inv_eq_right_inv h

lemma inn_conj_apply (Y X : GL (Fin n) K) (M : Mat n K) :
    C.inn (Y⁻¹ * X * Y).val M = (Y⁻¹).val * C.inn X.val (Y.val * M * (Y⁻¹).val) * Y.val := by
  have h : (Y⁻¹ * X * Y)⁻¹ = Y⁻¹ * X⁻¹ * Y := by group
  rw [innerAut_apply_eq_conj, innerAut_apply_eq_conj, h]
  simp only [Units.val_mul, Matrix.mul_assoc]

lemma innerAut_conj_congr (Y X X' : GL (Fin n) K) (h : C.inn X.val = C.inn X'.val) :
    C.inn (Y⁻¹ * X * Y).val = C.inn (Y⁻¹ * X' * Y).val := by
  funext M; rw [inn_conj_apply, inn_conj_apply, h]

lemma innerAut_units_smul (A M : GL (Fin n) K) (c : Kˣ) (h : A.val = (c : K) • M.val) :
    C.inn A.val = C.inn M.val := by
  have hi : (A⁻¹).val = ((c⁻¹ : Kˣ) : K) • (M⁻¹).val := by
    apply inv_val_of
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp
  funext X
  rw [innerAut_apply_eq_conj, innerAut_apply_eq_conj, hi, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp

lemma gl_smul (c : Kˣ) (M : GL (Fin n) K) : ∃ M' : GL (Fin n) K, M'.val = (c : K) • M.val :=
  ⟨⟨(c : K) • M.val, ((c⁻¹ : Kˣ) : K) • (M⁻¹).val, by simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul],
    by simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩, rfl⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

lemma fix_inv (A : GL (Fin n) K) (h : C.Fix p A.val) : C.Fix p (A⁻¹).val := by
  have hm : A.val.map (frobenius K p) = A.val := by
    ext i j; simpa [frobenius_def] using h i j
  have h1 : A.val * (A⁻¹).val = 1 := by simp
  have h2 : A.val * ((A⁻¹).val).map (frobenius K p) = 1 := by
    have := congrArg (fun X => (frobenius K p).mapMatrix X) h1
    simp only [map_mul, map_one] at this
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hm] at this
    exact this
  have h3 := inv_val_of A _ h2
  intro i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.map_apply, frobenius_def] at this
  exact this.symm

lemma fix_det (M : Mat n K) (h : C.Fix p M) : M.det ^ p = M.det := by
  have hm : M.map (frobenius K p) = M := by
    ext i j; simpa [frobenius_def] using h i j
  have := RingHom.map_det (frobenius K p) M
  rw [RingHom.mapMatrix_apply, hm, frobenius_def] at this
  exact this

lemma fix_smul (M : Mat n K) (h : C.Fix p M) (c : K) (hc : c ^ p = c) : C.Fix p (c • M) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, hc, h i j]

lemma root (m : ℕ) (hm : Nat.Coprime m (p - 1)) (d : K) (hd : d ≠ 0) (hp : d ^ p = d) :
    ∃ e : K, e ≠ 0 ∧ e ^ p = e ∧ e ^ m = d := by
  have p1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 : d ^ (p - 1) = 1 := by
    have : d ^ (p - 1) * d = 1 * d := by rw [← pow_succ, Nat.sub_add_cancel p1, hp, one_mul]
    exact mul_right_cancel₀ hd this
  have hb := Nat.gcd_eq_gcd_ab m (p - 1)
  rw [hm] at hb
  refine ⟨d ^ (Nat.gcdA m (p - 1)), zpow_ne_zero _ hd, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp]
  · rw [← zpow_natCast, ← zpow_mul]
    have h2 : Nat.gcdA m (p - 1) * (m : ℤ) = 1 - ((p - 1 : ℕ) : ℤ) * Nat.gcdB m (p - 1) := by
      push_cast at hb ⊢; linarith
    rw [h2, zpow_sub₀ hd, zpow_one, zpow_mul, zpow_natCast, h1]
    simp
end lin

lemma coprime_of {n p : ℕ} (hn : n.Prime) (h : ¬ p ≡ 1 [MOD n]) (p1 : 1 ≤ p) : Nat.Coprime n (p - 1) := by
  refine (Nat.Prime.coprime_iff_not_dvd hn).2 fun hd => h ?_
  exact ((Nat.modEq_iff_dvd' p1).2 hd).symm

lemma not_dvd_of {N n u p : ℕ} (hP : Par N n u) (hp : p.Prime) (h : p ≡ 1 [MOD N]) : ¬ p ∣ n := by
  have hN : 3 ≤ N := hP.three
  haveI : NeZero N := ⟨by omega⟩
  have h1 : n ≤ N := by
    have := orderOf_le_card_univ (x := (u : ZMod N))
    rwa [hP.ord, ZMod.card] at this
  have h2 : N ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).1 h.symm
  have h3 : N ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) h2 |> fun x => x
  have h4 := hp.two_le
  intro hd
  have := Nat.le_of_dvd hP.np.pos hd
  omega
end DworkFamily.R.D
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation D

theorem goursatTransport_holds : GoursatTransport := by
  intro N n u p l _ _ jp jl Jp Jl Fp Fl L c S Θ hP hpN hpn hCM GR
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := hP.np.pos
  have n2 : 2 ≤ n := hP.np.two_le
  have hco := coprime_of hP.np hpn pp.one_le
  have hdv := not_dvd_of hP pp hpN
  obtain ⟨Y, hrat, hsl⟩ := GR.sl
  refine ⟨Y, fun Ap Al hAp hAl => ?_⟩
  have rat : ∀ h, S.σ h ∈ Gal L → IsProjRational p (Ap.ρ h) := by
    intro h hh
    obtain ⟨μ, hμ⟩ := hrat _ (Θ.in0 h hh)
    refine ⟨μ, ?_⟩
    rw [hAp h]
    simpa [Units.val_mul, Matrix.coe_units_inv] using hμ
  have big : ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 →
      ∃ k, S.σ k = 1 ∧ C.inn (Ap.ρ k).val = C.inn A.val := by
    intro A hA hd
    obtain ⟨g, hg, hi⟩ := hsl A hA hd
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_⟩
    have h1 : C.inn (Fp.rhob (Θ.g k)).val = C.inn (Y * A * Y⁻¹).val := by
      simpa [Units.val_mul, Matrix.coe_units_inv] using hi
    have h2 := innerAut_conj_congr Y _ _ h1
    rw [hAp k, h2]
    congr 2
    group
  have one : (1 : G) ∈ Gal L := (Gal L).one_mem
  refine ⟨rat, ?_, ?_, ?_⟩
  ·
    intro h hout
    have key := C.projective_normaliser_SL p (kl p) n 1 (Ap.J h) one_pos n2 (by simpa using hdv) ?_
    · simpa [IsProjRational] using key
    intro A hA hd
    rw [pow_one] at hA
    let B : GL (Fin n) (kl p) := ⟨(A⁻¹).valᵀ, A.valᵀ, by
      rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    have hBf : C.Fix p B.val := fun i j => fix_inv p A hA j i
    have hBd : B.val.det = 1 := by
      have h1 : (A⁻¹).val.det * A.val.det = 1 := by
        rw [← Matrix.det_mul]; simp
      show ((A⁻¹).valᵀ).det = 1
      rw [Matrix.det_transpose]
      rwa [hd, mul_one] at h1
    obtain ⟨k, hk, hi⟩ := big B hBf hBd
    obtain ⟨c', hc⟩ := ((C.scale₃ n (kl p) (Ap.ρ k) B 1 1 n0).1 hi)
    have hinv : ((Ap.ρ k)⁻¹).val = ((c'⁻¹ : (kl p)ˣ) : kl p) • A.valᵀ := by
      apply inv_val_of
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have : B.val * A.valᵀ = 1 := B.val_inv ▸ rfl
      rw [this]; simp
    have hkin : S.σ k ∈ Gal L := hk ▸ one
    have hcin : S.σ (h * k * h⁻¹) ∈ Gal L := by
      simp [map_mul, map_inv, hk, one]
    obtain ⟨μ, hμ⟩ := rat _ hcin
    rw [Ap.pol h k hout hkin, hinv, Matrix.transpose_smul, Matrix.transpose_transpose] at hμ
    refine ⟨μ * Ap.lam k * c'⁻¹, ?_⟩
    rw [pow_one]
    convert hμ using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, mul_assoc]
  ·
    rintro M ⟨μ, hμ⟩
    have hdet0 : ((μ : kl p) • M.val).det ≠ 0 := by
      rw [Matrix.det_smul]
      have : M.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        exact this.ne_zero
      exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) this
    obtain ⟨e, e0, ep, en⟩ := root p n hco _ hdet0 (fix_det p _ hμ)
    let eu : (kl p)ˣ := Units.mk0 e e0
    obtain ⟨A, hAv⟩ := gl_smul (eu⁻¹ * μ) M
    have hAf : C.Fix p A.val := by
      have : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
        rw [hAv, smul_smul]; simp
      rw [this]
      exact fix_smul p _ hμ _ (by simp [eu, ep])
    have hAd : A.val.det = 1 := by
      have : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
        rw [hAv, smul_smul]; simp
      rw [this, Matrix.det_smul, ← en, Fintype.card_fin]
      simp [eu, e0]
    obtain ⟨k, hk, hi⟩ := big A hAf hAd
    refine ⟨k, hk, ?_⟩
    rw [Ap.adi k (hk ▸ one), hi]
    exact innerAut_units_smul A M _ hAv
  ·
    intro k₁ k₂ h₁ h₂
    obtain ⟨g, hg, e₁, e₂⟩ := GR.goursat_joint_surjective _ _ (Θ.geo k₁ h₁) (Θ.geo k₂ h₂)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [Ap.adi k (hk ▸ one), Ap.adi k₁ (h₁ ▸ one), hAp, hAp]
      exact innerAut_conj_congr Y _ _ e₁
    · apply DFunLike.coe_injective
      rw [Al.adi k (hk ▸ one), Al.adi k₂ (h₂ ▸ one), hAl, hAl]
      exact innerAut_conj_congr 1 _ _ e₂
end DworkFamily.R
end
end
