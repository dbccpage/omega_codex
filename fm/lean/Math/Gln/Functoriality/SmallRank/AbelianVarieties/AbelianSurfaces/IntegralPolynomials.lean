import Mathlib
open Polynomial
noncomputable section
namespace AbelianSurfaceModularity.IsogenyDegreePolynomial

section Ev
variable {G : Type*} [CommGroup G] (np : ℕ → G)

def ev (p : ℤ[X]) : G := ∏ i ∈ Finset.range (p.natDegree + 1), np i ^ p.coeff i

theorem ev_eq (p : ℤ[X]) (N : ℕ) (h : p.natDegree < N) :
    ev np p = ∏ i ∈ Finset.range N, np i ^ p.coeff i := by
  refine Finset.prod_subset (fun i hi => by simp at *; omega) fun i _ hi => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi), zpow_zero]

theorem ev_add (p q : ℤ[X]) : ev np (p + q) = ev np p * ev np q := by
  obtain ⟨N, h1, h2, h3⟩ : ∃ N, p.natDegree < N ∧ q.natDegree < N ∧ (p + q).natDegree < N :=
    ⟨max p.natDegree q.natDegree + 1, by omega, by omega,
      Nat.lt_succ_of_le (natDegree_add_le p q)⟩
  rw [ev_eq np _ N h3, ev_eq np _ N h1, ev_eq np _ N h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [coeff_add, zpow_add]

theorem ev_monomial (k : ℕ) (a : ℤ) : ev np (monomial k a) = np k ^ a := by
  rw [ev_eq np _ (k + 1) (Nat.lt_succ_of_le (natDegree_monomial_le a)), Finset.prod_eq_single k]
  · simp
  · intro i _ hi; simp [coeff_monomial, Ne.symm hi]
  · simp

theorem ev_one : ev np 1 = np 0 := by
  rw [← monomial_zero_one, ev_monomial, zpow_one]

structure Rg (c : G → G → G) (e b : G) (H : Subgroup G) : Prop where
  np0 : np 0 = e
  np_succ : ∀ i, np (i + 1) = c (np i) b
  idr : ∀ x, c x e = x
  asc : ∀ x y z, c (c x y) z = c x (c y z)
  lm : ∀ x y z, c x (y * z) = c x y * c x z
  rm : ∀ x y z, z ∈ H → c (x * y) z = c x z * c y z
  eH : e ∈ H
  bH : b ∈ H
  cH : ∀ x y, x ∈ H → y ∈ H → c x y ∈ H

variable {np} {c : G → G → G} {e b : G} {H : Subgroup G}

theorem Rg.np_mem_of_Rg (h : Rg np c e b H) (i : ℕ) : np i ∈ H := by
  induction i with
  | zero => rw [h.np0]; exact h.eH
  | succ i ih => rw [h.np_succ]; exact h.cH _ _ ih h.bH

theorem Rg.ev_mem (h : Rg np c e b H) (p : ℤ[X]) : ev np p ∈ H :=
  Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (h.np_mem_of_Rg i) _

theorem Rg.comp_npow_npow_eq_npow_add (h : Rg np c e b H) (i j : ℕ) : c (np i) (np j) = np (i + j) := by
  induction j with
  | zero => rw [h.np0, h.idr]; rfl
  | succ j ih => rw [← add_assoc, h.np_succ, h.np_succ, ← ih, h.asc]

theorem Rg.ev_mul (h : Rg np c e b H) (p q : ℤ[X]) : ev np (p * q) = c (ev np p) (ev np q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [add_mul, ev_add, ev_add, h₁, h₂, h.rm _ _ _ (h.ev_mem q)]
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [mul_add, ev_add, ev_add, h₁, h₂, h.lm]
    | monomial j d =>
      have h1 := map_zpow (MonoidHom.mk' (c (np i ^ a)) (h.lm _)) (np j) d
      have h2 := map_zpow (MonoidHom.mk' (fun x => c x (np j)) fun x y => h.rm x y _ (h.np_mem_of_Rg j))
        (np i) a
      simp only [MonoidHom.mk'_apply] at h1 h2
      rw [monomial_mul_monomial, ev_monomial, ev_monomial, ev_monomial, ← h.comp_npow_npow_eq_npow_add, h1, h2,
        zpow_mul]

end Ev

section Mv

theorem exN (b n : ℕ) (Ph : MvPolynomial (Fin (b + 2)) ℚ) (hh : Ph.IsHomogeneous n)
    (h1 : MvPolynomial.eval (Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℚ) Ph = 1) :
    ∃ N : MvPolynomial (Fin (b + 1)) ℚ, N.totalDegree ≤ n ∧ N.coeff (Finsupp.single 0 n) = 1 ∧
      ∀ s : Fin (b + 1) → ℚ, MvPolynomial.eval s N =
        MvPolynomial.eval (Fin.cons 1 s : Fin (b + 2) → ℚ) Ph := by
  have hdeg : ∀ d ∈ Ph.support, d 0 + ∑ i : Fin (b + 1), d i.succ = n := fun d hd => by
    have := hh (MvPolynomial.mem_support_iff.1 hd)
    rw [← Fin.sum_univ_succ (fun i => d i), ← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  set ds : Fin (b + 2) →₀ ℕ := Finsupp.cons 0 (Finsupp.single 0 n) with hds
  have hA : ∀ d ∈ Ph.support, Finsupp.tail d = Finsupp.single 0 n → d = ds := fun d hd ht => by
    have h2 := hdeg d hd
    have h3 : ∑ i : Fin (b + 1), d i.succ = n := by
      have : ∀ i : Fin (b + 1), d i.succ = (Finsupp.single (0 : Fin (b + 1)) n) i := fun i => by
        rw [← ht]; rfl
      simp [this]
    have h0 : d 0 = 0 := by omega
    rw [hds, ← ht, ← h0, Finsupp.cons_tail]
  have hB : ∀ d ∈ Ph.support,
      (∏ i, (Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℚ) i ^ d i) ≠ 0 → d = ds := fun d hd hp => by
    have hz : ∀ i, (Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℚ) i = 0 → d i = 0 := fun i hi => by
      by_contra hne
      exact hp (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_pow hne))
    have h0 : d 0 = 0 := hz 0 rfl
    have hs : ∀ j : Fin (b + 1), j ≠ 0 → d j.succ = 0 := fun j hj => hz _ (by simp [hj])
    have h2 := hdeg d hd
    rw [h0, zero_add, Finset.sum_eq_single 0 (fun j _ hj => hs j hj) (by simp)] at h2
    refine hA d hd (Finsupp.ext fun j => ?_)
    by_cases hj : j = 0
    · subst hj; simpa [Finsupp.tail_apply] using h2
    · simp [Finsupp.tail_apply, hs j hj, Ne.symm hj]
  have hc : Ph.coeff ds = 1 := by
    rw [MvPolynomial.eval_eq', Finset.sum_eq_single ds] at h1
    · have : (∏ i, (Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℚ) i ^ ds i) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        refine Fin.cases (by simp [hds]) (fun j => ?_) i
        by_cases hj : j = 0
        · subst hj; simp [hds]
        · simp [hds, hj]
      simpa [this] using h1
    · intro d hd hne
      by_contra hx
      exact hne (hB d hd (right_ne_zero_of_mul hx))
    · intro hn; simp [MvPolynomial.notMem_support_iff.1 hn]
  refine ⟨∑ d ∈ Ph.support, MvPolynomial.monomial (Finsupp.tail d) (Ph.coeff d), ?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have := hdeg d hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa [Finsupp.tail_apply] using (by omega : ∑ i : Fin (b + 1), d i.succ ≤ n)
  · rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ds]
    · rw [if_pos (by rw [hds, Finsupp.tail_cons])]; exact hc
    · intro d hd hne
      exact if_neg fun ht => hne (hA d hd ht)
    · intro hn
      exact absurd (MvPolynomial.mem_support_iff.2 (by rw [hc]; exact one_ne_zero)) hn
  · intro s
    rw [map_sum, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succ (fun i => (Fin.cons 1 s : Fin (b + 2) → ℚ) i ^ d i)]
    simp [Finsupp.tail_apply]

theorem mvPolynomial_eval_zero_eq_eval_zero (N : MvPolynomial (Fin 1) ℚ) (P : ℚ[X]) (S : ℤ → Prop)
    (hS : ∀ n : ℕ, S n ∨ S (n + 1))
    (h : ∀ c : ℤ, S c → MvPolynomial.eval (fun _ => (c : ℚ)) N = P.eval (-(c : ℚ))) :
    MvPolynomial.eval (fun _ => (0 : ℚ)) N = P.eval 0 := by
  have hev0 : ∀ (M : MvPolynomial (Fin 1) ℚ) (x : ℚ),
      (MvPolynomial.aeval (fun _ => (X : ℚ[X])) M).eval x = MvPolynomial.eval (fun _ => x) M := by
    intro M x
    induction M using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  obtain ⟨T, hev⟩ : ∃ T : ℚ[X], ∀ x : ℚ, T.eval x = MvPolynomial.eval (fun _ => x) N :=
    ⟨_, fun x => hev0 N x⟩
  have hinf : Set.Infinite {x : ℚ | T.eval x = (P.comp (-X)).eval x} := by
    have key : ∀ c : ℤ, S c → (c : ℚ) ∈ {x : ℚ | T.eval x = (P.comp (-X)).eval x} := fun c hc => by
      change T.eval _ = _
      rw [hev, h c hc]; simp
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt a
    rcases hS n with hs | hs
    · exact ⟨_, key _ hs, by simpa using hn⟩
    · refine ⟨_, key _ hs, ?_⟩
      push_cast; linarith
  have := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  rw [← hev, this]; simp

end Mv

section Integral

theorem exists_dvd_X_pow_mul_X_pow_sub_one (r : ℕ) [Fact r.Prime] (F : (ZMod r)[X]) (hF : F ≠ 0) :
    ∃ i j : ℕ, F ∣ X ^ (i + 1) * (X ^ (j + 1) - 1) := by
  have : Module.Finite (ZMod r) (AdjoinRoot F) := (AdjoinRoot.powerBasis hF).finite
  have : Finite (AdjoinRoot F) := Module.finite_of_finite (ZMod r)
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => AdjoinRoot.root F ^ (k + 1))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, b = a + (j + 1) := ⟨b - a - 1, by omega⟩
  have he' : AdjoinRoot.root F ^ (a + 1) = AdjoinRoot.root F ^ (a + (j + 1) + 1) := he
  refine ⟨a, j, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero]
  simp only [map_mul, map_pow, map_sub, map_one, AdjoinRoot.mk_X]
  rw [mul_sub, mul_one, ← pow_add, sub_eq_zero, show a + 1 + (j + 1) = a + (j + 1) + 1 by omega]
  exact he'.symm

theorem exPrim (P : ℚ[X]) (hP : P.Monic) : ∃ Pt : ℤ[X], Pt.IsPrimitive ∧ ∃ a : ℚ, a ≠ 0 ∧
    Pt.map (Int.castRingHom ℚ) = C a * P := by
  obtain ⟨b, hbm, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hq0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ) P ≠ 0 := fun h =>
    hP.ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.1 h)
  set q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P with hq
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hbm
  have hc0 : (q.content : ℚ) ≠ 0 := by exact_mod_cast content_eq_zero_iff.not.2 hq0
  refine ⟨q.primPart, q.isPrimitive_primPart, (b : ℚ) / q.content, div_ne_zero hb0 hc0, ?_⟩
  have h1 : C (q.content : ℚ) * q.primPart.map (Int.castRingHom ℚ) = C (b : ℚ) * P := by
    have h2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) q.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, map_C] at h2
    simp only [eq_intCast] at h2
    rw [← h2, ← algebraMap_int_eq, hb]
    simp [zsmul_eq_mul]
  have hC : C (q.content : ℚ) * C ((q.content : ℚ))⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  calc q.primPart.map (Int.castRingHom ℚ)
      = C ((q.content : ℚ))⁻¹ * (C (q.content : ℚ) * q.primPart.map (Int.castRingHom ℚ)) := by
        rw [← mul_assoc, mul_comm (C _), hC, one_mul]
    _ = _ := by rw [h1, ← mul_assoc, ← C_mul, div_eq_inv_mul]

theorem int_of_res (P : ℚ[X]) (hP : P.Monic)
    (hz : ∀ Q : ℤ[X], Q.Monic → Q.coeff 0 = 1 →
      ∃ z : ℤ, (Q.map (Int.castRingHom ℚ)).resultant P = z) :
    ∃ P' : ℤ[X], P'.Monic ∧ P'.map (Int.castRingHom ℚ) = P := by
  obtain ⟨Pt, hPt, a, ha, hm⟩ := exPrim P hP
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hac : a = (Pt.leadingCoeff : ℚ) := by
    have h1 := congrArg leadingCoeff hm
    rw [leadingCoeff_map_of_injective hinj, leadingCoeff_mul, leadingCoeff_C, hP.leadingCoeff,
      mul_one] at h1
    simpa using h1.symm
  have hnd : Pt.natDegree = P.natDegree := by
    have h1 := congrArg natDegree hm
    rwa [natDegree_map_eq_of_injective hinj, natDegree_C_mul ha] at h1
  by_cases hu : IsUnit Pt.leadingCoeff
  · have hcc : (Pt.leadingCoeff : ℚ) * Pt.leadingCoeff = 1 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [h]
    have hmap : (C Pt.leadingCoeff * Pt).map (Int.castRingHom ℚ) = P := by
      rw [Polynomial.map_mul, hm, map_C, ← mul_assoc, ← C_mul, hac]
      simp [hcc]
    exact ⟨_, monic_of_injective hinj (hmap ▸ hP), hmap⟩
  exfalso
  set c := Pt.leadingCoeff with hc
  have hn1 : c.natAbs ≠ 1 := fun h => hu (Int.isUnit_iff_natAbs_eq.2 h)
  set r := c.natAbs.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime hn1
  have hrc : (r : ℤ) ∣ c := Int.natCast_dvd.2 (Nat.minFac_dvd _)
  have : Fact r.Prime := ⟨hrp⟩
  set F := Pt.map (Int.castRingHom (ZMod r)) with hFd
  have hF : F ≠ 0 := fun h => by
    have h1 : C (r : ℤ) ∣ Pt := C_dvd_iff_dvd_coeff _ _ |>.2 fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [hFd] using congrArg (fun p => coeff p i) h
    have h2 := hPt _ h1
    rw [Int.isUnit_iff_natAbs_eq] at h2
    exact hrp.one_lt.ne' (by simpa using h2)
  obtain ⟨i, j, A, hA⟩ := exists_dvd_X_pow_mul_X_pow_sub_one r F hF
  set m := i + 1 + (j + 1) with hmd
  set Q : ℤ[X] := X ^ m + (1 - X ^ (i + 1)) with hQ
  have hd : (1 - X ^ (i + 1) : ℤ[X]).degree < m := by
    have h1 : (1 - X ^ (i + 1) : ℤ[X]).natDegree ≤ i + 1 := by compute_degree
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))
  have hQm : Q.Monic := monic_X_pow_add hd
  have hQd : Q.natDegree = m := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hQ0 : Q.coeff 0 = 1 := by
    simp [hQ, coeff_X_pow, coeff_one, hmd]
  obtain ⟨z, hzz⟩ := hz Q hQm hQ0
  rw [hQm.natDegree_map, hQd] at hzz
  set n := P.natDegree with hn
  have h1 := resultant_map_map (f := Q) (g := Pt) (m := m) (n := n) (Int.castRingHom ℚ)
  rw [hm, resultant_C_mul_right, hzz, hac] at h1
  have h2 : Q.resultant Pt m n = c ^ m * z := by
    have : ((Q.resultant Pt m n : ℤ) : ℚ) = ((c ^ m * z : ℤ) : ℚ) := by
      push_cast; simpa using h1.symm
    exact_mod_cast this
  have h3 : (r : ℤ) ∣ Q.resultant Pt m n :=
    h2 ▸ Dvd.dvd.mul_right (hrc.trans (dvd_pow_self c (by omega))) z
  have h4 := resultant_map_map (f := Q) (g := Pt) (m := m) (n := n) (Int.castRingHom (ZMod r))
  rw [eq_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h3] at h4
  have hQb : (Q.map (Int.castRingHom (ZMod r))).Monic := hQm.map _
  have hQbd : (Q.map (Int.castRingHom (ZMod r))).natDegree = m := by
    rw [hQm.natDegree_map, hQd]
  have hFn : F.natDegree ≤ n := hnd ▸ natDegree_map_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hFn
  have hcop : IsCoprime (Q.map (Int.castRingHom (ZMod r))) F := by
    refine ⟨1, -A, ?_⟩
    have : Q.map (Int.castRingHom (ZMod r)) = 1 + F * A := by
      rw [← hA]; simp [hQ, hmd, Polynomial.map_sub]; ring
    rw [this]; ring
  have h5 := (isUnit_resultant_iff_isCoprime hQb).2 hcop
  rw [hQbd] at h5
  rw [hk, ← hFd, resultant_add_right_deg (hg := le_rfl), ← hQbd, hQb.coeff_natDegree, one_pow,
    one_mul, hQbd] at h4
  exact h5.ne_zero h4

end Integral

end AbelianSurfaceModularity.IsogenyDegreePolynomial
