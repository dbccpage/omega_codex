import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.LinearSystemDescent
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Polynomial

def dividedIterateDerivation {H : Type*} [Field H] (δ : Derivation ℤ H H) (k : ℕ) (x : H) : H :=
  ((k.factorial : H))⁻¹ * (⇑δ)^[k] x

def derivationTaylorSeries {H : Type*} [Field H] (δ : Derivation ℤ H H) (x : H) : PowerSeries H :=
  PowerSeries.mk fun k => dividedIterateDerivation δ k x

theorem derivation_iterate_add₂ {H : Type*} [Field H] (δ : Derivation ℤ H H) (k : ℕ) (x y : H) :
    (⇑δ)^[k] (x + y) = (⇑δ)^[k] x + (⇑δ)^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

theorem derivationTaylorSeries_add {H : Type*} [Field H] (δ : Derivation ℤ H H) (x y : H) :
    derivationTaylorSeries δ (x + y) = derivationTaylorSeries δ x + derivationTaylorSeries δ y := by
  ext k
  simp only [derivationTaylorSeries, dividedIterateDerivation, PowerSeries.coeff_mk, map_add, derivation_iterate_add₂ δ, mul_add]

theorem derivative_derivationTaylorSeries {H : Type*} [Field H] [CharZero H] (δ : Derivation ℤ H H) (x : H) :
    CompatibilityTheory.PowerSeries.derivative H (derivationTaylorSeries δ x) = derivationTaylorSeries δ (δ x) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [derivationTaylorSeries, dividedIterateDerivation, PowerSeries.coeff_mk]
  rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((n : H) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 : (n.factorial : H) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  push_cast
  field_simp

theorem derivationTaylorSeries_mul {H : Type*} [Field H] [CharZero H] (δ : Derivation ℤ H H) (x y : H) :
    derivationTaylorSeries δ (x * y) = derivationTaylorSeries δ x * derivationTaylorSeries δ y := by
  ext n
  induction n generalizing x y with
  | zero => simp [derivationTaylorSeries, dividedIterateDerivation, PowerSeries.coeff_mul]
  | succ n ih =>
    have hL : CompatibilityTheory.PowerSeries.derivative H (derivationTaylorSeries δ (x * y)) =
        derivationTaylorSeries δ (x * δ y) + derivationTaylorSeries δ (y * δ x) := by
      rw [derivative_derivationTaylorSeries, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivationTaylorSeries_add]
    have hR : CompatibilityTheory.PowerSeries.derivative H (derivationTaylorSeries δ x * derivationTaylorSeries δ y) =
        derivationTaylorSeries δ x * derivationTaylorSeries δ (δ y) + derivationTaylorSeries δ y * derivationTaylorSeries δ (δ x) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_derivationTaylorSeries, derivative_derivationTaylorSeries]
    have key : PowerSeries.coeff n (CompatibilityTheory.PowerSeries.derivative H (derivationTaylorSeries δ (x * y))) =
        PowerSeries.coeff n (CompatibilityTheory.PowerSeries.derivative H (derivationTaylorSeries δ x * derivationTaylorSeries δ y)) := by
      rw [hL, hR, map_add, map_add, ih, ih]
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at key
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) key

theorem delta_eval {H : Type*} [Field H] (δ : Derivation ℤ H H) (t : H) (ht : δ t = 1)
    (P : H[X]) (hP : ∀ i, δ (P.coeff i) = 0) : δ (P.eval t) = (derivative P).eval t := by
  rw [derivative_eval, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hP, ht]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  ring

theorem derivation_coeff_derivative_eq_zero {H : Type*} [Field H] (δ : Derivation ℤ H H) (P : H[X])
    (hP : ∀ i, δ (P.coeff i) = 0) : ∀ i, δ ((derivative P).coeff i) = 0 := by
  intro i
  have e : ((i : H) + 1) = ((i + 1 : ℕ) : H) := by push_cast; ring
  rw [coeff_derivative, e, Derivation.leibniz, Derivation.map_natCast, hP]
  simp

theorem iter_eval {H : Type*} [Field H] (δ : Derivation ℤ H H) (t : H) (ht : δ t = 1)
    (k : ℕ) : ∀ P : H[X], (∀ i, δ (P.coeff i) = 0) →
      (⇑δ)^[k] (P.eval t) = ((⇑(derivative (R := H)))^[k] P).eval t := by
  induction k with
  | zero => intro P _; rfl
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, delta_eval δ t ht P hP,
      ih _ (derivation_coeff_derivative_eq_zero δ P hP)]

theorem dividedIterateDerivation_eval {H : Type*} [Field H] [CharZero H] (δ : Derivation ℤ H H) (t : H)
    (ht : δ t = 1) (P : H[X]) (hP : ∀ i, δ (P.coeff i) = 0) (k : ℕ) :
    dividedIterateDerivation δ k (P.eval t) = (taylor t P).coeff k := by
  rw [dividedIterateDerivation, iter_eval δ t ht k P hP, taylor_coeff, ← factorial_smul_hasseDeriv,
    LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  have h : (k.factorial : H) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [inv_mul_cancel_left₀ h]

def polyOfCoeffVector {H : Type*} [Field H] {n : ℕ} (x : Fin n → H) : H[X] :=
  ∑ i : Fin n, monomial (i : ℕ) (x i)

theorem polyOfCoeffVector_coeff {H : Type*} [Field H] {n : ℕ} (x : Fin n → H) (j : ℕ) :
    (polyOfCoeffVector x).coeff j = if h : j < n then x ⟨j, h⟩ else 0 := by
  rw [polyOfCoeffVector, finsetSum_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro e
    have := b.isLt
    omega

theorem polyOfCoeffVector_self {H : Type*} [Field H] (P : H[X]) (n : ℕ) (hn : P.natDegree < n) :
    polyOfCoeffVector (fun i : Fin n => P.coeff i) = P := by
  ext j
  rw [polyOfCoeffVector_coeff]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem polyOfCoeffVector_deg {H : Type*} [Field H] {n : ℕ} (x : Fin (n + 1) → H) :
    (polyOfCoeffVector x).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [polyOfCoeffVector_coeff, dif_neg (by omega)]

theorem polyOfCoeffVector_coe {H : Type*} [Field H] {n : ℕ} (x : Fin n → H) :
    ((polyOfCoeffVector x : H[X]) : PowerSeries H) = ∑ i, x i • PowerSeries.X ^ (i : ℕ) := by
  rw [polyOfCoeffVector, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial, PowerSeries.X_pow_eq,
    ← map_smul, smul_eq_mul, mul_one]

theorem coeff_taylor_mem_subfield {H : Type*} [Field H] (L : Subfield H) (P : H[X])
    (hP : ∀ n, P.coeff n ∈ L) (a : H) (ha : a ∈ L) (n : ℕ) : (taylor a P).coeff n ∈ L := by
  have hl : P ∈ lifts L.subtype := (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨P₀, hP₀⟩ := (mem_lifts P).1 hl
  have e : taylor a P = map L.subtype (taylor ⟨a, ha⟩ P₀) := by
    rw [taylor_apply, taylor_apply, Polynomial.map_comp, hP₀, Polynomial.map_add, map_X, map_C]
    rfl
  rw [e, coeff_map]
  exact ((taylor _ P₀).coeff n).2

theorem coeff_num_denom_mem_differential_subfield {H : Type*} [Field H] [CharZero H] (δ : Derivation ℤ H H) (C : Subfield H)
    (hC : ∀ x, x ∈ C ↔ δ x = 0) (L : Subfield H) (hL : ∀ x ∈ L, δ x ∈ L) (t : H) (htL : t ∈ L)
    (ht : δ t = 1) (f : H) (hf : f ∈ L) (R S : Polynomial C) (hRS : IsCoprime R S)
    (hS : S.Monic) (hfRS : f * Polynomial.aeval t S = Polynomial.aeval t R) :
    ∀ i, ((R.coeff i : C) : H) ∈ L ∧ ((S.coeff i : C) : H) ∈ L := by
  classical
  obtain ⟨R', hR'⟩ : ∃ P : H[X], P = R.map (algebraMap C H) := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ P : H[X], P = S.map (algebraMap C H) := ⟨_, rfl⟩
  have hcR : ∀ i, δ (R'.coeff i) = 0 := fun i => by
    rw [hR', coeff_map]; exact (hC _).1 (R.coeff i).2
  have hcS : ∀ i, δ (S'.coeff i) = 0 := fun i => by
    rw [hS', coeff_map]; exact (hC _).1 (S.coeff i).2
  have hfe : f * S'.eval t = R'.eval t := by
    rw [hR', hS', eval_map, eval_map, ← aeval_def, ← aeval_def]; exact hfRS
  obtain ⟨Rt, hRt⟩ : ∃ P : H[X], P = taylor t R' := ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ P : H[X], P = taylor t S' := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : PowerSeries H, A = derivationTaylorSeries δ f := ⟨_, rfl⟩
  have hE : ∀ P : H[X], (∀ i, δ (P.coeff i) = 0) →
      ((taylor t P : H[X]) : PowerSeries H) = derivationTaylorSeries δ (P.eval t) := by
    intro P hP
    ext k
    rw [Polynomial.coeff_coe, derivationTaylorSeries, PowerSeries.coeff_mk, dividedIterateDerivation_eval δ t ht P hP]
  have hkey : (St : PowerSeries H) * A = (Rt : PowerSeries H) := by
    rw [hSt, hRt, hE S' hcS, hE R' hcR, hA, ← derivationTaylorSeries_mul, mul_comm (S'.eval t) f, hfe]
  have hSm : St.Monic := by
    unfold Monic
    rw [hSt, leadingCoeff_taylor, hS']
    exact (hS.map _).leadingCoeff
  have hcop : IsCoprime St Rt := by
    obtain ⟨a, b, hab⟩ := hRS
    refine ⟨taylor t (b.map (algebraMap C H)), taylor t (a.map (algebraMap C H)), ?_⟩
    have e : (b.map (algebraMap C H)) * S' + (a.map (algebraMap C H)) * R' = 1 := by
      rw [hR', hS', ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, add_comm,
        hab, Polynomial.map_one]
    rw [hSt, hRt, ← taylor_mul, ← taylor_mul, ← _root_.map_add, e, taylor_one, C_1]
  obtain ⟨r, hr⟩ : ∃ r, Rt.natDegree = r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, St.natDegree = s := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin ((r + 1) + (s + 1)) → PowerSeries H,
      G = Fin.append (fun i : Fin (r + 1) => -(PowerSeries.X ^ (i : ℕ)))
        (fun j : Fin (s + 1) => PowerSeries.X ^ (j : ℕ) * A) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin ((r + 1) + (s + 1)) → H,
      v = Fin.append (fun i : Fin (r + 1) => Rt.coeff i) (fun j : Fin (s + 1) => St.coeff j) :=
    ⟨_, rfl⟩
  have hAL : ∀ k, dividedIterateDerivation δ k f ∈ L := by
    intro k
    have h : ∀ k, (⇑δ)^[k] f ∈ L := by
      intro k
      induction k with
      | zero => exact hf
      | succ k ih => rw [Function.iterate_succ_apply']; exact hL _ ih
    exact mul_mem (inv_mem (natCast_mem L _)) (h k)
  have hAmem : ∀ (n : ℕ) l, PowerSeries.coeff n (G l) ∈ L := by
    intro n l
    induction l using Fin.addCases with
    | left i =>
      rw [hG, Fin.append_left, map_neg, PowerSeries.coeff_X_pow]
      split_ifs
      · exact neg_mem (one_mem L)
      · rw [neg_zero]; exact zero_mem L
    | right j =>
      rw [hG, Fin.append_right, PowerSeries.coeff_X_pow_mul']
      split_ifs
      · rw [hA, derivationTaylorSeries, PowerSeries.coeff_mk]; exact hAL _
      · exact zero_mem L
  have hsys : ∀ (z : Fin ((r + 1) + (s + 1)) → H) (n : ℕ),
      ∑ l, PowerSeries.coeff n (G l) * z l =
        PowerSeries.coeff n
          (((polyOfCoeffVector (fun j : Fin (s + 1) => z (Fin.natAdd (r + 1) j)) : H[X]) :
              PowerSeries H) * A -
            ((polyOfCoeffVector (fun i : Fin (r + 1) => z (Fin.castAdd (s + 1) i)) : H[X]) :
              PowerSeries H)) := by
    intro z n
    have e : ∑ l, z l • G l =
        ((polyOfCoeffVector (fun j : Fin (s + 1) => z (Fin.natAdd (r + 1) j)) : H[X]) :
            PowerSeries H) * A -
          ((polyOfCoeffVector (fun i : Fin (r + 1) => z (Fin.castAdd (s + 1) i)) : H[X]) :
            PowerSeries H) := by
      rw [Fin.sum_univ_add, polyOfCoeffVector_coe, polyOfCoeffVector_coe, hG]
      simp only [Fin.append_left, Fin.append_right, smul_neg, Finset.sum_neg_distrib,
        Finset.sum_mul, smul_mul_assoc]
      abel
    rw [← e, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PowerSeries.coeff_smul, mul_comm, smul_eq_mul]
  have hvL : (fun i : Fin (r + 1) => v (Fin.castAdd (s + 1) i)) = fun i : Fin (r + 1) => Rt.coeff i := by
    funext i; rw [hv, Fin.append_left]
  have hvR : (fun j : Fin (s + 1) => v (Fin.natAdd (r + 1) j)) = fun j : Fin (s + 1) => St.coeff j := by
    funext j; rw [hv, Fin.append_right]
  have hvs : ∀ n, ∑ l, PowerSeries.coeff n (G l) * v l = 0 := by
    intro n
    rw [hsys, hvL, hvR, polyOfCoeffVector_self Rt (r + 1) (by omega),
      polyOfCoeffVector_self St (s + 1) (by omega), hkey, sub_self, map_zero]
  have hk : v (Fin.natAdd (r + 1) (Fin.last s)) = 1 := by
    rw [hv, Fin.append_right, Fin.val_last, ← hs]
    exact hSm.coeff_natDegree
  have huniq : ∀ z : Fin ((r + 1) + (s + 1)) → H,
      (∀ n, ∑ l, PowerSeries.coeff n (G l) * z l = 0) →
        z = z (Fin.natAdd (r + 1) (Fin.last s)) • v := by
    intro z hz
    obtain ⟨U, hU⟩ : ∃ U : H[X], U = polyOfCoeffVector (fun i : Fin (r + 1) => z (Fin.castAdd (s + 1) i)) :=
      ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : H[X], W = polyOfCoeffVector (fun j : Fin (s + 1) => z (Fin.natAdd (r + 1) j)) :=
      ⟨_, rfl⟩
    have h0 : (W : PowerSeries H) * A - U = 0 := by
      ext n
      rw [map_zero, hW, hU, ← hsys z n, hz n]
    have h1 : (W : PowerSeries H) * A = U := sub_eq_zero.mp h0
    have h2 : W * Rt = St * U := by
      apply Polynomial.coe_injective
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hkey, ← h1]
      ring
    obtain ⟨Q, hQ⟩ := hcop.dvd_of_dvd_mul_right ⟨U, h2⟩
    have hWdeg : W.natDegree ≤ s := hW ▸ polyOfCoeffVector_deg _
    have hQ0 : Q = Polynomial.C (Q.coeff 0) := by
      by_cases hq : Q = 0
      · simp [hq]
      apply eq_C_of_natDegree_eq_zero
      have := natDegree_mul hSm.ne_zero hq
      rw [← hQ] at this
      omega
    obtain ⟨c, hc⟩ : ∃ c, Q = Polynomial.C c := ⟨_, hQ0⟩
    have hWc : W = Polynomial.C c * St := by rw [hQ, hc, mul_comm]
    have hUc : U = Polynomial.C c * Rt := by
      apply Polynomial.coe_injective
      rw [← h1, hWc, Polynomial.coe_mul, mul_assoc, hkey, Polynomial.coe_mul]
    have hzk : z (Fin.natAdd (r + 1) (Fin.last s)) = c := by
      have e : z (Fin.natAdd (r + 1) (Fin.last s)) = W.coeff s := by
        rw [hW, polyOfCoeffVector_coeff, dif_pos (Nat.lt_succ_self s)]
        rfl
      rw [e, hWc, coeff_C_mul, ← hs, hSm.coeff_natDegree, mul_one]
    rw [hzk]
    funext l
    induction l using Fin.addCases with
    | left i =>
      have e : z (Fin.castAdd (s + 1) i) = U.coeff i := by
        rw [hU, polyOfCoeffVector_coeff, dif_pos i.2]
      rw [Pi.smul_apply, e, hUc, coeff_C_mul, smul_eq_mul, hv, Fin.append_left]
    | right j =>
      have e : z (Fin.natAdd (r + 1) j) = W.coeff j := by
        rw [hW, polyOfCoeffVector_coeff, dif_pos j.2]
      rw [Pi.smul_apply, e, hWc, coeff_C_mul, smul_eq_mul, hv, Fin.append_right]
  have hvL' := mem_subfield_of_unique_kernel_solution L (fun n l => PowerSeries.coeff n (G l)) hAmem v
    (Fin.natAdd (r + 1) (Fin.last s)) hk hvs huniq
  have hRtL : ∀ n, Rt.coeff n ∈ L := by
    intro n
    by_cases h : n < r + 1
    · have := hvL' (Fin.castAdd (s + 1) ⟨n, h⟩)
      rwa [hv, Fin.append_left] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem L
  have hStL : ∀ n, St.coeff n ∈ L := by
    intro n
    by_cases h : n < s + 1
    · have := hvL' (Fin.natAdd (r + 1) ⟨n, h⟩)
      rwa [hv, Fin.append_right] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem L
  have hR'b : R' = taylor (-t) Rt := by rw [hRt, taylor_taylor, neg_add_cancel, taylor_zero]
  have hS'b : S' = taylor (-t) St := by rw [hSt, taylor_taylor, neg_add_cancel, taylor_zero]
  intro i
  have eR : ((R.coeff i : C) : H) = R'.coeff i := by rw [hR', coeff_map]; rfl
  have eS : ((S.coeff i : C) : H) = S'.coeff i := by rw [hS', coeff_map]; rfl
  refine ⟨?_, ?_⟩
  · rw [eR, hR'b]; exact coeff_taylor_mem_subfield L Rt hRtL (-t) (neg_mem htL) i
  · rw [eS, hS'b]; exact coeff_taylor_mem_subfield L St hStL (-t) (neg_mem htL) i

end
