import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Matrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
noncomputable section
open Classical PowerSeries
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {n : ℕ}
theorem eq_zero_of_X_mul_derivative_eq_mul [CharZero Om] {D g : Om⟦X⟧} (h : X * CompatibilityTheory.PowerSeries.derivative Om D = D * g) (d0 : coeff 0 D = 0) (g0 : coeff 0 g = 0) : D = 0 := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simpa using d0
    | succ m =>
      have := congrArg (coeff (m + 1)) h
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mul, Finset.sum_eq_zero] at this
      · simpa [Nat.cast_add_one_ne_zero] using this
      · rintro ⟨i, j⟩ hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hj : j = 0
        · simp only [hj, g0, mul_zero]
        · rw [ih i (by dsimp only at hp; omega)]; simp
theorem ode_prod (B : Multiset Om) : X * CompatibilityTheory.PowerSeries.derivative Om (((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) : Om⟦X⟧) =
    (((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) : Om⟦X⟧) * mk fun m => if m = 0 then 0 else -psm B m := by
  induction B using Multiset.induction_on with
  | empty =>
    have : (mk fun m => if m = 0 then 0 else -psm (0 : Multiset Om) m) = 0 := by ext m; simp [psm]
    simp [this]
  | cons b B ih =>
    have e1 : (mk fun m => if m = 0 then 0 else -psm (b ::ₘ B) m) = (mk fun m => if m = 0 then 0 else -b ^ m) + mk fun m => if m = 0 then 0 else -psm B m := by
      ext m; by_cases h : m = 0 <;> simp [psm, h, add_comm]
    have e2 : (1 - C b * X : Om⟦X⟧) * (mk fun m => if m = 0 then 0 else -b ^ m) = -(C b * X) := by
      ext m
      rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, map_neg, coeff_C_mul]
      rcases m with _ | _ | m <;> simp [coeff_succ_X_mul, coeff_X, pow_succ']
    have e3 : CompatibilityTheory.PowerSeries.derivative Om (1 - C b * X : Om⟦X⟧) = -C b := by simp [Derivation.leibniz]
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, Derivation.leibniz, e1, e3, smul_eq_mul]
    linear_combination (1 - C b * X) * ih - (((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) : Om⟦X⟧) * e2
theorem LS_eq_Lc_of_isL (eu : EulerProductLogDerivative₂) {gen K0 om ψ} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {S : Finset (P ka K)} {A : Sat ka K Om} {B : Multiset Om} (h : A.IsPartialLFunction₄ (pl S) B 0) (d : ℕ) :
    PartialLSeriesCoeff S A d = EulerPolynomialCoeff B d := by
  have := fr.2.2.1
  obtain ⟨a, b⟩ := eu ka K Om gen K0 om ψ 0 fr S A
  have e : (mk fun m => if m = 0 then 0 else A.sn (sS S) m) = mk fun m => if m = 0 then 0 else -psm B m := by
    ext m; by_cases hm : m = 0
    · simp [hm]
    · simp only [coeff_mk, if_neg hm]; exact (h.2 m (by omega)).trans (by simp [psm])
  rw [e] at b
  have c := ode_prod B
  have z := eq_zero_of_X_mul_derivative_eq_mul (D := mk (PartialLSeriesCoeff S A) - (((B.map fun b => 1 - Polynomial.C b * Polynomial.X).prod : Polynomial Om) : Om⟦X⟧)) (g := mk fun m => if m = 0 then 0 else -psm B m) (by rw [map_sub, mul_sub, sub_mul, b, c]) (by
    rw [map_sub, coeff_mk, a, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]; simp) (by simp)
  have := congrArg (coeff d) (sub_eq_zero.1 z)
  simpa [EulerPolynomialCoeff] using this
theorem deg_add (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg := map_add (B.degHom ka K) D E
theorem deg_single (V : P ka K) (m : ℤ) : B.HDiv.deg (Finsupp.single V m) = m * V.deg := Finsupp.sum_single_index (by simp)
theorem hd_eq_sum_deg (a : Fin n → B.HDiv ka K) : hd a n = ∑ i, (a i).deg := Finset.sum_congr rfl fun i _ => if_pos i.2
def sg (V : P ka K) (μ : Fin n → ℤ) : Fin n → B.HDiv ka K := fun i => Finsupp.single V (μ i)
theorem partial_divisor_sum_add (a b : Fin n → B.HDiv ka K) : hd (a + b) n = hd a n + hd b n := by simp [hd_eq_sum_deg, deg_add, Finset.sum_add_distrib]
theorem hd_sg_eq_sum_mul_deg (V : P ka K) (μ : Fin n → ℤ) : hd (sg V μ) n = (∑ i, μ i) * V.deg := by simp [hd_eq_sum_deg, sg, deg_single, Finset.sum_mul]
theorem eul_prod (S : Finset (P ka K)) (Φ : (Fin n → B.HDiv ka K) → Om) (c : P ka K → (Fin n → ℤ) → Om) (c0 : ∀ V ∉ S, c V 0 = 1)
    (h1 : ∀ V ∉ S, ∀ a μ, (∀ i, a i V = 0) → Φ (a + sg V μ) = c V μ * Φ a) (b : Fin n → B.HDiv ka K) (hb : ∀ V ∉ S, ∀ i, b i V = 0)
    (a : Fin n → B.HDiv ka K) (ha : ∀ V ∈ S, ∀ i, a i V = 0) : Φ (a + b) = (∏ᶠ (V) (_ : V ∉ S), c V fun i => a i V) * Φ b := by
  have key : ∀ U : Finset (P ka K), (∀ V ∈ U, V ∉ S) → ∀ a : Fin n → B.HDiv ka K, (∀ V ∉ U, ∀ i, a i V = 0) → Φ (a + b) = (∏ V ∈ U, c V fun i => a i V) * Φ b := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _ a ha; have : a = 0 := by funext i; ext V; exact ha V (by simp) i
               simp [this]
    | insert V U hV ih =>
      intro hU a ha
      have hVS := hU V (by simp)
      have e : a + b = (a - sg V (fun i => a i V) + b) + sg V fun i => a i V := by abel
      rw [e, h1 V hVS _ _ (fun i => by simp [sg, hb V hVS]), ih (fun W hW => hU W (by simp [hW])), Finset.prod_insert hV, mul_assoc]
      · congr 2
        refine Finset.prod_congr rfl fun W hW => congrArg _ (funext fun i => ?_)
        have : V ≠ W := fun e => hV (e ▸ hW)
        simp [sg, this]
      · intro W hW i
        by_cases e : V = W
        · simp [sg, e]
        · simp [sg, e, ha W (by simp [hW, Ne.symm e])]
  have hU : ∀ V ∈ Finset.univ.biUnion fun i => (a i).support, V ∉ S := fun V hV hS => by simp [ha V hS] at hV
  rw [key _ hU a (fun V hV i => by simp at hV; exact hV i)]
  congr 1
  symm
  refine finprod_cond_eq_prod_of_cond_iff _ fun {V} hV => ⟨fun hS => ?_, hU V⟩
  by_contra e
  simp at e
  exact hV (by simp only [e]; exact c0 V hS)
theorem euler (S : Finset (P ka K)) (x : P ka K) (hx : x ∈ S) (Φ : (Fin n → B.HDiv ka K) → Om) (c : P ka K → (Fin n → ℤ) → Om) (c0 : ∀ V ∉ S, c V 0 = 1)
    (c1 : ∀ V ∉ S, ∀ μ, c V μ ≠ 0 → 0 ≤ μ) (h1 : ∀ V ∉ S, ∀ a μ, (∀ i, a i V = 0) → Φ (a + sg V μ) = c V μ * Φ a)
    (h2 : ∀ a, Φ a ≠ 0 → ∀ z ∈ S, z ≠ x → ∀ i, a i z = 0) (h3 : ∀ μ, Φ (sg x μ) ≠ 0 → 0 ≤ μ) (d : ℤ) (hf : {a | hd a n = d ∧ Φ a ≠ 0}.Finite) (B : Multiset Om)
    (eu : ∀ e : ℕ, ∑ᶠ (a : Fin n → PadicSections.B.HDiv ka K) (_ : (∀ i, Off S (a i)) ∧ hd a n = e), (∏ᶠ (V) (_ : V ∉ S), c V fun i => a i V) = EulerPolynomialCoeff B e) :
    ∑ᶠ (a) (_ : hd a n = d), Φ a = ∑ᶠ m : ℕ, EulerPolynomialCoeff B (d - m * x.deg) * ∑ᶠ (μ : Fin n → ℤ) (_ : 0 ≤ μ ∧ ∑ i, μ i = m), Φ (sg x μ) := by
  have eu' : ∀ e : ℤ, ∑ᶠ (a : Fin n → PadicSections.B.HDiv ka K) (_ : (∀ i, Off S (a i)) ∧ hd a n = e), (∏ᶠ (V) (_ : V ∉ S), c V fun i => a i V) = EulerPolynomialCoeff B e := fun e => by
    by_cases he : 0 ≤ e
    · lift e to ℕ using he; exact eu e
    · rw [EulerPolynomialCoeff, if_neg he]
      refine finsum_eq_zero_of_forall_eq_zero fun a => finsum_eq_if.trans (if_neg fun h => he ?_)
      rw [← h.2, hd_eq_sum_deg]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun V _ => mul_nonneg ((h.1 i).1 V) (Nat.cast_nonneg _)
  have hs : ∀ μ : Fin n → ℤ, ∀ V ∉ S, ∀ i, sg x μ i V = 0 := fun μ V hV i => Finsupp.single_eq_of_ne fun e => hV (e ▸ hx)
  let Q : ℕ × (Fin n → ℤ) × (Fin n → PadicSections.B.HDiv ka K) → Prop := fun p => (0 ≤ p.2.1 ∧ ∑ i, p.2.1 i = p.1) ∧ (∀ i, Off S (p.2.2 i)) ∧ hd p.2.2 n = d - p.1 * x.deg
  let e : ℕ × (Fin n → ℤ) × (Fin n → PadicSections.B.HDiv ka K) → _ := fun p => p.2.2 + sg x p.2.1
  have bij : Set.BijOn e ({p | Q p} ∩ Function.support fun p => Φ (e p)) ({a | hd a n = d} ∩ Function.support Φ) := by
    refine ⟨fun p hp => ⟨?_, hp.2⟩, ?_, ?_⟩
    · show hd (_ + _) n = d
      rw [partial_divisor_sum_add, hd_sg_eq_sum_mul_deg, hp.1.2.2, hp.1.1.2]; ring
    · rintro ⟨m, μ, a⟩ hp ⟨m', μ', a'⟩ hp' (h : a + sg x μ = a' + sg x μ')
      have : μ = μ' := funext fun i => by
        have := congrArg (fun b => b i x) h
        have z1 : a i x = 0 := (hp.1.2.1 i).2 x hx
        have z2 : a' i x = 0 := (hp'.1.2.1 i).2 x hx
        simpa [sg, z1, z2] using this
      subst this
      have m1 : m = m' := by exact_mod_cast hp.1.1.2.symm.trans hp'.1.1.2
      rw [m1, add_right_cancel h]
    · rintro a ⟨(ha : hd a n = d), (h0 : Φ a ≠ 0)⟩
      have z : ∀ V ∈ S, ∀ i, (a - sg x fun i => a i x) i V = 0 := fun V hV i => by
        by_cases e : x = V
        · simp [sg, e]
        · simp [sg, e, h2 a h0 V hV (Ne.symm e)]
      have pr := eul_prod S Φ c c0 h1 _ (hs fun i => a i x) _ z
      rw [sub_add_cancel] at pr
      have p1 := h3 _ (right_ne_zero_of_mul (pr ▸ h0))
      have p2 : 0 ≤ ∑ i, a i x := Finset.sum_nonneg fun i _ => p1 i
      have p3 := partial_divisor_sum_add (a - sg x fun i => a i x) (sg x fun i => a i x)
      rw [sub_add_cancel, hd_sg_eq_sum_mul_deg, ha] at p3
      have ee : e ((∑ i, a i x).toNat, fun i => a i x, a - sg x fun i => a i x) = a := sub_add_cancel _ _
      refine ⟨_, ⟨⟨⟨p1, (Int.toNat_of_nonneg p2).symm⟩, fun i => ⟨fun V => ?_, fun V hV => z V hV i⟩, ?_⟩, ?_⟩, ee⟩
      · by_cases hV : V ∈ S
        · exact (z V hV i).ge
        · have := h1 V hV (a - sg V fun i => a i V) (fun i => a i V) (fun i => by simp [sg])
          rw [sub_add_cancel] at this
          have := c1 V hV _ (left_ne_zero_of_mul (this ▸ h0)) i
          simpa [hs _ V hV i] using this
      · dsimp only; rw [Int.toNat_of_nonneg p2, p3]; ring
      · rw [Function.mem_support, ee]; exact h0
  have s1 : ∑ᶠ (a) (_ : hd a n = d), Φ a = ∑ᶠ p, ∑ᶠ (_ : Q p), Φ (e p) := by
    have := finsum_mem_eq_of_bijOn (f := fun p => Φ (e p)) (g := Φ) e bij fun _ _ => rfl
    rw [finsum_mem_inter_support, finsum_mem_inter_support] at this
    exact this.symm
  rw [s1, finsum_curry₃]
  · refine finsum_congr fun m => ?_
    rw [← eu', mul_finsum]
    refine finsum_congr fun μ => ?_
    rw [finsum_mul]
    refine finsum_congr fun a => ?_
    simp only [Q, e, finsum_eq_if]
    by_cases q1 : 0 ≤ μ ∧ ∑ i, μ i = m
    · by_cases q2 : (∀ i, Off S (a i)) ∧ hd a n = d - m * x.deg
      · rw [if_pos ⟨q1, q2⟩, if_pos q1, if_pos q2, eul_prod S Φ c c0 h1 _ (hs μ) _ fun V hV i => (q2.1 i).2 V hV]
      · rw [if_neg fun h => q2 h.2, if_neg q2, zero_mul]
    · rw [if_neg fun h => q1 h.1, if_neg q1, mul_zero]
  · refine (Set.Finite.of_injOn bij.1 bij.2.1 hf).subset fun p hp => ?_
    rw [Function.mem_support, finsum_eq_if] at hp
    by_cases q : Q p
    · exact ⟨q, by rwa [if_pos q] at hp⟩
    · exact (hp (if_neg q)).elim
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
