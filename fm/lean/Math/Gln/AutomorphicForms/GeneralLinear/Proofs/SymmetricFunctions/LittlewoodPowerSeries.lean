import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CauchyPowerSeries

open Finset Polynomial GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions

def SubsetCardPolynomial (n : ℕ) (p : Finset ℕ → Prop) : ℂ[X] := ∑ J ∈ powerset (range n), if p J then X ^ J.card else 0
theorem subsetCardPolynomial_congr {n p q} (h : ∀ J, n ∉ J → (p J ↔ q J)) : SubsetCardPolynomial n p = SubsetCardPolynomial n q :=
  sum_congr rfl fun J hJ => if_congr (h J fun c => notMem_range_self (mem_powerset.1 hJ c)) rfl rfl
theorem Sm_succ_eq_add_X_mul (n p) : SubsetCardPolynomial (n + 1) p = SubsetCardPolynomial n p + X * SubsetCardPolynomial n fun J => p (insert n J) := by
  rw [SubsetCardPolynomial, range_add_one, sum_powerset_insert notMem_range_self, SubsetCardPolynomial, SubsetCardPolynomial, mul_sum]
  congr 1
  exact sum_congr rfl fun J hJ => by
    rw [card_insert_of_notMem fun c => notMem_range_self (mem_powerset.1 hJ c), pow_succ', mul_ite, mul_zero]
theorem Sm_succ_mem_and_notMem (n) (p : Finset ℕ → Prop) : SubsetCardPolynomial (n + 1) (fun J => p J ∧ n ∈ J) = X * SubsetCardPolynomial n (fun J => p (insert n J)) ∧
    SubsetCardPolynomial (n + 1) (fun J => p J ∧ n ∉ J) = SubsetCardPolynomial n p := by
  have z : SubsetCardPolynomial n (fun _ => False) = 0 := by simp [SubsetCardPolynomial]
  rw [Sm_succ_eq_add_X_mul, Sm_succ_eq_add_X_mul, subsetCardPolynomial_congr (q := fun _ => False) fun J h => by simp [h], subsetCardPolynomial_congr (p := fun J => p J ∧ n ∉ J) (q := p)
    fun J h => by simp [h]]
  simp [z]
def cA (e : ℕ → Prop) (n : ℕ) (J : Finset ℕ) : Prop := ∀ j < n, e j → j + 1 ∈ J → j ∈ J
def cR (e : ℕ → Prop) (n : ℕ) (J : Finset ℕ) : Prop := ∀ j < n, e j → j ∈ J → j + 1 ∈ J
theorem strips (e : ℕ → Prop) (n : ℕ) : SubsetCardPolynomial n (fun J => cR e n (insert n J)) = SubsetCardPolynomial n (cA e n) ∧
    SubsetCardPolynomial n (cR e n) + X * SubsetCardPolynomial n (cA e n) = SubsetCardPolynomial n (cA e n) + X * SubsetCardPolynomial n fun J => cA e n (insert n J) := by
  induction n with
  | zero => simp [SubsetCardPolynomial, cA, cR]
  | succ n ih =>
    have a0 : SubsetCardPolynomial (n + 1) (cA e (n + 1)) = SubsetCardPolynomial (n + 1) (cA e n) := subsetCardPolynomial_congr fun J h => by unfold cA; grind
    have r1 : SubsetCardPolynomial (n + 1) (fun J => cR e (n + 1) (insert (n + 1) J)) = SubsetCardPolynomial (n + 1) (cR e n) := subsetCardPolynomial_congr fun J h => by
      simp only [cR, mem_insert]; grind
    have a1 : SubsetCardPolynomial (n + 1) (fun J => cA e (n + 1) (insert (n + 1) J)) = SubsetCardPolynomial (n + 1) fun J => cA e n J ∧ (e n → n ∈ J) :=
      subsetCardPolynomial_congr fun J h => by simp only [cA, mem_insert]; grind
    have r0 : SubsetCardPolynomial (n + 1) (cR e (n + 1)) = SubsetCardPolynomial (n + 1) fun J => cR e n J ∧ (e n → n ∉ J) := subsetCardPolynomial_congr fun J h => by unfold cR; grind
    have t : SubsetCardPolynomial (n + 1) (cR e n) = SubsetCardPolynomial (n + 1) (cA e n) := by rw [Sm_succ_eq_add_X_mul, Sm_succ_eq_add_X_mul, ih.1, ih.2]
    refine ⟨by rw [r1, a0, t], ?_⟩
    rw [a0, a1, r0]
    by_cases c : e n <;> simp only [c, true_imp_iff, false_imp_iff, and_true]
    · rw [(Sm_succ_mem_and_notMem n _).1, (Sm_succ_mem_and_notMem n _).2, Sm_succ_eq_add_X_mul]
      linear_combination ih.2
    · exact congrArg (· + _) t
theorem gp_indicator_eq_C_mul_Sm {N : ℕ} (c : ℂ) (p : Finset (Fin N) → Prop) [DecidablePred p] (q) (h : ∀ I, p I ↔ q (I.map Fin.valEmbedding)) :
    gp (fun I => c * if p I then 1 else 0) = C c * SubsetCardPolynomial N q := by
  rw [SubsetCardPolynomial, mul_sum]
  refine sum_nbij (·.map Fin.valEmbedding) (fun I _ => mem_powerset.2 fun j hj => ?_) (Finset.map_injective _).injOn (fun J hJ => ?_)
    fun I _ => by simp only [card_map, ← C_mul_X_pow_eq_monomial, h I]; split_ifs <;> simp
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hj
    exact mem_range.2 i.2
  · obtain ⟨I, -, e⟩ := subset_map_iff.1 (show J ⊆ (univ : Finset (Fin N)).map Fin.valEmbedding from fun j hj =>
      mem_map.2 ⟨⟨j, mem_range.1 (mem_powerset.1 hJ hj)⟩, mem_univ _, rfl⟩)
    exact ⟨I, mem_coe.2 (mem_univ _), e.symm⟩

variable {n : ℕ}
theorem Gen.last {a} {s : (Fin (n + 1) → ℕ) → ℂ} (h : Gen (LinearFactorProduct₂ a) s) (c : a.card ≤ n) {μ} (h0 : μ (.last n) ≠ 0) : s μ = 0 := by
  by_cases an : Antitone μ
  swap; · exact h.zero μ an
  have r := congrArg (coeff · (univ : Finset (Fin (n + 1))).card) (h.rule (fun j => μ j - 1) fun a b ab => Nat.sub_le_sub_right (an ab) 1)
  simp only [coeff_generatingPoly, powersetCard_self, sum_singleton, coeff_C_mul, coeff_EE_eq_esymm] at r
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp; omega), show (fun j => μ j - 1) + id1 univ = μ from
    funext fun j => by have := an j.le_last; simp [id1]; omega] at r
  simpa using r
theorem pt (c : ℂ) {μ : Fin (n + 1) → ℕ} (an : Antitone μ) (h0 : μ (.last n) = 0) :
    gp (fun I => c * if id1 I ≤ μ ∧ Antitone (μ - id1 I) then 1 else 0) +
      X * gp (fun I => c * if Antitone (μ + id1 I) ∧ (μ + id1 I) (.last n) = 0 then 1 else 0) =
    gp fun I => c * if Antitone (μ + id1 I) then 1 else 0 := by
  let e : ℕ → Prop := fun j => ∀ h : j < n, μ ⟨j, by omega⟩ = μ ⟨j + 1, by omega⟩
  have m : ∀ (I : Finset (Fin (n + 1))) j (h : j < n + 1), j ∈ I.map Fin.valEmbedding ↔ id1 I ⟨j, h⟩ = 1 := fun I j h =>
    (mem_map' (a := ⟨j, h⟩) Fin.valEmbedding).trans (by simp [id1])
  have st : ∀ f : Fin (n + 1) → ℕ, Antitone f ↔ ∀ j (h : j < n), f ⟨j + 1, by omega⟩ ≤ f ⟨j, by omega⟩ := fun f =>
    Fin.antitone_iff_succ_le.trans Fin.forall_iff
  have a1 := (st μ).1 an
  have A : ∀ I, Antitone (μ + id1 I) ↔ cA e n (I.map Fin.valEmbedding) := fun I => (st _).trans (forall₂_congr fun j h => by
    have := a1 j h; have := id1_le I ⟨j, by omega⟩; have := id1_le I ⟨j + 1, by omega⟩
    simp only [e, h, forall_true_left, m I j (by omega), m I (j + 1) (by omega), Pi.add_apply]; omega)
  have l : ∀ I : Finset (Fin (n + 1)), n ∉ I.map Fin.valEmbedding ↔ id1 I (.last n) = 0 := fun I => by
    have := id1_le I (.last n); rw [m I n (by omega)]; unfold Fin.last at *; omega
  rw [gp_indicator_eq_C_mul_Sm c _ _ A, gp_indicator_eq_C_mul_Sm c _ (fun J => cA e n J ∧ n ∉ J) fun I => and_congr (A I) (by rw [l, Pi.add_apply, h0, zero_add]),
    gp_indicator_eq_C_mul_Sm c _ (fun J => cR e n J ∧ n ∉ J) fun I => ?_, (Sm_succ_mem_and_notMem n _).2, (Sm_succ_mem_and_notMem n _).2, Sm_succ_eq_add_X_mul]
  · linear_combination C c * (strips e n).2
  have B : Antitone (fun j => μ j + 1 - id1 I j) ↔ cR e n (I.map Fin.valEmbedding) := (st _).trans (forall₂_congr fun j h => by
    have := a1 j h; have := id1_le I ⟨j, by omega⟩; have := id1_le I ⟨j + 1, by omega⟩
    simp only [e, h, forall_true_left, m I j (by omega), m I (j + 1) (by omega)]; omega)
  rw [← B, l]
  refine ⟨fun ⟨b, d⟩ => ⟨fun i j ij => ?_, by have : id1 I (.last n) ≤ μ (.last n) := b _; omega⟩, fun ⟨b, d⟩ => ⟨fun j => ?_, fun i j ij => ?_⟩⟩
  · have : μ j - id1 I j ≤ μ i - id1 I i := d ij
    have : id1 I i ≤ μ i := b i
    have : id1 I j ≤ μ j := b j
    show μ j + 1 - id1 I j ≤ μ i + 1 - id1 I i
    omega
  · have : μ (.last n) + 1 - id1 I (.last n) ≤ μ j + 1 - id1 I j := b j.le_last
    show id1 I j ≤ μ j
    omega
  · have : μ j + 1 - id1 I j ≤ μ i + 1 - id1 I i := b ij
    show μ j - id1 I j ≤ μ i - id1 I i
    omega

def LittlewoodPolynomial (a : Multiset ℂ) : ℂ[X] := (LinearFactorProduct₂ a).comp (-X) * (LinearFactorProduct₂ (exteriorSquareParameters a)).comp (-X ^ 2)
theorem eval_neg_EE_eq_eul (a : Multiset ℂ) (x : ℂ) : (LinearFactorProduct₂ a).eval (-x) = eulerFactorPolynomial a x := by
  simp [LinearFactorProduct₂, eulerFactorPolynomial, eval_multiset_prod, sub_eq_add_neg]
theorem LP_eval (a x) : (LittlewoodPolynomial a).eval x = eulerFactorPolynomial a x * eulerFactorPolynomial (exteriorSquareParameters a) (x ^ 2) := by simp [LittlewoodPolynomial, eval_neg_EE_eq_eul]
theorem littleF (a : Multiset ℂ) : ∀ s : (Fin (n + 1) → ℕ) → ℂ, a.card ≤ n → Gen (LinearFactorProduct₂ a) s → PS s * aeval .X (LittlewoodPolynomial a) = .C (s 0) := by
  induction a using Multiset.induction_on with
  | empty => exact fun s _ h => by simpa [LittlewoodPolynomial, LinearFactorProduct₂, exteriorSquareParameters, Multiset.powersetCard_zero_right] using degreeSeries_mul_eq_C h 1
  | cons z a ih =>
    intro s c h
    have c' : a.card + 1 ≤ n := Multiset.card_cons z a ▸ c
    have hd := h.br (by omega)
    have key : gp (fun I => PS fun μ => s μ * if id1 I ≤ μ ∧ Antitone (μ - id1 I) then 1 else 0) +
        X * gp (fun I => PS fun μ => s μ * if Antitone (μ + id1 I) ∧ (μ + id1 I) (.last n) = 0 then 1 else 0) =
        gp fun I => PS fun μ => s μ * if Antitone (μ + id1 I) then 1 else 0 := Polynomial.ext fun i => by
      have := fun μ => (show _ + X * _ = _ from if b : s μ = 0 then by simp [b, gp] else
        pt (s μ) (by_contra fun x => b (h.zero μ x)) (by_contra fun x => b (h.last c x)))
      rw [coeff_gp_PS]
      simp only [← this, coeff_add]
      cases i
      · simp [coeff_gp_PS]
      · simp only [coeff_X_mul, coeff_gp_PS, ← map_add]; rfl
    have k := congrArg (eval (-z • PowerSeries.X)) key
    rw [eval_add, eval_mul, eval_X, eval_generatingPoly, eval_generatingPoly, eval_generatingPoly, ← degreeSeries_alternatingPieriSum_mul z s (fun ν => if Antitone ν then 1 else 0) fun l b => if_neg b,
      ← degreeSeries_alternatingPieriSum_mul z s (fun ν => if Antitone ν ∧ ν (.last n) = 0 then 1 else 0) fun l b => if_neg fun x => b x.1,
      show (fun ν => AlternatingPieriSum z s ν * if Antitone ν then 1 else 0) = AlternatingPieriSum z s from funext fun ν => by
        split_ifs with b <;> simp [hd.zero, b],
      show (fun ν => AlternatingPieriSum z s ν * if Antitone ν ∧ ν (.last n) = 0 then 1 else 0) = AlternatingPieriSum z s from funext fun ν => by
        split_ifs with b
        exacts [mul_one _, by rw [mul_zero, (not_and_or.1 b).elim (hd.zero ν) (hd.last (by omega))]]] at k
    have u := sum_pow_mul_degreeSeries (t := fun I ν => if Antitone ν then s (ν + id1 I) else 0) (f := s) (E := LinearFactorProduct₂ (z ::ₘ a)) (fun μ => by
      by_cases b : Antitone μ
      · simpa only [if_pos b] using h.rule μ b
      · simp [b, h.zero μ b, gp]) (-z • PowerSeries.X * PowerSeries.X)
    simp only [mul_pow, mul_assoc, X_pow_mul_degreeSeries] at u
    rw [sum_congr rfl fun I _ => congrArg (_ * PS ·) (funext fun ν => show _ = if id1 I ≤ ν then
      (if Antitone (ν - id1 I) then s (ν - id1 I + id1 I) else 0) else 0 by
        by_cases b : id1 I ≤ ν <;> simp [b, tsub_add_cancel_of_le]), u] at k
    have p : (1 + z • X) * LittlewoodPolynomial (z ::ₘ a) = (LinearFactorProduct₂ (z ::ₘ a)).comp (-(z • X * X)) * LittlewoodPolynomial a := Polynomial.funext fun x => by
      simp only [eval_mul, LP_eval, eval_comp, eval_neg, eval_neg_EE_eq_eul]
      simp [eulerFactorPolynomial, exteriorSquareParameters, Multiset.powersetCard_one, mul_assoc, mul_left_comm, sq]
      ring
    have p := congrArg (aeval (PowerSeries.X : PowerSeries ℂ)) p
    simp only [map_mul, map_add, map_one, map_smul, aeval_X, aeval_comp, map_neg] at p
    refine mul_left_cancel₀ (show (1 + z • PowerSeries.X : PowerSeries ℂ) ≠ 0 from fun x => by
      simpa using congrArg PowerSeries.constantCoeff x) ?_
    rw [neg_smul, neg_mul] at k
    rw [← alternatingPieriSum_zero z s, ← ih _ (by omega) hd]
    linear_combination PS s * p + aeval PowerSeries.X (LittlewoodPolynomial a) * k

theorem little : St_little := by
  intro n a s x L ps e
  have := ev_end (f := pd n.le_succ s) (by simpa using hasSum_pad₂ n.le_succ s (fun _ => 1) (by simpa using e))
    (littleF a _ ps.card.le (generated_pad_of_pieri n.le_succ ps))
  rwa [pad_apply_zero, LP_eval] at this

end GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions
