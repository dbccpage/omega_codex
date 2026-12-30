import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.GeneratingFunctions

open Finset Polynomial GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions

variable {N : ℕ}

def PS : ((Fin N → ℕ) → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun f := .mk fun d => ∑ μ ∈ piAntidiag univ d, f μ
  map_add' f g := by ext; simp [sum_add_distrib]
  map_smul' c f := by ext; simp [mul_sum]
theorem coeff_degreeSeries (f : (Fin N → ℕ) → ℂ) (d) : (PS f).coeff d = ∑ μ ∈ piAntidiag univ d, f μ :=
  PowerSeries.coeff_mk d fun d => ∑ μ ∈ piAntidiag univ d, f μ
theorem X_pow_mul_degreeSeries (f : (Fin N → ℕ) → ℂ) (I) : .X ^ I.card * PS f = PS fun ν => if id1 I ≤ ν then f (ν - id1 I) else 0 := by
  ext d
  have sb : ∀ ν, id1 I ≤ ν → ∑ j, ν j = ∑ j, (ν - id1 I) j + I.card := fun ν h => by
    rw [← sum_id1, ← sum_add_distrib]; exact sum_congr rfl fun j _ => (Nat.sub_add_cancel (h j)).symm
  rw [PowerSeries.coeff_X_pow_mul', coeff_degreeSeries, coeff_degreeSeries, ← sum_filter]
  split_ifs with h
  · refine sum_bij' (fun μ _ => μ + id1 I) (fun ν _ => ν - id1 I) (fun μ hμ => ?_) (fun ν hν => ?_) (fun μ _ => add_tsub_cancel_right _ _)
      (fun ν hν => tsub_add_cancel_of_le (mem_filter.1 hν).2) fun μ _ => by rw [add_tsub_cancel_right]
    · have := sb (μ + id1 I) le_add_self
      simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true, add_tsub_cancel_right] at hμ this ⊢
      exact ⟨by rw [← Nat.sub_add_cancel h, ← hμ]; exact this, le_add_self⟩
    · simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hν ⊢
      exact Nat.eq_sub_of_add_eq ((sb ν hν.2).symm.trans hν.1)
  · refine (sum_eq_zero fun ν hν => (h ?_).elim).symm
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hν
    exact le_add_self.trans_eq ((sb ν hν.2).symm.trans hν.1)
theorem coeff_gp_PS (t : Finset (Fin N) → (Fin N → ℕ) → ℂ) (i) : (gp fun I => PS (t I)).coeff i = PS fun μ => (gp (t · μ)).coeff i := by
  simp only [coeff_generatingPoly, ← map_sum]; congr 1; ext; simp
theorem sum_pow_mul_degreeSeries {t : Finset (Fin N) → (Fin N → ℕ) → ℂ} {f E} (h : ∀ μ, gp (t · μ) = C (f μ) * E) (y) :
    ∑ I, y ^ I.card * PS (t I) = PS f * aeval y E := by
  have : (gp fun I => PS (t I)) = C (PS f) * E.map (algebraMap _ _) := Polynomial.ext fun i => by
    rw [coeff_gp_PS, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def, ← map_smul]
    congr 1; ext; simp [h, mul_comm]
  rw [← eval_generatingPoly, this, eval_mul, eval_C, eval_map_algebraMap]
theorem degreeSeries_alternatingPieriSum_mul (z) (s t : (Fin N → ℕ) → ℂ) (h : ∀ l, ¬ Antitone l → t l = 0) :
    PS (fun ν => AlternatingPieriSum z s ν * t ν) = ∑ I : Finset (Fin N), (-z • .X) ^ I.card * PS fun μ => s μ * t (μ + id1 I) := by
  simp only [_root_.smul_pow, smul_mul_assoc, X_pow_mul_degreeSeries, ← map_smul, ← map_sum]
  congr 1; ext ν
  rw [AlternatingPieriSum, Finset.sum_apply]
  split_ifs with a
  · rw [sum_mul]
    exact sum_congr rfl fun I _ => by by_cases b : id1 I ≤ ν <;> simp [b, tsub_add_cancel_of_le, mul_assoc]
  · exact (zero_mul _).trans (sum_eq_zero fun I _ => by by_cases b : id1 I ≤ ν <;> simp [b, tsub_add_cancel_of_le, h ν a]).symm
theorem degreeSeries_mul_eq_C {s : (Fin N → ℕ) → ℂ} (h : Gen (LinearFactorProduct₂ 0) s) (t : (Fin N → ℕ) → ℂ) : PS (fun μ => s μ * t μ) = .C (s 0 * t 0) := by
  have : s = fun l => if l = 0 then s 0 else 0 := h.uq ⟨fun l a => if_neg fun e : l = 0 => a (e ▸ an0), fun l _ => by
    rw [gp, sum_eq_single_of_mem ∅ (mem_univ _) fun I _ n => by
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 n
      rw [if_neg fun e => by simpa [id1, hj] using congrFun e j, map_zero], show id1 ∅ = 0 from funext fun j => by simp [id1]]
    simp [LinearFactorProduct₂]⟩ (by simp)
  ext d
  rw [this]
  simp [coeff_degreeSeries, PowerSeries.coeff_C, eq_comm]

theorem cauchyF {E} {t : (Fin N → ℕ) → ℂ} (ht : Gen E t) (a : Multiset ℂ) : ∀ s, a.card ≤ N → Gen (LinearFactorProduct₂ a) s →
    PS (fun μ => s μ * t μ) * (a.map fun z => aeval (-z • (.X : PowerSeries ℂ)) E).prod = .C (s 0 * t 0) := by
  induction a using Multiset.induction_on with
  | empty => exact fun s _ h => (mul_one _).trans (degreeSeries_mul_eq_C h t)
  | cons z a ih =>
    intro s c h
    rw [Multiset.card_cons] at c
    rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc, ← sum_pow_mul_degreeSeries (t := fun I μ => s μ * t (μ + id1 I)) fun μ => by
      by_cases b : Antitone μ
      · exact (ht.smul (s μ)).rule μ b
      · simp [h.zero μ b, gp], ← degreeSeries_alternatingPieriSum_mul z s t ht.zero, ih _ (by omega) (h.br c), alternatingPieriSum_zero]

def HasPowerSeriesValue (x : ℂ) (G : PowerSeries ℂ) (L : ℂ) : Prop := HasSum (fun d => G.coeff d * x ^ d) L
theorem ev_X {x G L} (h : HasPowerSeriesValue x G L) : HasPowerSeriesValue x (G * .X) (L * x) :=
  (hasSum_nat_add_iff' 1).1 (by simpa [pow_succ, mul_assoc] using h.mul_right x)
theorem ev_pol {x G L} (h : HasPowerSeriesValue x G L) (P : ℂ[X]) : HasPowerSeriesValue x (G * aeval .X P) (L * P.eval x) := by
  induction P using Polynomial.recOnHorner with
  | M0 => simpa [HasPowerSeriesValue] using hasSum_zero
  | MC p a _ _ ih =>
    simpa only [HasPowerSeriesValue, map_add, aeval_C, mul_add, eval_add, eval_C, mul_comm G (algebraMap _ _ a), ← Algebra.smul_def, map_smul,
      smul_eq_mul, add_mul, mul_assoc, mul_comm L a] using ih.add (h.mul_left a)
  | MX p _ ih => simpa only [map_mul, aeval_X, eval_mul, eval_X, mul_assoc] using ev_X ih
theorem ev_end {f : (Fin N → ℕ) → ℂ} {x L c} {P : ℂ[X]} (h : HasSum (fun μ => f μ * x ^ ∑ j, μ j) L)
    (e : PS f * aeval .X P = .C c) : L * P.eval x = c := by
  have h1 : HasPowerSeriesValue x (PS f) L := HasSum.sigma ((Equiv.sigmaFiberEquiv fun μ : Fin N → ℕ => ∑ j, μ j).hasSum_iff.2 h) fun d => by
    have := hasSum_subtype_iff_indicator.1 ((piAntidiag univ d).hasSum fun μ => f μ * x ^ ∑ j, μ j)
    rw [show ((piAntidiag univ d : Finset (Fin N → ℕ)) : Set (Fin N → ℕ)) = {μ | ∑ j, μ j = d} by ext; simp,
      sum_congr rfl fun μ hμ => by rw [show ∑ j, μ j = d from (mem_piAntidiag.1 hμ).1], ← sum_mul, ← coeff_degreeSeries] at this
    exact hasSum_subtype_iff_indicator.2 this
  have h2 := ev_pol h1 P
  rw [e] at h2
  simpa using h2.unique (hasSum_single 0 fun d n => by simp [PowerSeries.coeff_C, n])

theorem coeff_EE_eq_esymm (a : Multiset ℂ) (i) : (LinearFactorProduct₂ a).coeff i = a.esymm i := by
  induction a using Multiset.induction_on generalizing i with
  | empty => cases i <;> simp [LinearFactorProduct₂, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons z a ih =>
    rw [show LinearFactorProduct₂ (z ::ₘ a) = LinearFactorProduct₂ a + X * (C z * LinearFactorProduct₂ a) by simp only [LinearFactorProduct₂, Multiset.map_cons, Multiset.prod_cons]; ring]
    cases i <;> simp [ih, Multiset.esymm, Multiset.sum_map_mul_left]
def pd {m : ℕ} (h : m ≤ N) (s : (Fin m → ℤ) → ℂ) (l : Fin N → ℕ) : ℂ :=
  if ∀ j : Fin N, m ≤ j.val → l j = 0 then s fun i => l (i.castLE h) else 0
theorem generated_pad_of_pieri {m : ℕ} (h : m ≤ N) {a} {s : (Fin m → ℤ) → ℂ} (p : Pieri a s) : Gen (LinearFactorProduct₂ a) (pd h s) := by
  refine ⟨fun l n => ite_eq_right_iff.2 fun b => p.zero _ fun c => n fun i j ij => ?_, fun l an => ?_⟩
  · rcases lt_or_ge j.val m with d | d
    · exact Int.ofNat_le.1 (c (show (⟨i, lt_of_le_of_lt ij d⟩ : Fin m) ≤ ⟨j, d⟩ from ij))
    · exact (b j d).trans_le (Nat.zero_le _)
  by_cases b : ∀ j : Fin N, m ≤ j.val → l j = 0
  swap
  · rw [pd, if_neg b, map_zero, zero_mul]
    exact sum_eq_zero fun I _ => by beta_reduce; rw [pd, if_neg fun c => b fun j d => Nat.eq_zero_of_add_eq_zero_right (c j d), map_zero]
  have : gp (fun I => pd h s (l + id1 I)) = gp fun I => s ((fun i => (l (i.castLE h) : ℤ)) + fun j => if j ∈ I then 1 else 0) := by
    refine (sum_of_injOn (·.map (Fin.castLEEmb h)) (Finset.map_injective _).injOn (fun _ _ => mem_univ _) (fun I _ n => ?_)
      fun I _ => ?_).symm
    · beta_reduce
      rw [pd, if_neg fun c => n ?_, map_zero]
      obtain ⟨J, -, e⟩ := subset_map_iff.1 (show I ⊆ univ.map (Fin.castLEEmb h) from fun j hj => mem_map.2
        ⟨⟨j, lt_of_not_ge fun d => by simpa [id1, hj] using c j d⟩, mem_univ _, rfl⟩)
      exact ⟨J, mem_coe.2 (mem_univ _), e.symm⟩
    · beta_reduce
      rw [card_map, pd, if_pos fun j d => by
        rw [Pi.add_apply, b j d, id1, if_neg fun c => by
          obtain ⟨i, -, rfl⟩ := mem_map.1 c
          exact absurd i.2 (not_lt.2 d)]]
      congr 2; ext i
      simp [id1]
  rw [this, pd, if_pos b]
  ext i
  rw [coeff_generatingPoly, coeff_C_mul, coeff_EE_eq_esymm, mul_comm]
  rcases le_or_gt i m with d | d
  · exact p.rule _ (fun i j ij => by exact_mod_cast an (show i.castLE h ≤ j.castLE h from ij)) i d
  · rw [powersetCard_eq_empty.2 (by simpa), Multiset.esymm, Multiset.powersetCard_eq_empty _ (p.card ▸ d)]; simp
theorem pad_apply_zero {m : ℕ} (h : m ≤ N) (s : (Fin m → ℤ) → ℂ) : pd h s 0 = s 0 := if_pos fun _ _ => rfl
theorem hasSum_pad₂ {m : ℕ} (h : m ≤ N) (t : (Fin m → ℤ) → ℂ) (g : (Fin N → ℤ) → ℂ) {x L}
    (e : HasSum (fun μ : Fin m → ℕ => g (pad N μ) * t (pad m μ) * x ^ ∑ i, μ i) L) :
    HasSum (fun l : Fin N → ℕ => g (fun j => l j) * pd h t l * x ^ ∑ j, l j) L := by
  let ι : (Fin m → ℕ) → Fin N → ℕ := fun μ j => if c : j.val < m then μ ⟨j, c⟩ else 0
  have i1 : ∀ μ i, ι μ (Fin.castLE h i) = μ i := fun μ i => dif_pos i.2
  refine (Function.Injective.hasSum_iff (g := ι) (fun μ ν c => funext fun i => by rw [← i1 μ, c, i1]) fun l n => ?_).1
    (Eq.mp (congrArg (HasSum · L) (funext fun μ => ?_)) e)
  · rw [pd, if_neg fun c => n ⟨fun i => l (i.castLE h), funext fun j => ?_⟩, mul_zero, zero_mul]
    by_cases d : j.val < m
    exacts [dif_pos d, (dif_neg d).trans (c j (not_lt.1 d)).symm]
  · rw [Function.comp, pd, if_pos fun j d => dif_neg (not_lt.2 d), sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn
      (fun _ _ => mem_univ _) (fun j _ n => dif_neg fun c => n ⟨⟨j, c⟩, mem_coe.2 (mem_univ _), rfl⟩) fun i _ => (i1 μ i).symm]
    congr 3 <;> ext j <;> simp [pad, ι, apply_dite (Nat.cast : ℕ → ℤ)]

theorem cauchy : St_cauchy := by
  intro n m a b s t x L h ps pt e
  have := ev_end (P := (a.map fun z => (LinearFactorProduct₂ b).comp (-z • X)).prod) (f := fun l => pd le_rfl s l * pd h t l)
    (by simpa [pd] using hasSum_pad₂ h t s e) (by
      rw [← cauchyF (generated_pad_of_pieri h pt) a _ ps.card.le (generated_pad_of_pieri le_rfl ps), map_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, aeval_comp, map_smul, aeval_X])
  rw [pad_apply_zero, pad_apply_zero] at this
  rw [← this, eval_multiset_prod, eulerFactorPolynomial, ten, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, eval_comp, LinearFactorProduct₂, eval_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun w _ => by simp; ring)

end GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions
