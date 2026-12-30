import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.OneStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingIntegrationOrder
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_uni uni_val last_eq_dite)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)
open GeneralLinearForms.Proofs₂.UnfoldingProductAverage (avg_const)

section
variable {R : Type} [CommRing R] {n i l : ℕ}
theorem unipotentRadical_blockUnipotent (X : Blk n l → R) : IsUnipotentTrivialColumns₂ l (uni X : GL (Fin n) R) := by
  refine ⟨uni_uni X, fun a b hb hab => ?_⟩
  have : ¬ (a.val < l ∧ l ≤ b.val) := fun e => by omega
  rw [uni_val, Matrix.add_apply, Matrix.one_apply, if_neg hab]; simp [blk, this]
theorem sup_uni (X : Blk n l → R) : sup (l - 1) (uni X : GL (Fin n) R) = sup 0 (uni X : GL (Fin n) R) := by
  unfold SymmetricFunctions.sup
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a.val + 1 = b.val
  · by_cases h2 : l - 1 ≤ a.val
    · simp [h, h2]
    · have h3 : ¬ (a.val < l ∧ l ≤ b.val) := fun e => by omega
      have h4 : a ≠ b := fun e => by rw [e] at h; omega
      rw [if_neg (fun e => h2 e.1), if_pos ⟨Nat.zero_le _, h⟩, uni_val, Matrix.add_apply, Matrix.one_apply, if_neg h4]; simp [blk, h3]
  · rw [if_neg (fun e => h e.2), if_neg (fun e => h e.2)]
theorem cornerBlockEmbed_mul (a b : GL (Fin i) R) : (nuA (a * b) : GL (Fin (i + l)) R) = nuA a * nuA b := by
  have : (bl (a * b) 1 : GL (Fin (i + l)) R) = bl a 1 * bl b 1 := by apply Units.ext; simp [bl, fromBlocks_multiply]
  unfold nuA; rw [this]; group
theorem cornerBlockEmbed_one : (nuA (1 : GL (Fin i) R) : GL (Fin (i + l)) R) = 1 := by
  have : (bl (1 : GL (Fin i) R) 1 : GL (Fin (i + l)) R) = 1 := by apply Units.ext; simp [bl]
  unfold nuA; rw [this]; group
theorem col_zero (hm : St_mat) (p : ℕ) : (RankinSelbergDefinitions.col p (0 : Fin p → R) : GL (Fin n) R) = 1 := by
  have := ((hm R n).col p (0 : Fin p → R) 0).2.1
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)
end

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → WeylConjugateBlockSwap → UnipotentColumnIdentities → UnipotentFixedCoefficientProperties → RadicalCoefficientEquivariant → RadicalCoefficientCommutesSteps → FourierStepOnRadicalType → EisensteinSums.St_ord := by
  intro _ _ hp ha hm h1 hw _ hN hE hK hS k _ _ _ i l c φ g cφ iφ
  have hψ := ps_of hp k
  have C := h1 k (i + l) c
  have Ci := h1 k i c
  have Cl := h1 k l c
  have N := hN k (i + l) c φ cφ iφ
  have K : ∀ d p, i + l ≤ p + 1 + d → l ≤ p + 1 → co c p (PiU c φ) = PiU c (co c p φ) := by
    intro d
    induction d with
    | zero => intro p h _; rw [C.top p _ h, C.top p _ h]
    | succ d ih =>
      intro p h hl
      by_cases hpn : i + l ≤ p + 1
      · rw [C.top p _ hpn, C.top p _ hpn]
      · have e1 : co c p (PiU c φ) = step c (p + 1) (co c (p + 1) (PiU c φ)) := C.step (p + 1) _ (Nat.succ_pos p) (by omega)
        have e2 : co c p φ = step c (p + 1) (co c (p + 1) φ) := C.step (p + 1) _ (Nat.succ_pos p) (by omega)
        rw [e1, e2, ih (p + 1) (by omega) (by omega), hK k i l c _ (p + 1) (N (p + 1)).1 (N (p + 1)).2.1 hl (by omega)]
  have K' : ∀ p, l ≤ p + 1 → co c p (PiU c φ) = PiU c (co c p φ) := fun p => K (i + l) p (by omega)
  have Q : ∀ p, l ≤ p + 1 → EqU c (co c p (PiU c φ)) ∧ Continuous (co c p (PiU c φ)) := fun p hl => by
    rw [K' p hl]; exact (hE k i l c _).1 (N p).1 (N p).2.1
  have Ba : ∀ h : G k (i + l), ∀ d j, i ≤ j + 1 + d → ∀ a₀ : G k i, co c j (fun a : G k i => PiU c φ (nuA a * h)) a₀ = co c (l + j) (PiU c φ) (nuA a₀ * h) := by
    intro h d
    induction d with
    | zero => intro j hj a₀; rw [Ci.top j _ hj, C.top (l + j) _ (by omega)]
    | succ d ih =>
      intro j hj a₀
      by_cases hji : i ≤ j + 1
      · rw [Ci.top j _ hji, C.top (l + j) _ (by omega)]
      · have e1 : co c j (fun a : G k i => PiU c φ (nuA a * h)) = step c (j + 1) (co c (j + 1) fun a : G k i => PiU c φ (nuA a * h)) := Ci.step (j + 1) _ (Nat.succ_pos j) (by omega)
        have e2 : co c (l + j) (PiU c φ) = step c (l + (j + 1)) (co c (l + (j + 1)) (PiU c φ)) := C.step (l + (j + 1)) _ (by omega) (by omega)
        rw [e1, e2, hS k i l c _ (j + 1) (Q _ (by omega)).2 (Q _ (by omega)).1 (by omega) (by omega)]
        unfold step
        congr 1; funext x
        rw [ih (j + 1) (by omega), cornerBlockEmbed_mul, (hw (Ad k) i l).2 (j + 1) x (by omega), mul_assoc]
  have X4 : co c (l - 1) φ = co c l (PiU c φ) := by
    have q : EqU c (co c (l - 1) φ) := by
      intro X h
      have hz : IsUnipotentTrivialColumns₂ (l - 1 + 1) (uni X : G k (i + l)) := by
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · have := (((hm (Ad k) (i + l)).z0 (uni X : G k (i + l))).2.2.1).1 (uni_uni X)
          rw [show l - 1 + 1 = 1 by omega]; exact this
        · rw [Nat.sub_add_cancel h0]; exact unipotentRadical_blockUnipotent X
      rw [(N (l - 1)).2.2 _ _ hz, sup_uni]
    have e0 : co c (l - 1) φ = co c (l - 1) (PiU c φ) := by rw [K' (l - 1) (by omega), (hE k i l c _).2 q]
    rw [e0]
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [show l - 1 = l by omega]
    · by_cases hi : i = 0
      · rw [C.top _ _ (by omega), C.top _ _ (by omega)]
      · have e2 : co c (l - 1) (PiU c φ) = step c l (co c l (PiU c φ)) := C.step l _ h0 (by omega)
        rw [e2]
        funext h
        have := hS k i l c _ 0 (Q l (by omega)).2 (Q l (by omega)).1 (Nat.pos_of_ne_zero hi) h0 h
        rw [show step c l (co c l (PiU c φ)) h = step c (l + 0) (co c l (PiU c φ)) h from rfl, this]
        have e3 : ∀ x : Fin 0 → Ad k, eL l x = 0 := by
          intro x; funext r
          unfold eL
          rw [dif_neg (by have := r.2; omega)]; rfl
        have e4 : ∀ x : Fin 0 → Ad k, lastEntry x = 0 := fun x => by rw [last_eq_dite]; simp
        simp only [e3, e4, col_zero hm, one_mul, mul_zero, hψ.zero, map_one, mul_one]
        exact avg_const ha _ _
  have In : ∀ dd : G k l, co c 0 (fun a : G k i => avg fun X : Blk (i + l) l → Ad k =>
      φ (uni X * ((wb i l)⁻¹ * bl a dd * wb i l) * g) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) 1 = co c (l - 1) φ (up (Nat.le_add_left l i) dd * g) := by
    intro dd
    have : (fun a : G k i => avg fun X : Blk (i + l) l → Ad k =>
        φ (uni X * ((wb i l)⁻¹ * bl a dd * wb i l) * g) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) = fun a => PiU c φ (nuA a * (up (Nat.le_add_left l i) dd * g)) := by
      funext a
      unfold PiU
      rw [(hw (Ad k) i l).1 a dd]
      simp only [mul_assoc]
    rw [this, Ba _ i 0 (by omega) 1, cornerBlockEmbed_one, one_mul, X4]; rfl
  simp only [In]
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0
    rw [Cl.top 0 _ (by omega), map_one, one_mul]
  · have Bd : ∀ d j, j + 1 + d = l → ∀ d₀ : G k l, co c j (fun dd : G k l => co c (l - 1) φ (up (Nat.le_add_left l i) dd * g)) d₀ = co c j φ (up (Nat.le_add_left l i) d₀ * g) := by
      intro d
      induction d with
      | zero =>
        intro j hj d₀
        rw [Cl.top j _ (by omega)]
        have : l - 1 = j := by omega
        rw [this]
      | succ d ih =>
        intro j hj d₀
        have e1 : co c j (fun dd : G k l => co c (l - 1) φ (up (Nat.le_add_left l i) dd * g)) = step c (j + 1) (co c (j + 1) fun dd : G k l => co c (l - 1) φ (up (Nat.le_add_left l i) dd * g)) :=
          Cl.step (j + 1) _ (Nat.succ_pos j) (by omega)
        have e2 : co c j φ = step c (j + 1) (co c (j + 1) φ) := C.step (j + 1) _ (Nat.succ_pos j) (by omega)
        rw [e1, e2]
        unfold step
        congr 1; funext x
        rw [ih (j + 1) (by omega), map_mul, ((hm (Ad k) (i + l)).reductionTheoryField1.2 (j + 1) l (by omega) (Nat.le_add_left l i)).2 (by omega) x, mul_assoc]
    rw [Bd (l - 1) 0 (by omega) 1, map_one, one_mul]

end GeneralLinearForms.Proofs₂.UnfoldingIntegrationOrder
