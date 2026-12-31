import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Roots
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusElement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.EigenvalueDuality
open HE FunctionFieldLanglands
theorem ms {F : Type} [Field F] [CharZero F] (io : F →+* ℂ) {q : ℝ} (hq : 1 < q) {B B' C C' D D' : Multiset F} (h0 : 0 ∉ B) (h1 : ∀ b ∈ B, ‖io b‖ < q) (h2 : ∀ b ∈ B', ‖io b‖ = q)
    (e1 : ∀ n, 1 ≤ n → psm B' n - psm B n = psm C' n - psm C n) (e2 : ∀ n, 1 ≤ n → psm D n = 0) (c0 : 0 ∉ C + C') (d1 : ∀ b ∈ D', q ≤ ‖io b‖)
    (e : (C + D').map io + C'.map (fun b => (q : ℂ) / star (io b)) = (C' + D).map io + C.map fun b => (q : ℂ) / star (io b)) :
    B' = 0 ∧ B.map io = B.map fun b => (q : ℂ) / star (io b) := by
  have q0 : 0 < q := zero_lt_one.trans hq
  rw [Multiset.mem_add, not_or] at c0
  obtain rfl : D = 0 := (localSystem_roots_holds F D 0 (fun z => by
    have : io 0 ∈ (C + D').map io + C'.map (fun b => (q : ℂ) / star (io b)) := e ▸ Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (.inr z))))
    have n : 0 ∉ D' := fun z => (d1 0 z).not_gt (by simpa using q0)
    simp [q0.ne', c0, n] at this) (by simp)).2 1 fun n hn => by simpa [psm] using e2 n hn
  rw [add_zero] at e
  have b0 : 0 ∉ B' := fun z => by simpa [q0.ne] using h2 0 z
  have e3 : B' + C = C' + B := (localSystem_roots_holds F _ _ (by simp [b0, c0]) (by simp [h0, c0])).2 1 fun n hn => by
    have := e1 n hn
    simp only [psm, Multiset.map_add, Multiset.sum_add] at this ⊢
    linear_combination this
  have e4 := congrArg (Multiset.map io) e3
  have e5 := congrArg (Multiset.map fun b => (q : ℂ) / star (io b)) e3
  have e6 : B.map io + D'.map io + B'.map (fun b => (q : ℂ) / star (io b)) = B'.map io + B.map fun b => (q : ℂ) / star (io b) := by
    refine Multiset.ext.2 fun x => ?_
    have a := congrArg (Multiset.count x) e
    have b := congrArg (Multiset.count x) e4
    have c := congrArg (Multiset.count x) e5
    simp only [Multiset.map_add, Multiset.count_add] at a b c ⊢
    omega
  obtain rfl : B' = 0 := Multiset.eq_zero_of_forall_notMem fun b hb => by
    have : (q : ℂ) / star (io b) ∈ B'.map io + B.map fun b => (q : ℂ) / star (io b) := e6 ▸ Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hb))
    rcases Multiset.mem_add.1 this with x | x <;> obtain ⟨c, hc, x⟩ := Multiset.mem_map.1 x
    · have := congrArg norm x
      rw [norm_div, norm_star, h2 b hb, h2 c hc, Complex.norm_real, Real.norm_of_nonneg q0.le, div_self q0.ne'] at this
      exact hq.ne' this
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' (by simpa using q0.ne'), inv_inj, star_inj] at x
      exact (h1 c hc).ne (x ▸ h2 b hb)
  obtain rfl : D' = 0 := by simpa using congrArg Multiset.card e6
  simpa using e6
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
theorem cv (wg : LFunctionRootPoleBounds) (ws : CompleteLFunctionSymmetry) (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (σ : Gal K l r) (S : Finset (P ka K)) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (io : LadicAlgebraicClosure₂ l →+* ℂ) (h : IsPureOffSet σ S A io) :
    ∃ B B', A.IsPartialLFunction₄ (B2.sS S) B B' ∧ (∀ b ∈ B, ‖io b‖ < Nat.card ka) ∧ (∀ b ∈ B', ‖io b‖ = Nat.card ka) ∧
      ((∀ V ∈ S, ∀ s, below s = V.1 → ∀ v, (∀ g, InertAt g s → (σ.ρ g).val.mulVec v = v) → v = 0) → B' = 0 ∧ B.map io = B.map fun b => ((Nat.card ka : ℝ) : ℂ) / star (io b)) := by
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : LadicAlgebraicClosure₂ l) two_pos
  obtain ⟨p, hp⟩ := CharP.exists ka
  obtain ⟨B, B', a, b, c⟩ := wg ka K l sq r hK hl hsq σ S A io h
  refine ⟨B, B', a, b, c, fun z => ?_⟩
  have sS : ∀ V : P ka K, V.1 ∈ B2.sS S ↔ V ∈ S := fun V => ⟨fun ⟨W, x, y⟩ => (Subtype.ext y : W = V) ▸ x, fun x => ⟨V, x, rfl⟩⟩
  obtain ⟨C, C', D, D', y1, y2, y3, -, y4, y5⟩ := ws ka K l sq r hK hl hsq σ S A io h (fun V => if V ∈ S then 0 else A V) fun V => by
    obtain ⟨w, -, hw, g, hg⟩ := frobenius_element_exists p (CharP.char_is_prime ka p) ka K hK V.1 V.2.2
    refine ⟨w, g, hw, hg, ?_⟩
    by_cases v : V ∈ S
    · refine ⟨0, 0, 0, fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨?_, fun hx => ⟨0, by simp [z V v w hw x hx]⟩⟩, by simp, by simp [v]⟩
      rintro ⟨y, rfl⟩ _ _; simp
    · refine ⟨r, 1, _, fun _ _ e => by simpa using e, fun x => ⟨fun _ i hi => by simp [(h.2 V v).1.1 w hw i hi], fun _ => ⟨x, by simp⟩⟩, by rw [mul_one, one_mul], ?_⟩
      simp only [v, if_false]; exact ((h.2 V v).1.2 w hw g hg).symm
  refine ms io (by exact_mod_cast Finite.one_lt_card) a.1 b c (fun n hn => ?_) (fun n hn => ?_) y3 y4 y5
  · rw [← a.2 n hn, ← y1.2 n hn]
    exact finsum_congr fun V => finsum_congr fun v => by simp only [if_neg ((sS V).not.1 v.1)]
  · have : psm (C' + D) n - psm C n = psm C' n - psm C n := by
      rw [← y1.2 n hn, ← y2.2 n hn]
      refine finsum_congr fun V => ?_
      by_cases v : V ∈ S
      · simp [v, psm]
      · simp only [sS, v, Set.mem_empty_iff_false]
    simpa [psm] using this
end PadicSections.G.PurityGeneralLinear.EigenvalueDuality
