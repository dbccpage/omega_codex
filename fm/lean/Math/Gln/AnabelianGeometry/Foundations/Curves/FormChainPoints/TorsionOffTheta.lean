import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

namespace PadicSections.G.FixedPointSums

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem fixedOver_sub (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X - Y) := fun σ hσ => by rw [smul_sub, hX σ hσ, hY σ hσ]

theorem fixedOver_sum₂ (T : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {n : ℕ} (B : Fin n → T.M)
    (hB : ∀ i, T.IsFixedOverSubfield L (B i)) : T.IsFixedOverSubfield L (∑ i, B i) := fun σ hσ => by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => hB i σ hσ

theorem newX (hS0a : S0a) (hDl : CurveBaseChangeStatement) {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hOK : T.IsThetaVariety p k h)
    (hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω)) (A₀ z : T.M) (hA : T.IsFixedOverSubfield (k0 K k Ω) A₀) (hz : T.IsFixedOverSubfield (k0 K k Ω) z)
    (hz0 : T.ϑ z = 0) (r : ℕ) (x : Fin r → T.M) (hx : ∀ j, T.IsFixedOverSubfield (k0 K k Ω) (x j)) :
    ∃ X, T.IsFixedOverSubfield (k0 K k Ω) X ∧ (∃ m : ℕ, ¬ p ∣ m ∧ X ∈ T.TorsionPreimageSubgroup m) ∧ T.ϑ (X + A₀) ≠ 0 ∧
      ∀ j, X - x j ∉ T.Λ := by
  set k₀ := k0 K k Ω
  let B : Fin (r + 2) → T.M := Fin.cons A₀ (Fin.cons A₀ (fun j => z - x j))
  have hB : ∀ i, T.IsFixedOverSubfield k₀ (B i) := by
    intro i
    refine Fin.cases hA (fun i => Fin.cases hA (fun j => fixedOver_sub T hz (hx j)) i) i
  have hS := hS0a p K k Ω hp hU h T hOK k₀ hcl
  have hf : T.ThetaTranslateProduct B ∈ T.Sec k₀ (r + 2) (∑ i, B i) := hS.1 (r + 2) B (by omega) hB
  obtain ⟨A, -, hA'⟩ := hOK.o11 (insert A₀ (Finset.univ.image fun j => z - x j)) {1}
    (by
      intro n hn hd
      rw [Finset.mem_singleton] at hn
      subst hn
      have := Int.eq_one_of_dvd_one (by positivity) hd
      exact hp.one_lt.ne' (by exact_mod_cast this))
  have hf0 : T.ThetaTranslateProduct B ≠ 0 := by
    intro h0
    have := congrFun h0 A
    simp only [ThetaVarietyData.ThetaTranslateProduct, Pi.zero_apply] at this
    rw [Finset.prod_eq_zero_iff] at this
    obtain ⟨i, -, hi⟩ := this
    revert hi
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · have := hA' A₀ (Finset.mem_insert_self _ _) 1 (Finset.mem_singleton_self _)
      simpa [B, add_comm] using this
    · have := hA' A₀ (Finset.mem_insert_self _ _) 1 (Finset.mem_singleton_self _)
      simpa [B, add_comm] using this
    · have := hA' (z - x j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        1 (Finset.mem_singleton_self _)
      simpa [B, add_comm] using this
  set jj := p * (r + 2) + 1 with hjj
  have hpj : ¬ p ∣ jj := by
    intro hd
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (r + 2))).1 hd
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hj2 : r + 2 + 2 ≤ jj ^ 2 := by
    have h2 : 2 ≤ p := hp.two_le
    have : r + 4 ≤ jj := by rw [hjj]; nlinarith
    nlinarith
  obtain ⟨X, hXT, hXfx, hfX⟩ := hDl p K k Ω hp hU h T hOK k₀ (r + 2) (∑ i, B i) (T.ThetaTranslateProduct B) hcl
    (by omega) (fixedOver_sum₂ T B hB) hf hf0 jj hpj hj2
  have hfac : ∀ i, T.ϑ (X + B i) ≠ 0 := by
    intro i h0
    apply hfX
    simp only [ThetaVarietyData.ThetaTranslateProduct]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  refine ⟨X, hXfx, ⟨jj ^ 2, fun hd => hpj (hp.dvd_of_dvd_pow hd), hXT⟩, ?_, ?_⟩
  · simpa [B] using hfac 0
  · intro j hj
    have := hfac (Fin.succ (Fin.succ j))
    apply this
    have e : X + B (Fin.succ (Fin.succ j)) = z + (X - x j) := by
      simp only [B, Fin.cons_succ]; abel
    rw [e, hOK.o1 z ⟨_, hj⟩, hz0, mul_zero]

end PadicSections.G.FixedPointSums
