import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.FormEvaluation

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}

theorem exists_point_off_hyperplanes (G : GaussField₂ p g) {δ : ℕ} (Y : Fin δ → Fin n → G.CC) (hY : ∀ i, Y i ≠ 0) :
    ∃ w0 : Fin n → ℂ_[p], ∀ i, ∑ j, Y i j * algebraMap ℂ_[p] G.CC (w0 j) ≠ 0 := by
  obtain ⟨a, -, ha⟩ := exists_integral_point_norm_sum_eq_norm G.io G.io_norm Y
  refine ⟨a, fun i h => hY i ?_⟩
  have h1 := ha i
  have h2 : ∑ k, G.io (a k) * Y i k = ∑ j, Y i j * algebraMap ℂ_[p] G.CC (a j) :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h2, h, norm_zero] at h1
  exact norm_eq_zero.mp h1.symm

def linearSystemPolynomials (w : Fin g → Fin n → ℂ_[p]) : Fin n → MvPolynomial (Fin g) ℂ_[p] :=
  fun i => ∑ k, X k * C (w k i)

theorem aeval_linearSystemPolynomials {A : Type} [CommRing A] [Algebra ℂ_[p] A] (w : Fin g → Fin n → ℂ_[p]) (x : Fin g → A)
    (i : Fin n) : aeval x (linearSystemPolynomials w i) = ∑ k, x k * algebraMap ℂ_[p] A (w k i) := by
  simp [linearSystemPolynomials]

theorem exists_chAt_linear_combination_ne_zero (G : GaussField₂ p g) {δ : ℕ} (Ch : BigradedPolynomial p n) (w : Fin g → Fin n → ℂ_[p]) (c : G.CC)
    (Y : Fin δ → Fin n → G.CC)
    (hcy : polynomialInSecondVariables p Ch (fun i => ∑ j, G.θ j * algebraMap ℂ_[p] G.CC (w j i)) = linProd c Y)
    (hc : c ≠ 0) (hY : ∀ i, Y i ≠ 0) :
    ∃ b : Fin g → ℂ_[p], polynomialInSecondVariables p Ch (fun i => ∑ k, b k * w k i) ≠ 0 := by
  classical
  obtain ⟨w0, hw0⟩ := exists_point_off_hyperplanes G Y hY
  set P : MvPolynomial (Fin g) ℂ_[p] := bind₁ (Sum.elim (linearSystemPolynomials w) fun j => C (w0 j)) Ch with hP
  have hev : ∀ {A : Type} [CommRing A] [Algebra ℂ_[p] A] (x : Fin g → A), aeval x P =
      aeval (Sum.elim (fun i => ∑ k, x k * algebraMap ℂ_[p] A (w k i))
        fun j => algebraMap ℂ_[p] A (w0 j)) Ch := by
    intro A _ _ x
    rw [hP, aeval_bind₁]
    refine congrArg (fun f => aeval f Ch) (funext fun z => ?_)
    cases z with
    | inl i => simp only [Sum.elim_inl]; exact aeval_linearSystemPolynomials w x i
    | inr j => simp
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := hev G.θ
    rw [h0, map_zero, ← eval_chAt, hcy, eval_linProd] at h1
    refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => hw0 i) h1.symm
  obtain ⟨b, hb⟩ : ∃ b : Fin g → ℂ_[p], eval b P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  refine ⟨b, fun h0 => hb ?_⟩
  change aeval b P = 0
  rw [hev b]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [← eval_chAt, h0, map_zero]

theorem ap_ne_zero_of_supp (hpts : ChowFormHyperplanePoints p) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] {δ : ℕ}
    {Ch : BigradedPolynomial p n} (hF : SplitsOnHyperplanes p Ω δ Ch) (w : Fin g → Fin n → ℂ_[p])
    (hbp : ∀ y : Fin n → ℂ_[p], Supp p Ch y → (∀ j, ap p (w j) y = 0) → y = 0)
    (b : Fin g → ℂ_[p]) (hb : polynomialInSecondVariables p Ch (fun i => ∑ k, b k * w k i) ≠ 0)
    (y : Fin n → Ω) (hy0 : y ≠ 0) (hy : Supp p Ch y) : (fun k => ap p (w k) y) ≠ 0 := by
  intro hw
  have hw' : ∀ k, ap p (w k) y = 0 := fun k => congrFun hw k
  obtain ⟨-, hiff, hpt⟩ := (hpts Ω n δ Ch hF).2.2.2 ℂ_[p] (Algebra.ofId ℂ_[p] Ω)
  have hon : ∑ j, (Algebra.ofId ℂ_[p] Ω) ((fun i => ∑ k, b k * w k i) j) * y j = 0 := by
    simp only [Algebra.ofId_apply, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hw' k
    simp only [ap] at this
    calc ∑ x, algebraMap ℂ_[p] Ω (b k) * algebraMap ℂ_[p] Ω (w k x) * y x
        = algebraMap ℂ_[p] Ω (b k) * ∑ i, algebraMap ℂ_[p] Ω (w k i) * y i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, mul_zero]
  obtain ⟨la, y0, hy'⟩ := hpt _ y hb hon hy
  have hla : la ≠ 0 := by
    rintro rfl; exact hy0 (by rw [hy', zero_smul])
  have hs0 : Supp p Ch y0 := (hiff y0).mpr (supp_of_supp_smul (la := la) (hy' ▸ hy))
  have hz : y0 = 0 := by
    refine hbp y0 hs0 fun k => ?_
    have h1 := hw' k
    rw [hy', ap_smul_right] at h1
    have h2 : ap p (w k) (fun i => (Algebra.ofId ℂ_[p] Ω) (y0 i)) = algebraMap ℂ_[p] Ω (ap p (w k) y0) :=
      ap_algebraMap (w k) y0
    rw [h2] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hla
    · exact (map_eq_zero_iff _ (algebraMap ℂ_[p] Ω).injective).mp h
  apply hy0
  rw [hy', hz]
  funext i; simp

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
