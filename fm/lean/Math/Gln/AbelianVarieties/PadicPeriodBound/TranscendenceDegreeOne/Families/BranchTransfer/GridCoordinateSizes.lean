import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.HurwitzSeries

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tf
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
variable {K S ν : Type} [Field K] [CommRing S] [Fintype ν] [DecidableEq ν] (χ : S →+* Matrix ν ν K)
def HasIntegralSize₂ (s : ℝ) (F : S) : Prop := ∀ y x, IsIntegral ℤ (χ F y x) ∧ ∀ σ : K →+* ℂ, card ν * ‖σ (χ F y x)‖ ≤ Real.exp s
variable {χ} {s s' L : ℝ} {F F' : S}
theorem HasIntegralSize₂.mono (h : HasIntegralSize₂ χ s F) (l : s ≤ s') : HasIntegralSize₂ χ s' F := fun y x => ⟨(h y x).1, fun σ => ((h y x).2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem HasIntegralSize₂.mul (h : HasIntegralSize₂ χ s F) (h' : HasIntegralSize₂ χ s' F') : HasIntegralSize₂ χ (s + s') (F * F') := fun y x => by
  rw [map_mul, mul_apply]
  refine ⟨.sum _ fun z _ => (h y z).1.mul (h' z x).1, fun σ => ?_⟩
  have p : (0 : ℝ) < card ν := Nat.cast_pos.2 (card_pos_iff.2 ⟨y⟩)
  refine le_of_mul_le_mul_left ?_ p
  rw [map_sum, ← mul_assoc, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_).trans (nsmul_eq_mul _ _).le
  rw [map_mul, norm_mul, mul_mul_mul_comm]
  exact mul_le_mul ((h y z).2 σ) ((h' z x).2 σ) (by positivity) (by positivity)
theorem HasIntegralSize₂.sum {I : Type} {A : Finset I} {F : I → S} (h : ∀ i ∈ A, HasIntegralSize₂ χ s (F i)) (c : A.card ≤ Real.exp L) : HasIntegralSize₂ χ (L + s) (∑ i ∈ A, F i) := fun y x => by
  rw [map_sum, Matrix.sum_apply]
  refine ⟨.sum _ fun i a => (h i a y x).1, fun σ => ?_⟩
  rw [map_sum, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_card_nsmul _ _ _ fun i a => (h i a y x).2 σ).trans ((nsmul_eq_mul _ _).le.trans (by gcongr))
theorem HasIntegralSize₂.add (h : HasIntegralSize₂ χ s F) (h' : HasIntegralSize₂ χ s F') : HasIntegralSize₂ χ (1 + s) (F + F') := by
  simpa using HasIntegralSize₂.sum (A := Finset.univ) (F := fun b => cond b F F') (L := 1) (fun b _ => by cases b <;> assumption) (by have := Real.add_one_le_exp 1; simp; linarith)
theorem HasIntegralSize₂.prod (o : HasIntegralSize₂ χ L 1) {I : Type} (A : Finset I) {F : I → S} {s : I → ℝ} (h : ∀ i, HasIntegralSize₂ χ (s i) (F i)) : HasIntegralSize₂ χ (L + ∑ i ∈ A, s i) (∏ i ∈ A, F i) := by
  induction A using Finset.induction_on with
  | empty => simpa using o
  | insert i A m ih => rw [Finset.prod_insert m, Finset.sum_insert m, add_left_comm]; exact (h i).mul ih
theorem HasIntegralSize₂.mon (o : HasIntegralSize₂ χ L 1) {I : Type} [Fintype I] {D F : I → S} {s : I → ℝ} {e a : I → ℕ} (h : ∀ i, HasIntegralSize₂ χ (s i) (D i) ∧ HasIntegralSize₂ χ (s i) (D i * F i) ∧ a i ≤ e i) :
    HasIntegralSize₂ χ (L + ∑ i, (2 * L + e i * s i)) ((∏ i, D i ^ e i) * ∏ i, F i ^ a i) := by
  rw [← Finset.prod_mul_distrib]
  refine o.prod _ fun i => ?_
  obtain ⟨d, q⟩ := Nat.exists_eq_add_of_le (h i).2.2
  convert (o.prod (Finset.range (a i)) fun _ => (h i).2.1).mul (o.prod (Finset.range d) fun _ => (h i).1) using 1 <;> simp [q] <;> ring
end
section
variable {n : ℕ} {Ax R : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] {p : Ax → ℕ} {o : Fin n → ℕ}
theorem jetRepresentation_C (F : PS n R) : jetMatrixRepresentation p o (.C F) = (1 : Matrix (ExponentBox₅ p) _ R) ⊗ₖ jm o F := by
  ext y x
  change jm o (Vl.J _ p (.C F) y.1 x.1) y.2 x.2 = _
  rw [J_C]; by_cases h : y.1 = x.1 <;> simp [h, jm, one_apply]
theorem jetRepresentation_X {u} (h : p u = 1) : jetMatrixRepresentation (R := R) p o (.X u) = 0 := (congrArg (blockMatrixHom (jH o) _) (by simpa [h] using J_nil (k := PS n R) (n := p) u)).trans (map_zero _)
variable {K : Type} [Field K] {L s : ℝ} (c : card (ExponentBox₅ p × ExponentBox₅ o) ≤ Real.exp L)
include c
theorem sz_C {F : PS n K} (h : ∀ β : Fin n →₀ ℕ, β.degree ≤ ∑ i, o i → IsIntegral ℤ (F.coeff β) ∧ ∀ σ : K →+* ℂ, ‖σ (F.coeff β)‖ ≤ Real.exp s) :
    HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) (L + s) (.C F) := fun y x => by
  rw [jetRepresentation_C, kronecker_apply, one_apply, jm, MvPowerSeries.coeff_mul_monomial, mul_one]
  split_ifs
  · have := h (mon y.2 - mon x.2) (h_deg _ ▸ Finset.sum_le_sum fun i _ => (Nat.sub_le _ _).trans (y.2 i).2.le)
    rw [one_mul, Real.exp_add]
    exact ⟨this.1, fun σ => mul_le_mul c (this.2 σ) (by positivity) (by positivity)⟩
  all_goals simp [isIntegral_zero, Real.exp_nonneg]
theorem sz_CC {x : K} (h : IsIntegral ℤ x) (b : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp s) : HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) (L + s) (.C (.C x)) := sz_C c fun β _ => by
  rw [MvPowerSeries.coeff_C]; split_ifs; exacts [⟨h, b⟩, by simp [isIntegral_zero, Real.exp_nonneg]]
theorem sz_nat {x : ℕ} (b : x ≤ Real.exp s) : HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) (L + s) x := by
  simpa using sz_CC c (x := (x : K)) (by simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := x)) fun σ => by simpa using b
theorem sz_X (i) : HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) (L + 0) (.C (.X i)) := sz_C c fun β _ => by
  rw [MvPowerSeries.coeff_X]; split_ifs <;> simp [isIntegral_zero, isIntegral_one]
theorem sz_pt (l : 1 ≤ L) {y : Fin n → K} {d₀ h t : ℕ} {d : 𝓞 K} {b : MvPolynomial (Fin n) (𝓞 K)} {w : PS n K} (d0 : d₀ ≤ Real.exp L) (t0 : t ≤ Real.exp L)
    (h0 : ((h + 1) ^ n : ℕ) ≤ Real.exp L) (y0 : ∀ i, IsIntegral ℤ (d₀ * y i) ∧ ∀ σ : K →+* ℂ, ‖σ (d₀ * y i)‖ ≤ Real.exp L) :
    (∀ i, HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) (4 * L) (d₀ * .C (.C (y i) + .X i))) ∧ ((d : K) • w = b.eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) (fun i => .C (y i) + .X i) ∧ b.totalDegree ≤ h ∧
      (∀ x ∈ insert d (Set.range b.coeff), ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) → ∀ u, p u = 1 → ∀ D : Aj Ax n K, D = .C (.C ((d : K) * ∏ _ : Fin n, d₀ ^ h)) →
      HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) ((4 * n + 5) * (h + 1) * L) D ∧ HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) ((4 * n + 5) * (h + 1) * L) (D * (.C (w + t) + .X u))) := by
  have a : ∀ i, HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) (4 * L) (d₀ * .C (.C (y i) + .X i)) := fun i => by
    have := (((sz_CC c (y0 i).1 (y0 i).2).mono (by linarith)).add ((sz_nat c d0).mul (sz_X c i))).mono (s' := 4 * L) (by linarith)
    simpa [mul_add] using this
  refine ⟨a, fun ⟨e, g, z⟩ u q D hD => ?_⟩
  have o1 : HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) L 1 := by simpa using sz_nat (K := K) c (x := 1) (s := 0) (by simp)
  have k := fun (x : 𝓞 K) m (μ : Fin n → ℕ) (f : ∀ i, μ i ≤ h) => (sz_CC c x.2 (z x m)).mul
    (o1.mon (e := fun _ => h) fun i => ⟨(sz_nat c d0).mono (by linarith), a i, f i⟩)
  simp only [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul] at k
  have kD := k d (.inl rfl) 0 fun _ => Nat.zero_le _
  have hn : (0 : ℝ) ≤ n * L := by positivity
  have hh : (h : ℝ) ≤ h * L := le_mul_of_one_le_right h.cast_nonneg l
  have h0' : (0 : ℝ) ≤ h := h.cast_nonneg
  have hD' : D = .C (.C (d : K)) * ∏ _ : Fin n, (d₀ : Aj Ax n K) ^ h := by simp [hD]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at kD
  replace kD : HasIntegralSize₂ (jetMatrixRepresentation (R := K) p o) _ D := hD' ▸ kD
  refine ⟨kD.mono (by linarith), fun y' x => ?_⟩
  have f : ∀ μ ∈ b.support, ∀ i, μ i ≤ h := fun μ m i => (MvPolynomial.monomial_le_degreeOf i m).trans ((b.degreeOf_le_totalDegree i).trans g)
  have := (((HasIntegralSize₂.sum (fun μ m => k (b.coeff μ) (.inr ⟨μ, rfl⟩) μ (f μ m)) (le_trans (Nat.cast_le.2 ?_) h0)).mono (by linarith)).add (kD.mul (sz_nat c t0))).mono
    (s' := (4 * n + 5) * (h + 1) * L) (by linarith) y' x
  · rw [mul_add, map_add, map_mul _ D (.X u), jetRepresentation_X q, Matrix.mul_zero, add_zero, map_add, mul_add, map_natCast]
    rw [MvPolynomial.eval₂_eq', MvPowerSeries.smul_eq_C_mul] at e
    have e' := congrArg (fun F => (∏ _ : Fin n, (d₀ : Aj Ax n K) ^ h) * MvPolynomial.C F) e
    simp only [map_mul, map_sum, map_prod, map_pow, Finset.mul_sum] at e'
    rwa [show D * .C w = _ from (by rw [hD']; ring : _ = _).trans (e'.trans (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _))]
  · simpa using Finset.card_le_card_of_injOn (t := piFinset fun _ : Fin n => Finset.range (h + 1)) (fun μ : Fin n →₀ ℕ => ⇑μ)
      (fun μ m => by simpa [Nat.lt_succ_iff] using f μ m) fun _ _ _ _ a => DFunLike.coe_injective a
end

end TranscendenceDegreeOne.E.Tf
