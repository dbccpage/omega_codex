import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.SeparationOnLines
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0
  Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem continuous_addHom_toV_eq_sum {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (a : Fin h → ℤ_[p]) :
    f (toV p a) = ∑ i, GaussFieldAbelConverse.zc p (a i) * f (Pi.single i 1) := AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single f hf _

theorem continuous_addHom_toV_smul {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    f (toV p (t • a)) = GaussFieldAbelConverse.zc p t * f (toV p a) := by
  rw [continuous_addHom_toV_eq_sum f hf, continuous_addHom_toV_eq_sum f hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

theorem zc_cyclotomicCharacter_ne_zero (σ : padicInertiaSubgroup p) : GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) ≠ 0 :=
  ((inertiaCyclotomicChar p σ).isUnit.map (GaussFieldAbelConverse.zc p)).ne_zero

theorem smul_form_toV_eq_of_weight_one (hHT : openActionHodgeTateData p d e act c up) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) {x : Fin (d + 1 + e) → ℤ_[p]}
    (hx : act σ (toV p x) = toV p (inertiaCyclotomicCharVal p σ • x)) (j : Fin (d + 1)) : σ • c j (toV p x) = c j (toV p x) := by
  have h1 := hHT.2.2.2.2.2.1 σ hσ j (toV p x)
  rw [hx, continuous_addHom_toV_smul _ (hHT.2.2.1 j), GaussFieldAbelConverse.Ch.rankOneBaseCp_iota] at h1
  exact (mul_left_cancel₀ (zc_cyclotomicCharacter_ne_zero σ) h1).symm

theorem up_toV_eq_zero_of_weight_one (hp3 : 3 ≤ p) (hHT : openActionHodgeTateData p d e act c up) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hG : H ≤ act.G) {x : Fin (d + 1 + e) → ℤ_[p]}
    (hx : ∀ σ ∈ H, act σ (toV p x) = toV p (inertiaCyclotomicCharVal p σ • x)) (l : Fin e) : up l (toV p x) = 0 := by
  refine GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant hp3 H hH (m := -1) (by norm_num) _ fun σ hσ => ?_
  have h1 := hHT.2.2.2.2.2.2.1 σ (hG hσ) l (toV p x)
  rw [hx σ hσ, continuous_addHom_toV_smul _ (hHT.2.2.2.1 l)] at h1
  rw [← h1, ← mul_assoc, ← map_mul, _root_.zpow_neg_one]
  change GaussFieldAbelConverse.zc p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) * (inertiaCyclotomicChar p σ : ℤ_[p])) * _ = _
  rw [Units.inv_mul, map_one, one_mul]

theorem exists_combination_forms_eq_dotProduct (hHT : openActionHodgeTateData p d e act c up) (l : Fin (d + 1 + e) → ℤ_[p]) : ∃ la : Fin (d + 1) → ℂ_[p],
    ∀ x : Fin (d + 1 + e) → ℤ_[p], (∀ k, up k (toV p x) = 0) → ∑ j, la j * c j (toV p x) = GaussFieldAbelConverse.zc p (l ⬝ᵥ x) := by
  set μ := (linearFormMatrixInv c up).mulVec (fun i => GaussFieldAbelConverse.zc p (l i)) with hμ
  have hMN : (linearFormMatrix c up).mulVec μ = fun i => GaussFieldAbelConverse.zc p (l i) := by
    rw [hμ, Matrix.mulVec_mulVec, linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.one_mulVec]
  refine ⟨fun j => μ (Fin.castAdd e j), fun x hx => ?_⟩
  have h1 : ∑ k, μ k * appendedLinearForms c up k (toV p x) = GaussFieldAbelConverse.zc p (l ⬝ᵥ x) := by
    have hF : ∀ k, appendedLinearForms c up k (toV p x) = ∑ i, GaussFieldAbelConverse.zc p (x i) * linearFormMatrix c up i k := fun k =>
      continuous_addHom_toV_eq_sum _ (continuous_appendedLinearForms hHT k) x
    simp_rw [hF, Finset.mul_sum]
    rw [Finset.sum_comm, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrFun hMN i
    rw [Matrix.mulVec, dotProduct] at this
    rw [map_mul, ← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← h1, Fin.sum_univ_add (a := d + 1) (b := e)]
  simp only [appendedLinearForms, Fin.append_left, Fin.append_right, hx, mul_zero, Finset.sum_const_zero, add_zero]

theorem addChar_eq_prod_pow_toZModPow {CC : Type} [Field CC] {h n : ℕ} (ψ : AddChar (Fin h → ℤ_[p]) CC) (hn : ∀ a, ψ a ^ p ^ n = 1)
    (a : Fin h → ℤ_[p]) : ψ a = ∏ i, ψ (Pi.single i 1) ^ (PadicInt.toZModPow n (a i)).val := by
  have hs : ∀ (s : Finset (Fin h)) (f : Fin h → Fin h → ℤ_[p]), ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  conv_lhs => rw [← Finset.univ_sum_single a, hs]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨e, h1, h2, h3⟩ := Hv.exists_addChar_padicInt_of_pow_eq_one (hn (Pi.single i 1))
  rw [← h2]
  exact Hv.addChar_padicInt_ext_of_pow_eq_one (e := ψ.compAddMonoidHom (AddMonoidHom.single (fun _ => ℤ_[p]) i)) (fun t => hn _) h1
    h3.symm (a i)

theorem exists_preimage_of_pow_eq_one₂ {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) {y : CC} {m : ℕ} (hm : 0 < m) (hy : y ^ m = 1) :
    ∃ a, io a = y := by
  have h1 := IsAlgClosed.splits (Polynomial.X ^ m - Polynomial.C (1 : ℂ_[p]))
  exact h1.mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero hm 1) (i := io) (by simp [hy])
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
