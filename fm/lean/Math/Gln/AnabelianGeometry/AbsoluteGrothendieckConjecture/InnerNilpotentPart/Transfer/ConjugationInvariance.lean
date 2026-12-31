import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntegralEntries

namespace AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {V : Subgroup F}

theorem cj_mem_hm_of_normal (hV : V.Normal) (q : F) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) : cj p hV q φ ∈ HomsKillingCusps p V := by
  refine ⟨⟨hφ.1.1.comp (Continuous.subtype_mk (by fun_prop) _), fun u v => ?_⟩, fun r hr => ?_⟩
  · unfold cj
    rw [← hφ.1.2]
    congr 1
    ext
    simp [mul_assoc]
  · exact hφ.2 _ (by simpa using ClosedNormalSubgroupData.nrm.conj_mem (r : F) hr q⁻¹)

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem cj_mul_eq_cj_cj₂ (hV : V.Normal) (q q' : F) (φ : V → ℂ_[p]) :
    cj p hV (q * q') φ = cj p hV q (cj p hV q' φ) := by
  funext v
  unfold cj
  congr 1
  ext
  simp [mul_assoc]

omit [IsTopologicalGroup F] in
theorem cj_eq_self_of_mem₂ (hV : V.Normal) {q : F} (hq : q ∈ V) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) : cj p hV q φ = φ := by
  funext v
  have e1 := hφ.1.2 ⟨q, hq⟩ (⟨q, hq⟩⁻¹ * v * ⟨q, hq⟩)
  rw [← mul_assoc, mul_inv_cancel_left, hφ.1.2] at e1
  have e2 : cj p hV q φ v = φ (⟨q, hq⟩⁻¹ * v * ⟨q, hq⟩) := rfl
  rw [e2]
  linear_combination -e1

omit [IsTopologicalGroup F] in
theorem smul_mem_hm (a : ℂ_[p]) {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) : a • φ ∈ HomsKillingCusps p V :=
  ⟨⟨hφ.1.1.const_smul a, fun u v => by simp [hφ.1.2, mul_add]⟩, fun r hr => by simp [hφ.2 r hr]⟩

omit [IsTopologicalGroup F] in
theorem padicIntToComplexPadic_comp_mem_hm {l : F → ℤ_[p]} (hl : IsHom p V l) (h0 : KillsInterCuspSubgroup V fun v : V => l v) :
    (fun v : V => padicIntToComplexPadic p (l v)) ∈ HomsKillingCusps p V :=
  ⟨⟨(rankOneBaseCp p).ι_cont.comp (continuousOn_iff_continuous_domRestrict.1 hl.1), fun u v => by
    simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, map_add]⟩, fun r hr => by
      have := h0 r hr
      simp only at this
      simp only [this, map_zero]⟩

variable {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {g : ℕ} {α β : Fin g → V}

theorem form_conj_eq_mul_form_conj (hV : V.Normal) (hS : IsSurfaceGroupQuotient p ρ V g α β) (q : F) {φ ψ φ0 ψ0 : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V)
    (hψ : ψ ∈ HomsKillingCusps p V) (hφ0 : φ0 ∈ HomsKillingCusps p V) (hψ0 : ψ0 ∈ HomsKillingCusps p V) (h1 : om p α β φ0 ψ0 = 1) :
    om p α β (cj p hV q φ) (cj p hV q ψ) = om p α β φ ψ * om p α β (cj p hV q φ0) (cj p hV q ψ0) := by
  have hsm : ∀ (a : ℂ_[p]) (x y : V → ℂ_[p]), om p α β (a • x) y = a * om p α β x y := fun a x y => by
    simp only [om, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hh : ∀ i : Fin 2, ![φ, (-om p α β φ ψ) • φ0] i ∈ HomsKillingCusps p V ∧ ![ψ, ψ0] i ∈ HomsKillingCusps p V := by
    intro i
    fin_cases i
    · exact ⟨hφ, hψ⟩
    · exact ⟨smul_mem_hm _ hφ0, hψ0⟩
  obtain ⟨f, hf, hK, -⟩ := hS.int 2 _ _ hh (by simp [Fin.sum_univ_two, hsm, h1, -neg_smul])
  have hf2 : (fun y => f (q⁻¹ * y * q)) ∈ AdjointOperator.quotientPolynomialFunctions p V 3 :=
    AdjointOperator.ad_lt hV (AdjointOperator.mul_right_mem_quotientPolynomialFunctions (f := f) ⟨hf.1, hK⟩ q) q⁻¹
  have := hS.nec 2 (fun i => cj p hV q (![φ, (-om p α β φ ψ) • φ0] i)) (fun i => cj p hV q (![ψ, ψ0] i))
    (fun y => f (q⁻¹ * y * q)) (fun i => ⟨cj_mem_hm_of_normal hV q (hh i).1, cj_mem_hm_of_normal hV q (hh i).2⟩)
    ⟨hf2.1, by simpa using hf.2.1, fun u v => by
      have e := hf.2.2 ⟨q⁻¹ * u * q, by simpa using hV.conj_mem u u.2 q⁻¹⟩
        ⟨q⁻¹ * v * q, by simpa using hV.conj_mem v v.2 q⁻¹⟩
      refine Eq.trans ?_ e
      simp [mul_assoc]⟩ hf2.2
  rw [Fin.sum_univ_two] at this
  have e : om p α β (cj p hV q φ) (cj p hV q ψ) +
      om p α β ((-om p α β φ ψ) • cj p hV q φ0) (cj p hV q ψ0) = 0 := this
  rw [hsm] at e
  linear_combination e

theorem form_conj_invariant (hp : p ≠ 2) (hV : V.Normal) (hS : IsSurfaceGroupQuotient p ρ V g α β) (k : ℕ) (q : F) (hq : q ^ p ^ k ∈ V)
    {φ ψ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) (hψ : ψ ∈ HomsKillingCusps p V) :
    om p α β (cj p hV q φ) (cj p hV q ψ) = om p α β φ ψ := by
  classical
  rcases g with _ | g
  · simp [om]
  obtain ⟨l, hl, hlK, hle⟩ := hS.ex (Pi.single 0 1) 0
  obtain ⟨m, hm, hmK, hme⟩ := hS.ex 0 (Pi.single 0 1)
  have h0 := padicIntToComplexPadic_comp_mem_hm hl hlK
  have h0' := padicIntToComplexPadic_comp_mem_hm hm hmK
  have h1 : om p α β (fun v : V => padicIntToComplexPadic p (l v)) (fun v : V => padicIntToComplexPadic p (m v)) = 1 := by
    simp [om, hle, hme, Fin.sum_univ_succ]
  set s := om p α β (cj p hV q fun v : V => padicIntToComplexPadic p (l v)) (cj p hV q fun v : V => padicIntToComplexPadic p (m v)) with hs
  have hn : ∀ n : ℕ, om p α β (cj p hV (q ^ n) fun v : V => padicIntToComplexPadic p (l v))
      (cj p hV (q ^ n) fun v : V => padicIntToComplexPadic p (m v)) = s ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, cj_eq_self_of_mem₂ hV V.one_mem h0, cj_eq_self_of_mem₂ hV V.one_mem h0', h1, pow_zero]
    | succ n ih =>
      rw [pow_succ', cj_mul_eq_cj_cj₂, cj_mul_eq_cj_cj₂, form_conj_eq_mul_form_conj hV hS q (cj_mem_hm_of_normal hV _ h0) (cj_mem_hm_of_normal hV _ h0') h0 h0' h1,
        ih, pow_succ]
  have hs1 := hn (p ^ k)
  rw [cj_eq_self_of_mem₂ hV hq h0, cj_eq_self_of_mem₂ hV hq h0', h1] at hs1
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], padicIntToComplexPadic p z = s :=
    ⟨∑ i, (l (q⁻¹ * α i * q) * m (q⁻¹ * β i * q) - l (q⁻¹ * β i * q) * m (q⁻¹ * α i * q)), by
      simp only [hs, om, cj, map_sum, map_sub, map_mul]⟩
  have hz1 : z = 1 := padicInt_eq_one_of_pow_prime_pow_eq_one p hp k z (SenOperatorExistence.padicIntToComplexPadic_injective₂ p (by
    simp only [map_pow, map_one]
    rw [show (rankOneBaseCp p).ι z = s from hz, hs1]))
  rw [form_conj_eq_mul_form_conj hV hS q hφ hψ h0 h0' h1, ← hs, ← hz, hz1]
  simp
end
end AbsoluteGrothendieck.InnerNilpotentPart.TransferCorestriction
