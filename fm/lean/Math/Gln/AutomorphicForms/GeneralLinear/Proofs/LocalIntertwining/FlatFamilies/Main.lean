import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.FlatFamilies.ExponentsUnderElementary
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.RootElementMembership

open NumberField IsDedekindDomain Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.LocalIntertwining GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (norm_ex unramifiedCharacter_eq_getD_zpow)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ}

theorem lp_mono (c : ℂ) (β₀ : Fin n → ℂ) (h0 : β₀ ∈ Tor n) (l : Fin n → ℤ) : LPf fun β : Fin n → ℂ => c * ∏ i, (β i / β₀ i) ^ l i := by
  set N : ℕ := ∑ i, (l i).natAbs with hN
  have hl : ∀ i, 0 ≤ l i + N := fun i => by
    have : (l i).natAbs ≤ N := Finset.single_le_sum (f := fun i => (l i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨MvPolynomial.C (c * ∏ i, (β₀ i) ^ (-l i)) * ∏ i, MvPolynomial.X i ^ (l i + N).toNat, N, fun β hβ => ?_⟩
  rw [map_mul, MvPolynomial.eval_C, map_prod, ← Finset.prod_pow, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, MvPolynomial.eval_X, ← zpow_natCast (β i) (l i + N).toNat, Int.toNat_of_nonneg (hl i), zpow_add₀ (hβ i), zpow_natCast, div_zpow,
    _root_.zpow_neg, div_eq_mul_inv]
  ring

theorem getD_fn (β : Fin n → ℂ) (i : Fin n) : (List.ofFn β).getD i.val 1 = β i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem two (a b : Fin n) (h : b ≠ a) (φ : Fin n → ℂ) : ∏ i, φ i = φ a * (φ b * ∏ i ∈ (Finset.univ.erase a).erase b, φ i) := by
  rw [Finset.mul_prod_erase _ φ (Finset.mem_erase.2 ⟨h, Finset.mem_univ b⟩), Finset.mul_prod_erase _ φ (Finset.mem_univ a)]

theorem core (I : In k v n ϖ) (t : v.adicCompletion k) (β₀ : Fin n → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (h0 : β₀ ∈ Tor n) (hF : IsInducedOfLevel v (List.ofFn β₀) t F) :
    ∃ f, IsLaurentInducedFamily v t f ∧ f β₀ = F ∧ (∀ β, ∀ κ ∈ KO v n, f β κ = F κ) ∧ ∀ a b : Fin n, a.val + 1 = b.val → (∀ z g, F (lI a.val z * g) = F g) → ∀ β ∈ Tor n,
      β a * β₀ b = β b * β₀ a → ∀ z g, f β (lI a.val z * g) = f β g := by
  refine ⟨fun β g => F g * ∏ i, (β i / β₀ i) ^ lw ϖ g i, ⟨fun β hβ => ⟨fun y τ g hy => ?_, fun κ hκ g => ?_⟩, fun g => lp_mono _ β₀ h0 _⟩, ?_, fun β κ hκ => ?_,
    fun a b hab hl β hβ hab' z g => ?_⟩
  · choose m hm using fun i => norm_ex (v := v) I.bs (τ i).ne_zero
    have hρ : ∀ i, β i / β₀ i ≠ 0 := fun i => div_ne_zero (hβ i) (h0 i)
    have e1 : ∀ i, lw ϖ (y * dg τ * g) i = -m i + lw ϖ g i := fun i => lw_uni_mul_dg_mul I hy τ g i (-m i) (by rw [neg_neg, hm])
    show F (y * dg τ * g) * _ = _ * (F g * _)
    rw [hF.1 y τ g hy]
    simp only [e1, unramifiedCharacter_eq_getD_zpow _ _ _ _ (hm _), getD_fn, zpow_add₀ (hρ _), Finset.prod_mul_distrib]
    have e2 : ∏ i, β i ^ (-m i) = (∏ i, β₀ i ^ (-m i)) * ∏ i, (β i / β₀ i) ^ (-m i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ (h0 i))]
    rw [e2]; ring
  · show F (g * κ) * ∏ i, (β i / β₀ i) ^ lw ϖ (g * κ) i = F g * _
    have := hF.2 κ hκ g
    rw [MonoidHom.id_apply] at this
    rw [this, lw_mul_of_mem_KO I g hκ.1]
  · funext g
    simp [div_self (h0 _)]
  · simp [iwasawaExponent_eq_zero_of_mem_integralGL I hκ]
  · have h : b ≠ a := fun e => by rw [e] at hab; omega
    obtain ⟨k1, k2⟩ := lw_lI_mul_eq_and_add_eq I a b hab z g
    have hρ : β a / β₀ a = β b / β₀ b := by rw [div_eq_div_iff (h0 a) (h0 b)]; exact hab'
    have hρ0 : β b / β₀ b ≠ 0 := div_ne_zero (hβ b) (h0 b)
    have key : ∏ i, (β i / β₀ i) ^ lw ϖ (lI a.val z * g) i = ∏ i, (β i / β₀ i) ^ lw ϖ g i := by
      rw [two a b h, two a b h, hρ, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hρ0, ← zpow_add₀ hρ0, k2]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [k1 i (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Finset.mem_erase.1 hi).1]
    show F (lI a.val z * g) * _ = F g * _
    rw [hl, key]

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu →
    LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → TwistsAndConjugates.UniformiserAndDetCompatibility → LocalIntertwining.ExistsFlatFamily := by
  intro hb _ hm _ _ _ hc _ hq _ _ _ _ _ _ _ _ _ hi hp k _ _ v n t β₀ F _ _ h0 hF
  obtain ⟨ϖ, hϖ⟩ := (hp k n v).1
  exact core ⟨hb k, hc k n, hm _ n, (hq k).1 v, hϖ, hi k v n ϖ hϖ⟩ t β₀ F h0 hF

end GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
