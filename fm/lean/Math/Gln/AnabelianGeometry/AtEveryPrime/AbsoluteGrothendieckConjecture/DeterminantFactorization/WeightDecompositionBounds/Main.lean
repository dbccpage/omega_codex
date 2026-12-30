import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.WeightOneBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.TransferSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements


namespace AbsoluteGrothendieck.DeterminantFactorization.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hi_main_atEveryPrime : WeightOneFixedVectorAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG hW
  classical
  obtain ⟨c, hc⟩ := hi_th_atEveryPrime hG hW
  refine ⟨c, fun k V S hV hS Ω _ _ _ Y h0 hfix C hC l φ hl hφ => ?_⟩
  obtain ⟨hVo, hth⟩ := hc k V hV
  have add := fun (l : F → ℤ_[p]) (hl : AbH p ρ ⊤ l) (a b : F) =>
    hl.1.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _)
  have inv := fun (l : F → ℤ_[p]) (hl : AbH p ρ ⊤ l) (a : F) => AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl.1 (Subgroup.mem_top a)
  haveI : V.Normal := ⟨fun v hv g => (hV _).2 fun l hl => by
    rw [add l hl, add l hl, inv l hl, add_neg_cancel_comm]
    exact (hV v).1 hv l hl⟩
  have hC0 : 0 ≤ C := by
    simpa using hC 0 0 ⟨⟨continuousOn_const, fun _ _ _ _ => by simp⟩, fun _ _ => rfl⟩ fun u => by simp [padicIntToComplexPadic]
  have key : ∀ m : ContinuousPadicComplexHoms p V, (∀ v, ‖(m : V → ℂ_[p]) v‖ ≤ 1) → ‖Y m‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C := fun m hm => by
    obtain ⟨φ1, h1, h2, h3⟩ := hth m m.2 1 hm
    have sub : ∀ w, Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V w) ≤ ContinuousPadicComplexHoms p V := fun w =>
      Submodule.span_le.2 fun ψ ⟨_, _, _, h⟩ => h.1
    have z : ∀ ψ (hψ : ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 0)), Y ⟨ψ, sub 0 hψ⟩ = 0 := fun ψ hψ => by
      induction hψ using Submodule.span_induction with
      | mem ψ h => exact h0 _ h
      | zero => exact map_zero Y
      | add a b ha hb iha ihb => exact (map_add Y ⟨a, sub 0 ha⟩ ⟨b, sub 0 hb⟩).trans (by rw [iha, ihb, add_zero])
      | smul r a ha ih => exact (map_smul Y r ⟨a, sub 0 ha⟩).trans (by rw [ih, smul_zero])
    have e1 : Y m = Y ⟨φ1, sub 1 h1⟩ := by
      rw [← sub_eq_zero, ← map_sub]
      exact z _ h2
    obtain ⟨r, L, d, hL, hd⟩ := hi_sat_atEveryPrime hG hVo φ1 h1 _ h3
    have ιc : Continuous (padicIntToComplexPadic p) := (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι
      (AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p)).continuous
    let ψ : Fin r → ContinuousPadicComplexHoms p V := fun j => ⟨fun v => padicIntToComplexPadic p (L j v), ιc.comp (hL j).1.1.1.restrict, fun u v => by
      simp only [Subgroup.coe_mul, (hL j).1.1.2 _ u.2 _ v.2, padicIntToComplexPadic, map_add]⟩
    have e2 : (⟨φ1, sub 1 h1⟩ : ContinuousPadicComplexHoms p V) = ∑ j, d j • ψ j := by
      refine Subtype.ext (funext fun v => ?_)
      simp [ψ, hd v]
    rw [e1, e2, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [map_smul, norm_smul]
    exact mul_le_mul (by simpa using (hL j).2) (hC (L j) (ψ j) (hL j).1 fun _ => rfl) (norm_nonneg _) (by positivity)
  obtain ⟨e, he⟩ := hG.2.2.1 V hVo ‹_›
  obtain ⟨e', -, he'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (he ▸ Subgroup.relIndex_dvd_index_of_le hS)
  haveI : Finite (S ⧸ V.subgroupOf S) :=
    Subgroup.index_ne_zero_iff_finite.1 (he'.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  haveI := Fintype.ofFinite (S ⧸ V.subgroupOf S)
  obtain ⟨m, hm, hm1, hsum⟩ := hi_m_atEveryPrime hG V S hVo (fun a b => (hV _).2 fun l hl => by
    rw [add l hl, inv l hl, add l hl, add l hl, add_comm (l b), neg_add_cancel]
    exact dvd_zero _) hS l hl.1
  let mc : S ⧸ V.subgroupOf S → ContinuousPadicComplexHoms p V := fun i =>
    ⟨fun u => m ⟨(i.out : F) * u * (i.out : F)⁻¹, Subgroup.Normal.conj_mem ‹_› _ u.2 _⟩,
      hm.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _), fun u v => by
        rw [← hm.2]
        refine congrArg m (Subtype.ext ?_)
        simp only [Subgroup.coe_mul]
        group⟩
  have e3 : φ = ∑ i, mc i := by
    refine Subtype.ext (funext fun v => ?_)
    simp [mc, hφ v, hsum v]
  have e4 : ∀ i, Y (mc i) = Y ⟨m, hm⟩ := fun i => hfix _ i.out.2 ⟨m, hm⟩ (mc i) fun u u' h =>
    congrArg m (Subtype.ext h.symm)
  have e5 : Y φ = ((p : ℂ_[p]) ^ e') • Y ⟨m, hm⟩ := by
    rw [e3, map_sum, Finset.sum_congr rfl fun i _ => e4 i, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact congrArg (· • _) he'
  rw [e5, norm_smul, norm_pow, (rankOneBaseCp p).norm_p, he', Nat.cast_pow, inv_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (key ⟨m, hm⟩ hm1) (by positivity)

end

end AbsoluteGrothendieck.DeterminantFactorization.Hi
