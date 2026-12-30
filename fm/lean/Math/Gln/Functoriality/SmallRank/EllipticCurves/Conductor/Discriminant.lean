import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity.ConductorDiscriminantProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k]
theorem q1 (v : Pl k) : (1 : ℝ) < (ptV k v).q := by
  have := (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.1
  exact_mod_cast (by omega : 1 < (ptV k v).q)
theorem finprod_residueCard_rpow_pos₂ (m : Pl k → ℝ) : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v :=
  finprod_induction _ one_pos (fun _ _ => mul_pos) fun v => Real.rpow_pos_of_pos (by linarith [q1 v]) _
theorem cpow_q (v : Pl k) (t : ℝ) (s : ℂ) :
    ((ptV k v).q : ℂ) ^ (-((t : ℂ) * s)) = ((((ptV k v).q : ℝ) ^ t : ℝ) : ℂ) ^ (-s) := by
  rw [← mul_neg, ← Complex.ofReal_natCast, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
theorem m_zero {v : Pl k} {π : Cusp k (Fin 2)} {t : ℝ} (h : HasEpsilonExponent₂ π v t)
    (h1 : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s = 1) : t = 0 := by
  obtain ⟨c, hc⟩ := h
  have a := (h1 0).symm.trans (hc 0)
  have b := (h1 1).symm.trans (hc 1)
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at a
  rw [← a, one_mul, cpow_q v t 1, Complex.cpow_neg_one] at b
  have hq := q1 v
  have : ((ptV k v).q : ℝ) ^ t = 1 := by
    have e : ((((ptV k v).q : ℝ) ^ t : ℝ) : ℂ) = 1 := by
      exact inv_eq_one.1 b.symm
    exact_mod_cast e
  rcases lt_trichotomy t 0 with h | h | h
  · have := Real.rpow_lt_rpow_of_exponent_lt hq h; rw [Real.rpow_zero] at this; linarith
  · exact h
  · have := Real.rpow_lt_rpow_of_exponent_lt hq h; rw [Real.rpow_zero] at this; linarith
theorem eps_m (π : Cusp k (Fin 2)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) (m : Pl k → ℝ)
    (hm : ∀ v, HasEpsilonExponent₂ π v (m v)) : (Function.support m).Finite ∧
    ∃ C : ℂ, ∀ s, ∏ᶠ v, ε v s = C * (((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := by
  set T := (ArchimedeanFactorCancellation.sph_ev π).toFinset
  have one : ∀ v ∉ T, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s = 1 := fun v hv s => by
    have h : ¬ ¬ (nPsi (ptV k v) (psi (ptV k v)) = 0 ∧ (π.loc v).Sph) := fun h =>
      hv ((Set.Finite.mem_toFinset _).2 h)
    have h' := not_not.1 h
    exact LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 h'.1 (ArchimedeanFactorCancellation.unr_of π h'.2)
  have sT : Function.support m ⊆ T := fun v hv => by
    by_contra h
    exact hv (m_zero (hm v) (one v h))
  refine ⟨T.finite_toSet.subset sT, ?_⟩
  choose c hc using hm
  refine ⟨∏ v ∈ T, c v, fun s => ?_⟩
  have e1 : ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      exact hv ((hε v s).trans (one v hc' s))
  have e2 : ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v = ∏ v ∈ T, ((ptV k v).q : ℝ) ^ m v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      apply hv
      show ((ptV k v).q : ℝ) ^ m v = 1
      rw [show m v = 0 by by_contra h; exact hc' (sT h), Real.rpow_zero]
  rw [e1, e2]
  simp_rw [hε, hc, cpow_q]
  rw [Finset.prod_mul_distrib]
  congr 1
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by positivity) _)]
section
open WeilDeligneTheory.F
theorem vol_sq (v : Pl k) : ClassFieldsTheory.H.vol v ^ 2 * ((ptV k v).q : ℝ) ^ (nP v : ℝ) = 1 := by
  have q := ClassFieldsTheory.H.q_pos (ptV k v)
  rw [ClassFieldsTheory.H.vol, (psi'.sd _ _ (psi_good _)).2, ← Real.rpow_natCast, ← Real.rpow_mul q.le, ← Real.rpow_add q]
  simp
theorem residueCard_rpow_eq_inv_vol_sq (v : Pl k) : ((ptV k v).q : ℝ) ^ (nP v : ℝ) = (ClassFieldsTheory.H.vol v ^ 2)⁻¹ := by
  have := vol_sq v
  have h0 : ClassFieldsTheory.H.vol v ^ 2 ≠ 0 := pow_ne_zero _ (ClassFieldsTheory.H.vol_pos).ne'
  exact (eq_inv_of_mul_eq_one_right this)
theorem disc_psi (k : Fld) [NumberField k] :
    ∏ᶠ v : Pl k, ((ptV k v).q : ℝ) ^ (nP v : ℝ) = |(discr k : ℝ)| := by
  have c := ClassFieldsTheory.H.cst_one ClassFieldsTheory.theta k
  have c' : ClassFieldsTheory.H.Cst k = 1 := by exact_mod_cast c
  have hs : (Function.mulSupport fun v : Pl k => ClassFieldsTheory.H.vol v).Finite :=
    (Filter.eventually_cofinite.1 (psi'.ae k)).subset fun v hv h => hv (ClassFieldsTheory.H.vol_one h)
  have hd : 0 < |(discr k : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero k)
  have e : ∏ᶠ v : Pl k, ClassFieldsTheory.H.vol v = (√|(discr k : ℝ)|)⁻¹ := by
    rw [ClassFieldsTheory.H.Cst, inv_eq_one] at c'
    exact eq_inv_of_mul_eq_one_right c'
  simp_rw [residueCard_rpow_eq_inv_vol_sq]
  rw [finprod_inv_distrib, ← finprod_pow hs, e, inv_pow, inv_inv, Real.sq_sqrt hd.le]
end
end TotallyRealModularity.ConductorDiscriminantProduct
namespace TotallyRealModularity
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem weightTwo_functional_equation_conductor : ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (π : Cusp k (Fin 2)) (m : Pl k → ℝ), QuaternionJacquetLanglands.IsWeightTwo π →
    π.IsCC (Hecke.one k) → (∀ v, HasEpsilonExponent₂ π v (m v)) → (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) *
        Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧ ∀ s, Λ (1 - s) = w * Λ s := by
  intro k _ _ π m hW hcc hm
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have hu : π.Unitary := hW.1
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := ArchimedeanFactorCancellation.exists_localFactors_eq_parameter π
  have sd : ∀ v : Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨hsupp, C, hE⟩ := ConductorDiscriminantProduct.eps_m π ε hε m hm
  have hA : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v with hAdef
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  obtain ⟨n, hI⟩ := ArchimedeanFactorCancellation.ind_pi π hW
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp _ _ _ _ _ _ _ _ a b two_pos hu u' hI
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  have := ArchimedeanFactorCancellation.isEmpty_complexPlaces (k := k)
  simp only [Fin.prod_univ_two, RankinSelbergTheory.iR, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero,
    Bool.toNat_false, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.add_mod_right] at hg
  choose h σ hσ hh hY using fun w : RP k => ArchimedeanFactorCancellation.gammaReal_inv_mul_eq_gammaComplex_inv (n w % 2) (Nat.mod_lt _ two_pos)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ x, (t + 1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹ * (t + -1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ Fintype.card (RP k) := fun t ht => by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← (hY w t ht).2]; ring_nf
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 →
      (∏ x, (1 - t - 1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹ * (1 - t - -1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ Fintype.card (RP k) := fun t ht => by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← (hY w (1 - t) ht).2]; ring_nf
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := Fintype.card (RP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨hsupp, F, Λ, w, dF, dΛ, hw, fun s hs => ArchimedeanFactorCancellation.conv π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, ArchimedeanFactorCancellation.card_realPlaces_eq_finrank₃], hfe⟩
theorem epsA : EpsilonExponentFunctionalEquation := ⟨fun k _ => ConductorDiscriminantProduct.disc_psi k, weightTwo_functional_equation_conductor⟩
end TotallyRealModularity
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity.ConductorDiscriminantProduct
open WeilDeligneTheory
variable {k : Fld} [NumberField k]
theorem ex_m (π : Cusp k (Fin 2)) (u : Pl k) : ∃ t : ℝ, HasEpsilonExponent₂ π u t := by
  obtain ⟨c, A, hA, e⟩ := ArchimedeanFactorCancellation.eps_shape (ptV k u) (Cusp.par (ptV k u) π)
  have h1 := q1 u
  refine ⟨Real.logb ((ptV k u).q : ℝ) A⁻¹, c, fun s => ?_⟩
  rw [e s, cpow_q, Real.rpow_logb (by linarith) (by linarith) (inv_pos.2 hA), ArchimedeanFactorCancellation.flip_pow hA]
theorem add_of {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} {u : Pl K} (hg : ¬ Good W u)
    (hm : ¬ (minEq W u).HasMultiplicativeReduction (u.adicCompletionIntegers K)) :
    (minEq W u).HasAdditiveReduction (u.adicCompletionIntegers K) := by
  rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R := u.adicCompletionIntegers K) (W := minEq W u) with h | h | h
  · exact (hg h).elim
  · exact (hm h).elim
  · exact h
theorem six {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {σ : K ≃+* L} {u : Pl K} {v : Pl L}
    (h : AutomorphicRepresentationsGL.Over σ u v) (h6 : (6 : 𝓞 L) ∉ v.asIdeal) : (6 : 𝓞 K) ∉ u.asIdeal := fun h' =>
  h6 (by have := (h 6).1 h'; rwa [map_ofNat] at this)
theorem two_of_six {K : Type} [Field K] [NumberField K] {u : Pl K} (h : (6 : 𝓞 K) ∉ u.asIdeal) :
    (2 : 𝓞 K) ∉ u.asIdeal := fun h2 => h (by
  have := u.asIdeal.mul_mem_left 3 h2
  rwa [show (3 : 𝓞 K) * 2 = 6 by norm_num] at this)
variable {F : Type} [Field F] [NumberField F]
theorem finite_nP_ne_zero (k : Fld) [NumberField k] : {u : Pl k | nP u ≠ 0}.Finite :=
  Filter.eventually_cofinite.1 (LocalCoefficients.wlf.psi.ae k)
theorem f_supp (σ : k ≃+* F) (mF : Pl F → ℝ) (hs : (Function.support fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)).Finite) :
    (Function.support fun v => mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)).Finite := by
  refine ((hs.union (finite_nP_ne_zero k)).preimage (AutomorphicRepresentationsGL.plE σ).injective.injOn).subset fun v hv => ?_
  simp only [Function.mem_support, Set.mem_preimage, Set.mem_union, Set.mem_setOf_eq,
    Equiv.symm_apply_apply] at hv ⊢
  by_contra hc
  push Not at hc
  exact hv (by rw [hc.1, hc.2]; simp)
theorem a_eq (σ : k ≃+* F) (mF : Pl F → ℝ) (hs : (Function.support fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)).Finite)
    (hq : ∀ v, ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) = (q v : ℝ))
    (hd : ∏ᶠ u : Pl k, ((ptV k u).q : ℝ) ^ (nP u : ℝ) = |(discr k : ℝ)|) (hdisc : discr k = discr F) :
    ∏ᶠ u, ((ptV k u).q : ℝ) ^ mF ((AutomorphicRepresentationsGL.plE σ).symm u) =
      ((discr F).natAbs : ℝ) ^ 2 * ∏ᶠ v, (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)) := by
  rw [← finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ)]
  simp only [Equiv.symm_apply_apply]
  have sp : ∀ v, ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ mF v = (((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ (nP (AutomorphicRepresentationsGL.plE σ v) : ℝ)) ^ 2 *
      (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)) := fun v => by
    have h0 : (0 : ℝ) < (ptV k (AutomorphicRepresentationsGL.plE σ v)).q := by linarith [q1 (AutomorphicRepresentationsGL.plE σ v)]
    rw [← hq, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    congr 1; push_cast; ring
  simp_rw [sp]
  have f1 : (Function.mulSupport fun v => ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ (nP (AutomorphicRepresentationsGL.plE σ v) : ℝ)).Finite :=
    ((finite_nP_ne_zero k).preimage (AutomorphicRepresentationsGL.plE σ).injective.injOn).subset fun v hv => by
      simp only [Function.mem_mulSupport, Set.mem_preimage, Set.mem_setOf_eq] at hv ⊢
      intro h; exact hv (by rw [h]; simp)
  have f2 : (Function.mulSupport fun v => (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v))).Finite :=
    (f_supp σ mF hs).subset fun v hv => by
      simp only [Function.mem_mulSupport, Function.mem_support] at hv ⊢
      intro h; exact hv (by rw [h]; simp)
  rw [finprod_mul_distrib (f1.subset (Function.mulSupport_pow _ 2)) f2, ← finprod_pow f1,
    finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ) (f := fun u => ((ptV k u).q : ℝ) ^ (nP u : ℝ)), hd, ← hdisc, sq_abs,
    Nat.cast_natAbs, Int.cast_abs, sq_abs]
end TotallyRealModularity.ConductorDiscriminantProduct
namespace TotallyRealModularity
open Zz
theorem hasseWeilConductorAssembly_holds : HasseWeilConductorAssembly := by
  intro mf ea loz lom cc gm gt tr' md pu me eum epm epg F _ _ _ W _
  obtain ⟨f, k, _, _, _, x, s, σ, -, -, hk, -⟩ := md.1 ℚ F
  have : IsTotallyReal k := hk inferInstance
  obtain ⟨π, hW, hM⟩ := mf k (W.map (σ.symm : F →+* k))
  have hb' := (me k (W.map (σ.symm : F →+* k)) ⟨π, hW, hM⟩).2.2
  have hcc : π.IsCC (Hecke.one k) := cc k 2 π two_pos hW.1
    ((gm k (W.map (σ.symm : F →+* k))).2.mono fun u hu => by rw [(hM u hu).2, UnramifiedQuadraticLocalFactors.frobeniusRoots_prod_eq_one])
  have ho : ∀ v, AutomorphicRepresentationsGL.Over σ (AutomorphicRepresentationsGL.plE σ v) v := AutomorphicRepresentationsGL.over_placeTransport σ
  have hMt : Match (W.map (σ.symm : F →+* k)) π := ⟨hW, hcc, hM⟩
  choose e0 he0 using fun u => ConductorDiscriminantProduct.ex_m π u
  let mF : Pl F → ℝ := fun v => if Good W v then 2 * nP (AutomorphicRepresentationsGL.plE σ v)
    else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) then 1 + 2 * nP (AutomorphicRepresentationsGL.plE σ v)
    else if (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) ∧ (6 : 𝓞 F) ∉ v.asIdeal then
      2 + 2 * nP (AutomorphicRepresentationsGL.plE σ v)
    else e0 (AutomorphicRepresentationsGL.plE σ v)
  have hmF : ∀ v, HasEpsilonExponent₂ π (AutomorphicRepresentationsGL.plE σ v) (mF v) := fun v => by
    obtain ⟨g1, -, -⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    obtain ⟨t1, -⟩ := Zz.tr σ (ho v) W
    by_cases hg : Good W v
    · simp only [mF, if_pos hg]; exact (eum k _ π hMt _).1 (g1.2 hg)
    by_cases hmu : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
    · simp only [mF, if_neg hg, if_pos hmu]; exact (eum k _ π hMt _).2 (t1.1 hmu)
    by_cases ha : (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) ∧ (6 : 𝓞 F) ∉ v.asIdeal
    · simp only [mF, if_neg hg, if_neg hmu, if_pos ha]
      have ak := ConductorDiscriminantProduct.add_of (fun h => hg (g1.1 h)) (fun h => hmu (t1.2 h))
      have s6 := ConductorDiscriminantProduct.six (ho v) ha.2
      by_cases hj : IsJIntegralAt₂ W v
      · exact epg k _ π hMt _ (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) ak s6
      · exact epm k _ π hMt _ (fun h => hj (Zz.jIntegral_of_map σ (ho v) W h)) ak (ConductorDiscriminantProduct.two_of_six s6)
    · simp only [mF, if_neg hg, if_neg hmu, if_neg ha]; exact he0 _
  let m : Pl k → ℝ := fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)
  have hm : ∀ u, HasEpsilonExponent₂ π u (m u) := fun u => by
    have := hmF ((AutomorphicRepresentationsGL.plE σ).symm u); rwa [Equiv.apply_symm_apply] at this
  obtain ⟨hsupp, L, Λ, w, hL, hΛ, hw, hP, hf, he⟩ := ea.2 k π m hW hcc hm
  have hA : 0 < ∏ᶠ u, ((WeilDeligneTheory.ptV k u).q : ℝ) ^ m u := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ u, ((WeilDeligneTheory.ptV k u).q : ℝ) ^ m u with hAd
  have hbF : ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v) := fun v hv => by
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    have := hb' (AutomorphicRepresentationsGL.plE σ v) (g1.2 hv)
    rwa [g2 hv, g3] at this
  choose α β hps ha hb hg hn using fun v => HasseBoundPowerSeries.loc W v (hbF v)
  have key : ∀ v (s : ℂ), ParameterLFactorInv (Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) π) (s - 1 / 2) =
      (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) := by
    intro v s
    obtain ⟨g1, g2, g3⟩ := UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W
    by_cases hv : Good W v
    · obtain ⟨hS, hsat⟩ := hM _ (g1.2 hv)
      have pu' := pu k ⟨⟨2, π⟩, two_pos, hW.1⟩ (AutomorphicRepresentationsGL.plE σ v)
      change ParameterLFactorInv ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters ⟨⟨2, π⟩, two_pos, hW.1⟩).fin (AutomorphicRepresentationsGL.plE σ v)) _ = _
      rw [UnramifiedQuadraticLocalFactors.parameterLFactorInv_of_unramified _ _ (pu'.1.1 hS), pu'.2 hS]
      change ((RamanujanSelberg.satR π (AutomorphicRepresentationsGL.plE σ v)).map fun z => 1 - z * ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℂ) ^ (-(s - 1 / 2))).prod = _
      rw [hsat, UnramifiedQuadraticLocalFactors.qpt, sE, g2 hv, g3]
      obtain ⟨h1, h2⟩ := hg v hv
      exact UnramifiedQuadraticLocalFactors.good_fac (q v) (by have := HasseBoundPowerSeries.q2 v; omega) (a W v) (α v) (β v) h1 h2 s
    · have hu : ¬ Good (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hv (g1.1 h)
      obtain ⟨-, hn2⟩ := hn v hv
      by_cases hj : IsJIntegralAt₂ W v
      · rw [(loz k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) (UnramifiedQuadraticLocalFactors.jIntegral_map_of_over σ (ho v) W hj) hu).2 (s - 1 / 2)]
        have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv (UnramifiedQuadraticLocalFactors.not_mult W v hj), map_one])
        rw [a0, hn2]; simp
      · have hj' : ¬ IsJIntegralAt₂ (W.map (σ.symm : F →+* k)) (AutomorphicRepresentationsGL.plE σ v) := fun h => hj (jIntegral_of_map σ (ho v) W h)
        obtain ⟨t1, t2⟩ := Zz.tr σ (ho v) W
        rw [lom k _ π hW hM (AutomorphicRepresentationsGL.plE σ v) hj' (s - 1 / 2), g3, show s - 1 / 2 + 1 / 2 = s by ring, hn2]
        by_cases hS : (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F)
        · rw [if_pos (t2.1 hS)]
          have a1 : α v = 1 := geo_eq2 (by rw [← hn2, ← hps v, ps_spl W v hv hS, hn2])
          rw [a1]; simp
        · rw [if_neg (fun g => hS (t2.2 g))]
          by_cases hM' : (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F)
          · rw [if_pos (t1.1 hM')]
            have a1 : α v = -1 := geo_eq2 (by rw [← hn2, ← hps v, ps_non W v hv hS hM', hn2])
            rw [a1]; simp
          · rw [if_neg (fun g => hM' (t1.2 g))]
            have a0 : α v = 0 := UnramifiedQuadraticLocalFactors.geo_eq hn2 (by rw [← hps v, UnramifiedQuadraticLocalFactors.ps_bad W v hv hM', map_one])
            rw [a0]; simp
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → L (s - 1 / 2) = W.LSeries s := fun s hs => by
    have h2 := hP (s - 1 / 2) (by simp; linarith)
    have h3 := (AutomorphicRepresentationsGL.plE σ).hasProd_iff.2 h2
    simp only [Function.comp_def, key] at h3
    exact h3.unique (HasseBoundPowerSeries.euler W hps ha hb hs)
  obtain ⟨dΛ', hf', he'⟩ := UnramifiedQuadraticLocalFactors.functional_equation_shift_half L Λ A w (Module.finrank ℚ k) hL hΛ hA hf he
  have hd : Module.finrank ℚ k = Module.finrank ℚ F :=
    (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp).toLinearEquiv.finrank_eq
  have hq : ∀ v, ((WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) = (q v : ℝ) := fun v => by
    rw [UnramifiedQuadraticLocalFactors.qpt, (UnramifiedQuadraticLocalFactors.good_iff σ gm gt (ho v) W).2.2]
  have hdisc : discr k = discr F := NumberField.discr_eq_discr_of_algEquiv (K := k)
    (AlgEquiv.ofRingEquiv (R := ℚ) (f := σ) fun x => by simp)
  have hAe : A = ((discr F).natAbs : ℝ) ^ 2 * ∏ᶠ v, (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)) :=
    ConductorDiscriminantProduct.a_eq σ mF hsupp hq (ea.1 k) hdisc
  refine ⟨fun s => L (s - 1 / 2), fun s => (A : ℂ) ^ (1 / 4 : ℂ) * Λ (s - 1 / 2), fun v => mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v), w,
    hL.comp (differentiable_id.sub_const _), dΛ', hw, ConductorDiscriminantProduct.f_supp σ mF hsupp, fun v hv => ?_, fun v hv => ?_,
    fun v hv h6 => ?_, hLS, fun s hs => ?_, he'⟩
  · simp only [mF, if_pos hv]; ring
  · simp only [mF, if_neg (show ¬ Good W v from hv.not_hasGoodReduction), if_pos hv]; ring
  · simp only [mF, if_neg (show ¬ Good W v from hv.not_hasGoodReduction), if_neg hv.not_hasMultiplicativeReduction,
      if_pos (show _ ∧ _ from ⟨hv, h6⟩)]; ring
  · dsimp only
    rw [hf' s hs, hd, hAe]
end TotallyRealModularity
end
end
