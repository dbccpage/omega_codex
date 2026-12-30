import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
set_option autoImplicit false
open scoped NumberField Topology Classical
open NumberField IsDedekindDomain AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c
open Filter in
theorem hecke_finite_order_on_units {F : Type} [Field F] [NumberField F] (ω : Hecke F) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : (FiniteAdeles₄ F)ˣ, u ∈ IntegralFiniteAdeleUnits F → ω.χ (1, u) ^ d = 1 := by
  have hcs : CompactSpace (IntegralFiniteAdeleUnits F) := isCompact_iff_compactSpace.1 isCompact_UO
  have td : TotallyDisconnectedSpace (FiniteAdeles₄ F) := ⟨fun s _ hs a ha b hb => ext_ev fun v =>
    (hs.image _ (ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have td' : TotallyDisconnectedSpace (FiniteAdeles₄ F)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  have c : Continuous fun y : IntegralFiniteAdeleUnits F => (ω.χ (1, y.1) : ℂ) :=
    Units.continuous_val.comp (ω.cont.comp (continuous_const.prodMk continuous_subtype_val))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := IntegralFiniteAdeleUnits F) (U := {y | ‖(ω.χ (1, y.1) : ℂ) - 1‖ < 1})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by simp [show ((1, 1) : IdeleGroup₃ F) = 1 from rfl])
  have k1 : ∀ y ∈ U, ω.χ (1, y.1) = 1 := fun y hy => Units.ext (AdelicSymplecticBasics.no_small (ω.unit (by
      simp [abI, mem_integralFiniteAdeleUnits_iff.1 y.2])) fun k => by
    have := hU (pow_mem hy k)
    rwa [Set.mem_ofPred_eq, SubmonoidClass.coe_pow, show ((1, y.1 ^ k) : IdeleGroup₃ F) = (1, y.1) ^ k by simp, map_pow,
      Units.val_pow_eq_pow_val] at this)
  haveI : (U.toSubgroup).Normal := U.isNormal'
  haveI : Finite (IntegralFiniteAdeleUnits F ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  refine ⟨U.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun u hu => ?_⟩
  have h1 := k1 _ (Subgroup.pow_index_mem U.toSubgroup ⟨u, hu⟩)
  rw [SubmonoidClass.coe_pow] at h1
  rw [← map_pow, show ((1, u) : IdeleGroup₃ F) ^ U.toSubgroup.index = (1, u ^ U.toSubgroup.index) by simp]
  exact h1

variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem one_jI_snd_eq_jI (v : Pl E) (z : (Fv E v)ˣ) : ((1, (localIdeleEmbedding₂ v z).2) : IdeleGroup₃ E) = localIdeleEmbedding₂ v z := rfl

theorem idele_dec (T : Finset (Pl E)) : ∀ x : (FiniteAdeles₄ E)ˣ, (∀ v ∉ T, ‖AutomorphicRepresentationsGL.ev v x.val‖ = 1) →
    ∃ e : Pl E → ℤ, ∃ u ∈ IntegralFiniteAdeleUnits E, x = u * ∏ v ∈ T, (localIdeleEmbedding₂ v (SymplecticTransfer.unif v ^ e v)).2 := by
  induction T using Finset.induction_on with
  | empty =>
    exact fun x hx => ⟨0, x, mem_integralFiniteAdeleUnits_iff.2 fun v => hx v (Finset.notMem_empty v), by simp⟩
  | @insert a T ha ih =>
    intro x hx
    let xa : (Fv E a)ˣ := Units.map (AutomorphicRepresentationsGL.ev a).toMonoidHom x
    let n : ℤ := -WithZero.log (Valued.v xa.val)
    have hn : ‖xa.val‖ = ‖(SymplecticTransfer.unif a ^ n).val‖ := by
      rw [SymplecticTransfer.norm_unif_zpow, neg_neg, SymplecticTransfer.norm_of_val a (WithZero.exp_log (by simp)).symm]
    obtain ⟨e, u, hu, h⟩ := ih (x * (localIdeleEmbedding₂ a (SymplecticTransfer.unif a ^ n)).2⁻¹) (fun v hv => by
      rw [Units.val_mul, map_mul, norm_mul]
      show _ * ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd a 1 ((SymplecticTransfer.unif a ^ n)⁻¹ : (Fv E a)ˣ).val)‖ = 1
      by_cases h : v = a
      · subst h
        rw [AutomorphicRepresentationsGL.ev_update_self, show ‖AutomorphicRepresentationsGL.ev v x.val‖ = ‖xa.val‖ from rfl, hn, ← norm_mul, Units.mul_inv, norm_one]
      · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_one, norm_one, mul_one, hx v (by simp [h, hv])])
    refine ⟨Function.update e a n, u, hu, ?_⟩
    rw [Finset.prod_insert ha, Function.update_self, Finset.prod_congr rfl fun v hv => by
      rw [Function.update_of_ne (show v ≠ a from fun c => ha (c ▸ hv))]]
    rw [mul_inv_eq_iff_eq_mul] at h
    rw [h, mul_left_comm, mul_comm]

variable [IsTotallyComplex E] {N : ℕ}

def weightSum₅ (a : (E →+* ℂ) → Fin N → ℤ) : ℤ := ∑ τ, ∑ i, a τ i

theorem cc_nat (ω : Hecke E) {A : (E →+* ℂ) → ℤ} (hA : LocalCoefficients.Alg ω A) {p : ℕ} (hp : p ≠ 0) (d : Eˣ)
    (hd : (d : E) = p) : (ω.χ (1, (principalIdele₂ E d).2) : ℂ) = (p : ℂ) ^ (∑ τ, A τ) := by
  have h := ω.triv d
  have e : principalIdele₂ E d = ((principalIdele₂ E d).1, 1) * (1, (principalIdele₂ E d).2) := by simp
  rw [e, map_mul, hA _ rfl (fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))] at h
  have ht : ∀ τ : E →+* ℂ, (WeilDeligneTheory.R.archimedeanComponentAt τ ((principalIdele₂ E d).1, (1 : (FiniteAdeles₄ E)ˣ)) : ℂ) = p := by
    intro τ
    simp only [WeilDeligneTheory.R.archimedeanComponentAt]
    rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))]
    split_ifs <;> simp [AutomorphicRepresentationsGL.principalIdele₂, AutomorphicRepresentationsGL.coE, hd]
  have h' := congrArg (fun z : ℂˣ => (z : ℂ)) h
  simp only [Units.val_mul, Units.val_one, Units.coe_prod, Units.val_zpow_eq_zpow_val, ht] at h'
  simp only [zpow_neg] at h'
  rw [Finset.prod_inv_distrib, inv_mul_eq_one₀ (Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (Nat.cast_ne_zero.2 hp))] at h'
  rw [← h']
  induction (Finset.univ : Finset (E →+* ℂ)) using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (Nat.cast_ne_zero.2 hp), ih]

theorem norm_algebraic_hecke_eq_exp (ω : Hecke E) {A : (E →+* ℂ) → ℤ} (hA : LocalCoefficients.Alg ω A) :
    ‖(ω.χ (aI 1) : ℂ)‖ = Real.exp (-(∑ τ, A τ : ℤ)) := by
  rw [hA _ rfl (fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)))]
  have ht : ∀ τ : E →+* ℂ, ‖(WeilDeligneTheory.R.archimedeanComponentAt τ (aI 1) : ℂ)‖ = Real.exp 1 := by
    intro τ
    simp only [WeilDeligneTheory.R.archimedeanComponentAt]
    rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))]
    split_ifs <;> simp [AutomorphicRepresentationsGL.aI, Complex.norm_exp]
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, norm_prod, norm_zpow, ht]
  rw [Int.cast_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← Real.rpow_intCast, ← Real.exp_mul]
  push_cast
  ring_nf

theorem big_prime (S : Finset (Pl E)) : ∃ p : ℕ, p.Prime ∧ ∀ v ∈ S, (p : 𝓞 E) ∉ v.asIdeal := by
  have hf : (⋃ v ∈ S, {p : ℕ | p.Prime ∧ (p : 𝓞 E) ∈ v.asIdeal}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun v _ => Set.Subsingleton.finite fun p hp q hq => by
      by_contra h
      exact NormFunctor.SphericalLevelExistence.not_both hp.1 hq.1 h hp.2 hq.2
  obtain ⟨p, hp, hn⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finite hf
  exact ⟨p, hp, fun v hv h => hn (Set.mem_iUnion₂.2 ⟨v, hv, hp, h⟩)⟩

theorem unit_conj (G : BaseChangeAndInduction.Glob) (hN : 0 < N) (P P' : Cusp E (Fin N)) (hR : P.IsRegularAlgebraic) (hR' : P'.IsRegularAlgebraic) (hu : P.Unitary)
    (τ : ℂ ≃+* ℂ) (S : Finset (Pl E))
    (hs : ∀ v ∉ S, (P.loc v).Sph ∧ (P'.loc v).Sph ∧ τ (AutomorphicTensorProduct.sat (P.loc v)).prod = (AutomorphicTensorProduct.sat (P'.loc v)).prod) :
    P'.Unitary := by
  obtain ⟨wt, hwt⟩ := hR
  obtain ⟨wt', hwt'⟩ := hR'
  obtain ⟨ω, hω⟩ := P.exists_cc
  obtain ⟨ω', hω'⟩ := P'.exists_cc
  have hA := LocalCoefficients.Det.alg_cc hwt hω
  have hA' := LocalCoefficients.Det.alg_cc hwt' hω'
  have A0 : (∑ σ, ∑ i, wt σ i) = 0 := by
    have h1 := (Hecke.unitary_iff ω).1 (CyclicBaseChange.A.UnitaryCuspFormDual.cc_unit hω hu) (aI 1)
    rw [norm_algebraic_hecke_eq_exp ω hA, Real.exp_eq_one_iff, neg_eq_zero] at h1
    exact_mod_cast h1
  obtain ⟨p, hp, hpS⟩ := big_prime S
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  let d : Eˣ := Units.mk0 (p : E) hp0
  let T : Finset (Pl E) := (NormFunctor.SphericalLevelExistence.fin_over (L := E) p hp).toFinset
  obtain ⟨e, u, hu', hdec⟩ := idele_dec T (principalIdele₂ E d).2 (fun v hv => by
    have hv' : (p : 𝓞 E) ∉ v.asIdeal := by simpa [T] using hv
    show ‖AutomorphicRepresentationsGL.ev v (algebraMap E (FiniteAdeles₄ E) (p : E))‖ = 1
    rw [map_natCast, map_natCast]
    have h1 : Valued.v ((algebraMap E (Fv E v)) (algebraMap (𝓞 E) E (p : 𝓞 E))) = WithZero.exp (0 : ℤ) := by
      rw [WithZero.exp_zero]
      refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).trans ?_
      rw [Algebra.algebraMap_self, RingHom.id_apply, HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.2 hv'
    rw [map_natCast, map_natCast] at h1
    rw [SymplecticTransfer.norm_of_val v h1, zpow_zero])
  obtain ⟨n, hn, hωn⟩ := hecke_finite_order_on_units ω
  obtain ⟨n', hn', hωn'⟩ := hecke_finite_order_on_units ω'
  have key : ∀ (Q : Cusp E (Fin N)) (ψ : Hecke E) (b : (E →+* ℂ) → Fin N → ℤ), Q.IsCC ψ →
      LocalCoefficients.Alg ψ (fun σ => ∑ i, b σ i) → (∀ v ∈ T, (Q.loc v).Sph) → ψ.χ (1, u) ^ (n * n') = 1 →
      ((p : ℂ) ^ (∑ σ, ∑ i, b σ i)) ^ (n * n') = (∏ v ∈ T, (AutomorphicTensorProduct.sat (Q.loc v)).prod ^ e v) ^ (n * n') := by
    intro Q ψ b hc ha hq h1
    rw [← cc_nat ψ ha hp.ne_zero d rfl]
    have e1 : ((1, (principalIdele₂ E d).2) : IdeleGroup₃ E) = (1, u) * ∏ v ∈ T, localIdeleEmbedding₂ v (SymplecticTransfer.unif v ^ e v) := by
      rw [hdec]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_mul, Prod.fst_prod]
        show (1 : _) = 1 * ∏ v ∈ T, _
        rw [one_mul]
        exact (Finset.prod_eq_one fun v _ => rfl).symm
      · rw [Prod.snd_mul, Prod.snd_prod]
    rw [e1, map_mul, map_prod, Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, one_mul, Units.coe_prod]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [← Hecke.loc_apply, map_zpow, Units.val_zpow_eq_zpow_val]
    congr 1
    have s2 := CyclicBaseChange.A.UnitaryCuspFormDual.sph_cc G hN hc v (hq v hv)
    exact Multiset.singleton_inj.1 ((CyclicBaseChange.A.UnitaryCuspFormDual.sat_char G ψ v s2.1).symm.trans s2.2)
  have hTS : ∀ v ∈ T, v ∉ S := fun v hv c => hpS v c (by simpa [T] using hv)
  have k := key P ω wt hω hA (fun v hv => (hs v (hTS v hv)).1) (by rw [pow_mul, hωn u hu', one_pow])
  have k' := key P' ω' wt' hω' hA' (fun v hv => (hs v (hTS v hv)).2.1) (by rw [mul_comm, pow_mul, hωn' u hu', one_pow])
  rw [A0, zpow_zero, one_pow] at k
  have k2 : ((p : ℂ) ^ (∑ σ, ∑ i, wt' σ i)) ^ (n * n') = 1 := by
    rw [k', ← Finset.prod_congr rfl fun v hv => by rw [← (hs v (hTS v hv)).2.2]]
    simp only [← map_zpow₀, ← map_prod, ← map_pow]
    rw [← k, map_one]
  have A0' : (∑ σ, ∑ i, wt' σ i) = 0 := by
    have h := congrArg (fun z : ℂ => ‖z‖) k2
    simp only [norm_pow, norm_zpow, Complex.norm_natCast, norm_one] at h
    have h2 : (p : ℝ) ^ (∑ σ, ∑ i, wt' σ i) = 1 :=
      (pow_eq_one_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _) (Nat.mul_ne_zero hn.ne' hn'.ne')).1 h
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact (zpow_eq_one_iff_right₀ (by linarith) hp1.ne').1 h2
  have hwu : ‖(ω'.χ (aI 1) : ℂ)‖ = 1 := by rw [norm_algebraic_hecke_eq_exp ω' hA', A0']; simp
  obtain ⟨s, hs'⟩ := ω'.exp
  refine ⟨s, ?_, fun φ hφ t g => by rw [hω' φ hφ, hs']⟩
  have h3 := hs' 1
  rw [h3, Complex.norm_exp, Real.exp_eq_one_iff] at hwu
  simpa using hwu

end ArtinGaloisProofs.l1c
