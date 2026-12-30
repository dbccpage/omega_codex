import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
noncomputable section
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.FrobeniusIterateFixedPoints EichlerShimuraIwahori.CrystallineFrobeniusSpan EichlerShimuraIwahori.FrobeniusBmaxToBcris
namespace ArtinAllFieldsProofs.CrystallinePeriodCharacters
variable {p : ℕ} [Fact p.Prime]

abbrev TensorFrobenius₂ : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) (φB (p := p))
abbrev TensorGaloisAction₂ (g : Γ p) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) (σB g)
abbrev aQ : Qp p →+* EichlerShimuraIwahori.BQ p := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
def CoefficientGaloisAction₂ (s : Γ p) : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p :=
  (Algebra.TensorProduct.map ((s : Qp p →ₐ[ℚ_[p]] Qp p).restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (Bcris p))).toRingHom

theorem Dq_aQ_eq_aQ_apply (s : Γ p) (a : Qp p) : CoefficientGaloisAction₂ s (aQ a) = aQ (s a) := by simp [CoefficientGaloisAction₂, aQ]

theorem fix_B1 {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {y : Bcris p}
    (hy : ∀ g ∈ K.fixingSubgroup, σB g y = y) (hf : φB y = y) : ∃ c : ℚ_[p], y = qm isUnit_p_bcris c := by
  obtain ⟨b, hb, e⟩ := M_inv (K := K) (x := βT ℤ_[p] y) fun g hg => by
    rw [σM, ← βT_σ, hy g hg]
  have hg : ∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g b = b := fun g hg => by
    refine bT_injective coef_padicInt₂ ?_
    rw [← σM_alg, ← e, σM, ← βT_σ, hy g hg]
  have hf' : fB ℤ_[p] b = b := by
    refine bT_injective coef_padicInt₂ ?_
    rw [← φT_b, ← e, ← βT_φ, hf]
  obtain ⟨c, z, hz⟩ := PeriodModule.PeriodRingFixedPoints.exists_p_pow_mul_eq_of_invariant_of_frobenius_fixed (IntermediateField.fixingSubgroup_isOpen K) b hg hf'
  have h : (p : Bcris p) ^ c * y = algebraMap ℤ_[p] (Bcris p) z := by
    refine βT_inj ?_
    rw [← frobeniusBmaxToBcris_padicInt, βT_ps, map_mul, map_pow, map_natCast, e,
      show fB ℤ_[p] (aB ℤ_[p] z) = aB ℤ_[p] z from PeriodModule.UnramifiedDeformationCombination.frobenius_coeff z, ← hz, map_mul, map_pow, map_natCast]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨algebraMap ℤ_[p] ℚ_[p] z / (p : ℚ_[p]) ^ c, ((isUnit_p_bcris (p := p)).pow c).mul_left_cancel ?_⟩
  rw [h]
  have e1 : (p : Bcris p) ^ c = qm isUnit_p_bcris ((p : ℚ_[p]) ^ c) := by rw [map_pow, map_natCast]
  rw [e1, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero c hp0), qm_algebraMap]

theorem fix_const {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {x : EichlerShimuraIwahori.BQ p}
    (hx : ∀ g ∈ K.fixingSubgroup, TensorGaloisAction₂ g x = x) (hf : TensorFrobenius₂ x = x) : ∃ k : Qp p, x = aQ k := by
  classical
  have hL : ∀ l : Qp p →ₗ[ℚ_[p]] ℚ_[p], ∃ c : ℚ_[p], L isUnit_p_bcris l x = qm isUnit_p_bcris c := fun l =>
    fix_B1 (K := K) (fun g hg => by rw [← L_map isUnit_p_bcris isUnit_p_bcris]; exact congrArg _ (hx g hg))
      (by rw [← L_map isUnit_p_bcris isUnit_p_bcris]; exact congrArg _ hf)
  have e := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
  choose c hc using fun i => hL (e.coord i)
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset x
  let T := S.biUnion fun z => (e.repr z.1).support
  have pure : ∀ z ∈ S, z.1 ⊗ₜ[ℤ_[p]] z.2 =
      ∑ i ∈ T, (e i) ⊗ₜ[ℤ_[p]] L isUnit_p_bcris (e.coord i) (z.1 ⊗ₜ z.2) := fun z hz => by
    have h1 : z.1 = ∑ i ∈ T, e.repr z.1 i • e i := by
      conv_lhs => rw [← e.linearCombination_repr z.1]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_subset (Finset.subset_biUnion_of_mem (fun z => (e.repr z.1).support) hz)
        fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]
    conv_lhs => rw [h1, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_tmul_eq_tmul_padic_mul isUnit_p_bcris, L_t]; rfl
  refine ⟨∑ i ∈ T, c i • e i, ?_⟩
  have hx' : x = ∑ i ∈ T, (e i) ⊗ₜ[ℤ_[p]] L isUnit_p_bcris (e.coord i) x := by
    conv_lhs => rw [hS, Finset.sum_congr rfl pure, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.tmul_sum, ← map_sum, ← hS]
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i]
  change _ = (c i • e i) ⊗ₜ[ℤ_[p]] (1 : Bcris p)
  rw [smul_tmul_eq_tmul_padic_mul isUnit_p_bcris, mul_one]

variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

theorem exists_injective_equivariant_comparisonMap : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p,
    (∀ a, G (aB (OE E) a) = aQ (a : Qp p)) ∧ IsUnit (G (tB p (OE E))) ∧
    (∀ g z, G (gB (OE E) g z) = TensorGaloisAction₂ g (G z)) ∧ (∀ z, G (fB (OE E) z) = TensorFrobenius₂ (G z)) ∧
    Function.Injective G ∧ ∀ s ∈ E.fixingSubgroup, ∀ z, CoefficientGaloisAction₂ s (G z) = G z := by
  obtain ⟨G, a1, a2, a3, a4⟩ := PeriodModule.FrobeniusMatrixComparison.psi_phi (p := p) E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  have h2 : ∀ x, o (coeffTensorMap _ (eA good_φ) x) = algClosureTensorMap φB (o x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, φB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  have hD : ∀ s ∈ E.fixingSubgroup, ∀ x, CoefficientGaloisAction₂ s (o x) = o x := fun s hs x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [ho]
      change (s a.1) ⊗ₜ[ℤ_[p]] (cB b) = _
      rw [show s a.1 = a.1 from (IntermediateField.mem_fixingSubgroup_iff E s).1 hs a.1 a.2.1]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  have hmx : ∀ z : AmaxWithCoefficients p ℤ_[p], G ((mx (Algebra.ofId ℤ_[p] (OE E))).M z) = 1 ⊗ₜ psM z := fun z =>
    amax_ringHom_ext ht (fun x hx => haus_dvd _ hx) (G.comp (mx (Algebra.ofId ℤ_[p] (OE E))).M)
      (Algebra.TensorProduct.includeRight.toRingHom.comp psM) (fun b => by
        simp only [RingHom.comp_apply]
        rw [Mor.M_alg, Mor.morphism_map_ainf, a2, frobeniusAmaxToAcris_ainf]
        rfl) z
  have hJ : ∀ y : BmaxPlusWithCoefficients p ℤ_[p], F ((mx (Algebra.ofId ℤ_[p] (OE E))).B y) = bcrisIncludeRight (psB y) := fun y =>
    RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))
      (j := F.comp (mx (Algebra.ofId ℤ_[p] (OE E))).B) (k := bcrisIncludeRight.comp psB) (RingHom.ext fun z => by
        simp only [RingHom.comp_apply]
        rw [Mor.B_alg, hF, hmx, ho, frobeniusBmaxToBcris_amax]
        rfl)) y
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mφ p _).B)
      (k := (algClosureTensorMap φB).toRingHom.comp F) (RingHom.ext fun z => ?_)), ?_, fun s hs => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := (CoefficientGaloisAction₂ s).comp F)
      (k := F) (RingHom.ext fun z => ?_))⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h2]; rfl
  · have hA : FF p (OE E) := BreuilKisin.PointClosedness.ffO inferInstance
    have := hA.1; have := hA.2
    let e := Module.finBasis ℤ_[p] (OE E)
    have hB := ((BreuilKisin.fn p) (OE E) hA).2 _ e
    refine (injective_iff_map_eq_zero F).2 fun x hx => ?_
    obtain ⟨b, rfl⟩ := hB.B.2 x
    have hp : IsUnit (p : Bcris p) := PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris
    have hb : ∀ j, b j = 0 := fun j => by
      obtain ⟨l, hl⟩ := PeriodModule.IntegralDualBasis.ex_dual _ (PeriodModule.IntegralDualBasis.linearIndependent_integral_basis E e) j
      have := congrArg (L hp l) hx
      simp only [map_sum, map_mul, map_zero] at this
      have ee : ∀ i, L hp l (F (aB (OE E) (e i)) * F ((mx (Algebra.ofId ℤ_[p] (OE E))).B (b i))) =
          qm hp (l ((e i : OE E) : Qp p)) * psB (b i) := fun i => by
        rw [hJ]
        change L hp l (F (rB p _ (aR p _ (e i))) * _) = _
        have ea : F (rB p _ (aR p _ (e i))) = ((e i : OE E) : Qp p) ⊗ₜ[ℤ_[p]] (1 : Bcris p) :=
          (hF (aM p _ (aR p _ (e i)))).trans (by rw [a1, ho, map_one])
        rw [ea]
        change L hp l (_ * (1 ⊗ₜ[ℤ_[p]] psB (b i))) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, L_t]
      simp only [ee, hl] at this
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, map_one, one_mul] at this
      exact frobeniusBmaxToBcris_injective (by rw [this, map_zero])
    have : b = 0 := funext hb
    subst this
    simp
  · simp only [RingHom.comp_apply]
    rw [hF, hD s hs]

theorem comparisonMap_padicInt {G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p} (ha : ∀ a, G (aB (OE E) a) = aQ (a : Qp p)) (z : ℤ_[p]) :
    G (W.zB p (OE E) z) = aQ (algebraMap ℤ_[p] (Qp p) z) := by
  have e : aB (OE E) (algebraMap ℤ_[p] (OE E) z) = W.zB p (OE E) z :=
    congrArg (rB p (OE E)) (aR_alg (p := p) (A := OE E) z)
  rw [← e, ha]
  rfl

end ArtinAllFieldsProofs.CrystallinePeriodCharacters
