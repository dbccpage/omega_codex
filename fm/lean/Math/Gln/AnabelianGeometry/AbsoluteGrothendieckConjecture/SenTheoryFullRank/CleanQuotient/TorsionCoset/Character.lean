import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.Equivariance

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.PolydiscTaylorSeries.Gd MvPowerSeries Filter Topology

noncomputable section

section Gen

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def padicIntLattice (p h : ℕ) [Fact p.Prime] : AddSubgroup (padicRationalSpace p h) where
  carrier := {a | ∀ i, ‖a i‖ ≤ 1}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    exact (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  neg_mem' := by intro a ha i; simpa using ha i

theorem padicIntLattice_single (i : Fin h) : (Pi.single i 1 : padicRationalSpace p h) ∈ padicIntLattice p h :=
  single_norm i

def padicIntBinomialProduct (a : padicRationalSpace p h) : padicIntMvPowerSeries p h := ∏ j, onePlusXPadicPow p j (latticeCoord a j)

theorem padicIntBinomialProduct_add {a b : padicRationalSpace p h} (ha : a ∈ padicIntLattice p h) (hb : b ∈ padicIntLattice p h) :
    padicIntBinomialProduct (a + b) = padicIntBinomialProduct a * padicIntBinomialProduct b := by
  unfold padicIntBinomialProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [latticeCoord_add₂ ha hb, padicBinomialPow_add]

theorem padicIntBinomialProduct_zero : padicIntBinomialProduct (0 : padicRationalSpace p h) = 1 := by
  unfold padicIntBinomialProduct
  simp only [latticeCoord_zero, padicBinomialPow_zero, Finset.prod_const_one]

theorem padicIntBinomialProduct_single (i : Fin h) : padicIntBinomialProduct (Pi.single i 1 : padicRationalSpace p h) = onePlusXPadicPow p i 1 := by
  unfold padicIntBinomialProduct
  rw [Finset.prod_eq_single i]
  · rw [latticeCoord_single, if_pos rfl]
  · intro j _ hji
    rw [latticeCoord_single, if_neg hji, padicBinomialPow_zero]
  · intro hi; exact absurd (Finset.mem_univ _) hi

theorem padicIntBinomialProduct_int (a : padicRationalSpace p h) (I : Fin h →₀ ℕ) :
    ‖coeff I (MvPowerSeries.map (rankOneBaseCp p).ι (padicIntBinomialProduct a))‖ ≤ 1 :=
  polydisc_tay_int _ I

end Gen

section ConstSub

variable {K : Type*} [CommRing K] {h g : ℕ}

theorem constantCoeff_subst_of_constantCoeff_eq_zero₂ {a : Fin h → MvPowerSeries (Fin g) K} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries (Fin h) K) :
    constantCoeff (subst a F) = constantCoeff F := by
  have e : F = (F - C (constantCoeff F)) + C (constantCoeff F) := by ring
  have h0 : constantCoeff (F - C (constantCoeff F)) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  conv_lhs => rw [e]
  rw [subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, constantCoeff_C,
    zero_add]

end ConstSub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
    (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]} {m : ℕ}

def quotientLatticeImage (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (a : padicRationalSpace p h) : padicRationalSpace p S.h :=
  q a ∘ Fin.cast O.hh

theorem quotientLatticeImage_add (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (a b : padicRationalSpace p h) :
    quotientLatticeImage O q (a + b) = quotientLatticeImage O q a + quotientLatticeImage O q b := by
  unfold quotientLatticeImage
  rw [map_add]
  rfl

theorem quotientLatticeImage_zero (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) : quotientLatticeImage O q 0 = 0 := by
  unfold quotientLatticeImage
  rw [map_zero]
  rfl

theorem quotientLatticeImage_lat (hq : preservesLattice q) {a : padicRationalSpace p h} (ha : a ∈ padicIntLattice p h) :
    quotientLatticeImage O q a ∈ S.lat 0 :=
  comp_cast_mem_lat_zero O (hq a ha)

theorem quotientBasisImage_eq (i : Fin h) : quotientBasisImage O q i = quotientLatticeImage O q (Pi.single i 1) := rfl

def evalAtTorsion (hze : ∀ i, ze i ^ (p ^ m) = 1) : padicIntMvPowerSeries p h →+* ℂ_[p] :=
  polydiscEvalRingHom (fun i => ze i - 1) (norm_sub_one_lt_one_of_pow_prime_pow_eq_one hze)

theorem evalAtTorsion_apply (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) :
    evalAtTorsion hze f = taylorCoeffAt (fun i => ze i - 1) (MvPowerSeries.map (rankOneBaseCp p).ι f) 0 := by
  rw [evalAtTorsion, polydiscEvalRingHom_apply, taylorSeries_apply_eq_taylorCoeffAt]

theorem evalAtTorsion_single (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    evalAtTorsion hze (padicIntBinomialProduct (Pi.single i 1 : padicRationalSpace p h)) = ze i := by
  rw [padicIntBinomialProduct_single, evalAtTorsion, polydiscEvalRingHom_apply, eval_binomialSeries_one, add_sub_cancel]

theorem evalAtTorsion_norm (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) : ‖evalAtTorsion hze f‖ ≤ 1 := by
  rw [evalAtTorsion_apply, ← taylorSeriesAt_coeff, coeff_zero_eq_constantCoeff_apply]
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact norm_coeff_taylorSeriesAt_le_one (norm_sub_one_le_one_of_pow_prime_pow_eq_one hze) (polydisc_tay_int f) 0

theorem constantCoeff_torsionPullbackZp (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) :
    constantCoeff (torsionPullbackZp O Y q ze f) = O.io (evalAtTorsion hze f) := by
  rw [torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackCp_eq_subst, constantCoeff_subst_of_constantCoeff_eq_zero₂ (hasSubst_torsionSubstVar O Y q ze hq)
    (constantCoeff_torsionSubstVar O Y q ze hq), constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply,
    taylorSeriesAt_coeff, evalAtTorsion_apply]

theorem exists_radius_norm_rootOfUnity_sub_one_le (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖ze i - 1‖ ≤ r := by
  obtain ⟨k, -, hk⟩ := rad_exists hze (x := 0) zero_lt_one
  obtain ⟨h0, h1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) k)
  exact ⟨_, h0, h1, hk⟩

theorem torsionPullbackZp_mul (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) (f f' : padicIntMvPowerSeries p h) :
    torsionPullbackZp O Y q ze (f * f') = torsionPullbackZp O Y q ze f * torsionPullbackZp O Y q ze f' := by
  obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
  rw [torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackZp_eq_torsionPullbackCp, map_mul,
    torsionPullbackCp_mul hq hr0 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f hr0.le hr1)
      (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f' hr0.le hr1)]

theorem torsionPullbackZp_one (hq : preservesLattice q) : torsionPullbackZp O Y q ze 1 = 1 := by
  rw [torsionPullbackZp_eq_torsionPullbackCp, map_one, torsionPullbackCp_one hq]

theorem torsionPullbackZp_mem_integralPowerSeries (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) :
    torsionPullbackZp O Y q ze f ∈ S.integralPowerSeries :=
  torsionPullbackCp_mem_integralPowerSeries hq hze (polydisc_tay_int f)

theorem torsionPullbackZp_binomialProduct (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) {a : padicRationalSpace p h}
    (ha : a ∈ padicIntLattice p h) :
    torsionPullbackZp O Y q ze (padicIntBinomialProduct a) = C (O.io (evalAtTorsion hze (padicIntBinomialProduct a))) * Y.ua (quotientLatticeImage O q a) := by
  classical
  set LA := padicIntLattice p h with hLA
  set Φ : padicRationalSpace p h → S.PS := fun a => torsionPullbackZp O Y q ze (padicIntBinomialProduct a) with hΦ
  set Ψ : padicRationalSpace p h → S.PS := fun a =>
    C (O.io (evalAtTorsion hze (padicIntBinomialProduct a))) * Y.ua (quotientLatticeImage O q a) with hΨ
  have hΦ0 : Φ 0 = 1 := by simp only [hΦ, padicIntBinomialProduct_zero, torsionPullbackZp_one O Y hq]
  have hΨ0 : Ψ 0 = 1 := by
    simp only [hΨ, padicIntBinomialProduct_zero, map_one, quotientLatticeImage_zero, Y.unit_zero₂, mul_one]
  have hΦa : ∀ a ∈ LA, ∀ b ∈ LA, Φ (a + b) = Φ a * Φ b := by
    intro a ha b hb
    simp only [hΦ]
    rw [padicIntBinomialProduct_add ha hb, torsionPullbackZp_mul O Y hq hze]
  have hΨa : ∀ a ∈ LA, ∀ b ∈ LA, Ψ (a + b) = Ψ a * Ψ b := by
    intro a ha b hb
    simp only [hΨ]
    rw [padicIntBinomialProduct_add ha hb, map_mul, map_mul, map_mul, quotientLatticeImage_add,
      Y.unit_add₂ _ (quotientLatticeImage_lat O hq ha) _ (quotientLatticeImage_lat O hq hb)]
    ring
  have hΨneg : ∀ a ∈ LA, Ψ a * Ψ (-a) = 1 := fun a ha => by
    rw [← hΨa a ha (-a) (neg_mem ha), add_neg_cancel, hΨ0]
  set Q : padicRationalSpace p h → S.PS := fun a => Φ a * Ψ (-a) with hQ
  have hQ0 : Q 0 = 1 := by simp only [hQ, neg_zero, hΦ0, hΨ0, mul_one]
  have hQa : ∀ a ∈ LA, ∀ b ∈ LA, Q (a + b) = Q a * Q b := by
    intro a ha b hb
    simp only [hQ]
    rw [hΦa a ha b hb, neg_add, hΨa _ (neg_mem ha) _ (neg_mem hb)]
    ring
  have hQs : ∀ i : Fin h, Q (Pi.single i 1) = 1 := fun i => by
    simp only [hQ]
    have hΦs : Φ (Pi.single i 1) = Ψ (Pi.single i 1) := by
      simp only [hΦ, hΨ]
      obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
      rw [evalAtTorsion_single hze i, padicIntBinomialProduct_single, padicBinomialPow_one, torsionPullbackZp_eq_torsionPullbackCp, map_add, map_one, map_X,
        torsionPullbackCp_add hq hr0 hz (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i),
        torsionPullbackCp_one hq, torsionPullbackCp_X hq hr0 hz, quotientBasisImage_eq]
      ring
    rw [hΦs, hΨneg _ (padicIntLattice_single i)]
  have hQmem : ∀ b ∈ LA, Q b ∈ S.integralPowerSeries := fun b hb => by
    refine S.integralPowerSeries.mul_mem (torsionPullbackZp_mem_integralPowerSeries O Y hq hze _) ?_
    refine S.integralPowerSeries.mul_mem (fun I => ?_) (Y.unit_integral _ (quotientLatticeImage_lat O hq (neg_mem hb)))
    rw [coeff_C]
    split_ifs
    · rw [O.io_norm]; exact evalAtTorsion_norm hze _
    · simp
  have hQconst : ∀ b ∈ LA, constantCoeff (Q b) = 1 := fun b hb => by
    simp only [hQ, hΦ, hΨ]
    rw [map_mul, map_mul, constantCoeff_torsionPullbackZp O Y hq hze, constantCoeff_C,
      Y.unit_constantCoeff _ (quotientLatticeImage_lat O hq (neg_mem hb)), mul_one, ← map_mul, ← map_mul,
      ← padicIntBinomialProduct_add hb (neg_mem hb), add_neg_cancel, padicIntBinomialProduct_zero, map_one, map_one]
  have hnsm : ∀ b ∈ LA, ∀ n : ℕ, Q (n • b) = Q b ^ n := by
    intro b hb n
    induction n with
    | zero => rw [zero_smul, hQ0, pow_zero]
    | succ n ih => rw [succ_nsmul, hQa _ (AddSubgroup.nsmul_mem _ hb n) _ hb, ih, pow_succ]
  have hsum : ∀ (s : Finset (Fin h)) (v : Fin h → padicRationalSpace p h), (∀ i, v i ∈ LA) →
      Q (∑ i ∈ s, v i) = ∏ i ∈ s, Q (v i) := by
    intro s v hv
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, hQ0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        hQa _ (hv i) _ (AddSubgroup.sum_mem _ fun j _ => hv j), ih]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hQ1 : Q a = 1 := by
    refine eq_one_of_forall_integral_pow_prime_pow hp1 S.norm_p (Q a) fun k => ?_
    have ha' : ∀ i, ‖a i‖ ≤ 1 := ha
    set x : Fin h → ℤ_[p] := fun i => ⟨a i, ha' i⟩ with hx
    set n : Fin h → ℕ := fun i => (PadicInt.toZModPow k (x i)).val with hn
    have hdiv : ∀ i, ∃ y : ℤ_[p], x i - (n i : ℤ_[p]) = (p : ℤ_[p]) ^ k * y := by
      intro i
      have hker : x i - (n i : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
      obtain ⟨y, hy⟩ := hker
      exact ⟨y, hy⟩
    choose y hy using hdiv
    set b : padicRationalSpace p h := fun i => (y i : ℚ_[p]) with hb
    have hbm : b ∈ LA := fun i => (y i).2
    set nv : padicRationalSpace p h := ∑ i, n i • (Pi.single i 1 : padicRationalSpace p h) with hnv
    have hnvm : nv ∈ LA :=
      AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (padicIntLattice_single i) _
    have hpb : (p ^ k) • b ∈ LA := AddSubgroup.nsmul_mem _ hbm _
    have hnvj : ∀ j, nv j = (n j : ℚ_[p]) := fun j => by
      simp [hnv, Finset.sum_apply, Pi.single_apply]
    have hpbj : ∀ j, ((p ^ k) • b) j = (p : ℚ_[p]) ^ k * (y j : ℚ_[p]) := fun j => by
      simp [hb, nsmul_eq_mul]
    have hdec : a = nv + (p ^ k) • b := by
      funext j
      have hyj := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (hy j)
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hyj
      have hxj : ((x j : ℤ_[p]) : ℚ_[p]) = a j := rfl
      rw [hxj] at hyj
      rw [Pi.add_apply, hnvj, hpbj]
      linear_combination hyj
    refine ⟨Q b - 1, ?_, ?_, ?_⟩
    · rw [map_sub, hQconst b hbm, map_one, sub_self]
    · intro I
      exact S.integralPowerSeries.sub_mem (hQmem b hbm) S.integralPowerSeries.one_mem I
    · rw [add_sub_cancel, hdec, hQa _ hnvm _ hpb, hnsm b hbm, hnv,
        hsum _ _ (fun i => AddSubgroup.nsmul_mem _ (padicIntLattice_single i) _)]
      rw [Finset.prod_eq_one fun i _ => by rw [hnsm _ (padicIntLattice_single i), hQs i, one_pow], one_mul]
  have : Φ a = Q a * Ψ a := by
    simp only [hQ]
    rw [mul_assoc, mul_comm (Ψ (-a)), hΨneg a ha, mul_one]
  show Φ a = Ψ a
  rw [this, hQ1, one_mul]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
