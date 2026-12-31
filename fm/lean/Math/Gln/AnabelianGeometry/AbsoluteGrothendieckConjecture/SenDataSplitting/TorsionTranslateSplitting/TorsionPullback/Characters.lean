import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Character
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Pullback


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.PolydiscTaylorSeries.Gd MvPowerSeries Filter Topology

noncomputable section

section Gen

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

end Gen

section ConstSub

variable {K : Type*} [CommRing K] {h g : ℕ}

end ConstSub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
    (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]} {m : ℕ}

def latticeMapCast (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (a : padicRationalSpace p h) : padicRationalSpace p S.h :=
  q a ∘ Fin.cast O.hh

theorem latticeMapCast_add (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (a b : padicRationalSpace p h) :
    latticeMapCast O q (a + b) = latticeMapCast O q a + latticeMapCast O q b := by
  unfold latticeMapCast
  rw [map_add]
  rfl

theorem latticeMapCast_zero (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) : latticeMapCast O q 0 = 0 := by
  unfold latticeMapCast
  rw [map_zero]
  rfl

theorem latticeMapCast_lat (hq : preservesLattice q) {a : padicRationalSpace p h} (ha : a ∈ padicIntLattice p h) :
    latticeMapCast O q a ∈ S.lat 0 :=
  cast_lat O (hq a ha)

theorem basisImage_eq_latticeMapCast_single (i : Fin h) : cg_b O q i = latticeMapCast O q (Pi.single i 1) := rfl

theorem pullZ_const (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) :
    constantCoeff (torsionCosetPullbackPadicInt O Y q ze f) = O.io (evalAtTorsion hze f) := by
  rw [pullZ_eq, torsionCosetPullback_eq_subst, constantCoeff_subst_of_constantCoeff_eq_zero₂ (hasSubst_torsionCosetSubst O Y q ze hq)
    (constantCoeff_torsionCosetSubst O Y q ze hq), constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply,
    taylorSeriesAt_coeff, evalAtTorsion_apply]

theorem pullZ_mul (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) (f f' : padicIntMvPowerSeries p h) :
    torsionCosetPullbackPadicInt O Y q ze (f * f') = torsionCosetPullbackPadicInt O Y q ze f * torsionCosetPullbackPadicInt O Y q ze f' := by
  obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
  rw [pullZ_eq, pullZ_eq, pullZ_eq, map_mul,
    torsionCosetPullback_mul hq hr0 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f hr0.le hr1)
      (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f' hr0.le hr1)]

theorem pullZ_one (hq : preservesLattice q) : torsionCosetPullbackPadicInt O Y q ze 1 = 1 := by
  rw [pullZ_eq, map_one, torsionCosetPullback_one hq]

theorem pullZ_int (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) :
    torsionCosetPullbackPadicInt O Y q ze f ∈ S.integralPowerSeries :=
  torsionCosetPullback_mem_integralPowerSeries hq hze (polydisc_tay_int f)

theorem torsionCosetPullback_binomialProduct (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) {a : padicRationalSpace p h}
    (ha : a ∈ padicIntLattice p h) :
    torsionCosetPullbackPadicInt O Y q ze (padicIntBinomialProduct a) = C (O.io (evalAtTorsion hze (padicIntBinomialProduct a))) * Y.ua (latticeMapCast O q a) := by
  classical
  set LA := padicIntLattice p h with hLA
  set Φ : padicRationalSpace p h → S.PS := fun a => torsionCosetPullbackPadicInt O Y q ze (padicIntBinomialProduct a) with hΦ
  set Ψ : padicRationalSpace p h → S.PS := fun a =>
    C (O.io (evalAtTorsion hze (padicIntBinomialProduct a))) * Y.ua (latticeMapCast O q a) with hΨ
  have hΦ0 : Φ 0 = 1 := by simp only [hΦ, padicIntBinomialProduct_zero, pullZ_one O Y hq]
  have hΨ0 : Ψ 0 = 1 := by
    simp only [hΨ, padicIntBinomialProduct_zero, map_one, latticeMapCast_zero, Y.unit_zero₂, mul_one]
  have hΦa : ∀ a ∈ LA, ∀ b ∈ LA, Φ (a + b) = Φ a * Φ b := by
    intro a ha b hb
    simp only [hΦ]
    rw [padicIntBinomialProduct_add ha hb, pullZ_mul O Y hq hze]
  have hΨa : ∀ a ∈ LA, ∀ b ∈ LA, Ψ (a + b) = Ψ a * Ψ b := by
    intro a ha b hb
    simp only [hΨ]
    rw [padicIntBinomialProduct_add ha hb, map_mul, map_mul, map_mul, latticeMapCast_add,
      Y.unit_add₂ _ (latticeMapCast_lat O hq ha) _ (latticeMapCast_lat O hq hb)]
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
      rw [evalAtTorsion_single hze i, padicIntBinomialProduct_single, padicBinomialPow_one, pullZ_eq, map_add, map_one, map_X,
        torsionCosetPullback_add hq hr0 hz (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i),
        torsionCosetPullback_one hq, P_X hq hr0 hz, basisImage_eq_latticeMapCast_single]
      ring
    rw [hΦs, hΨneg _ (padicIntLattice_single i)]
  have hQmem : ∀ b ∈ LA, Q b ∈ S.integralPowerSeries := fun b hb => by
    refine S.integralPowerSeries.mul_mem (pullZ_int O Y hq hze _) ?_
    refine S.integralPowerSeries.mul_mem (fun I => ?_) (Y.unit_integral _ (latticeMapCast_lat O hq (neg_mem hb)))
    rw [coeff_C]
    split_ifs
    · rw [O.io_norm]; exact evalAtTorsion_norm hze _
    · simp
  have hQconst : ∀ b ∈ LA, constantCoeff (Q b) = 1 := fun b hb => by
    simp only [hQ, hΦ, hΨ]
    rw [map_mul, map_mul, pullZ_const O Y hq hze, constantCoeff_C,
      Y.unit_constantCoeff _ (latticeMapCast_lat O hq (neg_mem hb)), mul_one, ← map_mul, ← map_mul,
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

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
