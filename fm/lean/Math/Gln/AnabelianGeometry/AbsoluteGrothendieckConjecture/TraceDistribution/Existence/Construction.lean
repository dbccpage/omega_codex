import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mem_normalizer_coe_of_normal (N : Subgroup F) (hN : N.Normal) (d : F) :
    d ∈ Subgroup.normalizer (N : Set F) :=
  Subgroup.mem_normalizer_iff.2 fun x =>
    ⟨fun hx => hN.conj_mem x hx d, fun hx => by simpa [mul_assoc] using hN.conj_mem _ hx d⁻¹⟩

end Group

section Choice
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

def traceLevel {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (N : Subgroup F)
    (hN : IsOpen (N : Set F)) : ℕ :=
  Classical.choose (hCA.1.2.2.2.2 N hN)

def traceExponentSet {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (N : Subgroup F)
    (hN : IsOpen (N : Set F)) : Finset ℤ_[p] :=
  Classical.choose (Classical.choose_spec (hCA.1.2.2.2.2 N hN))

theorem kills_traceLevel_traceExponentSet {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (N : Subgroup F)
    (hN : IsOpen (N : Set F)) : Kills p φ E N (traceLevel p hCA N hN) (traceExponentSet p hCA N hN) :=
  Classical.choose_spec (Classical.choose_spec (hCA.1.2.2.2.2 N hN))

def exponentEndomorphism (hD1 : D1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E)
    (N : Subgroup F) (hN : IsOpen (N : Set F)) : Module.End ℚ_[p] (ContinuousPadicHoms p N) :=
  Classical.choose (hD1 F φ E hCA N hN _ _ (kills_traceLevel_traceExponentSet p hCA N hN))

theorem exponentEndomorphism_spec (hD1 : D1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E)
    (N : Subgroup F) (hN : IsOpen (N : Set F)) :
    IsWeightEndomorphism p φ E N (traceLevel p hCA N hN) (exponentEndomorphism p hD1 hCA N hN) :=
  (Classical.choose_spec (hD1 F φ E hCA N hN _ _ (kills_traceLevel_traceExponentSet p hCA N hN))).1

def conjugationEndomorphism (hC1 : C1_Cut p) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal) (x : F) :
    Module.End ℚ_[p] (ContinuousPadicHoms p N) :=
  Classical.choose (hC1 F N hN x (mem_normalizer_coe_of_normal N hn x))

theorem conjugationEndomorphism_spec (hC1 : C1_Cut p) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal)
    (x : F) : IsConjugationEndomorphism p N x (conjugationEndomorphism p hC1 N hN hn x) :=
  (Classical.choose_spec (hC1 F N hN x (mem_normalizer_coe_of_normal N hn x))).1

def indexNormalizedTrace (hD1 : D1_Cut p) (hC1 : C1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]}
    (hCA : CoreAb p φ E) (m : ℤ_[p]) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal)
    (x : F) : ℚ_[p] :=
  LinearMap.trace ℚ_[p] (ContinuousPadicHoms p N)
    (exponentEndomorphism p hD1 hCA N hN * (exponentEndomorphism p hD1 hCA N hN - (m : ℚ_[p]) • 1) * conjugationEndomorphism p hC1 N hN hn x) /
    (N.index : ℚ_[p])

def cosetTraceSum (hD1 : D1_Cut p) (hC1 : C1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]}
    (hCA : CoreAb p φ E) (m : ℤ_[p]) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal)
    (f : LocallyConstant F ℂ_[p]) : ℂ_[p] :=
  ∑ᶠ q : F ⧸ N, f (Quotient.out q) *
    algebraMap ℚ_[p] ℂ_[p] (indexNormalizedTrace p hD1 hC1 hCA m N hN hn (Quotient.out q))

theorem cosetTraceSum_le (hsum : traceCosetSumFormula p) (hD1 : D1_Cut p) (hC1 : C1_Cut p) {φ : MulAut F}
    {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (m : ℤ_[p]) (N N'' : Subgroup F)
    (hN : IsOpen (N : Set F)) (hn : N.Normal) (hN'' : IsOpen (N'' : Set F)) (hn'' : N''.Normal)
    (hle : N'' ≤ N) (f : LocallyConstant F ℂ_[p]) (hf : ∀ x y, x⁻¹ * y ∈ N → f x = f y) :
    cosetTraceSum p hD1 hC1 hCA m N'' hN'' hn'' f = cosetTraceSum p hD1 hC1 hCA m N hN hn f := by
  classical
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  haveI : Finite (F ⧸ N'') := Subgroup.quotient_finite_of_isOpen N'' hN''
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  letI : Fintype (F ⧸ N'') := Fintype.ofFinite _
  have hi : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hi'' : N''.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx : (N''.index : ℚ_[p]) = (N''.relIndex N : ℚ_[p]) * (N.index : ℚ_[p]) := by
    rw [← Subgroup.relIndex_mul_index hle, Nat.cast_mul]
  have hr : (N''.relIndex N : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hidx
    exact hi'' (by exact_mod_cast hidx)
  have hiQ : (N.index : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hi
  unfold cosetTraceSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let g : F ⧸ N'' → F ⧸ N := fun q => ((Quotient.out q : F) : F ⧸ N)
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hmem : ∀ i : F ⧸ N'', g i = q ↔ (Quotient.out q)⁻¹ * Quotient.out i ∈ N := by
    intro i
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  have exists_place_above₆ : ∀ i ∈ Finset.univ.filter (fun i => g i = q), f (Quotient.out i) = f (Quotient.out q) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact (hf _ _ ((hmem i).1 hi.2)).symm
  rw [Finset.sum_congr rfl fun i hi => by rw [exists_place_above₆ i hi], ← Finset.mul_sum, ← map_sum]
  congr 2
  have hS := hsum F φ E m hCA N N'' hN hN'' hn'' hle (Quotient.out q) (mem_normalizer_coe_of_normal N hn _) _ _ _ _
    (exponentEndomorphism p hD1 hCA N hN) (conjugationEndomorphism p hC1 N hN hn (Quotient.out q)) (exponentEndomorphism p hD1 hCA N'' hN'')
    (conjugationEndomorphism p hC1 N'' hN'' hn'') (kills_traceLevel_traceExponentSet p hCA N hN) (exponentEndomorphism_spec p hD1 hCA N hN)
    (conjugationEndomorphism_spec p hC1 N hN hn _) (kills_traceLevel_traceExponentSet p hCA N'' hN'') (exponentEndomorphism_spec p hD1 hCA N'' hN'')
    (fun x => conjugationEndomorphism_spec p hC1 N'' hN'' hn'' x)
  rw [finsum_mem_eq_toFinset_sum] at hS
  have hset : ({q'' : F ⧸ N'' | (Quotient.out q)⁻¹ * Quotient.out q'' ∈ N} : Set (F ⧸ N'')).toFinset =
      Finset.univ.filter (fun i => g i = q) := by
    ext i
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmem i).symm
  rw [hset] at hS
  unfold indexNormalizedTrace
  rw [← Finset.sum_div, hS, hidx, mul_div_mul_left _ _ hr]

end Choice

section Dist
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem cosetTraceSum_add (hD1 : D1_Cut p) (hC1 : C1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]}
    (hCA : CoreAb p φ E) (m : ℤ_[p]) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal)
    (f g : LocallyConstant F ℂ_[p]) :
    cosetTraceSum p hD1 hC1 hCA m N hN hn (f + g) =
      cosetTraceSum p hD1 hC1 hCA m N hN hn f + cosetTraceSum p hD1 hC1 hCA m N hN hn g := by
  classical
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  unfold cosetTraceSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LocallyConstant.coe_add, Pi.add_apply, add_mul]

theorem cosetTraceSum_smul (hD1 : D1_Cut p) (hC1 : C1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]}
    (hCA : CoreAb p φ E) (m : ℤ_[p]) (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal)
    (a : ℂ_[p]) (f : LocallyConstant F ℂ_[p]) :
    cosetTraceSum p hD1 hC1 hCA m N hN hn (a • f) = a * cosetTraceSum p hD1 hC1 hCA m N hN hn f := by
  classical
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  letI : Fintype (F ⧸ N) := Fintype.ofFinite _
  unfold cosetTraceSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

def constancySubgroup (hloc : locallyConstantFactorsThroughCosets p) (f : LocallyConstant F ℂ_[p]) : Subgroup F :=
  Classical.choose (hloc F f)

theorem constancySubgroup_spec₃ (hloc : locallyConstantFactorsThroughCosets p) (f : LocallyConstant F ℂ_[p]) :
    IsOpen (constancySubgroup p hloc f : Set F) ∧ (constancySubgroup p hloc f).Normal ∧
      ∀ x y, x⁻¹ * y ∈ constancySubgroup p hloc f → f x = f y :=
  Classical.choose_spec (hloc F f)

def traceDistributionFun (hloc : locallyConstantFactorsThroughCosets p) (hD1 : D1_Cut p) (hC1 : C1_Cut p) {φ : MulAut F}
    {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (m : ℤ_[p]) (f : LocallyConstant F ℂ_[p]) : ℂ_[p] :=
  cosetTraceSum p hD1 hC1 hCA m (constancySubgroup p hloc f) (constancySubgroup_spec₃ p hloc f).1 (constancySubgroup_spec₃ p hloc f).2.1 f

theorem normal_inf_of_normal (A B : Subgroup F) (hA : A.Normal) (hB : B.Normal) : (A ⊓ B).Normal := by
  haveI := hA
  haveI := hB
  infer_instance

theorem traceDistributionFun_eq (hsum : traceCosetSumFormula p) (hloc : locallyConstantFactorsThroughCosets p) (hD1 : D1_Cut p)
    (hC1 : C1_Cut p) {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (m : ℤ_[p])
    (N : Subgroup F) (hN : IsOpen (N : Set F)) (hn : N.Normal) (f : LocallyConstant F ℂ_[p])
    (hf : ∀ x y, x⁻¹ * y ∈ N → f x = f y) :
    traceDistributionFun p hloc hD1 hC1 hCA m f = cosetTraceSum p hD1 hC1 hCA m N hN hn f := by
  obtain ⟨h1, h2, h3⟩ := constancySubgroup_spec₃ p hloc f
  have hMo : IsOpen ((constancySubgroup p hloc f ⊓ N : Subgroup F) : Set F) := by
    rw [Subgroup.coe_inf]
    exact h1.inter hN
  have hMn := normal_inf_of_normal _ _ h2 hn
  unfold traceDistributionFun
  rw [← cosetTraceSum_le p hsum hD1 hC1 hCA m _ _ h1 h2 hMo hMn inf_le_left f h3,
    cosetTraceSum_le p hsum hD1 hC1 hCA m _ _ hN hn hMo hMn inf_le_right f hf]

def traceDistribution (hsum : traceCosetSumFormula p) (hloc : locallyConstantFactorsThroughCosets p) (hD1 : D1_Cut p) (hC1 : C1_Cut p)
    {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (m : ℤ_[p]) : Dist p F where
  toFun := traceDistributionFun p hloc hD1 hC1 hCA m
  map_add' f g := by
    obtain ⟨a1, a2, a3⟩ := constancySubgroup_spec₃ p hloc f
    obtain ⟨b1, b2, b3⟩ := constancySubgroup_spec₃ p hloc g
    have hMo : IsOpen ((constancySubgroup p hloc f ⊓ constancySubgroup p hloc g : Subgroup F) : Set F) := by
      rw [Subgroup.coe_inf]
      exact a1.inter b1
    have hMn := normal_inf_of_normal _ _ a2 b2
    have hf : ∀ x y, x⁻¹ * y ∈ constancySubgroup p hloc f ⊓ constancySubgroup p hloc g → f x = f y :=
      fun x y h => a3 x y (Subgroup.mem_inf.1 h).1
    have hg : ∀ x y, x⁻¹ * y ∈ constancySubgroup p hloc f ⊓ constancySubgroup p hloc g → g x = g y :=
      fun x y h => b3 x y (Subgroup.mem_inf.1 h).2
    have hfg : ∀ x y, x⁻¹ * y ∈ constancySubgroup p hloc f ⊓ constancySubgroup p hloc g → (f + g) x = (f + g) y := by
      intro x y h
      rw [LocallyConstant.coe_add, Pi.add_apply, Pi.add_apply, hf x y h, hg x y h]
    rw [traceDistributionFun_eq p hsum hloc hD1 hC1 hCA m _ hMo hMn _ hfg,
      traceDistributionFun_eq p hsum hloc hD1 hC1 hCA m _ hMo hMn _ hf,
      traceDistributionFun_eq p hsum hloc hD1 hC1 hCA m _ hMo hMn _ hg, cosetTraceSum_add]
  map_smul' a f := by
    obtain ⟨a1, a2, a3⟩ := constancySubgroup_spec₃ p hloc f
    have haf : ∀ x y, x⁻¹ * y ∈ constancySubgroup p hloc f → (a • f) x = (a • f) y := by
      intro x y h
      rw [LocallyConstant.coe_smul, Pi.smul_apply, Pi.smul_apply, a3 x y h]
    rw [RingHom.id_apply, smul_eq_mul, traceDistributionFun_eq p hsum hloc hD1 hC1 hCA m _ a1 a2 _ haf,
      cosetTraceSum_smul]
    rfl

theorem rat_traceDistribution (hsum : traceCosetSumFormula p) (hloc : locallyConstantFactorsThroughCosets p) (hD1 : D1_Cut p) (hC1 : C1_Cut p)
    {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (m : ℤ_[p]) :
    Rat p (traceDistribution p hsum hloc hD1 hC1 hCA m) := by
  classical
  intro f S hf
  obtain ⟨a1, a2, a3⟩ := constancySubgroup_spec₃ p hloc f
  haveI : Finite (F ⧸ constancySubgroup p hloc f) := Subgroup.quotient_finite_of_isOpen _ a1
  letI : Fintype (F ⧸ constancySubgroup p hloc f) := Fintype.ofFinite _
  show traceDistributionFun p hloc hD1 hC1 hCA m f ∈ _
  unfold traceDistributionFun cosetTraceSum
  rw [finsum_eq_sum_of_fintype]
  refine ⟨∑ q : F ⧸ constancySubgroup p hloc f, if Quotient.out q ∈ S then
    indexNormalizedTrace p hD1 hC1 hCA m _ a1 a2 (Quotient.out q) else 0, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : Quotient.out q ∈ S
  · rw [if_pos h, (hf _).1 h, one_mul]
  · rw [if_neg h, (hf _).2 h, zero_mul, map_zero]

theorem pin_traceDistribution (hsum : traceCosetSumFormula p) (hloc : locallyConstantFactorsThroughCosets p) (hD1 : D1_Cut p) (hC1 : C1_Cut p)
    {φ : MulAut F} {E : ℤ_[p] → ℤ_[p]} (hCA : CoreAb p φ E) (m : ℤ_[p]) :
    Pin p φ E m (traceDistribution p hsum hloc hD1 hC1 hCA m) := by
  classical
  intro N hN d hd j W D c hK hD hC f hf
  obtain ⟨k1, k2, k3⟩ := normalCore_isOpen_normal_le N hN
  have hfc : ∀ x y, x⁻¹ * y ∈ N.normalCore → f x = f y := by
    intro x y h
    have hxy : x⁻¹ * y ∈ N := k3 h
    by_cases hx : d⁻¹ * x ∈ N
    · have hy : d⁻¹ * y ∈ N := by
        have := N.mul_mem hx hxy
        simpa [mul_assoc] using this
      rw [(hf x).1 hx, (hf y).1 hy]
    · have hy : d⁻¹ * y ∉ N := by
        intro hy
        apply hx
        have := N.mul_mem hy (N.inv_mem hxy)
        simpa [mul_assoc] using this
      rw [(hf x).2 hx, (hf y).2 hy]
  haveI : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  haveI : Finite (F ⧸ N.normalCore) := Subgroup.quotient_finite_of_isOpen _ k1
  letI : Fintype (F ⧸ N.normalCore) := Fintype.ofFinite _
  have hi : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hi2 : N.normalCore.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx : (N.normalCore.index : ℚ_[p]) =
      (N.normalCore.relIndex N : ℚ_[p]) * (N.index : ℚ_[p]) := by
    rw [← Subgroup.relIndex_mul_index k3, Nat.cast_mul]
  have hr : (N.normalCore.relIndex N : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hidx
    exact hi2 (by exact_mod_cast hidx)
  show traceDistributionFun p hloc hD1 hC1 hCA m f = _
  rw [traceDistributionFun_eq p hsum hloc hD1 hC1 hCA m _ k1 k2 f hfc]
  unfold cosetTraceSum
  rw [finsum_eq_sum_of_fintype]
  have hS := hsum F φ E m hCA N N.normalCore hN k1 k2 k3 d hd j _ W _ D c
    (exponentEndomorphism p hD1 hCA _ k1) (conjugationEndomorphism p hC1 _ k1 k2) hK hD hC (kills_traceLevel_traceExponentSet p hCA _ k1)
    (exponentEndomorphism_spec p hD1 hCA _ k1) (fun x => conjugationEndomorphism_spec p hC1 _ k1 k2 x)
  rw [finsum_mem_eq_toFinset_sum, Set.toFinset_setOf] at hS
  have hterm : ∀ q : F ⧸ N.normalCore, f (Quotient.out q) *
      algebraMap ℚ_[p] ℂ_[p] (indexNormalizedTrace p hD1 hC1 hCA m _ k1 k2 (Quotient.out q)) =
      algebraMap ℚ_[p] ℂ_[p] (if d⁻¹ * Quotient.out q ∈ N then
        indexNormalizedTrace p hD1 hC1 hCA m _ k1 k2 (Quotient.out q) else 0) := by
    intro q
    by_cases h : d⁻¹ * Quotient.out q ∈ N
    · rw [if_pos h, (hf _).1 h, one_mul]
    · rw [if_neg h, (hf _).2 h, zero_mul, map_zero]
  rw [Finset.sum_congr rfl fun q _ => hterm q, ← map_sum, ← Finset.sum_filter]
  congr 1
  unfold indexNormalizedTrace
  rw [← Finset.sum_div, hS, hidx, mul_div_mul_left _ _ hr]

end Dist

theorem T1_of_cuts (hloc : locallyConstantFactorsThroughCosets p) (hsum : traceCosetSumFormula p) (hD1 : D1_Cut p)
    (hC1 : C1_Cut p) : T1_Cut p := by
  intro F _ _ _ _ _ _ φ E m hCA
  exact ⟨traceDistribution p hsum hloc hD1 hC1 hCA m, rat_traceDistribution p hsum hloc hD1 hC1 hCA m,
    pin_traceDistribution p hsum hloc hD1 hC1 hCA m⟩

end
end AbsoluteGrothendieck.SecondMomentModules.T1
