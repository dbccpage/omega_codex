import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.JetDetermination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.BinomialSeries

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch
  AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def jetCoordList {h : ℕ} (l : Fin h) (t : Fin (h + 1)) : List (Fin h) :=
  Fin.cases [l] (fun k => [k, l]) t

theorem jetCoordList_len {h : ℕ} (l : Fin h) (t : Fin (h + 1)) :
    1 ≤ (jetCoordList l t).length ∧ (jetCoordList l t).length ≤ 2 := by
  cases t using Fin.cases <;> simp [jetCoordList]

def jetCoordWord {h : ℕ} (x : Fin (h * (h + 1))) : nonemptyWordLe h 2 :=
  ⟨jetCoordList (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2,
    jetCoordList_len _ _⟩

theorem jetCoordWord_apply {h : ℕ} (l : Fin h) (t : Fin (h + 1)) :
    (jetCoordWord (finProdFinEquiv (l, t))).1 = jetCoordList l t := by
  simp [jetCoordWord]

theorem jetCoordWord_bij {h : ℕ} : Function.Bijective (jetCoordWord (h := h)) := by
  constructor
  · intro x y hxy
    obtain ⟨⟨l, t⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨l', t'⟩, rfl⟩ := finProdFinEquiv.surjective y
    have h1 := congrArg Subtype.val hxy
    rw [jetCoordWord_apply, jetCoordWord_apply] at h1
    congr 1
    cases t using Fin.cases <;> cases t' using Fin.cases <;> simp_all [jetCoordList]
  · rintro ⟨w, hw1, hw2⟩
    match w, hw1, hw2 with
    | [l], _, _ => exact ⟨finProdFinEquiv (l, 0), Subtype.ext (by simp [jetCoordWord, jetCoordList])⟩
    | [k, l], _, _ =>
      exact ⟨finProdFinEquiv (l, k.succ), Subtype.ext (by simp [jetCoordWord, jetCoordList])⟩
    | [], h1, _ => simp at h1
    | _ :: _ :: _ :: _, _, h2 => simp at h2

theorem jetBasisIndex_eq {h : ℕ} (l : Fin h) (t : Fin (h + 1)) :
    jetBasisIndex (R := h) (finProdFinEquiv (l, t)) = (l, jetMultiIndex t) := by
  simp [jetBasisIndex]

theorem g4b_coeffMul {h : ℕ} {K : Type} [CommRing K] (F G : MvPowerSeries (Fin h) K) (i : Fin h) :
    coeff (Finsupp.single i 1) (F * G) =
      coeff 0 F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * coeff 0 G := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem g4b_prod_lin {h : ℕ} {K : Type} [CommRing K] (f : Fin h → MvPowerSeries (Fin h) K)
    (hf : ∀ j, coeff 0 (f j) = 1) (k : Fin h) (s : Finset (Fin h)) :
    coeff (Finsupp.single k 1) (∏ j ∈ s, f j) = ∑ j ∈ s, coeff (Finsupp.single k 1) (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  | insert a s ha ih =>
    have h0 : coeff 0 (∏ j ∈ s, f j) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_prod]
      exact Finset.prod_eq_one fun j _ => by rw [← coeff_zero_eq_constantCoeff_apply, hf j]
    rw [Finset.prod_insert ha, Finset.sum_insert ha, g4b_coeffMul, ih, hf a, h0]
    ring

theorem coeff_single_one_pw {h : ℕ} (j k : Fin h) (c : ℤ_[p]) :
    coeff (Finsupp.single k 1) (onePlusXPadicPow p j c) = if k = j then c else 0 := by
  rw [AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.coeff_binomialPower_eq_choose p]
  by_cases hkj : k = j
  · subst hkj
    simp
  · rw [if_neg hkj, if_neg]
    intro hs
    have := congrArg (fun M : Fin h →₀ ℕ => M k) hs
    simp [Ne.symm hkj] at this

theorem coeff_single_one_galoisSubstSeries {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (m k : Fin h) : coeff (Finsupp.single k 1) (galoisSubstSeries p a σ m) = a σ m k := by
  classical
  unfold galoisSubstSeries
  rw [map_sub, g4b_prod_lin _ (fun j => by
      rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_padicBinomialPow_eq_one j _),
    coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
  simp [coeff_single_one_pw p]

section Cases

variable {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
  (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
  (c : ℂ_[p]) (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p])
  {w w' : nonemptyWordLe h 2}

theorem g4b_jet11 {l j : Fin h} (hw : w.1 = [l]) (hw' : w'.1 = [j]) :
    foxJetMatrix p a U σ w w' = coeff 0 (U σ l j) := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem g4b_jet21 {k l j : Fin h} (hw : w.1 = [k, l]) (hw' : w'.1 = [j]) :
    foxJetMatrix p a U σ w w' = coeff (Finsupp.single k 1) (U σ l j) := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem g4b_jet12 {l m j : Fin h} (hw : w.1 = [l]) (hw' : w'.1 = [m, j]) :
    foxJetMatrix p a U σ w w' = 0 := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem g4b_jet22 {k l m j : Fin h} (hw : w.1 = [k, l]) (hw' : w'.1 = [m, j]) :
    foxJetMatrix p a U σ w w' = coeff 0 (U σ l j) * a σ m k := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem foxJetOfDeriv_singleton_singleton {l j : Fin h} (hw : w.1 = [l]) (hw' : w'.1 = [j]) :
    foxJetOfDeriv p c Th w w' = Th (l, 0) (j, 0) := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem foxJetOfDeriv_pair_singleton {k l j : Fin h} (hw : w.1 = [k, l]) (hw' : w'.1 = [j]) :
    foxJetOfDeriv p c Th w w' = Th (l, Finsupp.single k 1) (j, 0) / c := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem foxJetOfDeriv_singleton_pair {l m j : Fin h} (hw : w.1 = [l]) (hw' : w'.1 = [m, j]) :
    foxJetOfDeriv p c Th w w' = c * Th (l, 0) (j, Finsupp.single m 1) := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

theorem foxJetOfDeriv_pair_pair {k l m j : Fin h} (hw : w.1 = [k, l]) (hw' : w'.1 = [m, j]) :
    foxJetOfDeriv p c Th w w' = Th (l, Finsupp.single k 1) (j, Finsupp.single m 1) := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'
  simp only at hw hw'; subst hw hw'; rfl

end Cases

theorem g4b_ψ0 {h : ℕ} (l : Fin h) : (jetCoordWord (finProdFinEquiv (l, 0))).1 = [l] := by
  rw [jetCoordWord_apply]; rfl

theorem g4b_ψs {h : ℕ} (l k : Fin h) :
    (jetCoordWord (finProdFinEquiv (l, k.succ))).1 = [k, l] := by
  rw [jetCoordWord_apply]; simp [jetCoordList]

theorem g4b_V {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (x y : Fin (h * (h + 1))) :
    firstJetAction a U σ x y = repMatrixComplexPadic p (foxJetMatrix p a U) σ (jetCoordWord x) (jetCoordWord y) := by
  classical
  obtain ⟨⟨l, t⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, t'⟩, rfl⟩ := finProdFinEquiv.surjective y
  unfold firstJetAction repMatrixComplexPadic
  rw [jetBasisIndex_eq, jetBasisIndex_eq]
  cases t using Fin.cases with
  | zero =>
    cases t' using Fin.cases with
    | zero =>
      rw [g4b_jet11 p a U σ (g4b_ψ0 l) (g4b_ψ0 j)]
      simp [jetMultiIndex_zero]
    | succ m =>
      rw [g4b_jet12 p a U σ (g4b_ψ0 l) (g4b_ψs j m), jetMultiIndex_zero,
        jetMultiIndex_succ]
      have hP : (∏ k, galoisSubstSeries p a σ k ^ (Finsupp.single m 1 : Fin h →₀ ℕ) k) = galoisSubstSeries p a σ m := by
        rw [Finset.prod_eq_single m (fun k _ hk => by simp [Ne.symm hk])
          (fun hm => absurd (Finset.mem_univ m) hm)]
        simp
      rw [hP, coeff_zero_eq_constantCoeff_apply, map_mul, galoisSubstSeries_const, mul_zero, map_zero]
      simp [padicIntToComplexPadic]
  | succ k =>
    cases t' using Fin.cases with
    | zero =>
      rw [g4b_jet21 p a U σ (g4b_ψs l k) (g4b_ψ0 j)]
      simp [jetMultiIndex_zero, jetMultiIndex_succ]
    | succ m =>
      rw [g4b_jet22 p a U σ (g4b_ψs l k) (g4b_ψs j m), jetMultiIndex_succ,
        jetMultiIndex_succ]
      have hP : (∏ k, galoisSubstSeries p a σ k ^ (Finsupp.single m 1 : Fin h →₀ ℕ) k) = galoisSubstSeries p a σ m := by
        rw [Finset.prod_eq_single m (fun k _ hk => by simp [Ne.symm hk])
          (fun hm => absurd (Finset.mem_univ m) hm)]
        simp
      rw [hP, g4b_coeffMul, coeff_single_one_galoisSubstSeries p, coeff_zero_eq_constantCoeff_apply (galoisSubstSeries p a σ m),
        galoisSubstSeries_const, mul_zero, add_zero]

theorem g4b_entry (hp2 : p ≠ 2) {h : ℕ} (hR : 0 < h) {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (Θ : Fin (h * (h + 1)) → Fin (h * (h + 1)) → ℂ_[p])
    (hΘ : ∀ x y, hasSenDerivAt p H (firstJetAction a U) x y → y = infiniteMatrixMulVec p Θ x) (n : ℕ)
    (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]) (hTh : isNullColMatrix Th)
    (hD : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th) (x y : Fin (h * (h + 1))) :
    Θ x y = Th (jetBasisIndex x) (jetBasisIndex y) * sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex y).2.degree *
      (sharpRootEpsilonSubOne p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹ := by
  classical
  have hp3 : 3 ≤ p := three_le_prime_of_ne_two hp2
  have hc : sharpRootEpsilonSubOne p hp2 n ≠ 0 := sharpRootEpsilonSubOne_ne p hp3 n
  set c := sharpRootEpsilonSubOne p hp2 n with hcdef
  set b := jetBasisIndex (R := h) y with hb
  set e : Fin h × (Fin h →₀ ℕ) → ℂ_[p] := Pi.single b 1 with he
  have he0 : tendstoZeroCofinite p e := by
    unfold tendstoZeroCofinite
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.2
      ((Set.finite_singleton b).subset fun b' hb' => ?_))
    by_contra hne
    exact hb' (by rw [he, Pi.single_eq_of_ne (Set.mem_singleton_iff.not.1 hne)])
  have hpin := congrFun (firstJetMap_infiniteMatrixMulVec hp2 hR hM Θ hΘ n Th hTh hD e he0) x
  rw [firstJetMap_apply] at hpin
  have hL : infiniteMatrixMulVec p Th e (jetBasisIndex x) = Th (jetBasisIndex x) b := by
    unfold infiniteMatrixMulVec
    rw [tsum_eq_single b fun b' hb' => by rw [he, Pi.single_eq_of_ne hb', mul_zero]]
    rw [he, Pi.single_eq_same, mul_one]
  have hRt : infiniteMatrixMulVec p Θ (firstJetMap c e) x = Θ x y * (c ^ b.2.degree)⁻¹ := by
    unfold infiniteMatrixMulVec
    rw [tsum_eq_single y fun x' hx' => by
      rw [firstJetMap_apply, he, Pi.single_eq_of_ne (fun h' => hx' (jetBasisIndex_inj h')), zero_mul,
        mul_zero]]
    rw [firstJetMap_apply, he, ← hb, Pi.single_eq_same, one_mul]
  rw [hL, hRt] at hpin
  have hcb : c ^ b.2.degree ≠ 0 := pow_ne_zero _ hc
  have hcx : c ^ (jetBasisIndex (R := h) x).2.degree ≠ 0 := pow_ne_zero _ hc
  calc Θ x y = Θ x y * (c ^ b.2.degree)⁻¹ * c ^ b.2.degree := (inv_mul_cancel_right₀ hcb _).symm
    _ = Th (jetBasisIndex x) b * (c ^ (jetBasisIndex (R := h) x).2.degree)⁻¹ * c ^ b.2.degree := by
      rw [← hpin]
    _ = _ := by ring

theorem jetOfDerivIsDeriv_holds : jetOfDerivIsDeriv p := by
  intro hp2 h H a U n Th hM hTh hD
  rcases Nat.eq_zero_or_pos h with rfl | hR
  · have hE : IsEmpty (nonemptyWordLe 0 2) := ⟨fun w => by
      obtain ⟨w, h1, -⟩ := w
      cases w with
      | nil => simp at h1
      | cons x _ => exact x.elim0⟩
    refine ⟨fun v w _ _ => funext fun i => hE.elim i, fun v _ ε hε =>
      ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩⟩
    simp only [vectorSupNorm]
    rw [Real.iSup_of_isEmpty]
    exact hε
  · have hp3 : 3 ≤ p := three_le_prime_of_ne_two hp2
    have hc : sharpRootEpsilonSubOne p hp2 n ≠ 0 := sharpRootEpsilonSubOne_ne p hp3 n
    obtain ⟨Θ, hΘ⟩ := exists_matrix_senDeriv_firstJetAction hp2 hR hM n Th hD
    have hne : Nonempty (Fin (h * (h + 1))) := ⟨⟨0, Nat.mul_pos hR (Nat.succ_pos h)⟩⟩
    have hDer : isSenDerivMatrix p H (firstJetAction a U) Θ := by
      refine ⟨fun v w _ hvw => hΘ v w hvw, fun y0 _ ε hε => ?_⟩
      obtain ⟨K, hKd⟩ : ∃ K : ℝ, 1 + ‖sharpRootEpsilonSubOne p hp2 n‖⁻¹ = K := ⟨_, rfl⟩
      have hK : 0 < K := by rw [← hKd]; positivity
      obtain ⟨k, a', u, hu, hlt⟩ := hD.2 (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y0)
        (firstJetLift_c0 _ y0) (ε / K) (div_pos hε hK)
      refine ⟨k, a', fun l => firstJetMap (sharpRootEpsilonSubOne p hp2 n) (u l),
        fun l => ⟨tendsto_cofinite_zero_of_finite p _, ?_⟩, ?_⟩
      · obtain ⟨w, hw⟩ := (hu l).2
        exact ⟨_, hasSenDerivAt_firstJetMap hp2 hR hM n (hu l).1 hw⟩
      · have hJ : y0 - ∑ l, a' l • firstJetMap (sharpRootEpsilonSubOne p hp2 n) (u l) =
            firstJetMap (sharpRootEpsilonSubOne p hp2 n) (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y0 - ∑ l, a' l • u l) := by
          rw [map_sub, map_sum, firstJetMap_lift hc]
          simp only [map_smul]
        rw [hJ]
        have hc0 : tendstoZeroCofinite p (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y0 - ∑ l, a' l • u l) := by
          have t1 := (firstJetLift_c0 (sharpRootEpsilonSubOne p hp2 n) y0).sub
            (tendsto_finsetSum Finset.univ fun l _ => ((hu l).1).const_mul (a' l))
          unfold tendstoZeroCofinite
          convert t1 using 1
          · funext b
            simp [Finset.sum_apply]
          · simp
        calc vectorSupNorm p (firstJetMap (sharpRootEpsilonSubOne p hp2 n)
              (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y0 - ∑ l, a' l • u l))
            ≤ K * vectorSupNorm p (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y0 - ∑ l, a' l • u l) := by
              unfold vectorSupNorm
              refine ciSup_le fun x => ?_
              rw [← hKd]
              exact firstJetMap_le _ hc0 x
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt hK
          _ = ε := by field_simp
    set e := Equiv.ofBijective _ (jetCoordWord_bij (h := h))
    have hfe : ∀ x, e.symm (jetCoordWord x) = x := fun x => e.symm_apply_apply x
    have hV : ∀ σ i i', firstJetAction a U σ (e.symm i) (e.symm i') =
        repMatrixComplexPadic p (foxJetMatrix p a U) σ i i' := by
      intro σ i i'
      obtain ⟨x, rfl⟩ := jetCoordWord_bij.2 i
      obtain ⟨y, rfl⟩ := jetCoordWord_bij.2 i'
      rw [hfe, hfe, g4b_V]
    have key := g1_deriv p e.symm H (repMatrixComplexPadic p (foxJetMatrix p a U)) (firstJetAction a U) Θ hV hDer
    convert key using 1
    funext w w'
    obtain ⟨x, rfl⟩ := jetCoordWord_bij.2 w
    obtain ⟨y, rfl⟩ := jetCoordWord_bij.2 w'
    rw [hfe, hfe, g4b_entry p hp2 hR hM Θ hΘ n Th hTh hD x y]
    obtain ⟨⟨l, t⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j, t'⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [jetBasisIndex_eq, jetBasisIndex_eq]
    have hd0 : (0 : Fin h →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
    cases t using Fin.cases with
    | zero =>
      cases t' using Fin.cases with
      | zero =>
        rw [foxJetOfDeriv_singleton_singleton p _ Th (g4b_ψ0 l) (g4b_ψ0 j)]
        simp [jetMultiIndex_zero, hd0]
      | succ m =>
        rw [foxJetOfDeriv_singleton_pair p _ Th (g4b_ψ0 l) (g4b_ψs j m)]
        simp only [jetMultiIndex_zero, jetMultiIndex_succ, hd0, Finsupp.degree_single, pow_zero,
          pow_one, inv_one, mul_one]
        ring
    | succ k =>
      cases t' using Fin.cases with
      | zero =>
        rw [foxJetOfDeriv_pair_singleton p _ Th (g4b_ψs l k) (g4b_ψ0 j)]
        simp only [jetMultiIndex_zero, jetMultiIndex_succ, hd0, Finsupp.degree_single, pow_zero,
          pow_one, mul_one]
        rw [div_eq_mul_inv]
      | succ m =>
        rw [foxJetOfDeriv_pair_pair p _ Th (g4b_ψs l k) (g4b_ψs j m)]
        simp only [jetMultiIndex_succ, Finsupp.degree_single, pow_one]
        field_simp

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
