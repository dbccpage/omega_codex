import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.SeparationOfPlaces
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.GammaFactorProducts
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.Main
section
open scoped Classical
noncomputable section
namespace CMBaseChange.ArchimedeanSeparation
open AutomorphicRepresentationsGL DirichletSeriesPositivity BaseChangeAndInduction.Ar
def RealPartsLeHalfWeight (X : Multiset (ℤ × ℂ)) : Prop := ∀ x ∈ X, 2 * |x.2.re| ≤ |(x.1 : ℝ)|
theorem ord_eq2 {X : Multiset (ℤ × ℂ)} (hX : RealPartsLeHalfWeight X) {t : ℂ} (ht : t.re < 1 / 2) :
    (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum = P X t := by
  unfold P
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  have b := le_abs_self x.2.re
  have c := hX x hx
  have : pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2) = 0 := pole_of_pos (by simp; linarith)
  rw [this, sub_zero]
theorem P_zero2 {X : Multiset (ℤ × ℂ)} (hX : RealPartsLeHalfWeight X) {t : ℂ} (ht : 1 / 2 ≤ t.re) : P X t = 0 := by
  unfold P
  refine Multiset.sum_eq_zero fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  have b := neg_abs_le x.2.re
  have c := hX x hx
  exact pole_of_pos (by simp [yv]; linarith)
theorem core2 {X Y : Multiset (ℤ × ℂ)} (hX : RealPartsLeHalfWeight X) (hY : RealPartsLeHalfWeight Y) {C : ℂ} (hC : C ≠ 0)
    (e : BaseChangeAndInduction.MeromorphicEq (gR X) fun s => C * gR Y s) : X.map yv = Y.map yv := by
  have hP : ∀ t, P X t = P Y t := fun t => by
    by_cases ht : t.re < 1 / 2
    · have o1 := (hasOrd_gammaQuotient X t).2
      have o2 := ((hasOrd_zero (f := fun _ => C) analyticAt_const hC).mul (hasOrd_gammaQuotient Y t)).2
      rw [e.order t] at o1
      rw [o1, zero_add] at o2
      have := WithTop.coe_injective o2
      rwa [ord_eq2 hX ht, ord_eq2 hY ht] at this
    · rw [P_zero2 hX (not_lt.1 ht), P_zero2 hY (not_lt.1 ht)]
  ext y
  have a := P_succ X (-y)
  have b := P_succ Y (-y)
  rw [neg_neg, hP, hP] at a
  rw [neg_neg] at b
  have : ((X.map yv).count y : ℤ) = (Y.map yv).count y := by linarith
  exact_mod_cast this
variable {ι : Type} [Fintype ι]
def realPartBound (X Y : ι → Multiset (ℤ × ℂ)) : ℕ := ∑ i, ((X i + Y i).map fun x => ⌈|x.2.re|⌉₊).sum
theorem abs_re_le_realPartBound {X Y : ι → Multiset (ℤ × ℂ)} {i x} (h : x ∈ X i ∨ x ∈ Y i) : |x.2.re| ≤ realPartBound X Y := by
  have h1 : ⌈|x.2.re|⌉₊ ≤ ((X i + Y i).map fun x => ⌈|x.2.re|⌉₊).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x : ℤ × ℂ => ⌈|x.2.re|⌉₊) (Multiset.mem_add.2 h))
  have h2 := h1.trans (Finset.single_le_sum (f := fun i => ((X i + Y i).map fun x => ⌈|x.2.re|⌉₊).sum)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
theorem hodge_multisets_eq_of_spread_twists (X Y : ι → Multiset (ℤ × ℂ))
    (H : ∀ a : ι → ℤ, (∀ j, ((gammaWeightBound X Y : ℕ) : ℤ) + (realPartBound X Y : ℕ) + 2 ≤ |a j|) → (sh a X).map yv = (sh a Y).map yv) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := gammaWeightBound X Y
  set N := realPartBound X Y
  let e := Fintype.equivFin ι
  let D : ℕ := 2 * (L + N + 2)
  let c : ι → ℕ := fun j => D * ((e j : ℕ) + 1)
  have hLc : ∀ j, D ≤ c j := fun j => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_weight_le_bound (i := j) h
    have := hLc j
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| ≤ N := fun j x h => abs_re_le_realPartBound h
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_weight_le_bound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * ((D : ℝ) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((D : ℤ)) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = (D : ℤ) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ D)]
      have : (0 : ℤ) ≤ D := by positivity
      nlinarith
    have h3 : (D : ℝ) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  have hD : (D : ℝ) / 2 = L + N + 2 := by simp only [D]; push_cast; ring
  have Hp : (sh (fun j => (c j : ℤ)) X).map yv = (sh (fun j => (c j : ℤ)) Y).map yv := H _ fun j => by
    rw [abs_of_nonneg (by positivity)]
    have := hLc j
    simp only [D] at this
    omega
  have Hn : (sh (fun j => -(c j : ℤ)) X).map yv = (sh (fun j => -(c j : ℤ)) Y).map yv := H _ fun j => by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have := hLc j
    simp only [D] at this
    omega
  have hL0 : (0 : ℝ) ≤ L := by positivity
  refine ⟨helper (fun j => (c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) ((D : ℝ) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hp i,
    helper (fun j => -(c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) ((D : ℝ) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc Hn i⟩
  · have a := abs_le.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [hD, abs_lt]; constructor <;> linarith
  · have a := abs_le.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [hD, abs_lt]; constructor <;> linarith
end CMBaseChange.ArchimedeanSeparation
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange.ArchimedeanSeparation
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.InfinityTypeSeparation
open BaseChangeAndInduction.SupportCharacterSeparation (PairIndex fa fb pairIndex_mem fam pr prod_pairIndex MuS InducedTensorSatakeClass)
open BaseChangeAndInduction (MeromorphicEq Glob UnitaryCuspFormPair)
variable {k : Fld} [NumberField k]
theorem complexParameter_twAbs₂ (I : T.LocInf) {n : ℕ} (π : Cusp k (Fin n)) (z : ℂ) (w : CP k) :
    (π.twAbs z).parC w = (π.parC w).map fun x => (x.1, x.2 + z) := by
  rw [Cusp.twAbs_eq, ((I k n π).2 w).2.2.1 (Hecke.abs k z) 0 z fun y => by
    refine (AutomorphicTensorProduct.Sl.abs_det_complexPlace_cpow w z (GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
    simp]
  simp
theorem gammaQuotient_shift (X : Multiset (ℤ × ℂ)) (z s : ℂ) : gR X (s + z) = gR (X.map fun x => (x.1, x.2 + z)) s := by
  simp only [gR, Multiset.map_map, Function.comp]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [show s + z + x.2 = s + (x.2 + z) by ring, show 1 - (s + z) - x.2 = 1 - s - (x.2 + z) by ring]
theorem exists_pair_archimedean_data (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsTotallyComplex k] (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary) (μ : Hecke k)
    (uμ : μ.cusp.Unitary) : ∃ (x y : ℂ → ℂ) (C : ℂ), C ≠ 0 ∧ (pr a b ua ub).Inf μ x y ∧ BaseChangeAndInduction.SupportCharacterSeparation.Ent y ∧
      MeromorphicEq (fun s => x s / y s) fun s => C * gR (TensorCharacterMultiset (a.f.tw μ) b.f) s := by
  obtain ⟨x, y, h⟩ := In.fe k _ _ (a.f.tw μ) b.f a.2 b.2 (ua.tw uμ) ub
  have g := h _ _ (ua.tw uμ) ub (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, hC, e⟩ := gamma_eq_gammaRatio_tensorCharacterMultiset LocalHarmonicAnalysis.locAll.2.1 M (a.f.tw μ) b.f a.2 b.2 (ua.tw uμ) ub g
  refine ⟨x, y, C, hC, ?_, ⟨g.2.1, g.2.2.2.1⟩, e⟩
  show RankinSelbergTheory.Gam b.f (a.f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) μ)) x y
  rw [BaseChangeAndInduction.SupportCharacterSeparation.heckeCharCompNorm_refl]
  exact BaseChangeAndInduction.SupportCharacterSeparation.gam_symm In.glob a.2 b.2 g
theorem nu_gam (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsTotallyComplex k] (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B)
    (μ : Hecke k) (uμ : μ.cusp.Unitary) (hU : BaseChangeAndInduction.UH μ) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) :
    ∃ D : ℂ, D ≠ 0 ∧ MeromorphicEq (gR (sh a (complexPlaceParameters B))) fun s => D * gR (sh a (projectionDatum X Z)) s := by
  have gl := In.glob
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  choose r hr using fun π : CF k => haveI : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩; π.f.exists_unitary
  have u1 : AutomorphicTensorProduct.Unit (oneI k) := fun π h => by
    rw [Multiset.mem_singleton.1 h]; exact (Hecke.unitary_iff _).2 fun _ => norm_one
  let A' : CF k → CF k := fun π => cf (π.f.twAbs (r π)) π.2
  let p : PairIndex B (oneI k) → UnitaryCuspFormPair k := fun i => pr (A' (fa i)) (fb i) (hr _) (u1 _ (pairIndex_mem i).2)
  let q := fam uX uZ
  obtain ⟨c, c0, -, -, c3⟩ := BaseChangeAndInduction.SupportCharacterSeparation.core In.part gl (p := p) (q := q) (z := fun i => -r (fa i)) (z' := 0) (by
    filter_upwards [W, BaseChangeAndInduction.SupportCharacterSeparation.sat_one gl (k := k), eventually_all.2 fun i : PairIndex B (oneI k) =>
      (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl (fa i).f (fa i).2).and (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl ((fa i).f.twAbs (r (fa i))) (fa i).2)] with v e o s
    rw [BaseChangeAndInduction.SupportCharacterSeparation.fam_mu, ← e, show satI B v = tens (satI B v) (satI (oneI k) v) by
      rw [oneI, satI, satI, Multiset.singleton_bind]; exact (BaseChangeAndInduction.SupportCharacterSeparation.tens_one _).symm.trans (congrArg _ o.symm), ← BaseChangeAndInduction.SupportCharacterSeparation.sum_pairIndex_tensor_satake]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [BaseChangeAndInduction.SupportCharacterSeparation.inducedTensorSatakeClass_pair, BaseChangeAndInduction.SupportCharacterSeparation.sat_abs gl _ (fa i).2 _ (s i).1 (s i).2, BaseChangeAndInduction.SupportCharacterSeparation.tens_map, Multiset.map_map]
    refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id' _)
    rw [Function.comp, mul_assoc, ← BaseChangeAndInduction.SupportCharacterSeparation.qPow_neg_add]; simp) In.fe
  choose x y C hC hI hY hE using fun i : PairIndex B (oneI k) => exists_pair_archimedean_data In M (A' (fa i)) (fb i) (hr _) (u1 _ (pairIndex_mem i).2) μ uμ
  choose x' y' C' hC' hI' hY' hE' using fun j : PairIndex X Z => exists_pair_archimedean_data In M (fa j) (fb j) (uX _ (pairIndex_mem j).1) (uZ _ (pairIndex_mem j).2) μ uμ
  have e3 := c3 μ x y x' y' hU hI hI'
  simp only [Pi.zero_apply, add_zero] at e3
  have eL : MeromorphicEq (fun s => ∏ i, x i (s + -r (fa i)) / y i (s + -r (fa i))) fun s => (∏ i, C i) * gR (sh a (complexPlaceParameters B)) s := by
    refine (MeromorphicEq.prod _ fun i _ => (hE i).shift (-r (fa i))).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    have e : ∀ π : CF k, (TensorCharacterMultiset ((A' π).f.tw μ) (cf (Hecke.one k).cusp one_pos).f).map (fun x => (x.1, x.2 + -(r π : ℂ))) =
        ∑ w, (π.f.parC w).map fun x => (x.1 + 2 * a w, x.2) := fun π => by
      rw [show TensorCharacterMultiset ((A' π).f.tw μ) (cf (Hecke.one k).cusp one_pos).f = Xpc ((A' π).f.tw μ) (Hecke.one k).cusp from rfl, Xpc_one I]
      simp only [A', complexParam_twist₂ I _ μ a hμ, complexParameter_twAbs₂ I]
      rw [← Multiset.coe_mapAddMonoidHom, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp
    simp only [gammaQuotient_shift]
    rw [prod_pairIndex B (oneI k) fun π o => gR ((TensorCharacterMultiset ((A' π).f.tw μ) o.f).map fun x => (x.1, x.2 + -(r π : ℂ))) s]
    simp only [oneI, Multiset.map_singleton, Multiset.prod_singleton, e]
    rw [← gammaQuotient_bind]
    simp only [bind_sum, sh, complexPlaceParameters, Multiset.map_bind]
  have eR : MeromorphicEq (fun s => ∏ j, x' j s / y' j s) fun s => (∏ j, C' j) * gR (sh a (projectionDatum X Z)) s := by
    refine (MeromorphicEq.prod _ fun j _ => hE' j).trans (MeromorphicEq.of_eq fun s => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [prod_pairIndex X Z fun π π' => gR (TensorCharacterMultiset (π.f.tw μ) π'.f) s, ← bind_tensorCharacterMultiset_twist I X Z μ a hμ, gammaQuotient_bind]
    simp only [gammaQuotient_bind]
  have hK : (∏ᶠ v, c v) ≠ 0 := finprod_induction (p := (· ≠ 0)) one_ne_zero (fun _ _ => mul_ne_zero) c0
  have hP : (∏ i, C i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC i
  have hP' : (∏ j, C' j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC' i
  have m1 : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s => ∏ i, y i (s + -r (fa i)) := (BaseChangeAndInduction.SupportCharacterSeparation.Ent.prod _ fun i _ => (hY i).shift _).mer
  have m2 : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero fun s => ∏ j, y' j s := (BaseChangeAndInduction.SupportCharacterSeparation.Ent.prod _ fun j _ => hY' j).mer
  refine ⟨(∏ i, C i)⁻¹ * (∏ᶠ v, c v)⁻¹ * ∏ j, C' j, mul_ne_zero (mul_ne_zero (inv_ne_zero hP) (inv_ne_zero hK)) hP', ?_⟩
  filter_upwards [e3, eL, eR, m1.ne, m2.ne] with s h1 h2 h3 n1 n2
  simp only [Finset.prod_div_distrib] at h2 h3
  have h4 : gR (sh a (complexPlaceParameters B)) s = (∏ i, C i)⁻¹ * ((∏ i, x i (s + -r (fa i))) / ∏ i, y i (s + -r (fa i))) := by
    rw [h2]; field_simp
  have h5 : gR (sh a (projectionDatum X Z)) s = (∏ j, C' j)⁻¹ * ((∏ j, x' j s) / ∏ j, y' j s) := by
    rw [h3]; field_simp
  rw [h4, h5]
  field_simp
  linear_combination h1
theorem realPartsLeHalfWeight_shift {a : CP k → ℤ} {Y : CP k → Multiset (ℤ × ℂ)} {L N : ℕ} (h : ∀ j, (L : ℤ) + N + 2 ≤ |a j|)
    (hY : ∀ w, ∀ x ∈ Y w, |x.2.re| ≤ N ∧ x.1.natAbs ≤ L) : RealPartsLeHalfWeight (sh a Y) := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
  have h1 := (hY w y hy).2
  have h2 := h w
  rw [Int.abs_eq_natAbs] at h2
  have h3 : (2 * N : ℤ) ≤ |y.1 + 2 * a w| := by rw [Int.abs_eq_natAbs]; omega
  have h4 : (2 * N : ℝ) ≤ |((y.1 + 2 * a w : ℤ) : ℝ)| := by exact_mod_cast h3
  have h5 := (hY w y hy).1
  show 2 * |y.2.re| ≤ |((y.1 + 2 * a w : ℤ) : ℝ)|
  linarith
theorem inf_nu (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsCMField k] (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) (w : CP k) :
    pz (complexPlaceParameters B w) = (pz (complexPlaceParameters X w)).bind (fun p => (pz (complexPlaceParameters Z w)).map (p + ·)) ∧
      antiholomorphicExponents (complexPlaceParameters B w) = (antiholomorphicExponents (complexPlaceParameters X w)).bind fun p => (antiholomorphicExponents (complexPlaceParameters Z w)).map (p + ·) := by
  have key : ∀ a : CP k → ℤ, (∀ j, ((BaseChangeAndInduction.Ar.gammaWeightBound (complexPlaceParameters B) (projectionDatum X Z) : ℕ) : ℤ) + (realPartBound (complexPlaceParameters B) (projectionDatum X Z) : ℕ) + 2 ≤ |a j|) →
      (sh a (complexPlaceParameters B)).map yv = (sh a (projectionDatum X Z)).map yv := by
    intro a ha
    obtain ⟨μ, uμ, hUH, hμ⟩ := ex_mu a
    obtain ⟨D, hD, e⟩ := nu_gam In M X Z B uX uZ W μ uμ hUH a hμ
    exact core2 (realPartsLeHalfWeight_shift ha fun w x hx => ⟨abs_re_le_realPartBound (.inl hx), natAbs_weight_le_bound (.inl hx)⟩)
      (realPartsLeHalfWeight_shift ha fun w x hx => ⟨abs_re_le_realPartBound (.inr hx), natAbs_weight_le_bound (.inr hx)⟩) hD e
  have hs := hodge_multisets_eq_of_spread_twists (complexPlaceParameters B) (projectionDatum X Z) key w
  rw [hs.1, hs.2, pz_prs_eq_bind, qz_prs_eq_bind]
  exact ⟨rfl, rfl⟩
end CMBaseChange.ArchimedeanSeparation
end
end
