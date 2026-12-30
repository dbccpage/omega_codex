import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.EulerPolynomialOfTwists
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.Statements.CMFields.BaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonSplitTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.SegmentMultiplicativity
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistIndependence
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.EulerConvergence
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.BoundedExponents
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Main
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.NonGaloisBaseChange
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.UnitarityOfLifts
variable {k K : Fld} [NumberField k] [NumberField K]
theorem eval_eulerPoly_eq_prod_rankinSelberg (hG : Glob) (hE : LocalExponentBounds) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (hs : ∀ π ∈ A, ((uu π).loc v).Sph) (τ : CF K)
    (hτ : (τ.f.loc v).Sph) (s : ℂ) :
    (eulerPolynomial₂ (tens (satI A v) (satI {τ} v))).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) =
      ∏ i : A.toEnumFinset, RankinSelbergTheory.eul (sa hG (U i.1.1) v) (sa hG τ v) ((SymplecticTransfer.qv v : ℂ) ^ (-(s + yy i.1.1))) := by
  rw [satI, satI, eulerPoly_tensor_bind, Polynomial.eval_multiset_prod, Multiset.map_map]
  rw [← enum_prod A]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hs _ (Multiset.mem_of_mem_toEnumFinset i.2)
  have e1 : sat ((uu i.1.1).loc v) = ms (sa hG (U i.1.1) v) := (sa_spec hG (U i.1.1) v hi).2
  have e2 : sat (τ.f.loc v) = ms (sa hG τ v) := (sa_spec hG τ v hτ).2
  have e3 : sat (τ.f.loc v) = (sat (τ.f.loc v)).map (· * 1) := by simp
  simp only [Function.comp, Multiset.map_singleton, Multiset.prod_singleton]
  rw [(satake_eq_map_unitaryNormalisation hG hE _ v hi).2, e3, tens_map_eval, e1, e2, eval_tens, mul_one, ← Complex.cpow_add _ _ (by exact_mod_cast (SymplecticTransfer.residueCard_ne_zero₄ v))]
  congr 2; ring
theorem inv_eulerFactor_eq_prod_placesOver_rankinSelberg (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ K) (A : Isob K) (τ : CF K) (v : AutomorphicTensorProduct.Pl k)
    (hv : ∀ w ∈ ov h v, (∀ π ∈ A, ((uu π).loc w).Sph) ∧ (τ.f.loc w).Sph) (s : ℂ) :
    ((∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A w) (satI {τ} w)))).eval
      ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ = ∏ w ∈ ov h v, ∏ i : A.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U i.1.1) w) (sa hG τ w) ((SymplecticTransfer.qv w : ℂ) ^ (-(s + yy i.1.1))))⁻¹ := by
  rw [Polynomial.eval_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hu : und h w = v := AutomorphicTensorProduct.mem_placesOver₅.1 hw
  rw [Polynomial.expand_eval, Finset.prod_inv_distrib, ← eval_eulerPoly_eq_prod_rankinSelberg hG hE A w (hv w hw).1 τ (hv w hw).2 s,
    residueCard_eq_pow_inertiaDeg₂ h w, hu, cpow_pow _ (by linarith [one_lt_residueCard₁₁ v]) _ _]
set_option maxHeartbeats 1000000 in
theorem unitary_of_rankinSelberg_product (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ K) (A : Isob K)
    (hq : ∀ τ : CF K, τ.f.Unitary → ∃ (J : Type) (_ : Fintype J) (q : J → UnitaryCuspFormPair k), ∀ᶠ v in cofinite,
      ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A w) (satI {τ} w))) = ∏ j, (q j).eul v)
    (hC : ∀ᶠ w in cofinite, ‖(satI A w).prod‖ = 1) : AutomorphicTensorProduct.Unit A := by
  by_contra hne
  have gS : ∀ᶠ w in cofinite, ∀ π ∈ A, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  obtain ⟨w0, hw0, hw0'⟩ := (gS.and hC).exists
  have hsum := sum_y hG hE A w0 hw0 hw0'
  have hneg : ∃ i : A.toEnumFinset, yy i.1.1 < 0 := by
    by_contra hc
    push Not at hc
    apply hne
    intro π hπ
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _))).1 hsum
      ⟨(π, 0), mem_enum A π hπ⟩ (Finset.mem_univ _)
    have hy : yy π = 0 := by
      rcases mul_eq_zero.1 hz with e | e
      · exact e
      · exact absurd (by exact_mod_cast e) π.2.ne'
    rw [f_eq π, hy, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact unitaryNormalisation_unitary π
  obtain ⟨i0, hi0⟩ := hneg
  obtain ⟨is, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : A.toEnumFinset => yy i.1.1) ⟨i0, Finset.mem_univ _⟩
  have hm : yy is.1.1 < 0 := lt_of_le_of_lt (hmin i0 (Finset.mem_univ _)) hi0
  have hy : ∀ i : A.toEnumFinset, yy is.1.1 ≤ yy i.1.1 := fun i => hmin i (Finset.mem_univ _)
  set τ : CF K := NormalisedDualForm is.1.1 with hτd
  have uτ : τ.f.Unitary := (unitaryNormalisation_unitary is.1.1).dual
  obtain ⟨J, _, q, hEq⟩ := hq τ uτ
  set s0 : ℝ := 1 - yy is.1.1 with hs0
  have mI : ∀ i : A.toEnumFinset, i.1.1 ∈ A := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have hτS : ∀ w, (∀ π ∈ A, ((uu π).loc w).Sph) → (τ.f.loc w).Sph := fun w hw =>
    (sat_dual hG hE (uu is.1.1) is.1.1.2 (unitaryNormalisation_unitary _) w (hw _ (mI is))).1
  have hB' : {w | ¬ ∀ π ∈ A, ((uu π).loc w).Sph}.Finite := Filter.eventually_cofinite.1 gS
  let Bk : Set (AutomorphicTensorProduct.Pl k) := ({v | ¬ (∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w)
      (eulerPolynomial₂ (tens (satI A w) (satI {τ} w))) = ∏ j, (q j).eul v)} ∪
    und h '' {w | ¬ ∀ π ∈ A, ((uu π).loc w).Sph}) ∪
    ⋃ j, und (q j).le '' {w | ¬(((q j).a.f.loc w).Sph ∧ ((q j).b.f.loc w).Sph)}
  have hBk : Bk.Finite := ((Filter.eventually_cofinite.1 hEq).union (hB'.image _)).union
    (Set.finite_iUnion fun j => (bad_fin hG (q j)).image _)
  let S := hBk.toFinset
  let S'' : Finset (AutomorphicTensorProduct.Pl K) := S.biUnion (ov h)
  have hmem : ∀ w, w ∉ S'' ↔ und h w ∉ S := fun w => by
    simp only [S'', Finset.mem_biUnion, AutomorphicTensorProduct.mem_placesOver₅, not_exists, not_and]
    exact ⟨fun h' e => h' _ e rfl, fun h' v hv e => h' (e ▸ hv)⟩
  have hgood : ∀ w, und h w ∉ S → ∀ π ∈ A, ((uu π).loc w).Sph := fun w hw => by
    by_contra hc; exact hw (hBk.mem_toFinset.2 (Or.inl (Or.inr ⟨w, hc, rfl⟩)))
  have hSq : ∀ j w, und (q j).le w ∉ S → ((q j).a.f.loc w).Sph ∧ ((q j).b.f.loc w).Sph := fun j w hw => by
    by_contra hc; exact hw (hBk.mem_toFinset.2 (Or.inr (Set.mem_iUnion.2 ⟨j, w, hc, rfl⟩)))
  have hSe : ∀ v ∉ S, ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w)
      (eulerPolynomial₂ (tens (satI A w) (satI {τ} w))) = ∏ j, (q j).eul v := fun v hv => by
    by_contra hc; exact hv (hBk.mem_toFinset.2 (Or.inl (Or.inl hc)))
  have sA : ∀ i : A.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S'' (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w (hgood w ((hmem w).1 hw) _ (mI i))).1
  have sD : RankinSelbergTheory.Sat τ.f S'' (sa hG τ) := fun w hw =>
    (sa_spec hG τ w (hτS w (hgood w ((hmem w).1 hw)))).1
  choose hh c1 n1 H1 using fun i : A.toEnumFinset =>
    partOrd hP (uu i.1.1) τ.f S'' _ _ i.1.1.2 τ.2 (unitaryNormalisation_unitary _) uτ (sA i) sD
      ((s0 + yy i.1.1 : ℝ) : ℂ) (by simp only [Complex.ofReal_re]; linarith [hy i])
  choose hq' c2 n2 H2 using fun j => partial_euler_product_pole_order hP hG (q j) S (hSq j) ((s0 : ℝ) : ℂ) (by simp only [Complex.ofReal_re]; linarith)
  have key := ord_eq s0 (fun s => ∏ i, hh i (s + yy i.1.1)) (fun s => ∏ j, hq' j s)
    (tendsto_finsetProd _ fun i _ => (c1 i).comp_of_eq (by fun_prop) (by push_cast; ring))
    (tendsto_finsetProd _ fun j _ => c2 j)
    (Finset.prod_ne_zero_iff.2 fun i _ => by
      have := n1 i; push_cast at this; exact this)
    (Finset.prod_ne_zero_iff.2 fun j _ => n2 j)
    (∑ i : A.toEnumFinset, od (uu i.1.1) τ.f ((s0 + yy i.1.1 : ℝ) : ℂ))
    (∑ j, od (q j).a.f (q j).b.f ((s0 : ℝ) : ℂ)) fun s hs => ?_
  · have hj0 : ∑ j, od (q j).a.f (q j).b.f ((s0 : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun j _ => poleOrder_eq_zero_of_re_ne_one _ _ _ (by simp only [Complex.ofReal_re]; linarith)
    rw [hj0, Finset.sum_eq_zero_iff] at key
    have := key is (Finset.mem_univ _)
    have e : ((s0 + yy is.1.1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by congr 1; rw [hs0]; ring
    rw [e] at this
    have e2 := od_uu_dual_one_eq_one is.1.1
    exact one_ne_zero (e2.symm.trans this)
  · have hs' : ∀ i : A.toEnumFinset, 1 < ((s : ℂ) + yy i.1.1).re := fun i => by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith [hy i]
    have L := hasProd_prod (s := Finset.univ) fun i _ => H1 i _ (hs' i)
    have L2 := regroup h S (fun w => ∏ i : A.toEnumFinset,
      (RankinSelbergTheory.eul (sa hG (U i.1.1) w) (sa hG τ w) ((SymplecticTransfer.qv w : ℂ) ^ (-((s : ℂ) + yy i.1.1))))⁻¹) _ L
    have R := hasProd_prod (s := Finset.univ) fun j _ => H2 j s (by simpa using (show 1 < s by linarith))
    have E : (fun v : {v // v ∉ S} => ∏ w ∈ ov h v, ∏ i : A.toEnumFinset,
        (RankinSelbergTheory.eul (sa hG (U i.1.1) w) (sa hG τ w) ((SymplecticTransfer.qv w : ℂ) ^ (-((s : ℂ) + yy i.1.1))))⁻¹) =
        fun v : {v // v ∉ S} => ∏ j, (((q j).eul v).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹ := by
      funext v
      rw [← inv_eulerFactor_eq_prod_placesOver_rankinSelberg hG hE h A τ v.1 (fun w hw => by
        have := hgood w (by rw [AutomorphicTensorProduct.mem_placesOver₅.1 hw]; exact v.2)
        exact ⟨this, hτS w this⟩) _, hSe v.1 v.2,
        Polynomial.eval_prod, Finset.prod_inv_distrib]
    rw [E] at L2
    have U := L2.unique R
    have ed : ∀ i : A.toEnumFinset,
        (s : ℂ) + yy i.1.1 - ((s0 + yy i.1.1 : ℝ) : ℂ) = (s : ℂ) - (s0 : ℂ) := fun i => by
      push_cast; ring
    simp only [ed] at U
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at U
    exact U
theorem tens_cm (s t : Multiset ℂ) : tens s t = tens t s := by
  rw [BaseChangeAndInduction.LocalBaseChange₃.tens_comm]; unfold tens
  exact Multiset.bind_congr fun b _ => Multiset.map_congr rfl fun a _ => mul_comm _ _
theorem finprod_eq_prod_placesOver (h : k ≤ K) (v : AutomorphicTensorProduct.Pl k) (f : AutomorphicTensorProduct.Pl K → Polynomial ℂ) :
    ∏ᶠ w ∈ {w | und h w = v}, f w = ∏ w ∈ ov h v, f w := by
  have e : {w | und h w = v} = ↑(ov h v) := by
    ext w; simp [AutomorphicTensorProduct.mem_placesOver₅]
  rw [e, finprod_mem_coe_finset]
theorem unitary_of_weakBaseChange (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ K) (A : Isob k) (A' : Isob K) (uA : AutomorphicTensorProduct.Unit A)
    (hAI : ∀ τ : CF K, τ.f.Unitary → HasAutomorphicInduction h {τ}) (hW : WBC h A A') : AutomorphicTensorProduct.Unit A' := by
  refine unitary_of_rankinSelberg_product hP hG hE h A' (fun τ uτ => ?_) ?_
  · obtain ⟨B, uB, hB, -⟩ := hAI τ uτ
    refine ⟨_, inferInstance, fam B A uB uA, ?_⟩
    filter_upwards [hB, BaseChangeAndInduction.eventually_iff_forall_placesOver.1 hW] with v h1 h2
    rw [fam_eul, BaseChangeAndInduction.LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand (ov h v) (fd h) _ (fun w => satI {τ} w) _ (h1.trans (finprod_eq_prod_placesOver h v _))]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [h2 w hw, AutomorphicTensorProduct.mem_placesOver₅.1 hw, tens_cm]
  · have g1 : ∀ᶠ v in cofinite, ∀ π ∈ A, (π.f.loc v).Sph :=
      ((Filter.eventually_all_finset A.toFinset).2 fun π _ => glob_sph hG π).mono fun v hv π hπ =>
        hv π (Multiset.mem_toFinset.2 hπ)
    filter_upwards [hW, BaseChangeAndInduction.eventually_placeUnder (h := h) g1] with w hw hs
    rw [hw, Multiset.prod_map_pow, Multiset.map_id', norm_pow, norm_unit hG hE A uA _ hs, one_pow]
end TotallyRealFunctoriality.NonGaloisBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.NonGaloisBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem absNorm_eq {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} (e : v.adicCompletion F ≃+* w.adicCompletion K)
    (hv : ∀ x, Valued.v (e x) = Valued.v x) : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := by
  have m1 : ∀ x, x ∈ v.adicCompletionIntegers F ↔ e x ∈ w.adicCompletionIntegers K := fun x => by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hv]
  let φ : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers K :=
    { toFun := fun x => ⟨e x.1, (m1 _).1 x.2⟩
      invFun := fun y => ⟨e.symm y.1, (m1 _).2 (by simpa using y.2)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have := Nat.card_congr (IsLocalRing.ResidueField.mapEquiv φ).toEquiv
  rwa [AutomorphyLiftingStatement.card_res, AutomorphyLiftingStatement.card_res] at this
theorem residueDegree_eq_one_of_splitIso {h : F ≤ K} {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} {e} (hs : IsSplitCompletionIso (incl h) v w e) : fd h w = 1 := by
  have hv := placeUnder_eq_of_splE hs
  subst hv
  have e1 := absNorm_eq (v := und h w) (w := w) e (valuation_isSplitCompletionIso hs)
  rw [fd, e1]
  have := Nat.log_pow (BaseChangeAndInduction.UnitarityOfLifts.absNorm_gt w) 1
  rwa [pow_one] at this
theorem exists_splitIso_of_splitIn (h1 : SplitPlacesInExtension) (h : F ≤ K) {w : AutomorphicTensorProduct.Pl K} (hs : SplitIn h (und h w)) :
    ∃ e, IsSplitCompletionIso (incl h) (und h w) w e := ((h1 F K h).2.1 _ hs w rfl).2
theorem localDatum_gen' (hG : Glob) (h1 : SplitPlacesInExtension) (h : F ≤ K) (a : CF F) (w : AutomorphicTensorProduct.Pl K)
    (hw : (a.f.loc (und h w)).Sph ∨ SplitIn h (und h w)) :
    (∀ c ∈ BaseChangeLocalDatum h a w, 0 < dm c ∧ IsGenericClass (ψv w) c) ∧ rk (BaseChangeLocalDatum h a w) = a.rk := by
  obtain ⟨-, -, -, hdm, hgp, -⟩ := hG F a.rk a.f (und h w) a.2
  by_cases hs : (a.f.loc (und h w)).Sph
  · rw [BaseChangeLocalDatum, if_pos hs]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hc
      exact ⟨by rw [dim_charClass (nu_cont z)]; exact one_pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp (WeilDeligneTheory.F.psi_good _) (cuspidal_charClass (nu_cont z))⟩
    · rw [rank_map_unramifiedChar, ← rank_map_unramifiedChar (x := ptV F (und h w)), ← (formUnramifiedExponents_spec hG a _ hs).2, rk_supp (by rw [hdm]; exact a.2), hdm]
  · have hsp : SplitIn h (und h w) := hw.resolve_left hs
    have hh : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e := exists_splitIso_of_splitIn h1 h hsp
    rw [BaseChangeLocalDatum, if_neg hs, dif_pos hh]
    have hT := (splE_incl hh.choose_spec (residueDegree_eq_one_of_splitIso hh.choose_spec)).symm
    have p0 : 0 < dm (localComponentClass a.f (und h w)) := by rw [hdm]; exact a.2
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [Multiset.mem_singleton.1 hc]
      refine ⟨by rw [rank_pull_class hT]; exact p0, ?_⟩
      have := generic_pull_class hT hgp
      rwa [psi_pull_eq hh.choose_spec] at this
    · simp only [rk, Multiset.map_singleton, Multiset.sum_singleton]
      exact (rank_pull_class hT _).trans hdm
def dat (hG : Glob) (hE : LocalExponentBounds) (h1 : SplitPlacesInExtension) (h : F ≤ K) (a : CF F) (ha : a.f.Unitary)
    (hyp : ∀ v, SplitIn h v ∨ (a.f.loc v).Sph) (S' : Finset (AutomorphicTensorProduct.Pl K)) : CD S' a.rk where
  D := BaseChangeLocalDatum h a
  gen := fun w _ => localDatum_gen' hG h1 h a w (hyp _).symm
  unr := baseChangeLocalDatum_eventually_unramified hG hE h a ha
structure TypedPlacesOver [IsCMField K] (h : F ≤ K) (a : CF F) (N : ℕ) (X : Finset (AutomorphicTensorProduct.Pl F)) where
  T : Types K N
  U : Finset (AutomorphicTensorProduct.Pl F)
  hS : ∀ w, w ∈ T.S ↔ und h w ∈ U
  hne : U.Nonempty
  hsp : ∀ u ∈ U, SplitIn h u
  hsph : ∀ u ∈ U, (a.f.loc u).Sph
  hX : Disjoint U X
theorem nonempty_typedPlacesOver [IsCMField K] (hG : Glob) (hSS : SimpleTraceFormula.SimpleSupercuspidalProperties) (h1 : SplitPlacesInExtension) (h : F ≤ K) (a : CF F) {N : ℕ} (hN : 0 < N)
    (X : Finset (AutomorphicTensorProduct.Pl F)) : Nonempty (TypedPlacesOver h a N X) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hG F a.rk a.f (Classical.arbitrary _) a.2
  have hfin : {u | ¬ (a.f.loc u).Sph}.Finite := Filter.eventually_cofinite.1 hev
  obtain ⟨U, hUn, hUd, hUs, hUw⟩ := (h1 F K h).2.2.2 (X ∪ hfin.toFinset)
  set S := U.biUnion (ov h)
  have memS : ∀ w, w ∈ S ↔ und h w ∈ U := fun w => by
    simp only [S, Finset.mem_biUnion, AutomorphicTensorProduct.mem_placesOver₅]
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hw => ⟨_, hw, rfl⟩⟩
  obtain ⟨S1, hS1, hp, hc⟩ := Ai.pick_pairs cv conjPlace_conjPlace₂ S fun w hw => (hUw w ((memS w).1 hw)).1
  have hcvS : ∀ w ∈ S, cv w ∈ S := fun w hw => (memS _).2 (hUw w ((memS w).1 hw)).2
  obtain ⟨u, hu⟩ := hUn
  obtain ⟨w, hw⟩ := placesOver_nonempty h u
  have hwS : w ∈ S := (memS w).2 (by rw [AutomorphicTensorProduct.mem_placesOver₅.1 hw]; exact hu)
  have hne : S1.Nonempty := by
    rcases hc w hwS with h' | h'
    · exact ⟨_, h'⟩
    · exact ⟨_, h'⟩
  let T : Types K N := { S1 := S1, ne := hne, sp := hp, τ0 := fun w => (exists_supercuspidal_class_of_rank hSS K w hN).choose,
                         cu := fun w _ => (exists_supercuspidal_class_of_rank hSS K w hN).choose_spec }
  refine ⟨⟨T, U, fun w => ?_, ⟨u, hu⟩, hUs, fun u hu => ?_, ?_⟩⟩
  · rw [← memS]
    show w ∈ S1 ∪ S1.image cv ↔ _
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h' | ⟨w', hw', rfl⟩)
      · exact hS1 h'
      · exact hcvS _ (hS1 hw')
    · intro h'
      rcases hc w h' with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨_, h2, conjPlace_conjPlace₂ w⟩
  · by_contra hn
    exact Finset.disjoint_left.1 hUd hu (Finset.mem_union_right _ (hfin.mem_toFinset.2 hn))
  · exact Finset.disjoint_of_subset_right Finset.subset_union_left hUd
end TotallyRealFunctoriality.NonGaloisBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.NonGaloisBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem rank_big [IsCMField K] (hG : Glob) (hTw : TwistComponentsAgree) (h1 : SplitPlacesInExtension) {h : F ≤ K} {a : CF F} {m : ℕ} {X : Finset (AutomorphicTensorProduct.Pl F)}
    (St : TypedPlacesOver h a (2 * m + 1) X) {l : ArithProgressionWeights K} {τ : Cusp K (Fin (2 * m + 1))} {z : AutomorphicTensorProduct.Pl K → ℂ} (hz : TwZ St.T l τ z)
    {A : Isob F} (hE : ExactInductionAtSplit h {cf τ (by omega)} A) : ∀ σ ∈ A, 2 * m + 1 ≤ σ.rk := by
  intro σ hσ
  obtain ⟨u, hu⟩ := St.hne
  have hsp : ∀ w ∈ ov h u, ∃ e, IsSplitCompletionIso (incl h) u w e := fun w hw => by
    have e := AutomorphicTensorProduct.mem_placesOver₅.1 hw
    subst e
    exact exists_splitIso_of_splitIn h1 h (St.hsp _ hu)
  let p : ∀ w, Cl (ptV K w) → Cl (ptV F u) := fun w c =>
    if hh : ∃ e, IsSplitCompletionIso (incl h) u w e then pull hh.choose.toRingHom c else ch 1
  have hp : ∀ w ∈ ov h u, ∃ e, IsSplitCompletionIso (incl h) u w e ∧ p w = pull e.toRingHom := fun w hw =>
    ⟨(hsp w hw).choose, (hsp w hw).choose_spec, funext fun c => by simp only [p, dif_pos (hsp w hw)]⟩
  have e := hE u p hp
  obtain ⟨-, -, -, hdm, -⟩ := hG F σ.rk σ.f u σ.2
  have p0 : 0 < dm (localComponentClass σ.f u) := by rw [hdm]; exact σ.2
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (supp_ne_zero p0)
  have hbA : b ∈ isobaricSupport A u := Multiset.mem_bind.2 ⟨σ, hσ, hb⟩
  rw [e] at hbA
  obtain ⟨w, hw, hbw⟩ := Multiset.mem_sum.1 hbA
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hbw
  have hwS : w ∈ St.T.S := (St.hS w).2 (by rw [AutomorphicTensorProduct.mem_placesOver₅.1 hw]; exact hu)
  obtain ⟨hcu, hcd⟩ := twist_supercuspidal_and_dim hG hTw St.T hz hwS
  rw [isobaricSupport_singleton₄] at hc
  have hcc : c = localComponentClass τ w := by
    have : c ∈ supp (localComponentClass τ w) := hc
    rw [hcu.supp] at this
    exact Multiset.mem_singleton.1 this
  obtain ⟨e', he', hpe⟩ := hp w hw
  have hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e' := splE_incl he' (residueDegree_eq_one_of_splitIso he')
  have hd : dm (p w c) = 2 * m + 1 := by rw [hpe, rank_pull_class hT, hcc]; exact hcd
  have h2 : dm (p w c) ≤ rk (supp (localComponentClass σ.f u)) := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem dm hb)
  rw [rk_supp p0, hdm, hd] at h2
  exact h2
theorem evalAtResiduePow_mul (u : AutomorphicTensorProduct.Pl F) (P Q : Polynomial ℂ) (s : ℂ) : evq u (P * Q) s = evq u P s * evq u Q s := by
  simp [evq, Polynomial.eval_mul]
theorem evalResidueCardPow_one (u : AutomorphicTensorProduct.Pl F) (s : ℂ) : evq u 1 s = 1 := by simp [evq]
theorem functional_equation_unitary_sum (hG : Glob) (hSh : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hEnt : RankinSelbergTheory.Ent) (hNZ : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (a : CF F) (ua : a.f.Unitary)
    (x y : CF F → ℂ → ℂ) (P Pd : CF F → AutomorphicTensorProduct.Pl F → Polynomial ℂ) (ε : CF F → AutomorphicTensorProduct.Pl F → ℂ → ℂ) (A : Isob F) :
    AutomorphicTensorProduct.Unit A → (∀ σ ∈ A, σ.rk ≠ a.rk) → (∀ σ ∈ A, RankinSelbergTheory.Gam σ.f a.f (x σ) (y σ)) → (∀ σ ∈ A, RankinSelbergTheory.AreFiniteLocalFactors σ.f a.f (P σ) (Pd σ) (ε σ)) →
    ∃ (f fd : ℂ → ℂ) (F₀ : Finset (AutomorphicTensorProduct.Pl F)), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧
      (∀ s : ℂ, 2 ≤ s.re → HasProd (fun u => (evq u ((A.map fun σ => P σ u).prod) s)⁻¹) (f s) ∧
        HasProd (fun u => (evq u ((A.map fun σ => Pd σ u).prod) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧
        ∀ u, evq u ((A.map fun σ => P σ u).prod) s ≠ 0 ∧ evq u ((A.map fun σ => Pd σ u).prod) s ≠ 0) ∧
      (∀ᶠ s in codiscrete ℂ, f (1 - s) = (A.map fun σ => x σ (1 - s) / y σ (1 - s)).prod *
        (∏ᶠ u, (A.map fun σ => ε σ u (1 - s)).prod) * fd s) ∧
      (∀ u ∉ F₀, ∀ s, (A.map fun σ => ε σ u s).prod = 1) ∧
      (∀ u, Continuous (fun s => (A.map fun σ => ε σ u s).prod) ∧ ∀ s, (A.map fun σ => ε σ u s).prod ≠ 0) := by
  induction A using Multiset.induction_on with
  | empty =>
    intro _ _ _ _
    refine ⟨fun _ => 1, fun _ => 1, ∅, differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩,
      differentiable_const _, fun s _ => ?_, .of_forall fun s => by simp, by simp, by simp [continuous_const]⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, evalResidueCardPow_one, inv_one]
    exact ⟨hasProd_one, hasProd_one, one_ne_zero, fun _ => ⟨one_ne_zero, one_ne_zero⟩⟩
  | cons σ A ih =>
    intro uA hr hg hJ
    have mem : σ ∈ σ ::ₘ A := Multiset.mem_cons_self σ A
    have sub : ∀ τ ∈ A, τ ∈ σ ::ₘ A := fun τ ht => Multiset.mem_cons_of_mem ht
    obtain ⟨f', fd', F', a1, a2, a3, a4, a5, a6, a7⟩ := ih (fun τ ht => uA τ (sub τ ht)) (fun τ ht => hr τ (sub τ ht))
      (fun τ ht => hg τ (sub τ ht)) (fun τ ht => hJ τ (sub τ ht))
    obtain ⟨f, fd, F₁, b1, b2, b3, b4, b5, b6, b7⟩ := Ai.rankinSelberg_pair_functional_equation hG hSh hP hEnt hNZ σ.2 a.2 (hr σ mem) (uA σ mem) ua (hg σ mem) (hJ σ mem)
    have hy := hg σ mem
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hy.2.2.2.1
    have My : IsMeromorphicNowhereLocallyZero (y σ) := isMeromorphicNowhereLocallyZero_of_entire hy.2.1 hz
    refine ⟨fun s => f s * f' s, fun s => fd s * fd' s, F₁ ∪ F', b1.mul a1, BaseChangeAndInduction.Cv.poly_mul b2 a2, b3.mul a3, fun s hs => ?_, ?_, ?_, ?_⟩
    · obtain ⟨c1, c2, c3, c4⟩ := a4 s hs
      obtain ⟨d1, d2, d3, d4⟩ := b4 s hs
      simp only [Multiset.map_cons, Multiset.prod_cons, evalAtResiduePow_mul, mul_inv]
      exact ⟨d1.mul c1, d2.mul c2, mul_ne_zero d3 c3,
        fun u => ⟨mul_ne_zero (d4 u).1 (c4 u).1, mul_ne_zero (d4 u).2 (c4 u).2⟩⟩
    · filter_upwards [a5, b5, (My.refl 1).ne] with s e1 e2 e3
      have hf1 : (Function.mulSupport fun u => ε σ u (1 - s)).Finite := F₁.finite_toSet.subset fun u hu => by
        by_contra hc; exact hu (b6 u hc _)
      have hf2 : (Function.mulSupport fun u => (A.map fun τ => ε τ u (1 - s)).prod).Finite := F'.finite_toSet.subset fun u hu => by
        by_contra hc; exact hu (a6 u hc _)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [finprod_mul_distrib hf1 hf2, e1]
      have e4 : f (1 - s) = x σ (1 - s) / y σ (1 - s) * (∏ᶠ u, ε σ u (1 - s)) * fd s := by
        field_simp; linear_combination e2
      rw [e4]; ring
    · intro u hu s
      have h1 : u ∉ F₁ := fun h' => hu (Finset.mem_union_left _ h')
      have h2 : u ∉ F' := fun h' => hu (Finset.mem_union_right _ h')
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [b6 u h1, a6 u h2, one_mul]
    · intro u
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨(b7 u).1.mul (a7 u).1, fun s => mul_ne_zero ((b7 u).2 s) ((a7 u).2 s)⟩
end TotallyRealFunctoriality.NonGaloisBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.NonGaloisBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem evalAtResiduePow_multiset_prod {ι : Type*} (u : AutomorphicTensorProduct.Pl F) (A : Multiset ι) (P : ι → Polynomial ℂ) (s : ℂ) :
    evq u ((A.map P).prod) s = (A.map fun σ => evq u (P σ) s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [evq]
  | cons a A ih => simp [evalAtResiduePow_mul, ih]
theorem exists_jacquetPiatetskiShapiroShalika_data (hG : Glob) (h1 : SplitPlacesInExtension) (h : F ≤ K) (a : CF F) (τ : CF K) (hyp : ∀ v, SplitIn h v ∨ (a.f.loc v).Sph) :
    ∃ (P Pd : ∀ w : AutomorphicTensorProduct.Pl K, Cl (ptV K w) → Polynomial ℂ) (ε : ∀ w : AutomorphicTensorProduct.Pl K, Cl (ptV K w) → ℂ → ℂ),
      ∀ w, ∀ d ∈ BaseChangeLocalDatum h a w, G.IsClassRankinSelbergData (ψv w) (localComponentClass τ.f w) d (P w d) (Pd w d) (ε w d) := by
  have : ∀ (w : AutomorphicTensorProduct.Pl K) (d : Cl (ptV K w)), ∃ (P Pd : Polynomial ℂ) (ε : ℂ → ℂ), d ∈ BaseChangeLocalDatum h a w →
      G.IsClassRankinSelbergData (ψv w) (localComponentClass τ.f w) d P Pd ε := fun w d => by
    by_cases hd : d ∈ BaseChangeLocalDatum h a w
    · obtain ⟨-, -, -, hdm, hgp, -⟩ := hG K τ.rk τ.f w τ.2
      obtain ⟨p, q⟩ := (localDatum_gen' hG h1 h a w (hyp _).symm).1 d hd
      obtain ⟨P, Pd, ε, H⟩ := G.exists_classRankinSelbergData (WeilDeligneTheory.F.psi_good _) (by rw [hdm]; exact τ.2) p hgp q
      exact ⟨P, Pd, ε, fun _ => H⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' hd⟩
  choose P Pd ε H using this
  exact ⟨P, Pd, ε, fun w d hd => H w d hd⟩
theorem localFactors_of_gammaData (hG : Glob) {w : AutomorphicTensorProduct.Pl K} {τ : CF K} {d : Cl (ptV K w)} {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
    (H : G.IsClassRankinSelbergData (ψv w) (localComponentClass τ.f w) d P Pd ε) : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) d.out.2 (ψv w) P Pd ε := by
  obtain ⟨g, -⟩ := hG K τ.rk τ.f w τ.2
  refine G.IsClassRankinSelbergData.any g (out_good (G.IsClassRankinSelbergData.pos H).2.1).1 (by rw [cl_out]; exact H)
theorem gam_at (hG : Glob) (h1 : SplitPlacesInExtension) (h3 : BaseChangeLocalFactors) {h : F ≤ K} {τ : CF K} {A : Isob F} {c : AutomorphicTensorProduct.Pl F → ℂ} {a : CF F}
    (hI : IsExactInductionWithConstants h τ A c) (ha : a.f.Unitary) (hyp : ∀ v, SplitIn h v ∨ (a.f.loc v).Sph) (u : AutomorphicTensorProduct.Pl F) (hc : c u = 1)
    (Q Qd : CF F → Polynomial ℂ) (ε' : CF F → ℂ → ℂ)
    (J : ∀ σ ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc u) (a.f.loc u) (ψv u) (Q σ) (Qd σ) (ε' σ)) (t : ℂ) :
    ∏ w ∈ ov h u, ((BaseChangeLocalDatum h a w).map fun d => gam (localComponentClass τ.f w) d (ψv w) t).prod =
      (A.map fun σ => ε' σ t).prod * evq u ((A.map Q).prod) t / evq u ((A.map Qd).prod) (1 - t) := by
  obtain ⟨P, Pd, ε, H⟩ := exists_jacquetPiatetskiShapiroShalika_data hG h1 h a τ hyp
  have L := h3 F K h τ A c a hI ha u (hyp u) P Pd ε Q Qd ε' (fun w _ d hd => localFactors_of_gammaData hG (H w d hd)) J
  obtain ⟨l1, -, l3⟩ := L t
  obtain ⟨-, l2, -⟩ := L (1 - t)
  rw [hc, one_pow, one_mul] at l3
  rw [evalAtResiduePow_multiset_prod, evalAtResiduePow_multiset_prod, ← l1, ← l2, ← l3, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  refine congrArg _ (Multiset.map_congr rfl fun d hd => ?_)
  exact congrFun (G.IsClassRankinSelbergData.gam (WeilDeligneTheory.F.psi_good _) (H w d hd)) t
theorem prod_gamma_unramified_twist (hDL : DivLoc) {x : Pt} {ψ : AddChar x.K Circle} (Gp : GoodPsi x ψ) {c : Cl x} (hc : Cu c) (h1 : dm c ≠ 1)
    (D : Multiset (Cl x)) (hD : ∀ d ∈ D, Cu d ∧ dm d = 1) :
    ∃ g : ℤ, ∀ Δ : ℂ, MeromorphicEq (fun t => (D.map fun d => gam (tw (nu x Δ) c) d ψ t).prod)
      fun t => (D.map fun d => gam c d ψ t).prod * (SymplecticTransfer.qv x.v : ℂ) ^ (-((g : ℂ) * Δ)) := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, fun Δ => MeromorphicEq.of_eq fun t => by simp⟩
  | cons d D ih =>
    obtain ⟨g, hg⟩ := ih fun e he => hD e (Multiset.mem_cons_of_mem he)
    obtain ⟨hd, hd1⟩ := hD d (Multiset.mem_cons_self d D)
    have cc : AllCuspidal ({c} : Multiset (Cl x)) := fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact hc
    have cd : AllCuspidal ({d} : Multiset (Cl x)) := fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact hd
    have hFF : ∀ s, FF ({c} : Multiset (Cl x)) {d} s = 0 := fun s => twistDualCount_eq_zero_iff.2 fun b hb e he E => by
      rw [Multiset.mem_singleton.1 hb, Multiset.mem_singleton.1 he] at E
      have := congrArg dm E
      rw [rank_class_twist (nu_cont s), rank_classDual, hd1] at this
      exact h1 this
    obtain ⟨f, hf⟩ := (hDL x ψ {c} {d} Gp cc cd).2.2.1 hFF
    refine ⟨f + g, fun Δ => ?_⟩
    have e0 : MeromorphicEq (gam c d ψ) (multisetGammaFactor {c} {d} ψ) := by
      have := gam_supp Gp hc.pos hd.pos (hc.gp Gp) (hd.gp Gp)
      rwa [hc.supp, hd.supp] at this
    have hc' : Cu (tw (nu x Δ) c) := hc.tw (nu_cont _)
    have e1 : MeromorphicEq (gam (tw (nu x Δ) c) d ψ) (multisetGammaFactor (({c} : Multiset (Cl x)).map (tw (nu x Δ))) {d} ψ) := by
      have := gam_supp Gp hc'.pos hd.pos (hc'.gp Gp) (hd.gp Gp)
      rw [hc'.supp, hd.supp] at this
      simpa using this
    have e2 : MeromorphicEq (gam (tw (nu x Δ) c) d ψ) fun t => gam c d ψ t * (SymplecticTransfer.qv x.v : ℂ) ^ (-((f : ℂ) * Δ)) :=
      e1.trans ((Ai.gam_shift Gp cc cd Δ hf).trans (e0.symm.mul MeromorphicEq.rfl))
    refine (MeromorphicEq.of_eq fun t => ?_).trans ((e2.mul (hg Δ)).trans (MeromorphicEq.of_eq fun t => ?_))
    · simp
    · have hq : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ x.v
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [show (-(((f + g : ℤ) : ℂ) * Δ)) = -((f : ℂ) * Δ) + -((g : ℂ) * Δ) by push_cast; ring, Complex.cpow_add _ _ hq]
      ring
end TotallyRealFunctoriality.NonGaloisBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.NonGaloisBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃ BaseChangeAndInduction.Ai
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
variable {F K : Fld} [NumberField F] [NumberField K]
theorem functional_equation_const_mul {S : Finset (AutomorphicTensorProduct.Pl K)} {n N : ℕ} {φ : CD S n} {x₀ : ℝ} {τ : Cusp K (Fin N)} {aa bb H E : ℂ → ℂ} (κ : ℂ)
    (h : FunctionalEquationOffDiscrete φ x₀ τ (fun s => κ * aa s) bb H E) : FunctionalEquationOffDiscrete φ x₀ τ aa bb (fun s => κ * H s) E := by
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, fun P Pd ε hl => ?_⟩
  obtain ⟨D, Ep, a, b, c, d⟩ := h P Pd ε hl
  refine ⟨D, Ep, a, b, c, d.mono fun s hs hr => ?_⟩
  rw [hs hr]; ring
theorem finprod_ne {α : Type*} {c : α → ℂ} (h : ∀ v, c v ≠ 0) : ∏ᶠ v, c v ≠ 0 :=
  finprod_induction (p := (· ≠ 0)) one_ne_zero (fun _ _ a b => mul_ne_zero a b) h
set_option maxHeartbeats 1000000 in
theorem nice [IsCMField K] (hG : Glob) (hE : LocalExponentBounds) (hTw : TwistComponentsAgree) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (hSh : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hEnt : RankinSelbergTheory.Ent)
    (hNZ : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hDL : DivLoc) (hMD : DatumEulerProductMultipliable) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (h4 : BaseChangeArchimedeanFactor) {h : F ≤ K} {a : CF F}
    (ha : a.f.Unitary) (hyp : ∀ v, SplitIn h v ∨ (a.f.loc v).Sph) {m : ℕ} (hn : a.rk ≤ m) {X : Finset (AutomorphicTensorProduct.Pl F)}
    (St : TypedPlacesOver h a (2 * m + 1) X) (hAI : ∀ τ : CF K, τ.f.Unitary → HasAutomorphicInduction h {τ}) (l : ArithProgressionWeights K) :
    IsNiceConverseDatum St.T l (dat hG hE h1 h a ha hyp St.T.S) 3 := by
  have hN : 0 < 2 * m + 1 := by omega
  have hm : 0 < m := lt_of_lt_of_le a.2 hn
  by_cases hex : ∃ τ z, TwZ St.T l τ z
  swap
  · exact ⟨fun _ => 1, fun _ => 0, fun τ z hz => absurd ⟨τ, z, hz⟩ hex⟩
  obtain ⟨τ₀, z₀, hz₀⟩ := hex
  obtain ⟨A₀, uA₀, W₀, E₀⟩ := hAI (cf τ₀ hN) hz₀.1
  obtain ⟨c₀, I₀⟩ := h2 F K h (cf τ₀ hN) A₀ hz₀.1 uA₀ W₀ E₀
  have exG : ∀ σ : CF F, ∃ x y, σ.f.Unitary → RankinSelbergTheory.Gam σ.f a.f x y := fun σ => by
    by_cases hσ : σ.f.Unitary
    · obtain ⟨x, y, hxy⟩ := hFE F σ.rk a.rk σ.f a.f σ.2 a.2 hσ ha
      exact ⟨x, y, fun _ => hxy _ _ hσ ha (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun h' => absurd h' hσ⟩
  choose x y hxy using exG
  have exJ := fun σ : CF F => Ai.localFactors_ex' hG σ.f a.f σ.2 a.2
  choose Q Qd ε' hJ using exJ
  let gg : Isob F → ℂ → ℂ := fun A s => (A.map fun σ => x σ s / y σ s).prod
  have gI : ∀ A, AutomorphicTensorProduct.Unit A → IsIsobaricArchimedeanGamma A {a} (gg A) := fun A uA => ⟨fun σ _ => x σ, fun σ _ => y σ,
    fun π hπ π' hπ' => by rw [Multiset.mem_singleton.1 hπ']; exact hxy π (uA π hπ), by funext s; simp [gg]⟩
  have hgex : ∀ w ∈ St.T.S, ∃ g : ℤ, ∀ Δ : ℂ, MeromorphicEq (fun t => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => gam (tw (nu _ Δ) (localComponentClass τ₀ w)) d (ψv w) t).prod)
      fun t => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => gam (localComponentClass τ₀ w) d (ψv w) t).prod * (SymplecticTransfer.qv w : ℂ) ^ (-((g : ℂ) * Δ)) := by
    intro w hw
    obtain ⟨hcu, hcd⟩ := twist_supercuspidal_and_dim hG hTw St.T hz₀ hw
    have hu := (St.hS w).1 hw
    refine prod_gamma_unramified_twist hDL (WeilDeligneTheory.F.psi_good _) hcu (by rw [hcd]; omega) _ fun d hd => ?_
    rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_pos (St.hsph _ hu)] at hd
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hd
    exact ⟨cuspidal_charClass (nu_cont z), dim_charClass (nu_cont z)⟩
  choose! g hg using hgex
  let C₀ : ℂ := (∏ᶠ v, c₀ v) ^ a.rk
  have hC₀ : C₀ ≠ 0 := pow_ne_zero _ (finprod_ne I₀.2.2.2.2.1)
  let γ₀ : AutomorphicTensorProduct.Pl K → ℂ → ℂ := fun w t => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => gam (localComponentClass τ₀ w) d (ψv w) t).prod
  refine isNiceConverseDatum_of_functionalEquationOffDiscrete St.T l _ 3 (gg A₀) (fun _ => 1) (fun s => C₀⁻¹ * (∏ w ∈ St.T.S1 ∪ St.T.S1.image cv, γ₀ w (1 - s)) *
    ∏ w ∈ St.T.S1, (SymplecticTransfer.qv w : ℂ) ^ ((((g w - g (cv w) : ℤ)) : ℂ) * z₀ w)) (fun w => g w - g (cv w))
    (differentiable_const _) (Function.ne_iff.2 ⟨0, one_ne_zero⟩) fun τ z hz => ?_
  obtain ⟨A, uA, W, Ex⟩ := hAI (cf τ hN) hz.1
  obtain ⟨c, I⟩ := h2 F K h (cf τ hN) A hz.1 uA W Ex
  have hr : ∀ σ ∈ A, σ.rk ≠ a.rk := fun σ hσ => by
    have := rank_big hG hTw h1 St hz Ex σ hσ; omega
  obtain ⟨f, fd, F₀, k1, k2, k3, k4, k5, k6, k7⟩ := functional_equation_unitary_sum hG hSh hP hEnt hNZ a ha x y Q Qd ε' A uA hr
    (fun σ hσ => hxy σ (uA σ hσ)) (fun σ _ => hJ σ)
  have hcU : ∀ u ∈ St.U, c u = 1 := fun u hu => I.2.2.2.2.2.2.1 u (St.hsp u hu)
  have hcne := I.2.2.2.2.1
  have hcf : {v | c v ≠ 1}.Finite := Filter.eventually_cofinite.1 I.2.2.2.2.2.1
  let C : ℂ := (∏ᶠ v, c v) ^ a.rk
  have hC : C ≠ 0 := pow_ne_zero _ (finprod_ne hcne)
  let κ : ℂ := C * C₀⁻¹
  have BA := h4 F K h (2 * m + 1) hN τ τ₀ A A₀ c c₀ a (gg A) (gg A₀) I I₀ ha (hTw K m St.T l τ z τ₀ z₀ hz hz₀).1 (gI A uA) (gI A₀ uA₀)
  have BA' : ∀ᶠ s in codiscrete ℂ, gg A (1 - s) = κ * gg A₀ (1 - s) := (BA.refl 1).mono fun s hs => by
    have e : C₀ * gg A (1 - s) = C * gg A₀ (1 - s) := hs
    simp only [κ]; field_simp; linear_combination e
  have notS : ∀ u ∉ St.U, ∀ w ∈ ov h u, w ∉ St.T.S := fun u hu w hw hwS =>
    hu (by rw [← AutomorphicTensorProduct.mem_placesOver₅.1 hw]; exact (St.hS w).1 hwS)
  have hF := weak_functional_equation_of_pair_base (h := h) St.hS (φ := dat hG hE h1 h a ha hyp St.T.S) (τ := τ) (x₀ := 3) (aa := fun s => κ * gg A₀ s)
    (bb := fun _ => 1) (f := f) (fd := fd) (PK := fun u => (A.map fun σ => Q σ u).prod)
    (PdK := fun u => (A.map fun σ => Qd σ u).prod) (εK := fun u s => (A.map fun σ => ε' σ u s).prod) F₀
    (c := fun u => c u ^ a.rk) k1 k2 k3
    (fun s hs => ⟨(k4 s (by linarith)).1, (k4 s (by linarith)).2.1, (k4 s (by linarith)).2.2.1,
      fun u _ => (k4 s (by linarith)).2.2.2 u⟩)
    (by
      filter_upwards [k5, BA'] with s e1 e2
      rw [mul_one, e1]
      show gg A (1 - s) * _ * _ = _
      rw [e2])
    k6 k7 (fun u => pow_ne_zero _ (hcne u))
    (hcf.subset fun u hu h' => hu (by show c u ^ a.rk = 1; rw [h', one_pow]))
    (fun P Pd ε hl => by
      obtain ⟨m1, m2⟩ := hMD F K h a (cf τ hN) ha hz.1 St.T.S _ (fun _ => rfl) P Pd ε hl
      refine ⟨m1, m2, fun u hu s => ?_⟩
      obtain ⟨l1, l2, l3⟩ := h3 F K h (cf τ hN) A c a I ha u (hyp u) P Pd ε (fun σ => Q σ u) (fun σ => Qd σ u) (fun σ => ε' σ u)
        (fun w hw d hd => hl w (notS u hu w hw) d hd) (fun σ _ => hJ σ u) s
      rw [evalAtResiduePow_multiset_prod, evalAtResiduePow_multiset_prod]
      exact ⟨l1, l2, l3⟩)
  refine ⟨_, (functional_equation_const_mul κ hF).congr ?_⟩
  have hfin : (∏ᶠ u : {u // u ∉ St.U}, c u ^ a.rk) = C := by
    rw [finprod_pow' c hcf St.U a.rk]
    show _ = (∏ᶠ v, c v) ^ a.rk
    rw [finprod_split c hcf St.U, Finset.prod_eq_one hcU, one_mul]
  let γ : AutomorphicTensorProduct.Pl K → ℂ → ℂ := fun w t => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => gam (localComponentClass τ w) d (ψv w) t).prod
  have e1 : ∀ s, ∏ u ∈ St.U, ((A.map fun σ => ε' σ u (1 - s)).prod * evq u ((A.map fun σ => Q σ u).prod) (1 - s) /
      evq u ((A.map fun σ => Qd σ u).prod) s) = ∏ w ∈ St.T.S1 ∪ St.T.S1.image cv, γ w (1 - s) := fun s => by
    have eS : St.T.S1 ∪ St.T.S1.image cv = St.U.biUnion (ov h) := by
      ext w
      show w ∈ St.T.S ↔ _
      rw [St.hS, Finset.mem_biUnion]
      simp only [AutomorphicTensorProduct.mem_placesOver₅]
      exact ⟨fun h' => ⟨_, h', rfl⟩, fun ⟨u, hu, e⟩ => e ▸ hu⟩
    rw [eS, Finset.prod_biUnion fun u _ u' _ hne => Finset.disjoint_left.2 fun w p q =>
      hne ((AutomorphicTensorProduct.mem_placesOver₅.1 p).symm.trans (AutomorphicTensorProduct.mem_placesOver₅.1 q))]
    refine Finset.prod_congr rfl fun u hu => ?_
    have := gam_at hG h1 h3 I ha hyp u (hcU u hu) (fun σ => Q σ u) (fun σ => Qd σ u) (fun σ => ε' σ u) (fun σ _ => hJ σ u) (1 - s)
    rw [sub_sub_cancel] at this
    exact this.symm
  have hγ : ∀ w ∈ St.T.S1 ∪ St.T.S1.image cv, MeromorphicEq (γ w)
      fun t => γ₀ w t * (SymplecticTransfer.qv w : ℂ) ^ (-((g w : ℂ) * TwistShift St.T.S1 z z₀ w)) := fun w hw => by
    have e := localComponentClass_eq_twist_twistShift hTw St.T hz hz₀ hw
    have e' : γ w = fun t => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => gam (tw (nu _ (TwistShift St.T.S1 z z₀ w)) (localComponentClass τ₀ w)) d (ψv w) t).prod := by
      simp only [γ]; rw [e]
    rw [e']
    exact hg w hw _
  have hI := H_indep' St.T.S1 St.T.sp conjPlace_conjPlace₂ qv_conjPlace_eq g z z₀ (TwistShift St.T.S1 z z₀) (fun w hw => by simp only [TwistShift, if_pos hw])
    (fun w hw => by unfold TwistShift; rw [if_neg (St.T.sp w hw), conjPlace_conjPlace₂]) γ γ₀ C₀ C₀ rfl hγ
  refine (MeromorphicEq.of_eq fun s => ?_).trans hI
  beta_reduce
  rw [hfin, e1 s]
  simp only [κ]
  field_simp
end TotallyRealFunctoriality.NonGaloisBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace NonGaloisBaseChange
variable {F K : Fld} [NumberField F] [NumberField K]
theorem exactOutside_of_mem_under (hG : Glob) (h : F ≤ K) (a : CF F) {S' : Finset (AutomorphicTensorProduct.Pl K)} {n : ℕ} (φ : CD S' n)
    (hD : ∀ w, φ.D w = CyclicBaseChange₃.BaseChangeLocalDatum h a w) (A' : Isob K) (hc : φ.Concl A') (X : Set (AutomorphicTensorProduct.Pl F)) (hX : ∀ w ∈ S', und h w ∈ X) :
    ExOut h {a} A' X := by
  intro v w e hvX hs
  have hv := placeUnder_eq_of_splE hs
  subst hv
  have hwS : w ∉ S' := fun hw => hvX (hX w hw)
  have hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (splE_incl hs (residueDegree_eq_one_of_splitIso hs)).symm
  obtain ⟨-, -, -, hdm, -⟩ := hG F a.rk a.f (und h w) a.2
  have p0 : 0 < dm (localComponentClass a.f (und h w)) := by rw [hdm]; exact a.2
  obtain ⟨h1, -, -⟩ := hc w hwS
  rw [h1, hD, isobaricSupport_singleton₄]
  unfold CyclicBaseChange₃.BaseChangeLocalDatum
  split_ifs with hsph hh
  · rw [bind_support_map_unramifiedChar, (formUnramifiedExponents_spec hG a _ hsph).2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show ch (nu _ z) = pull e.symm.toRingHom (ch (nu _ z))
    rw [pull_character_class, nu_pull hT]
  · have he : hh.choose = e := RingEquiv.toRingHom_injective (WeilDeligneTheory.F.Ex.uniq hh.choose_spec hs)
    rw [he, Multiset.singleton_bind, supp_pull hT p0]
  · exact absurd ⟨e, hs⟩ hh
theorem conv_out [IsCMField K] (hIn : AutomorphicTensorProduct.In) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (h4 : BaseChangeArchimedeanFactor) {h : F ≤ K} {a : CF F}
    (hu : IsUnramifiedCMField K) (ha : a.f.Unitary) (hyp : ∀ v, SplitIn h v ∨ (a.f.loc v).Sph) {m : ℕ} (hn : a.rk ≤ m)
    (hp : (2 * m + 1).Prime) {X : Finset (AutomorphicTensorProduct.Pl F)} (St : TypedPlacesOver h a (2 * m + 1) X)
    (hAI : ∀ τ : CF K, τ.f.Unitary → HasAutomorphicInduction h {τ}) :
    ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ WBC h {a} A' ∧ ExOut h {a} A' (St.U : Set (AutomorphicTensorProduct.Pl F)) := by
  have hG := hIn.glob
  have hE := hIn.exp
  set φ := dat hG hE h1 h a ha hyp St.T.S
  obtain ⟨b, hb⟩ := BaseChangeAndInduction.bdEx K St.T.S a.rk φ
  obtain ⟨κ0, hκ⟩ := hIn.convC K m a.rk St.T b 3 hu a.2 hn hp
  let l : ArithProgressionWeights K := { c := fun _ => 0, st := fun _ => κ0, c_conj := fun _ => by simp, st_conj := fun _ => rfl }
  obtain ⟨A', -, hc⟩ := hκ l (fun _ => le_rfl) φ hb (nice hG hE hIn.twC hIn.fe RankinSelbergTheory.Main.sha hIn.part hIn.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds divLoc
    (AutomorphicTensorProduct.baseChange_datum_multipliable hG hE) h1 h2 h3 h4 ha hyp hn St hAI l)
  have hw : WBC h {a} A' := weakBaseChange_of_converse₂ hG h a φ (fun _ => rfl) A' hc
  exact ⟨A', unitary_of_weakBaseChange hIn.part hG hE h {a} A' (unit_single ha) hAI hw, hw,
    exactOutside_of_mem_under hG h a φ (fun _ => rfl) A' hc _ fun w hw' => (St.hS w).1 hw'⟩
end NonGaloisBaseChange
open NonGaloisBaseChange in
theorem baseChange_of_induction_cm (hIn : AutomorphicTensorProduct.In) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (h4 : BaseChangeArchimedeanFactor) : BCg := by
  intro F K _ _ _ h hu hAI a ha hyp
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (2 * a.rk + 3)
  have hodd : p % 2 = 1 := by
    by_contra h'
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h3 | h3 <;> omega
  have hpm : 2 * (p / 2) + 1 = p := by omega
  have hn : a.rk ≤ p / 2 := by omega
  have hpr : (2 * (p / 2) + 1).Prime := by rw [hpm]; exact hp
  have hN : 0 < 2 * (p / 2) + 1 := by omega
  obtain ⟨St₁⟩ := nonempty_typedPlacesOver hIn.glob SimpleTraceFormula.simpleSupercuspidal_types h1 h a hN ∅
  obtain ⟨St₂⟩ := nonempty_typedPlacesOver hIn.glob SimpleTraceFormula.simpleSupercuspidal_types h1 h a hN St₁.U
  obtain ⟨A₁, u₁, w₁, e₁⟩ := conv_out hIn h1 h2 h3 h4 hu ha hyp hn hpr St₁ hAI
  obtain ⟨A₂, u₂, w₂, e₂⟩ := conv_out hIn h1 h2 h3 h4 hu ha hyp hn hpr St₂ hAI
  exact hasBaseChange_of_two hIn.smo (Finset.disjoint_coe.2 St₂.hX.symm) u₁ u₂ w₁ w₂ e₁ e₂
theorem bc4 (h : BCg) (h' : BiquadraticInduction) : BiquadraticBaseChangeExists := by
  intro F _ Q B a hF hS ua hsph
  refine h F Q.k Q.le Q.base.1 (fun τ uτ => h' F Q hF {τ} (unit_single uτ)) a ua fun v => ?_
  by_cases hv : v ∈ B
  · exact Or.inl (splitIn_trans _ _ v (hS v hv).1 (hS v hv).2.1)
  · exact Or.inr (hsph v hv)
end TotallyRealFunctoriality
end
end
