import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.SeparationOfPlaces
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArchimedeanWhittakerTheory.InfinityTypeSeparation
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Ar
variable {k : Fld} [NumberField k]
def TensorCharacterMultiset {n m : ℕ} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) : Multiset (ℤ × ℂ) :=
  ∑ w : CP k, (π.parC w).bind fun x => (π'.parC w).map fun y => (x.1 + y.1, x.2 + y.2)
def projectionDatum (X Z : Isob k) (w : CP k) : Multiset (ℤ × ℂ) :=
  (complexPlaceParameters X w).bind fun x => (complexPlaceParameters Z w).map fun y => (x.1 + y.1, x.2 + y.2)
theorem gammaRatio_pair_eq_prod {n m : ℕ} (A : Fin n → ℤ × ℂ) (B : Fin m → ℤ × ℂ) (s : ℂ) :
    gR ((Finset.univ.val.map A).bind fun x => (Finset.univ.val.map B).map fun y => (x.1 + y.1, x.2 + y.2)) s =
      ∏ i, ∏ j, RankinSelbergTheory.iC ((A i).1 + (B j).1) (s + ((A i).2 + (B j).2)) / RankinSelbergTheory.iC ((A i).1 + (B j).1) (1 - s - ((A i).2 + (B j).2)) := by
  simp only [gR, Multiset.map_bind, Multiset.bind_map, Multiset.prod_bind, Multiset.map_map, Function.comp]
  rfl
theorem gammaRatio_sum_eq_prod {ι : Type} [Fintype ι] (M : ι → Multiset (ℤ × ℂ)) (s : ℂ) : gR (∑ w, M w) s = ∏ w, gR (M w) s :=
  prod_sum_map Finset.univ M _
theorem gamma_eq_gammaRatio_tensorCharacterMultiset (I : T.LocInf) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsTotallyComplex k] {n m : ℕ} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m))
    (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam π π' a b) :
    ∃ C : ℂ, C ≠ 0 ∧ BaseChangeAndInduction.MeromorphicEq (fun s => a s / b s) fun s => C * gR (TensorCharacterMultiset π π') s := by
  obtain ⟨A, hA, eA⟩ := ex_ind I π
  obtain ⟨B, hB, eB⟩ := ex_ind I π'
  obtain ⟨c, hc, hs⟩ := M k n m π π' 0 0 _ _ 0 0 _ _ a b hn hm u u' hA hB h
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hs
  set D : ℂ := ∏ w : CP k, ∏ i, ∏ j, Complex.I ^ ((A w i).1 + (B w j).1).natAbs with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ Complex.I_ne_zero
  refine ⟨c * D, mul_ne_zero hc hD0, hs.trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_)⟩
  rw [TensorCharacterMultiset, gammaRatio_sum_eq_prod]
  simp only [eA, eB, gammaRatio_pair_eq_prod, BaseChangeAndInduction.gC, mul_div_assoc, Finset.prod_mul_distrib, hD, mul_assoc]
theorem bind_swap {α β E : Type} (X : Multiset α) (Z : Multiset β) (P : α → Multiset E) (Q : β → Multiset E) (f : E → E → E) :
    X.bind (fun π => Z.bind fun π' => (P π).bind fun x => (Q π').map (f x)) = (X.bind P).bind fun x => (Z.bind Q).map (f x) := by
  simp only [Multiset.bind_assoc, Multiset.map_bind]
  congr 1
  funext π
  rw [Multiset.bind_bind]
theorem bind_tensorCharacterMultiset_twist (I : T.LocInf) (X Z : Isob k) (μ : Hecke k) (a : CP k → ℤ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) :
    X.bind (fun π => Z.bind fun π' => TensorCharacterMultiset (π.f.tw μ) π'.f) = sh a (projectionDatum X Z) := by
  simp only [TensorCharacterMultiset, complexParam_twist₂ I _ μ a h, bind_sum, sh]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [projectionDatum, complexPlaceParameters, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp]
  have := bind_swap X Z (fun π => π.f.parC w) (fun π' => π'.f.parC w)
    (fun x y => (x.1 + 2 * a w + y.1, x.2 + y.2))
  refine this.trans ?_
  simp only [Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => Multiset.bind_congr fun π _ => Multiset.map_congr rfl fun y _ => ?_
  ext
  · simp; ring
  · simp
theorem gamma_twist_eq_gammaRatio_shift (I : T.LocInf) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsTotallyComplex k] (X Z : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (μ : Hecke k)
    (uμ : μ.cusp.Unitary) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) {g : ℂ → ℂ}
    (hg : IsIsobaricArchimedeanGamma (twI μ X) Z g) : ∃ C : ℂ, C ≠ 0 ∧ BaseChangeAndInduction.MeromorphicEq g fun s => C * gR (sh a (projectionDatum X Z)) s := by
  obtain ⟨fa, fb, hab, rfl⟩ := hg
  have h1 : ∀ π π' : CF k, ∃ C : ℂ, π ∈ X → π' ∈ Z → C ≠ 0 ∧
      BaseChangeAndInduction.MeromorphicEq (fun s => fa (cf (π.f.tw μ) π.2) π' s / fb (cf (π.f.tw μ) π.2) π' s)
        (fun s => C * gR (TensorCharacterMultiset (π.f.tw μ) π'.f) s) := fun π π' => by
    by_cases hπ : π ∈ X ∧ π' ∈ Z
    · obtain ⟨C, hC, e⟩ := gamma_eq_gammaRatio_tensorCharacterMultiset I M (π.f.tw μ) π'.f π.2 π'.2 ((uX π hπ.1).tw uμ) (uZ π' hπ.2)
        (hab _ (Multiset.mem_map_of_mem _ hπ.1) π' hπ.2)
      exact ⟨C, fun _ _ => ⟨hC, e⟩⟩
    · exact ⟨1, fun h h' => absurd ⟨h, h'⟩ hπ⟩
  choose C hC using h1
  refine ⟨(X.map fun π => (Z.map (C π)).prod).prod, Multiset.prod_ne_zero fun h => ?_, ?_⟩
  · obtain ⟨π, hπ, e⟩ := Multiset.mem_map.1 h
    have := Multiset.prod_eq_zero_iff.1 e
    obtain ⟨π', hπ', e'⟩ := Multiset.mem_map.1 this
    exact (hC π π' hπ hπ').1 e'
  · have e1 := BaseChangeAndInduction.MeromorphicEq.mprod X (F := fun π s => (Z.map fun π' => fa (cf (π.f.tw μ) π.2) π' s / fb (cf (π.f.tw μ) π.2) π' s).prod)
      (G := fun π s => (Z.map fun π' => C π π' * gR (TensorCharacterMultiset (π.f.tw μ) π'.f) s).prod)
      fun π hπ => BaseChangeAndInduction.MeromorphicEq.mprod Z fun π' hπ' => (hC π π' hπ hπ').2
    refine (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_).trans (e1.trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_))
    · simp [twI, Multiset.map_map]
    · simp only [Multiset.prod_map_mul]
      rw [← bind_tensorCharacterMultiset_twist I X Z μ a hμ, gammaQuotient_bind]
      simp only [gammaQuotient_bind]
theorem ok_sh_of_le_abs {a : CP k → ℤ} {Y : CP k → Multiset (ℤ × ℂ)} {L : ℕ} (h : ∀ j, (L : ℤ) + 2 ≤ |a j|)
    (hY : ∀ w, ∀ x ∈ Y w, |x.2.re| < 1 ∧ x.1.natAbs ≤ L) : Ok (sh a Y) := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
  refine ⟨(hY w y hy).1, ?_⟩
  have h1 := (hY w y hy).2
  have h2 := h w
  rw [Int.abs_eq_natAbs] at h2
  show 1 ≤ (y.1 + 2 * a w).natAbs
  omega
theorem pz_prs_eq_bind (X Z : Isob k) (w : CP k) : pz (projectionDatum X Z w) = (pz (complexPlaceParameters X w)).bind fun p => (pz (complexPlaceParameters Z w)).map (p + ·) := by
  simp only [pz, projectionDatum, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  push_cast; ring
theorem qz_prs_eq_bind (X Z : Isob k) (w : CP k) : antiholomorphicExponents (projectionDatum X Z w) = (antiholomorphicExponents (complexPlaceParameters X w)).bind fun p => (antiholomorphicExponents (complexPlaceParameters Z w)).map (p + ·) := by
  simp only [antiholomorphicExponents, projectionDatum, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  push_cast; ring
theorem abs_re_lt_one_of_mem_prs (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {X Z : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (w : CP k) :
    ∀ x ∈ projectionDatum X Z w, |x.2.re| < 1 := fun x hx => by
  obtain ⟨p, hp, hx⟩ := Multiset.mem_bind.1 hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  have a := abs_lt.1 (abs_re_isobaricComplexParam_lt_half I MS uX w p hp)
  have b := abs_lt.1 (abs_re_isobaricComplexParam_lt_half I MS uZ w q hq)
  simp only [Complex.add_re]
  rw [abs_lt]; constructor <;> linarith
end ArchimedeanWhittakerTheory.InfinityTypeSeparation
namespace ArchimedeanWhittakerTheory
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Ar InfinityTypeSeparation
theorem weakTensorCharacterOfGammaFactors_holds : WeakTensorCharacterOfGammaFactors := by
  intro In M k _ _ X Z A uX uZ uA hW φ
  have I := LocalHarmonicAnalysis.locAll.2.1
  have MS : RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
  have hA : ∀ w, ∀ x ∈ complexPlaceParameters A w, |x.2.re| < 1 := fun w x hx => (abs_re_isobaricComplexParam_lt_half I MS uA w x hx).trans (by norm_num)
  have hY := abs_re_lt_one_of_mem_prs I MS uX uZ
  obtain ⟨c, S, c0, -, -, C⟩ := In.lemG k A (oneI k) X Z uA AutomorphicTensorProduct.Ar.unit_one uX uZ (by
    filter_upwards [hW] with v hv
    rw [AutomorphicTensorProduct.Ar.isobaricSatake_one In, AutomorphicTensorProduct.Ar.tens_one, hv])
  have hP : (∏ v ∈ S, c v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => c0 v
  have key : ∀ a : CP k → ℤ, (∀ j, ((gammaWeightBound (complexPlaceParameters A) (projectionDatum X Z) : ℕ) : ℤ) + 2 ≤ |a j|) →
      (sh a (complexPlaceParameters A)).map yv = (sh a (projectionDatum X Z)).map yv := by
    intro a ha
    obtain ⟨μ, uμ, hUH, hμ⟩ := ex_mu a
    have tw : ∀ X : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit (twI μ X) := fun X uX π hπ => by
      obtain ⟨π0, h0, rfl⟩ := Multiset.mem_map.1 hπ
      exact (uX π0 h0).tw uμ
    obtain ⟨g, hg⟩ := exists_isobaric_gammaFactor₂ In.fe _ _ (tw A uA) AutomorphicTensorProduct.Ar.unit_one
    obtain ⟨g', hg'⟩ := exists_isobaric_gammaFactor₂ In.fe _ _ (tw X uX) uZ
    have e := C μ g g' hUH hg hg'
    obtain ⟨D, hD, eD⟩ := gam_sh I In.gj0 A uA μ uμ a hμ hg
    obtain ⟨D', hD', eD'⟩ := gamma_twist_eq_gammaRatio_shift I M X Z uX uZ μ uμ a hμ hg'
    have h1 : BaseChangeAndInduction.MeromorphicEq (gR (sh a (complexPlaceParameters A))) fun s => ((∏ v ∈ S, c v)⁻¹ * D⁻¹ * D') * gR (sh a (projectionDatum X Z)) s := by
      have h2 := (BaseChangeAndInduction.MeromorphicEq.mul (BaseChangeAndInduction.MeromorphicEq.rfl (f := fun _ => ∏ v ∈ S, c v)) eD).symm.trans (e.trans eD')
      have h3 := BaseChangeAndInduction.MeromorphicEq.mul (BaseChangeAndInduction.MeromorphicEq.rfl (f := fun _ => (∏ v ∈ S, c v)⁻¹ * D⁻¹)) h2
      refine (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_).trans (h3.trans (BaseChangeAndInduction.MeromorphicEq.of_eq fun s => ?_))
      · field_simp
      · ring
    refine core' (ok_sh_of_le_abs ha fun w x hx => ⟨hA w x hx, natAbs_weight_le_bound (.inl hx)⟩)
      (ok_sh_of_le_abs ha fun w x hx => ⟨hY w x hx, natAbs_weight_le_bound (.inr hx)⟩)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hP) (inv_ne_zero hD)) hD') h1
  have hsep := sep' (complexPlaceParameters A) (projectionDatum X Z) hA hY key
  rw [isobaricInfChar_eq_ite A φ, isobaricInfChar_eq_ite X φ, isobaricInfChar_eq_ite Z φ]
  split_ifs
  · rw [(hsep _).1, pz_prs_eq_bind]
  · rw [(hsep _).2, qz_prs_eq_bind]
end ArchimedeanWhittakerTheory
