import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.IntermediateField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.GaloisGenerator
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem valuationSubring_comap_intermediateField {M M' : IntermediateField F (twT K F E l S)} (h : M ≤ M')
    (W : ValuationSubring M') :
    letI := ptTwGenusUpB_alg h
    W.comap (algebraMap F M') = (W.comap (algebraMap M M')).comap (algebraMap F M) := by
  letI := ptTwGenusUpB_alg h
  haveI := ptTwGenusUpB_tower h
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]

theorem kummerStep_intermediateField_eq (M : IntermediateField F (twT K F E l S)) (y : twT K F E l S) (hyM : y ∈ M)
    (M' : IntermediateField F (twT K F E l S)) (hMM' : M ≤ M')
    (hM'le : M' ≤ IntermediateField.adjoin F ((M : Set (twT K F E l S)) ∪ {y})) : M' = M :=
  le_antisymm (hM'le.trans ((IntermediateField.adjoin_le_iff).2
    (Set.union_subset (subset_refl _) (Set.singleton_subset_iff.2 hyM)))) hMM'

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem kummer_step_degree_genus_bound (hK4 : KummerRootOrderDvdIntermediate) (hK : IsAlgClosed K) (hF : IsFunField K F) (hEc : IsAlgClosed E)
    (hA : Algebra.IsAlgebraic F E) (hl : l.Prime) (hlK : (l : K) ≠ 0) (hS : S.Finite)
    (M M' : IntermediateField F (twT K F E l S)) [FiniteDimensional F M] (y : twT K F E l S)
    (hyl : y ^ l ∈ M) (hyM' : y ∈ M') (hMM' : M ≤ M')
    (hM'le : M' ≤ IntermediateField.adjoin F ((M : Set (twT K F E l S)) ∪ {y})) {g s : ℕ}
    (hg : letI := intermediateConstantsAlgebra (K := K) M; IsGenus K M g) (hOv : (intermediatePlacesOver S M).Finite)
    (hs : (intermediatePlacesOver S M).ncard ≤ s) :
    FiniteDimensional F M' ∧ Module.finrank F M' ≤ l * Module.finrank F M ∧
    (∃ g' : ℕ, g' ≤ l * g + l * s ∧ (letI := intermediateConstantsAlgebra (K := K) M'; IsGenus K M' g')) ∧
    (intermediatePlacesOver S M').Finite ∧ (intermediatePlacesOver S M').ncard ≤ l * s := by
  classical
  by_cases hyM : y ∈ M
  · obtain rfl := kummerStep_intermediateField_eq M y hyM M' hMM' hM'le
    refine ⟨inferInstance, Nat.le_mul_of_pos_left _ hl.pos, ⟨g, ?_, hg⟩, hOv,
      hs.trans (Nat.le_mul_of_pos_left _ hl.pos)⟩
    nlinarith [hl.two_le]
  letI kM := intermediateConstantsAlgebra (K := K) M
  letI kM' := intermediateConstantsAlgebra (K := K) M'
  letI aMM' := ptTwGenusUpB_alg hMM'
  letI mMM' : Module M M' := aMM'.toModule
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI htowF : IsScalarTower F M M' := ptTwGenusUpB_tower hMM'
  have htow : IsScalarTower K M M' :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rw [ptTwGenusUpB_map hMM']; rfl)
  have hy0 : y ≠ 0 := fun h => hyM (h ▸ M.zero_mem)
  set a : M := ⟨y ^ l, hyl⟩ with ha
  have ha0 : a ≠ 0 := fun h => hy0 (pow_eq_zero_iff hl.ne_zero |>.1 (congrArg Subtype.val h))
  set f : Mˣ := Units.mk0 a ha0 with hfdef
  have hFM : IsFunField K M := isFunField_intermediateField hK hF M
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base K M hFM).2.2.1 (f : M) f.ne_zero
  set SM : Finset (HPlace K M) := hOv.toFinset with hSM
  have hfU : f ∈ twU K M SM l := ⟨D, hD, fun W hW =>
    hK4 K F E l S hK hF hEc hA hl hlK hS M ‹_› y a rfl ha0 D hD W
      (fun h => hW (hOv.mem_toFinset.2 h))⟩
  have hfP : f ∉ twPow M l := by
    rintro ⟨u, hu⟩
    apply hyM
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed hK hlK
    set ι := (algebraMap F (twT K F E l S)).comp (algebraMap K F)
    have hζT := hζ.map_of_injective ι.injective
    have hu0 : ((u : M) : twT K F E l S) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
    have hul : ((u : M) : twT K F E l S) ^ l = y ^ l := by
      have h1 : ((u ^ l : Mˣ) : M) = a := by
        have := congrArg (fun w : Mˣ => (w : M)) hu
        simpa [f] using this
      have h2 := congrArg Subtype.val h1
      simpa using h2
    have hw : (y / ((u : M) : twT K F E l S)) ^ l = 1 := by
      rw [div_pow, ← hul, div_self (pow_ne_zero _ hu0)]
    obtain ⟨i, -, hi⟩ := hζT.eq_pow_of_pow_eq_one hw
    have hyeq : y = ι ζ ^ i * ((u : M) : twT K F E l S) := by
      rw [hi, div_mul_cancel₀ _ hu0]
    rw [hyeq]
    exact M.mul_mem (pow_mem (show ι ζ ∈ M from M.algebraMap_mem (algebraMap K F ζ)) i) (u : M).2
  set y' : M' := ⟨y, hyM'⟩
  have hy' : y' ^ l = algebraMap M M' (f : M) := by
    apply Subtype.ext
    rw [ptTwGenusUpB_map hMM']
    rfl
  have hadj : IntermediateField.adjoin M {y'} = ⊤ := ptTwGenusUpB_adj hMM' y hyM' hM'le
  have hint : IsIntegral M y' := by
    apply IsIntegral.of_pow hl.pos
    rw [hy']
    exact isIntegral_algebraMap
  have hpd : Module.finrank M M' = (minpoly M y').natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, hadj, IntermediateField.finrank_top']
  have hpoly : (minpoly M y').natDegree ≤ l := by
    have hp0 : (Polynomial.X ^ l - Polynomial.C (f : M) : Polynomial M) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hl.pos _
    have hev : Polynomial.aeval y' (Polynomial.X ^ l - Polynomial.C (f : M)) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hy', sub_self]
    have h1 := minpoly.degree_le_of_ne_zero M y' hp0 hev
    rw [Polynomial.degree_X_pow_sub_C hl.pos] at h1
    exact Polynomial.natDegree_le_iff_degree_le.2 h1
  have hpos := minpoly.natDegree_pos hint
  haveI : FiniteDimensional M M' := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional F M' := Module.Finite.trans M M'
  have hrk : Module.finrank F M' = Module.finrank F M * Module.finrank M M' :=
    (Module.finrank_mul_finrank F M M').symm
  have hyp : twHyp K M g l := ⟨hK, hFM, hg, hl.one_lt.le, hlK⟩
  have H3 := kummerCoverHurwitzFormula_holds
  unfold KummerCoverHurwitzFormula at H3
  obtain ⟨-, hgen, hcount⟩ := @H3 K M _ _ kM SM g l hyp hl f hfU hfP D hD M' _ aMM' kM' htow
    y' hy' hadj
  obtain ⟨g', hg'⟩ := genus_intermediateField (K := K) hK hF M'
  have he := hgen g' hg'
  have hSMc : SM.card = (intermediatePlacesOver S M).ncard := by
    rw [hSM, Set.ncard_eq_toFinset_card _ hOv]
  have hr : (SM.filter fun V => ¬ (l : ℤ) ∣ D V).card ≤ SM.card := Finset.card_filter_le _ _
  have hl2 : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
  have hset : intermediatePlacesOver S M' = {W : HPlace K M' | twOverS K M SM M' W.1} := by
    ext W
    constructor
    · rintro ⟨V, hV, hW⟩
      have hK' : ∀ c : K, algebraMap K M c ∈ W.1.comap (algebraMap M M') := by
        intro c
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
        exact W.2.1 c
      have hne : W.1.comap (algebraMap M M') ≠ ⊤ := by
        intro htop
        apply V.2.2
        rw [← hW, valuationSubring_comap_intermediateField hMM', htop]
        ext x
        simp
      refine ⟨⟨W.1.comap (algebraMap M M'), hK', hne⟩, hOv.mem_toFinset.2 ⟨V, hV, ?_⟩, rfl⟩
      rw [← hW, valuationSubring_comap_intermediateField hMM']
    · rintro ⟨V', hV', hW⟩
      obtain ⟨V, hV, hVV⟩ := hOv.mem_toFinset.1 hV'
      exact ⟨V, hV, by rw [valuationSubring_comap_intermediateField hMM', hW, hVV]⟩
  have hfin : (intermediatePlacesOver S M').Finite := by
    rw [hset]
    by_cases h0 : SM.card = 0
    · have : {W : HPlace K M' | twOverS K M SM M' W.1} = ∅ := by
        ext W
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨V, hV, -⟩
        rw [Finset.card_eq_zero] at h0
        rw [h0] at hV
        exact Finset.notMem_empty _ hV
      rw [this]; exact Set.finite_empty
    · apply Set.finite_of_ncard_pos
      have : (0 : ℤ) < ({W : HPlace K M' | twOverS K M SM M' W.1}.ncard : ℤ) := by
        rw [hcount]
        have : (1 : ℤ) ≤ SM.card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        nlinarith
      exact_mod_cast this
  refine ⟨inferInstance, ?_, ⟨g', ?_, hg'⟩, hfin, ?_⟩
  · rw [hrk, mul_comm]; exact Nat.mul_le_mul_right _ (hpd ▸ hpoly)
  · have : (g' : ℤ) ≤ l * g + l * s := by
      have hs' : (SM.card : ℤ) ≤ s := by rw [hSMc]; exact_mod_cast hs
      have hr' : ((SM.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) ≤ SM.card := by exact_mod_cast hr
      have hr0 : (0 : ℤ) ≤ ((SM.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) := Nat.cast_nonneg _
      have h1 : ((l : ℤ) - 1) * ((SM.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) ≤ (l : ℤ) * s :=
        le_trans (mul_le_mul_of_nonneg_left hr' (by linarith))
          (le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hs' (by linarith)))
      have h2 : (l : ℤ) * (2 * (g : ℤ) - 2) = 2 * ((l : ℤ) * g) - 2 * l := by ring
      have h3 : (0 : ℤ) ≤ (l : ℤ) * s := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast this
  · have : ((intermediatePlacesOver S M').ncard : ℤ) ≤ l * s := by
      rw [hset, hcount]
      have hs' : (SM.card : ℤ) ≤ s := by rw [hSMc]; exact_mod_cast hs
      have hr0 : (0 : ℤ) ≤ ((SM.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) := Nat.cast_nonneg _
      have h1 : (0 : ℤ) ≤ ((l : ℤ) - 1) * ((SM.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) :=
        mul_nonneg (by linarith) hr0
      have h2 : (l : ℤ) * SM.card ≤ (l : ℤ) * s := mul_le_mul_of_nonneg_left hs' (by linarith)
      linarith
    exact_mod_cast this

end UltralimitFunctionField
end G
end PadicSections
