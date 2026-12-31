import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.FrobeniusCommutation
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.TraceStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteFixedPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ValuationExtension

noncomputable section

namespace PadicSections
namespace G
namespace KummerGaloisCharacter

open PadicSections.B Polynomial KummerReductionSourceData LFunctionModPrime ConstantCompositumField GeometricGaloisGroup

section Io

variable {kk : Type} [Field kk] {p : ℕ} [Fact p.Prime] {om : TeichmullerMapData kk p} {Q l : ℕ}

theorem ioT_mem (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (x : PadicAlgCl p)
    (hx : x ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) : ioT io x = io ⟨x, hx⟩ := by
  unfold ioT; rw [dif_pos hx]

theorem om_mem_closure_RQ (c : AlgebraicClosure kk) (hc : c ^ Q = c) :
    om.om c ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) :=
  Subring.subset_closure ⟨c, hc, rfl⟩

theorem ioT_om_mul (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (c c' : AlgebraicClosure kk)
    (hc : c ^ Q = c) (hc' : c' ^ Q = c') :
    ioT io (om.om (c * c')) = ioT io (om.om c) * ioT io (om.om c') := by
  rw [om.mul, ioT_mem io _ (Subring.mul_mem _ (om_mem_closure_RQ c hc) (om_mem_closure_RQ c' hc')),
    ioT_mem io _ (om_mem_closure_RQ c hc), ioT_mem io _ (om_mem_closure_RQ c' hc'), ← map_mul]
  rfl

theorem ioT_om_one (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) :
    ioT io (om.om (1 : AlgebraicClosure kk)) = 1 := by
  rw [ioT_mem io _ (om_mem_closure_RQ 1 (one_pow Q))]
  have : (⟨om.om 1, om_mem_closure_RQ 1 (one_pow Q)⟩ : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) = 1 :=
    Subtype.ext (teichmullerMap_one om)
  rw [this, map_one]

theorem ioT_om_pow (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (c : AlgebraicClosure kk)
    (hc : c ^ Q = c) (j : ℕ) :
    ioT io (om.om (c ^ j)) = ioT io (om.om c) ^ j := by
  have hcj : (c ^ j) ^ Q = c ^ j := by rw [← pow_mul, mul_comm, pow_mul, hc]
  rw [ioT_mem io _ (om_mem_closure_RQ _ hcj), ioT_mem io _ (om_mem_closure_RQ c hc), ← map_pow]
  congr 1
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow]
  exact teichmullerMap_pow om c j

theorem ioT_om_ne_one_of_ne_one (hQ : 2 ≤ Q) (hl : l.Prime) (hlQ : Q < l)
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (c : AlgebraicClosure kk) (hc : c ^ (Q - 1) = 1)
    (hne : c ≠ 1) : ioT io (om.om c) ≠ 1 := by
  have hcQ : c ^ Q = c := by
    have : Q = (Q - 1) + 1 := by omega
    rw [this, pow_succ, hc, one_mul]
  set ω : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) := ⟨om.om c, om_mem_closure_RQ c hcQ⟩ with hω
  have hω1 : (ω : PadicAlgCl p) ≠ 1 := by
    intro h
    apply hne
    apply om.sep
    change ‖(ω : PadicAlgCl p) - om.om 1‖ < 1
    rw [h, teichmullerMap_one om, sub_self, norm_zero]
    exact zero_lt_one
  have hωp : (ω : PadicAlgCl p) ^ (Q - 1) = 1 := by
    change om.om c ^ (Q - 1) = 1
    rw [← teichmullerMap_pow, hc, teichmullerMap_one]
  have hsum : ∑ j ∈ Finset.range (Q - 1), (ω : PadicAlgCl p) ^ j = 0 := by
    have h := geom_sum_mul (ω : PadicAlgCl p) (Q - 1)
    rw [hωp, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hω1)
  have hsum' : ∑ j ∈ Finset.range (Q - 1), ω ^ j = 0 := by
    apply Subtype.ext
    simpa using hsum
  rw [ioT_mem io _ (om_mem_closure_RQ c hcQ)]
  intro h1
  have := congrArg io hsum'
  rw [map_sum, map_zero] at this
  simp only [map_pow] at this
  change ∑ j ∈ Finset.range (Q - 1), (io ω) ^ j = 0 at this
  rw [h1] at this
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by omega) this
  omega

end Io

theorem isAlgebraicOverFiniteField_closure_of_finite (kk : Type) [Field kk] [Finite kk] : PadicSections.V.IsAlgebraicOverFiniteField (AlgebraicClosure kk) := by
  intro x
  haveI := Fintype.ofFinite kk
  haveI : Algebra.IsIntegral ℤ kk := ⟨fun a => by
    refine ⟨X ^ Fintype.card kk - X, ?_, ?_⟩
    · apply monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast Fintype.one_lt_card
    · rw [eval₂_sub, eval₂_X_pow, eval₂_X, FiniteField.pow_card, sub_self]⟩
  exact isIntegral_trans (R := ℤ) (A := kk) x (Algebra.IsIntegral.isIntegral x)

end KummerGaloisCharacter
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerGaloisCharacter

open PadicSections.B Polynomial KummerReductionSourceData LFunctionModPrime ConstantCompositumField GeometricGaloisGroup

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem chL_galoisToKAut_mul (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q)
    (hy : y ^ (Q - 1) = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (σ τ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    chL y (GaloisToKAut ι (σ * τ)) = chL y (GaloisToKAut ι σ) * chL y (GaloisToKAut ι τ) := by
  have : GaloisToKAut ι (σ * τ) = PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) (GaloisToKAut ι τ) :=
    PadicSections.V.functionFieldAut_ext₂ rfl
  rw [this]
  exact chL_comp ι y b hb (Q - 1) (by omega) hy hF _ _ (galoisToKAut_geo ι σ).1
    (galoisToKAut_geo ι τ).1 1 (fun a => by rw [pow_one]; exact (galoisToKAut_geo ι σ).2 a)
    (fun a _ => pow_one a)

theorem chL_galoisToKAut_one (ι : K →+* L1) (y : L1) (hy0 : y ≠ 0) :
    chL y (GaloisToKAut ι (1 : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)) = 1 :=
  chL_eq_of_algebraMap_mul_eq y hy0 _ 1 (by rw [map_one, one_mul]; rfl)

theorem pow_eq_self_of_pow_sub_one_eq_one {M : Type} [Monoid M] (Q : ℕ) (hQ : 2 ≤ Q) (c : M) (hc : c ^ (Q - 1) = 1) :
    c ^ Q = c := by
  have : Q = (Q - 1) + 1 := by omega
  rw [this, pow_succ, hc, one_mul]

variable {p : ℕ} [Fact p.Prime]

def GaloisCharacterZMod (om : TeichmullerMapData kk p) (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q)
    (hy : y ^ (Q - 1) = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1) {l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) :
    (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) →* (ZMod l)ˣ where
  toFun σ := Units.ofPowEqOne (ioT io (om.om (chL y (GaloisToKAut ι σ)))) (Q - 1) (by
      have h1 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι σ).1).2
      rw [← ioT_om_pow io _ (pow_eq_self_of_pow_sub_one_eq_one Q hQ _ h1), h1, ioT_om_one]) (by omega)
  map_one' := Units.ext (by
    have hy0 : y ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hy
      exact hb ((map_eq_zero ι).1 hy.symm)
    simp only [Units.val_ofPowEqOne, Units.val_one]
    rw [chL_galoisToKAut_one ι y hy0, ioT_om_one])
  map_mul' σ τ := Units.ext (by
    have h1 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι σ).1).2
    have h2 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι τ).1).2
    simp only [Units.val_ofPowEqOne, Units.val_mul]
    rw [chL_galoisToKAut_mul ι y b hb Q hQ hy hF,
      ioT_om_mul io _ _ (pow_eq_self_of_pow_sub_one_eq_one Q hQ _ h1) (pow_eq_self_of_pow_sub_one_eq_one Q hQ _ h2)])

theorem galoisCharacterZMod_val (om : TeichmullerMapData kk p) (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ)
    (hQ : 2 ≤ Q) (hy : y ^ (Q - 1) = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1) {l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    ((GaloisCharacterZMod om ι y b hb Q hQ hy hF io σ : (ZMod l)ˣ) : ZMod l) =
      ioT io (om.om (chL y (GaloisToKAut ι σ))) := rfl

theorem chL_galoisToKAut_inj (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q)
    (hy : y ^ (Q - 1) = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (σ τ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)
    (h : chL y (GaloisToKAut ι σ) = chL y (GaloisToKAut ι τ)) : σ = τ := by
  have h1 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι σ).1).1
  have h2 := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι τ).1).1
  have := ringHom_ext_of_constants_range_root (kk := kk) ι y hgen (GaloisToKAut ι σ).σ.toRingHom (GaloisToKAut ι τ).σ.toRingHom
    (fun a => by
      change (GaloisToKAut ι σ).σ _ = (GaloisToKAut ι τ).σ _
      rw [(galoisToKAut_geo ι σ).2, (galoisToKAut_geo ι τ).2])
    (fun x => by
      change (GaloisToKAut ι σ).σ _ = (GaloisToKAut ι τ).σ _
      rw [(galoisToKAut_geo ι σ).1, (galoisToKAut_geo ι τ).1])
    (by change (GaloisToKAut ι σ).σ y = (GaloisToKAut ι τ).σ y; rw [← h1, ← h2, h])
  exact AlgEquiv.ext fun z => congrArg (fun f : L1 →+* L1 => f z) this

theorem kummerGaloisCharacter_card (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q)
    (hy : y ^ (Q - 1) = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    [Fintype (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)] :
    Fintype.card (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) ≤ Q - 1 := by
  classical
  let T := (nthRoots (Q - 1) (1 : AlgebraicClosure kk)).toFinset
  let f : (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) → T := fun σ =>
    ⟨chL y (GaloisToKAut ι σ), by
      rw [Multiset.mem_toFinset, mem_nthRoots (by omega)]
      exact (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι σ).1).2⟩
  have hf : Function.Injective f := fun σ τ h =>
    chL_galoisToKAut_inj ι y b hb Q hQ hy hF hgen σ τ (congrArg Subtype.val h)
  calc Fintype.card (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) ≤ Fintype.card T := Fintype.card_le_of_injective f hf
    _ = T.card := Fintype.card_coe T
    _ ≤ Multiset.card (nthRoots (Q - 1) (1 : AlgebraicClosure kk)) := Multiset.toFinset_card_le _
    _ ≤ Q - 1 := card_nthRoots _ _

theorem kummerGaloisCharacter_nontriv (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q)
    (hy : y ^ (Q - 1) = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1) (hgal : IsGalois (ConstantFieldCompositum (kk := kk) ι) L1)
    (hyL0 : y ∉ ConstantFieldCompositum (kk := kk) ι) :
    ∃ σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1, chL y (GaloisToKAut ι σ) ≠ 1 := by
  by_contra h0
  have h : ∀ σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1, chL y (GaloisToKAut ι σ) = 1 :=
    fun σ => by by_contra hc; exact h0 ⟨σ, hc⟩
  apply hyL0
  have hfix : ∀ σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1, σ y = y := fun σ => by
    have := (chL_mul_eq_and_pow_eq_one ι y b hb (Q - 1) (by omega) hy hF _ (galoisToKAut_geo ι σ).1).1
    rw [h σ, map_one, one_mul] at this
    exact this.symm
  have hbot := (IsGalois.mem_bot_iff_fixed y).2 hfix
  rw [IntermediateField.mem_bot] at hbot
  obtain ⟨z, rfl⟩ := hbot
  exact z.2

end KummerGaloisCharacter
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerGaloisCharacter

open PadicSections.B Polynomial KummerReductionSourceData LFunctionModPrime ConstantCompositumField GeometricGaloisGroup

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem mem_and_inv_mem_of_valuation_eq_one₃ {F : Type} [Field F] (A : ValuationSubring F) (x : F) (hx : A.valuation x = 1) :
    x ∈ A ∧ x⁻¹ ∈ A := by
  refine ⟨(A.valuation_le_one_iff x).1 hx.le, (A.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, hx, inv_one]

theorem valuation_eq_one_of_mem_of_inv_mem₁₃ {F : Type} [Field F] (A : ValuationSubring F) (x : F) (hx : x ∈ A)
    (hx' : x⁻¹ ∈ A) (hx0 : x ≠ 0) : A.valuation x = 1 := by
  apply le_antisymm ((A.valuation_le_one_iff _).2 hx)
  have h3 := (A.valuation_le_one_iff _).2 hx'
  rw [map_inv₀] at h3
  have hne : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h3

theorem root_notMem_constantCompositum (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (y : L1) (b : K) (hb : b ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q) (hy : y ^ (Q - 1) = ι b)
    (hval : ∀ (V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι)) (f : ConstantFieldCompositum (kk := kk) ι),
      f ≠ 0 → ∃ b' : K, V.1.valuation f = V.1.valuation (ConstantCompositumEmbedding ι b'))
    (v : ValuationSubring K) (hv : v ≠ ⊤) (hvk : ∀ x : kk, algebraMap kk K x ∈ v)
    (hram : ¬ ∃ y' : K, v.valuation b = v.valuation y' ^ (Q - 1)) :
    y ∉ ConstantFieldCompositum (kk := kk) ι := by
  intro hyL0
  apply hram
  set L0 := ConstantFieldCompositum (kk := kk) ι
  set ι0 := ConstantCompositumEmbedding (kk := kk) ι
  letI : Algebra K L0 := ι0.toAlgebra
  have hgen0 := adjoin_range_eq_top_constantCompositum (kk := kk) ι hι
  have hint : ∀ c : AlgebraicClosure kk, IsIntegral K (algebraMap (AlgebraicClosure kk) L0 c) := by
    intro c
    obtain ⟨P, hPm, hP⟩ := (Algebra.IsIntegral.isIntegral (R := kk) c)
    refine ⟨P.map (algebraMap kk K), hPm.map _, ?_⟩
    rw [eval₂_map]
    have e : (algebraMap K L0).comp (algebraMap kk K) =
        (algebraMap (AlgebraicClosure kk) L0).comp (algebraMap kk (AlgebraicClosure kk)) := by
      ext a; exact hι a
    rw [e, ← Polynomial.hom_eval₂, hP, map_zero]
  have halg : Algebra.IsAlgebraic K L0 := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Algebra.adjoin K (Set.range (algebraMap (AlgebraicClosure kk) L0)) := by
      have h1 : z ∈ (Algebra.adjoin (AlgebraicClosure kk) (Set.range ι0)).toSubring := by
        rw [hgen0]; trivial
      rw [Algebra.adjoin_eq_ring_closure] at h1
      change z ∈ (Algebra.adjoin K (Set.range (algebraMap (AlgebraicClosure kk) L0))).toSubring
      rw [Algebra.adjoin_eq_ring_closure, Set.union_comm]
      exact h1
    have hle : Algebra.adjoin K (Set.range (algebraMap (AlgebraicClosure kk) L0)) ≤ integralClosure K L0 :=
      Algebra.adjoin_le (by rintro _ ⟨c, rfl⟩; exact hint c)
    exact (hle hz).isAlgebraic
  obtain ⟨V', hV'⟩ := valuation_ring_extends_algebraic K L0 halg v
  have hkb : ∀ c : AlgebraicClosure kk, algebraMap (AlgebraicClosure kk) L0 c ∈ V' := by
    intro c
    obtain ⟨P, hPm, hP⟩ := (Algebra.IsIntegral.isIntegral (R := kk) c)
    have hsub : ∀ a : kk, algebraMap (AlgebraicClosure kk) L0 (algebraMap kk _ a) ∈ V' := by
      intro a
      have : algebraMap kk K a ∈ V'.comap (algebraMap K L0) := by rw [hV']; exact hvk a
      rw [ValuationSubring.mem_comap] at this
      have e : algebraMap K L0 (algebraMap kk K a) = algebraMap (AlgebraicClosure kk) L0 (algebraMap kk _ a) :=
        Subtype.ext (hι a)
      rw [← e]; exact this
    let φ : kk →+* V' := ((algebraMap (AlgebraicClosure kk) L0).comp (algebraMap kk _)).codRestrict V' hsub
    have hI : IsIntegral V' (algebraMap (AlgebraicClosure kk) L0 c) := by
      refine ⟨P.map φ, hPm.map φ, ?_⟩
      rw [eval₂_map]
      have e : (algebraMap V' L0).comp φ =
          (algebraMap (AlgebraicClosure kk) L0).comp (algebraMap kk (AlgebraicClosure kk)) := rfl
      rw [e, ← Polynomial.hom_eval₂, hP, map_zero]
    have hint' : V'.valuation.Integers V' := by
      have := Valuation.valuationSubring.integers V'.valuation
      rwa [ValuationSubring.valuationSubring_valuation] at this
    have := hint'.mem_of_integral hI
    rw [Valuation.mem_integer_iff] at this
    exact (V'.valuation_le_one_iff _).1 this
  have hne : V' ≠ ⊤ := by
    intro h
    apply hv
    rw [← hV', h]
    ext x; simp
  let V : HPlace (AlgebraicClosure kk) L0 := ⟨V', hkb, hne⟩
  set z : L0 := ⟨y, hyL0⟩
  have hz0 : z ≠ 0 := by
    intro h
    have : y = 0 := congrArg Subtype.val h
    rw [this, zero_pow (by omega)] at hy
    exact hb ((map_eq_zero ι).1 hy.symm)
  have hzb : z ^ (Q - 1) = ι0 b := Subtype.ext hy
  obtain ⟨b', hb'⟩ := hval V z hz0
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hb'
    exact hz0 hb'
  refine ⟨b', ?_⟩
  set u := b / b' ^ (Q - 1) with hu
  have hu0 : u ≠ 0 := div_ne_zero hb (pow_ne_zero _ hb'0)
  have hVu : V'.valuation (ι0 u) = 1 := by
    rw [hu, map_div₀, map_div₀, ← hzb, map_pow, map_pow, map_pow, hb', div_self]
    rw [← map_pow, ← map_pow]
    exact (Valuation.ne_zero_iff _).2 ((map_ne_zero ι0).2 (pow_ne_zero _ hb'0))
  obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_valuation_eq_one₃ V' _ hVu
  have hv1 : u ∈ v := by rw [← hV']; exact h1
  have hv2 : u⁻¹ ∈ v := by rw [← hV']; change ι0 u⁻¹ ∈ V'; rw [map_inv₀]; exact h2
  have hvu := valuation_eq_one_of_mem_of_inv_mem₁₃ v u hv1 hv2 hu0
  have : b = u * b' ^ (Q - 1) := by rw [hu, div_mul_cancel₀ _ (pow_ne_zero _ hb'0)]
  rw [this, map_mul, hvu, one_mul, map_pow]

end KummerGaloisCharacter
end G
end PadicSections
