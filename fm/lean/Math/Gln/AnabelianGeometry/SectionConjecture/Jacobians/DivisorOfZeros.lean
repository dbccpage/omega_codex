import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.ForMathlib.Curve.Extension.Integral

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open ProPGrothendieck.FW IsDedekindDomain WithZero IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Classical

namespace Fibre

theorem card_eq_of_relNorm {A B Γ I : Type} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [LinearOrderedCommGroupWithZero Γ] [Fintype I] (f : A) (P : HeightOneSpectrum B)
    (hN : Ideal.relNorm A P.asIdeal = Ideal.span {f}) (v : I → Valuation B Γ) (q : I → HeightOneSpectrum B) (hv : ∀ i, (v i).IsEquiv (q i).intValuation)
    (w : Valuation A Γ) (hw : ∀ i, v i (algebraMap A B f) = w f) (hp : ∀ b, w (Algebra.intNorm A B b) = ∏ i, v i b) (h1 : w f < 1) (h0 : w f ≠ 0)
    (hle : ∀ a, w a ≤ 1) (m : ℕ) (hm : P.intValuation (algebraMap A B f) = exp (-(m : ℤ))) : (Finset.univ.filter fun i => q i = P).card = m := by
  have pos : 0 < w f := zero_lt_iff.2 h0
  have hc : ∏ i, (if q i = P then w f else 1) = w f ^ (Finset.univ.filter fun i => q i = P).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  apply le_antisymm
  ·
    obtain ⟨t, ht, h⟩ : ∃ t ∈ P.asIdeal, w f ≤ w (Algebra.intNorm A B t) := by
      by_contra! h
      let J : Ideal A :=
        { carrier := {a | w a < w f}
          add_mem' := fun ha hb => w.map_add_lt ha hb
          zero_mem' := by simpa using pos
          smul_mem' := fun c a ha => by
            change w (c * a) < w f
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle c)) ha }
      have : Ideal.relNorm A P.asIdeal ≤ J := by
        rw [Ideal.relNorm_apply, Ideal.span_le]
        rintro _ ⟨t, ht, rfl⟩
        exact h t ht
      exact lt_irrefl (w f) (this (hN ▸ Ideal.mem_span_singleton_self f))
    rw [← pow_le_pow_iff_right_of_lt_one₀ pos h1, ← hc]
    refine (pow_le_pow_left' h m).trans ?_
    rw [← map_pow, ← map_pow, hp]
    refine Finset.prod_le_prod fun i _ => ?_
    split_ifs with hi
    · rw [← hw i, (hv i).le_iff_le, hi, hm, HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact Ideal.pow_mem_pow ht m
    · exact (hv i).le_one_iff_le_one.2 ((q i).intValuation_le_one _)
  ·
    have hfP : algebraMap A B f ∈ P.asIdeal := Ideal.relNorm_le_comap A P.asIdeal (hN ▸ Ideal.mem_span_singleton_self f)
    have hf0 : algebraMap A B f ≠ 0 := fun h => exp_ne_zero (by rw [← hm, h, map_zero])
    obtain ⟨t, ht⟩ := exists_sup_span_eq (I := P.asIdeal * Ideal.span {algebraMap A B f}) (J := P.asIdeal) Ideal.mul_le_left
      (mul_ne_zero P.ne_bot (by simpa using hf0))
    have htP : t ∈ P.asIdeal := ht ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self t)
    have h2 : exp (-1 : ℤ) ≤ P.intValuation t := by
      have : t ∉ P.asIdeal ^ 2 := fun h => by
        refine (Ideal.pow_lt_self P.asIdeal P.ne_bot P.isPrime.ne_top 2 le_rfl).not_ge (ht.ge.trans (sup_le ?_ ?_))
        · rw [sq]; exact Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem _).2 hfP)
        · exact (Ideal.span_singleton_le_iff_mem _).2 h
      rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, not_le] at this
      have ne : P.intValuation t ≠ 0 := ne_zero_of_lt this
      rw [← exp_log ne] at this ⊢
      rw [exp_lt_exp] at this
      rw [exp_le_exp]
      omega
    have h : w (Algebra.intNorm A B t) ≤ w f := by
      have : Algebra.intNorm A B t ∈ Ideal.span {f} := hN ▸ Ideal.intNorm_mem_spanNorm A htP
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 this
      rw [← hc, map_mul]
      exact mul_le_of_le_one_left' (hle c)
    rw [← pow_le_pow_iff_right_of_lt_one₀ pos h1, ← hc]
    refine le_trans ?_ (pow_le_pow_left' h m)
    rw [← map_pow, ← map_pow, hp]
    refine Finset.prod_le_prod fun i _ => ?_
    split_ifs with hi
    · rw [← hw i, (hv i).le_iff_le, hi, hm, map_pow]
      refine le_trans (le_of_eq ?_) (pow_le_pow_left' h2 m)
      rw [← exp_nsmul]; simp
    · rw [map_pow]
      refine one_le_pow₀ ((hv i).one_le_iff_one_le.2 (not_lt.1 fun hlt => hi ?_))
      have hfq : algebraMap A B f ∈ (q i).asIdeal := ((q i).intValuation_lt_one_iff_mem _).1 ((hv i).lt_one_iff_lt_one.1 (hw i ▸ h1))
      refine HeightOneSpectrum.ext (P.isMaximal.eq_of_le (q i).isPrime.ne_top (ht.ge.trans (sup_le ?_ ?_))).symm
      · exact Ideal.mul_le_right.trans ((Ideal.span_singleton_le_iff_mem _).2 hfq)
      · exact (Ideal.span_singleton_le_iff_mem _).2 (((q i).intValuation_lt_one_iff_mem _).1 hlt)

theorem relNorm_eq_span {κ A B : Type} [Field κ] [IsAlgClosed κ] [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [Module.IsTorsionFree A B] [Algebra κ A] [Algebra κ B] [IsScalarTower κ A B] [CharZero A] (f : A)
    (hA : ∀ a, ∃ c b, a = algebraMap κ A c + b * f) (P : HeightOneSpectrum B) (hf : algebraMap A B f ∈ P.asIdeal) :
    Ideal.relNorm A P.asIdeal = Ideal.span {f} := by
  have := P.isMaximal
  let p := P.asIdeal.under A
  have hp : p.IsMaximal := inferInstance
  have e : p = Ideal.span {f} := by
    refine le_antisymm (fun a ha => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hf)
    obtain ⟨c, b, rfl⟩ := hA a
    have hc : algebraMap κ A c ∈ p := (Ideal.add_mem_iff_left _ (p.mul_mem_left b hf)).1 ha
    obtain rfl : c = 0 := by
      by_contra h
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ((IsUnit.mk0 c h).map _))
    rw [map_zero, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
  have s : Function.Surjective (algebraMap κ (A ⧸ p)) := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, b, rfl⟩ := hA a
    refine ⟨c, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 (p.mul_mem_left b hf), add_zero]
    rfl
  have : IsScalarTower κ (A ⧸ p) (B ⧸ P.asIdeal) := .of_algebraMap_eq fun c => by
    change Ideal.Quotient.mk _ (algebraMap κ B c) = Ideal.Quotient.mk _ (algebraMap A B (algebraMap κ A c))
    rw [← IsScalarTower.algebraMap_apply]
  have : Algebra.IsIntegral κ (A ⧸ p) := Algebra.isIntegral_of_surjective s
  have : Algebra.IsIntegral κ (B ⧸ P.asIdeal) := Algebra.IsIntegral.trans (A ⧸ p)
  have b := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ) (K := B ⧸ P.asIdeal)
  have b' : Function.Bijective (algebraMap (A ⧸ p) (B ⧸ P.asIdeal)) := ⟨FaithfulSMul.algebraMap_injective _ _, fun y => by
    obtain ⟨c, rfl⟩ := b.2 y
    exact ⟨algebraMap κ _ c, (IsScalarTower.algebraMap_apply ..).symm⟩⟩
  rw [Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal p, Ideal.inertiaDeg_eq_of_isMaximal p, Module.finrank_of_bijective_algebraMap b', pow_one, e]

theorem norm_eq_prod {K F L I : Type} [Field K] [CharZero K] [Field F] [Field L] [Algebra K F] [FiniteDimensional K F] [Algebra K L] [Fintype I]
    (e : I → F →ₐ[K] L) (he : Function.Injective e) (hI : Fintype.card I = Module.finrank K F) (x : F) :
    algebraMap K L (Algebra.norm K x) = ∏ i, e i x := by
  let E := AlgebraicClosure L
  let g : I → F →ₐ[K] E := fun i => (IsScalarTower.toAlgHom K L E).comp (e i)
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card, AlgHom.card]
    exact ⟨fun i j h => he (AlgHom.ext fun x => (algebraMap L E).injective (DFunLike.congr_fun h x)), hI⟩
  apply (algebraMap L E).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings, map_prod]
  exact (hg.prod_comp fun σ => σ x).symm

theorem adjoin_split {κ F : Type} [Field κ] [Field F] [Algebra κ F] (f : F) (a : Algebra.adjoin κ {f}) :
    ∃ c b, a = algebraMap κ _ c + b * ⟨f, Algebra.self_mem_adjoin_singleton κ f⟩ := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨p, rfl⟩ : ∃ p : Polynomial κ, Polynomial.aeval f p = a := by
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at ha
  refine ⟨p.coeff 0, ⟨Polynomial.aeval f p.divX, Polynomial.aeval_mem_adjoin_singleton κ f⟩, Subtype.ext ?_⟩
  change Polynomial.aeval f p = algebraMap κ F _ + Polynomial.aeval f p.divX * f
  conv_lhs => rw [← p.divX_mul_X_add]
  simp [add_comm]

end Fibre

open Fibre in
theorem fibre : AllFn fun κ F => ∀ (f : F) (D : Div κ F) (L : Type) [Field L] [Algebra κ L] (u : L) (W : Pl κ L) (I : Type) [Fintype I] (e : I → F →ₐ[κ] L)
    (r : I → Pl κ F), Fn κ L → IsDiv f D → Transcendental κ f → Function.Injective e → (∀ i, e i f = u) →
      Fintype.card I = Module.finrank (IntermediateField.adjoin κ {f}) F → W.1.valuation u < 1 → (∀ i, (r i).1 = W.1.comap (e i : F →+* L)) →
      ∑ i, Finsupp.single (r i) 1 = D.filter fun V => 0 < D V := by
  intro κ F _ _ _ _ _ hF f D L _ _ u W I _ e r _ hD hf he hu hI hW hr
  have : Algebra.EssFiniteType κ F := IntermediateField.fg_top_iff.1 hF.1
  have : Curve.IsFunctionField κ F := .of_trdeg_eq_one hF.2
  have : FiniteDimensional κ⟮f⟯ F := Curve.finiteDimensional_adjoin hf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap κ F).injective
  let A := Algebra.adjoin κ {f}
  let B := integralClosure A F
  have : IsDedekindDomain B := integralClosure.isDedekindDomain _ κ⟮f⟯ F
  have : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension κ⟮f⟯ F
  have : Module.Finite A B := IsIntegralClosure.finite A κ⟮f⟯ F B
  let f₀ : A := ⟨f, Algebra.self_mem_adjoin_singleton κ f⟩
  have prime (V : Pl κ F) (hV : f ∈ V.1) : ∃ p : HeightOneSpectrum B, V.1 = (p.valuation F).valuationSubring :=
    V.1.exists_eq_valuationSubring_adic V.2.2 fun b => isIntegral_adjoin_iff_forall_valuationSubring.1 b.2 V.1 V.2.1 (by simpa)
  have order (V : Pl κ F) (v : Valuation F ℤᵐ⁰) (hs : Function.Surjective v) (hV : V.1 = v.valuationSubring) : v f = exp (-D V) := by
    have eq : v.IsEquiv V.1.valuation := hV ▸ v.isEquiv_valuation_valuationSubring
    obtain ⟨t, ht⟩ := hs (exp (-1))
    have : Un V t := by
      refine ⟨eq.lt_one_iff_lt_one.1 (by rw [ht, ← exp_zero, exp_lt_exp]; omega), fun a ha => eq.le_iff_le.1 ?_⟩
      rw [← eq.lt_one_iff_lt_one] at ha
      rcases eq_or_ne (v a) 0 with h | h
      · simp [h]
      · rw [← exp_log h, ← exp_zero, exp_lt_exp] at ha
        rw [← exp_log h, ht, exp_le_exp]
        omega
    have h := hD.2 V t this
    rw [← map_zpow₀, ← eq.eq_iff, map_zpow₀, ht, ← exp_zsmul] at h
    simpa using h
  have zero (V : Pl κ F) : 0 < D V ↔ V.1.valuation f < 1 := by
    obtain ⟨P, hP⟩ := Curve.exists_place_ring_eq_of_ne_top V.1 V.2.1 V.2.2
    have eq : P.1.IsEquiv V.1.valuation := hP ▸ P.1.isEquiv_valuation_valuationSubring
    rw [← eq.lt_one_iff_lt_one, order V P.1 P.2.1 hP.symm, ← exp_zero, exp_lt_exp]
    omega
  have eqv (i : I) : (W.1.valuation.comap (e i : F →+* L)).IsEquiv (r i).1.valuation :=
    Valuation.isEquiv_of_val_le_one fun x => by
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, hr i]
      rfl
  have hlt (i : I) : (r i).1.valuation f < 1 := (eqv i).lt_one_iff_lt_one.1 (by
    change W.1.valuation (e i f) < 1
    rwa [hu i])
  ext V
  rw [Finsupp.finsetSum_apply, Finsupp.filter_apply]
  simp only [Finsupp.single_apply]
  split_ifs with hV
  swap
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h : r i = V => hV (h ▸ (zero _).2 (hlt i))
  choose q hq using fun i => prime (r i) ((ValuationSubring.valuation_le_one_iff _ _).1 (hlt i).le)
  obtain ⟨P, hP⟩ := prime V ((ValuationSubring.valuation_le_one_iff _ _).1 ((zero V).1 hV).le)
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (hI ▸ Module.finrank_pos)
  let : Algebra κ⟮f⟯ L := ((e i₀).comp κ⟮f⟯.val).toAlgebra
  have agree (i : I) : (e i).comp κ⟮f⟯.val = (e i₀).comp κ⟮f⟯.val := adjoin_algHom_ext κ (by
    rintro x rfl
    exact (hu i).trans (hu i₀).symm)
  let e' (i : I) : F →ₐ[κ⟮f⟯] L := { (e i : F →+* L) with commutes' := fun x => DFunLike.congr_fun (agree i) x }
  have he' : Function.Injective e' := fun i j h => he (AlgHom.ext fun x => DFunLike.congr_fun h x)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hV.le
  have hfm : P.intValuation (algebraMap A B f₀) = exp (-(m : ℤ)) := by
    rw [← P.valuation_of_algebraMap (K := F), ← hm]
    exact order V _ (P.valuation_surjective F) hP
  have hv (i : I) : ((W.1.valuation.comap (e i : F →+* L)).comap (algebraMap B F)).IsEquiv (q i).intValuation := by
    have eq : ((q i).valuation F).IsEquiv (r i).1.valuation := hq i ▸ ((q i).valuation F).isEquiv_valuation_valuationSubring
    refine (((eqv i).trans eq.symm).comap (algebraMap B F)).trans (.of_eq (Valuation.ext fun b => ?_))
    exact (q i).valuation_of_algebraMap b
  have key := card_eq_of_relNorm f₀ P (relNorm_eq_span f₀ (adjoin_split f) P (by
      rw [← P.intValuation_lt_one_iff_mem, hfm, ← exp_zero, exp_lt_exp]; omega)) _ q hv
    ((W.1.valuation.comap (e i₀ : F →+* L)).comap (algebraMap A F)) (fun i => congrArg W.1.valuation ((hu i).trans (hu i₀).symm))
    (fun b => by
      change W.1.valuation (algebraMap κ⟮f⟯ L (algebraMap A κ⟮f⟯ (Algebra.intNorm A B b))) = _
      rw [Algebra.algebraMap_intNorm (L := F), norm_eq_prod e' he' hI, map_prod]
      rfl)
    ((eqv i₀).lt_one_iff_lt_one.2 (hlt i₀)) ((Valuation.ne_zero_iff (W.1.valuation.comap (e i₀ : F →+* L))).2 hD.1)
    (fun a => (hv i₀).le_one_iff_le_one.2 ((q i₀).intValuation_le_one (algebraMap A B a))) m hfm
  rw [Finset.sum_boole, hm, ← key]
  congr 2
  refine Finset.filter_congr fun i _ => ⟨fun h => ?_, fun h => Subtype.ext (show (r i).1 = V.1 by rw [hq i, hP, h])⟩
  refine HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F) ?_
  rw [Valuation.isEquiv_iff_valuationSubring, ← hq i, ← hP, h]

end SectionsAndComplements.Jac
example (h : SectionsAndComplements.Jac.StDivisor) : SectionsAndComplements.Jac.StDivisor := { h with fibre := SectionsAndComplements.Jac.fibre }
