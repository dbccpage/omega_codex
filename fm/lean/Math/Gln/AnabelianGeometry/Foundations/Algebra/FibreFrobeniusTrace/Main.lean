import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.TeichmuellerSum
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.FibreSum
import Gln.AnabelianGeometry.Foundations.Curves.AffinePoints.Homomorphisms
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusCongruence.Main

noncomputable section

namespace PadicSections
namespace G
namespace FibrePointSum

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  FibPtsFib2 FibPtsFib3 TeichmuellerIterate AlgebraMapIterate FibPtsChi FibPtsChi2 FibPtsVal FibPtsSum Classical


theorem sum_conv {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ j : ℕ) (Fs : Finset k)
    (ev : A0k om (q ^ j) κ Fs →+* WittLevelRing om (q ^ j) κ) (d : ℕ) (M : Fin d → Fin d → A0k om q κ Fs) :
    ev (i0 om q j κ Fs (∑ l, M l l)) = ∑ l, (ev.comp (i0 om q j κ Fs)) (M l l) := by
  rw [← RingHom.comp_apply, map_sum]

theorem fibre (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K]
    [Algebra k K] (hK : B.IsFunField k K) (y : K) (Fs : Finset k) (th : K)
    (Fb : Polynomial (Polynomial k)) (hMD : MDb k y Fs th Fb) (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om)
    (q : ℕ) [NeZero q] (hq : q = Nat.card k) (I : Type) [Fintype I]
    (hP : I → MvPolynomial (Fin 3) k) (hf : Facts om q Fs Fb) (κ : ℕ) (hκ : 1 ≤ κ)
    (w : List (I → Fin q)) (hw : κ ≤ w.length) (f : ℕ) (hqf : q ^ w.length = p ^ f)
    (M : Fin Fb.natDegree → Fin Fb.natDegree → A0k om q κ Fs)
    (hM : ∀ l : Fin Fb.natDegree, bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ) =
        ∑ j, AdjoinRoot.of _ (M j l) * (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (j : ℕ)))
    (ev : A0k om (q ^ (2 * w.length)) κ Fs →+* WittLevelRing om (q ^ (2 * w.length)) κ)
    (z : WittLevelRing om (q ^ (2 * w.length)) κ) (hz1 : ev (yA _ _) = z) (hzn : z ^ (q ^ w.length) = z)
    [IsLocalRing (WittLevelRing om (q ^ (2 * w.length)) κ)] [Finite (WittLevelRing om (q ^ (2 * w.length)) κ)]
    (hf1 : 1 ≤ f)
    (hmax : IsLocalRing.maximalIdeal (WittLevelRing om (q ^ (2 * w.length)) κ) =
      Ideal.span {(p : WittLevelRing om (q ^ (2 * w.length)) κ)})
    (hcard : Nat.card (IsLocalRing.ResidueField (WittLevelRing om (q ^ (2 * w.length)) κ)) = (p ^ f) ^ 2)
    (hder : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb)))) :
    ∃ φ : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * w.length) κ Fs))) ≃ₐ[WittLevelRing om (q ^ (2 * w.length)) κ]
        AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * w.length) κ Fs))),
      (∀ a, φ (fibreSpecialization _ _ a) = fibreSpecialization _ _ (sIter (LevelFrobeniusLiftData om hf κ).si w.length a)) ∧
      IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * w.length) κ Fs))))
        (derivative ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * w.length) κ Fs))))) ∧
      (∃ c, φ (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
        ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * w.length) κ Fs)))) * c) ∧
      ∑ l, (ev.comp (i0 om q (2 * w.length) κ Fs)) (M l l) =
        ∑ᶠ x ∈ {x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * w.length) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * w.length)) κ]
          WittLevelRing om (q ^ (2 * w.length)) κ | x.comp φ.toAlgHom = x},
          x (fibreSpecialization (ev.comp (i0 om q (2 * w.length) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (bw hP hf κ w)) := by
  have hmon : (LevelPolynomialLift om q κ Fs Fb).Monic := LiftedPolynomialMonicDegree.monic_Fk om q κ Fs Fb hMD.2.2.2.1
  have hnt : Nontrivial (A0k om q κ Fs) := (ev.comp (i0 om q (2 * w.length) κ Fs)).domain_nontrivial
  have hdeg : (LevelPolynomialLift om q κ Fs Fb).natDegree = Fb.natDegree :=
    LiftedPolynomialMonicDegree.natDegree_Fk_of_monic om q κ Fs Fb hMD.2.2.2.1
  have hsi : IsFrobeniusLift om q κ Fs Fb (LevelFrobeniusLiftData om hf κ).si := (Classical.choose_spec (hf.1 κ)).1
  have hσ := hsig om q κ Fs Fb (2 * w.length) ev z hz1 w.length hzn (LevelFrobeniusLiftData om hf κ).si hsi
  have hcl := dat_closure (LevelFrobeniusLiftData om hf κ) hsi.2.1 w.length
  have hc := iter_cong (LevelFrobeniusLiftData om hf κ).si p q
      (FrobeniusLiftPowerCongruence.sicong_holds p k om q κ hq Fs Fb (LevelFrobeniusLiftData om hf κ).si hsi)
      (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) w.length
  rw [hqf] at hc
  exact fib_finsum (ev.comp (i0 om q (2 * w.length) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) hmon
    (sIter (LevelFrobeniusLiftData om hf κ).si w.length) hσ (yA _ _) hcl Fb.natDegree hdeg (bw hP hf κ w) M
    (fun l => by
      rw [show AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb) = levelAdjoinedRoot om q κ Fs Fb from rfl, hM l]
      simp only [sIter_apply]) p f (Fact.out) hf1 hmax hcard hc hder

theorem hs_finite {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (om : TeichmullerMapData k p) (q κ : ℕ) (hq : q = Nat.card k) (Fs : Finset k) (Fb : Polynomial (Polynomial k))
    (Q f' : ℕ) (hQ : Q = p ^ f') (hf' : f' ≠ 0) : Finite (HS om q κ Fs Fb Q) := by
  have hfix : Finite {x : AlgebraicClosure k // x ^ Q = x} := by
    rw [hQ]
    refine Nat.finite_of_card_ne_zero ?_
    rw [FibPtsW3.card_fix (p := p) (k := k) f' hf']
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine Finite.of_injective (fun χ : HS om q κ Fs Fb Q =>
    ((⟨χ.1 (yk om q κ Fs Fb), χ.2.2.1⟩ : {x : AlgebraicClosure k // x ^ Q = x}),
      (⟨χ.1 (levelAdjoinedRoot om q κ Fs Fb), χ.2.2.2⟩ : {x : AlgebraicClosure k // x ^ Q = x}))) ?_
  intro χ χ' hh
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hh
  have hc := charP_cl (p := p) (k := k)
  apply Subtype.ext
  have hw := TeichmullerRingExtensionProof.teichmullerRingExtension_holds p k om q κ hq (AlgebraicClosure k) (CharP.cast_eq_zero _ p)
    (χ.1.comp (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)))
    (χ'.1.comp (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb))) (fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, χ.2.1 a, χ'.2.1 a])
  exact LiftedRingHomExtProof.akext_holds p k om q κ Fs Fb (AlgebraicClosure k) _ _
    (fun c => congrArg (fun g => g c) hw) hh.1 hh.2

theorem norm_step {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (Q κ : ℕ)
    (s U : TeichmullerWittSubring k om Q)
    (h : (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om Q) ^ κ}) s) =
      Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om Q) ^ κ}) U) :
    ‖(s : PadicAlgCl p) - U‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have e : (s : PadicAlgCl p) - U = (c : PadicAlgCl p) * (p : PadicAlgCl p) ^ κ := by
    have := congrArg (fun t : TeichmullerWittSubring k om Q => (t : PadicAlgCl p)) hc
    push_cast at this
    exact this.symm
  rw [e, norm_mul]
  have hc1 : ‖(c : PadicAlgCl p)‖ ≤ 1 := (OmExR.mem_padicIntegers_iff_norm_le_one₇ p _).1 (WResA.wf_mem om Q c c.2)
  calc ‖(c : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p) ^ κ‖ ≤ 1 * ‖(p : PadicAlgCl p) ^ κ‖ :=
        mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    _ = _ := one_mul _

theorem pts_side (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K]
    [Algebra k K] (hK : B.IsFunField k K) (y : K) (Fs : Finset k) (th : K)
    (Fb : Polynomial (Polynomial k)) (hMD : MDb k y Fs th Fb) (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om)
    (q : ℕ) [NeZero q] (hq : q = Nat.card k) (I : Type) [Fintype I] (h : I → K)
    (hP : I → MvPolynomial (Fin 3) k)
    (hPs : ∀ i, MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (hP i) = h i)
    (κ : ℕ) (hκ : 1 ≤ κ) (w : List (I → Fin q)) (hn1 : 1 ≤ w.length) (f : ℕ)
    (hqf : q ^ w.length = p ^ f) (hf1 : 1 ≤ f) (hQ2 : q ^ (2 * w.length) = p ^ (2 * f)) :
    ∃ U : TeichmullerWittSubring k om (q ^ (2 * w.length)),
      (Ideal.Quotient.mk _ U : WittLevelRing om (q ^ (2 * w.length)) κ) =
        ∑ᶠ χ ∈ HS om q κ Fs Fb (q ^ w.length), TeichmullerValueOfRingHom om q w.length κ Fs Fb hP w χ ∧
      (U : PadicAlgCl p) = ∑ᶠ x ∈ Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length),
        om.om (x.2 (resid x.1 (∏ i, h i ^ ModelConstruction.xw w i)) ^ (q ^ (κ - 1))) := by
  obtain ⟨e, he⟩ := FiberPointsHom.fiber_points_hom_holds p k K hK y Fs th Fb hMD om hadd q hq κ hκ (q ^ w.length)
    ⟨w.length, hn1, rfl⟩
  let e' : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length) ≃ HS om q κ Fs Fb (q ^ w.length) :=
    e.trans (Equiv.subtypeEquivRight (fun χ => Iff.rfl))
  have hfinHS := hs_finite k om q κ hq Fs Fb (q ^ w.length) f hqf (by omega)
  have hfinP : Finite (Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length)) := Finite.of_equiv _ e'.symm
  let V : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length) → AlgebraicClosure k := fun x =>
    ((x : Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k).2
      (resid (x : Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k).1
        (∏ i, h i ^ ModelConstruction.xw w i))) ^ (q ^ (κ - 1))
  have hV : ∀ x, V x ^ (q ^ (2 * w.length)) = V x := by
    intro x
    apply pow2 q w.length
    change (_ ^ (q ^ (κ - 1))) ^ (q ^ w.length) = _
    rw [← pow_mul, Nat.mul_comm, pow_mul, x.2.2.2.2]
  have haev : MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (∏ i, hP i ^ ModelConstruction.xw w i) =
      ∏ i, h i ^ ModelConstruction.xw w i := by
    simp only [map_prod, map_pow, hPs]
  have hTv : ∀ x, TeichmullerValueOfRingHom om q w.length κ Fs Fb hP w (e' x).1 =
      Ideal.Quotient.mk _ (tQ om (q ^ (2 * w.length)) (V x)) := by
    intro x
    unfold TeichmullerValueOfRingHom
    congr 3
    change (e x).1 (hk om q κ Fs Fb (∏ i, hP i ^ ModelConstruction.xw w i)) = _
    rw [← he x, haev]
  refine ⟨∑ᶠ x : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length), tQ om (q ^ (2 * w.length)) (V x), ?_, ?_⟩
  · rw [map_finsum (Ideal.Quotient.mk _) (Set.toFinite _), ← finsum_set_coe_eq_finsum_mem]
    simp only [← hTv]
    exact finsum_comp_equiv e' (f := fun χ => TeichmullerValueOfRingHom om q w.length κ Fs Fb hP w χ.1)
  · change (TeichmullerWittSubring k om (q ^ (2 * w.length))).subtype
      (∑ᶠ x : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length), tQ om (q ^ (2 * w.length)) (V x)) = _
    rw [map_finsum (TeichmullerWittSubring k om (q ^ (2 * w.length))).subtype (Set.toFinite _),
      ← finsum_set_coe_eq_finsum_mem]
    refine finsum_congr (fun x => ?_)
    rw [Subring.coe_subtype, FibPtsChi.tQ_eq_of_mem_WF om _ _ (teichmuller_mem_of_pow_eq_self om _ (2 * f) hQ2 _ (hV x))]

theorem fibre_points_holds : PadicSections.G.GeoOfTrT.FibPts := by
  intro p _ k K _ _ _ _ _ hK y Fs th Fb hMD om hadd q _ hq I _ h hh hP hPs hf κ hκ w hw f hqf M hM
    ev hev s hs
  obtain ⟨F0, hF0, hq0⟩ := q_pow (p := p) k q hq
  have hq2 : 2 ≤ q := two_le q F0 hq0 hF0
  have hn1 : 1 ≤ w.length := le_trans hκ hw
  have hQ : 2 ≤ q ^ w.length := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, pow_zero] at hqf; omega
    · exact h0
  have hQ2 : q ^ (2 * w.length) = p ^ (2 * f) := by
    rw [pow_mul', hqf, ← pow_mul, mul_comm]
  have hQ22 : 2 ≤ q ^ (2 * w.length) := two_le _ (2 * f) hQ2 (by omega)
  haveI hloc := isLocal om hadd _ (2 * f) hQ2 κ (by omega) hκ
  haveI hfin := TeichmullerFiniteGenerators.finite_teichmullerRing_truncation om _ hQ22 κ
  have hmax := maxIdeal om hadd _ (2 * f) hQ2 κ (by omega) hκ
  have hcard : Nat.card (IsLocalRing.ResidueField (WittLevelRing om (q ^ (2 * w.length)) κ)) = (p ^ f) ^ 2 := by
    rw [card_res om hadd _ (2 * f) hQ2 κ (by omega) hκ, hQ2, ← pow_mul, mul_comm]
  have hmon : (LevelPolynomialLift om q κ Fs Fb).Monic := LiftedPolynomialMonicDegree.monic_Fk om q κ Fs Fb hMD.2.2.2.1
  have hder : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb))) := by
    obtain ⟨π, hπ1, hπ2⟩ := WResA.resid om hadd q hq
    exact DerivativeUnit.derivativeUnit_holds p k K hK y Fs th Fb hMD om q hq π hπ1
      (fun w hw => divp om q F0 hq0 hF0 w (hπ2 w hw)) κ
  have key : ∀ z : WittLevelRing om (q ^ (2 * w.length)) κ,
      ∃ φz : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * w.length) κ Fs))) ≃ₐ[WittLevelRing om (q ^ (2 * w.length)) κ]
        AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * w.length) κ Fs))),
      z ∈ mu om q w.length κ \ TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs →
        IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * w.length) κ Fs))))
          (derivative ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * w.length) κ Fs))))) ∧
        (∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
          ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * w.length) κ Fs)))) * c) ∧
        ∑ l, ((ev z).comp (i0 om q (2 * w.length) κ Fs)) (M l l) =
          ∑ᶠ x ∈ {x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * w.length) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * w.length)) κ]
            WittLevelRing om (q ^ (2 * w.length)) κ | x.comp φz.toAlgHom = x},
            x (fibreSpecialization ((ev z).comp (i0 om q (2 * w.length) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (bw hP hf κ w)) := by
    intro z
    by_cases hz : z ∈ mu om q w.length κ \ TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs
    · have hzmu := (Finset.mem_sdiff.1 hz).1
      have hms := mu_spec om hadd q w.length (2 * f) hQ2 κ hκ hQ z hzmu
      have hzn : z ^ (q ^ w.length) = z := by
        conv_lhs => rw [hms.2]
        rw [← map_pow, ← tQ_pow_of_pow_eq_self om _ (2 * f) hQ2 _ (pow2 q _ _ hms.1), hms.1, ← hms.2]
      obtain ⟨φz, -, h2, h3, h4⟩ := fibre p k K hK y Fs th Fb hMD om hadd q hq I hP hf κ hκ w hw f
        hqf M hM (ev z) z (hev z hz).1 hzn hf1 hmax hcard hder
      exact ⟨φz, fun _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨AlgEquiv.refl, fun h0 => absurd h0 hz⟩
  choose φ hφ using key
  have hsum : (Ideal.Quotient.mk _ s : WittLevelRing om (q ^ (2 * w.length)) κ) =
      ∑ᶠ χ ∈ HS om q κ Fs Fb (q ^ w.length), TeichmullerValueOfRingHom om q w.length κ Fs Fb hP w χ := by
    rw [hs, ← sum_all om hadd q hq w.length (2 * f) hQ2 κ hκ Fs Fb hP hf w (by omega) hmon hder f hqf
      hQ hQ22 ev hev φ (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    exact Eq.trans (sum_conv om q κ (2 * w.length) Fs (ev z) _ M) (hφ z hz).2.2
  obtain ⟨U, hU1, hU2⟩ := pts_side p k K hK y Fs th Fb hMD om hadd q hq I h hP hPs κ hκ w hn1 f hqf hf1 hQ2
  rw [← hU2]
  exact norm_step om _ κ s U (hsum.trans hU1.symm)

end FibrePointSum
end G
end PadicSections
