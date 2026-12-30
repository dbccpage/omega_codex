import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.CuspGroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.RelativeTransitivity

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

theorem genericLift_gen (hC3 : ConstantReductionRankOne) (hExt : TowerAutomorphismExtension) (hBar : ResidueAutomorphismInduced)
    (hSmoothWhittakerFactorisation : TrivialLiftActsInner) (hCont : LiftActionContinuous) (hGK : GaussRingPreserved) (hPt : TowerPlacesOverPoints)
    (hLim : TowerReductionExists) (hIo : TowerEmbeddingExists) (hSetOf : RankOneOverPlace) (hAd : GaloisConjHomeomorphism)
    (hCompactAbelianCharacterExtension : AutExtendsToAlgClosure) (hSi0 : InvariantValuationExtension) (hFrobS : FrobeniusPreservesTower)
    (hIoStab : GaloisPreservesTowerImage) (hKeepF : LiftPreservesFunctionField) (hIner : FrobeniusActionOnInertia)
    (hMove : LiftMovesCusps) (hRed : CuspReductionOfTowerHyp) (hBack : CuspInertiaLiftingOfTowerHyp)
    (hResOpen : RestrictionOpenSubgroup) (hFC : FrobeniusOnCanonicalGenerator)
    (hFB : IsBaseChangeFunctionField k L A F) (hAAc : IsAlgClosed AA) (hAAa : Algebra.IsAlgebraic F AA)
    (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x S)) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S)) (hD : towerDatumHypotheses S x z W Wc)
    (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
    (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S) (hdat : isTowerDatum z W Wc D e hr eb)
    (Q : ℕ) (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (hF : twFrob Q php)
    (hQ : Q % l = 1) (hW : W.1.comap php.toRingHom = W.1) (phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D)
    (hph : ∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D)) :
    ∃ rt, IsTowerPointPush W Wc D e Q php phD rt := by
  have hD' := hD
  obtain ⟨hT, hxS, hz, hWx, hWc, hWu⟩ := hD'
  have hk := hT.1
  have hCI := hT.2.1
  have hL := hT.2.2.1
  have hl := hT.2.2.2.2.2.1
  have hl0 := hT.2.2.2.2.2.2.1
  have hS := hT.2.2.2.2.2.2.2
  have hSf := hS.1
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · simp [h] at hQ
    · exact h
  obtain ⟨Φ, hΦ⟩ := exists_continuousMulEquiv_twIsConj hAd php hF.2.1 hF.2.2.1
  have pJΦ := frobenius_conj_keeps_inertia_normalClosure W php hW Φ hΦ
  have pdΦ : Φ (e D.de) = (e D.de) ^ Q :=
    hFC k L A l (insert x S) (twBase_of_twTowHyp hT) z hz Q php hF.2.1 hF.2.2.1 (fun a => hF.2.2.2.1 (z a))
      W hW (e D.de) (Φ (e D.de)) hdat.2.1 (hΦ _)
  have pcΦ := exists_twStab_map_frobenius_eq_conj z W Wc hD Q php hF hQ hW Φ hΦ
  obtain ⟨hkT, hkS⟩ := hFrobS k L A l S x hT hxS W hWx Q php hF hW
  set φ := RestrictRingAutLowerTower (Set.subset_insert x S) php hkT
  have hφ := restrictRingAutLowerTower_incl (Set.subset_insert x S) php hkT
  have hφs := restrictRingAutLowerTower_symm_incl (Set.subset_insert x S) php hkT
  obtain ⟨io, hioL, -, -⟩ := hIo k L A F AA l hFB hAAc hAAa hl hl0 S hSf
  have hio := hIoStab k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL
  have : Algebra.IsAlgebraic L A := hFB.2.2.2.1
  have hAlgT : Algebra.IsAlgebraic (twT k L A l (insert x S)) A := Algebra.IsAlgebraic.tower_top (K := L) _
  have hWphp : ∀ a, php a ∈ W.1 ↔ a ∈ W.1 := by
    intro a
    have := congrArg (fun V : ValuationSubring _ => a ∈ V) hW
    simpa using this
  obtain ⟨O, hO, si0, hsi0, hsi0O⟩ := hSi0 (twT k L A l (insert x S)) A hFB.2.2.1 hAlgT W.1 php hWphp
  have hsi0' : ∀ y : twT k L A l (insert x S), si0 (y : A) = (php y : A) := fun y => hsi0 y
  have hOmem : ∀ y : twT k L A l (insert x S), y ∈ W.1 ↔ (y : A) ∈ O := by
    intro y
    rw [← hO]; rfl
  have hOx : O.comap (algebraMap L A) = x.1 := by
    ext a
    rw [← hWx, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hOmem]
    rfl
  obtain ⟨hOset, hkO, hres⟩ := hSetOf k L A hk hL hFB.2.2.1 hFB.2.2.2.1 O x hOx
  let ι0 : k →+* O :=
    { toFun := fun c => ⟨algebraMap k A c, hkO c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let ι : k →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp ι0
  have hιs : Function.Surjective ι := by
    intro b
    obtain ⟨c, h, hc⟩ := hres b
    exact ⟨c, hc⟩
  let eι := RingEquiv.ofBijective ι ⟨ι.injective, hιs⟩
  let _ : Algebra (IsLocalRing.ResidueField O) L := ((algebraMap k L).comp eι.symm.toRingHom).toAlgebra
  have hcompat : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c := by
    intro c h
    show algebraMap k L (eι.symm (IsLocalRing.residue O ⟨_, h⟩)) = algebraMap k L c
    congr 1
    rw [RingEquiv.symm_apply_eq]
    rfl
  have : IsAlgClosed k := hk
  obtain ⟨G, hGL, -, -, -, hGP⟩ := hC3 k A O hOset hkO hres L hcompat hL F hFB.2.2.2.2.1
    hFB.2.2.2.2.2.1 hFB.2.2.2.2.2.2
  obtain ⟨R⟩ := hLim k L A F AA l hFB hAAc hAAa hl hl0 S x hSf hxS O hOx hcompat G hGL io hioL
  obtain ⟨hP1, -⟩ := hPt k L A F AA l hFB hAAc hAAa hl hl0 S hSf io hioL
  obtain ⟨⟨Wη, hWη⟩, -⟩ := hP1 (algebraMap (twT k L A l S) A)
    (fun c => (IsScalarTower.algebraMap_apply k L A c).symm)
  have hWη' : ∀ y : twT k L A l S,
      Wη.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1 := fun y => hWη y
  obtain ⟨W', -, hW'stab, hW'O⟩ := R.eta_over Wη hWη'
  obtain ⟨j0, hyp426, hj0⟩ := towerRelativeTransitive_holds k L A l S (insert x S) (twBase_of_twTowHyp hT)
    (Set.subset_insert x S) W W' (fun y y' hy => by rw [hOmem, hW'O y' ⟨y, hy.symm⟩])
  have hj0J := mem_inertia_normalClosure_of_fixes_lower hdat j0 (fun y => hyp426 y _ (towerInclusionOfSubset_val _ y))
  set red' := R.red.trans (InnerConjContinuousMulEquiv j0⁻¹)
  have hred : ∀ γ (y y₁ : twT k L A l S), γ (io y) = io y₁ →
      red' γ (TowerInclusionOfSubset (Set.subset_insert x S) y) = TowerInclusionOfSubset (Set.subset_insert x S) y₁ := by
    intro γ y y₁ h
    show (j0⁻¹ * R.red γ * j0⁻¹⁻¹) (TowerInclusionOfSubset (Set.subset_insert x S) y) = _
    rw [inv_inv]
    show j0.symm (R.red γ (j0 (TowerInclusionOfSubset (Set.subset_insert x S) y))) = _
    rw [hyp426 y _ (towerInclusionOfSubset_val _ y), reduction_apply_on_lower_tower R γ y y₁ h, AlgEquiv.symm_apply_eq,
      hyp426 y₁ _ (towerInclusionOfSubset_val _ y₁)]
  have hs' := twStab_map_conj_eq W W' j0.toRingEquiv (MulAut.conj j0) (twIsConj_mulAut_conj j0) (fun a => hj0 a)
  have hWη2 : ∀ σ ∈ twStab W, red'.symm σ ∈ twStab Wη := by
    intro σ hσ
    have h1 : j0 * σ * j0⁻¹ ∈ twStab W' := by rw [← hs']; exact ⟨σ, hσ, rfl⟩
    rw [← hW'stab] at h1
    obtain ⟨γ, hγ, hγe⟩ := h1
    have : red'.symm σ = γ := by
      rw [ContinuousMulEquiv.symm_apply_eq]
      show σ = j0⁻¹ * R.red γ * j0⁻¹⁻¹
      rw [show R.red γ = j0 * σ * j0⁻¹ from hγe, inv_inv]; group
    rw [this]; exact hγ
  have hI1 := fun g => exists_generic_lift_conj hExt hCompactAbelianCharacterExtension hKeepF hAd hIner hFB hAAc hAAa hl hl0 hSf io hioL Wη hWη' g
  choose si ta c hlg hsT _ hc hIn hone using hI1
  obtain ⟨ta0, c0, hl0', hs0, hc0, kk, hkk, hbar⟩ := genericLift_bar hExt hKeepF hAd hGK hBar hdat hFB hAAc
    hAAa hl hl0 hSf hxS O G io hioL hOx R Q php hF hQ0 hkS φ hφ hφs si0 hsi0' hsi0O Φ hΦ pJΦ j0 hj0J
  have hbar' : ∀ γ, red' (c0 γ) = kk * Φ (red' γ) * kk⁻¹ := by
    intro γ
    show j0⁻¹ * R.red (c0 γ) * j0⁻¹⁻¹ = kk * Φ (j0⁻¹ * R.red γ * j0⁻¹⁻¹) * kk⁻¹
    rw [inv_inv]; exact hbar γ
  have hFac := liftFactorizationHyp_of_algebraMap_compat hSmoothWhittakerFactorisation hFB hAAc hAAa hl hl0 hCI hS io hioL
  have hcusp := fun g i => genericLift_cusp hMove hRed hBack hD hFB hAAc hAAa O G hGL hGP hOx io hioL R j0
    g (si g) (ta g) (c g) (hlg g) (hc g) i
  have hcont := genericLift_cont hCont hResOpen hKeepF hAd hdat hFB hAAc hAAa hl hl0 hSf io hioL hFac
    red' hred si ta c hlg hsT hc
  exact tower_point_push_of_generic_lifts hdat Q php phD hph Φ hΦ pJΦ pdΦ pcΦ φ hφ io hio red' hred Wη hWη2 si ta c hlg hsT
    hc (hone 1 rfl) hIn si0 ta0 c0 hl0' hs0 hc0 kk hkk hbar' hFac hcusp hcont

end G
end PadicSections
