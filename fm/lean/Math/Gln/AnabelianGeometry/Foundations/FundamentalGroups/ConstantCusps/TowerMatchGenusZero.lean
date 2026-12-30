import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.ThreeCusps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.InertiaMatch
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero
open Pointwise

theorem markedLine_rel_frobeniusCompDeck {k' : Type} [Field k'] {n l : ℕ} {a : Fin n → Option k'} {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {ph : MarkedLineTower l a ≃+* MarkedLineTower l a}
    {al : MarkedLineGaloisGroup l a ≃ₜ* F} {e : E} (τ : MarkedLineGaloisGroup l a) (hR : Rel F l a ph al e) :
    Rel F l a (ringEquivCompDeck ph τ) al (e * (al τ : E)) := by
  intro σ σ' hσ
  have hc : twIsConj ph (τ * σ * τ⁻¹) σ' := by
    intro x
    rw [hσ x]
    rfl
  rw [hR _ _ hc, map_mul, map_mul, map_inv]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem comap_eq_pointToPlace_of_over {k : Type} [Field k] {l : ℕ} {S : Set (HPlace k (RatFunc k))} {x : Option k}
    {W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S}
    (h : twOverSet k (RatFunc k) {V | OverPt x V} _ W.1) :
    W.1.comap (algebraMap (RatFunc k) _) = (pl (pointToPlace x)).1 := by
  obtain ⟨V, hV, he⟩ := h
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  rw [he, (overPt_iff_eq_pointToPlace x o).1 hV]

theorem exists_eq_pointToPlace_of_mem_cusps {k : Type} [Field k] {n : ℕ} {a : Fin n → Option k} {V : HPlace k (RatFunc k)}
    (h : V ∈ ptS a) : ∃ i, V = pl (pointToPlace (a i)) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  exact ⟨i, by rw [(overPt_iff_eq_pointToPlace (a i) o).1 hi]⟩

set_option maxHeartbeats 1000000 in
theorem normedTuplesMatch_of_innerMatchFunctionFieldIso (hT : InnerMatchFunctionFieldIso) : NormedTuplesMatch := by
  intro p l n K _ hp hl hpl hn hc E _ _ _ F hFn c a a' N hN ha ha' hra hra' al al' hM hM' ph ps hTp hPp
    hTs hPs e e' w f hf hR hR' hw hconj
  haveI : CharP (kF (K := K) p) p := charP_constantField₂ hc
  haveI : Fact p.Prime := ⟨hp⟩
  have hkc : IsAlgClosed (kF (K := K) p) := FrobeniusFixedConstants.isAlgClosed_constantField hp hc
  haveI := hkc
  have hci : PadicSections.V.IsAlgebraicOverFiniteField (kF (K := K) p) := FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hc
  have hln : (l : kF (K := K) p) ≠ 0 := primeCast_ne_zero_in_constants_of_ne_char hc hp hl hpl
  have hFun : IsFunField (kF (K := K) p) (RatFunc (kF (K := K) p)) := RatFuncLinearPrimes.isFunField
  have hB : twBase (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l := ⟨hkc, hFun, inferInstance, inferInstance, hl, hln⟩
  have hfin : ∀ x : kF (K := K) p, ∃ e, 1 ≤ e ∧ x ^ (p ^ e) = x := by
    intro x
    obtain ⟨m, hm, hx⟩ := FrobeniusFixedConstants.mem_kF hp hc x.2
    exact ⟨m, hm, Subtype.ext (by simpa using hx)⟩
  have hph : twFrob (p ^ N) ph := isFrobenius_of_fixes_coordinate p hfin N hN hra ph hTp hPp
  have hps : twFrob (p ^ N) ps := isFrobenius_of_fixes_coordinate p hfin N hN hra' ps hTs hPs
  set τ := al.symm ⟨f⁻¹, F.inv_mem hf⟩ with hτ
  set ph₁ := ringEquivCompDeck ph τ with hph₁d
  have hph₁ : twFrob (p ^ N) ph₁ := isFrobenius_frobeniusCompDeck τ hph
  have hR₁ : Rel F l a ph₁ al (e * f⁻¹) := by
    have h := markedLine_rel_frobeniusCompDeck τ hR
    have hat : ((al τ : F) : E) = f⁻¹ := by rw [hτ, ContinuousMulEquiv.apply_symm_apply]
    rw [hat] at h
    exact h
  set β := normalConjContinuousMulEquiv F hFn (f * w) with hβ
  set alm := al'.trans (β.trans al.symm) with halm
  have halm_apply : ∀ x, ((al (alm x) : F) : E) = (f * w) * (al' x : E) * (f * w)⁻¹ := by
    intro x
    rw [halm]
    show ((al (al.symm (β (al' x))) : F) : E) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  have key : ∀ x ∈ F, (e * f⁻¹) * x * (e * f⁻¹)⁻¹ =
      ((f * w) * e' * (f * w)⁻¹) * x * ((f * w) * e' * (f * w)⁻¹)⁻¹ := by
    intro x hx
    have h := hconj (f⁻¹ * x * f) (by simpa using hFn.conj_mem x hx f⁻¹)
    calc (e * f⁻¹) * x * (e * f⁻¹)⁻¹ = e * (f⁻¹ * x * f) * e⁻¹ := by group
      _ = _ := h
      _ = _ := by group
  have fw : ∀ (i : Fin n) (W' : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS a')),
      W'.1.comap (algebraMap _ _) = (pl (pointToPlace (a' i))).1 →
      ∃ W : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) (AlgebraicClosure (RatFunc (kF (K := K) p)))
        l (ptS a), W.1.comap (algebraMap _ _) = (pl (pointToPlace (a i))).1 ∧
        (twStab W').map alm.toMulEquiv.toMonoidHom = twStab W := by
    intro i W' hW'
    obtain ⟨W₀', hW₀', f₀, h₀'⟩ := hM' i
    have hb0' := comap_eq_pointToPlace_of_over hW₀'
    obtain ⟨y, hy⟩ := exists_map_twStab_eq_conj_smul hB al' _ h₀' (hW'.trans hb0'.symm)
    obtain ⟨y₂, hy₂⟩ := normalConjContinuousMulEquiv_cls F hFn f w hf _ (hw i) y
    obtain ⟨W₀, hW₀, f₁, h₀⟩ := hM i
    have hb0 := comap_eq_pointToPlace_of_over hW₀
    set g₂ := al.symm (y₂ * f₁⁻¹) with hg₂
    refine ⟨placeTranslate g₂ W₀, (towerPlace_comap_eq_of_conj g₂ (placeTranslate_mem g₂ W₀)).trans hb0, ?_⟩
    have hs : (twStab (placeTranslate g₂ W₀)).map al.toMulEquiv.toMonoidHom =
        MulAut.conj y₂ • (Subgroup.zpowers (c i)).topologicalClosure := by
      rw [towerPlace_stabilizer_eq_map_conj g₂ (placeTranslate_mem g₂ W₀), map_conj_map_eq_conj_smul, h₀, hg₂,
        ContinuousMulEquiv.apply_symm_apply, ← mul_smul, ← map_mul, inv_mul_cancel_right]
    have e1 : (twStab W').map alm.toMulEquiv.toMonoidHom =
        (((twStab W').map al'.toMulEquiv.toMonoidHom).map β.toMulEquiv.toMonoidHom).map
          al.symm.toMulEquiv.toMonoidHom := by
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    rw [e1, hy, hy₂, ← hs]
    exact subgroup_map_map_symm al.toMulEquiv _
  have hinv : ∀ x : RatFunc (kF (K := K) p), ∃ y : RatFunc (kF (K := K) p),
      ph₁.symm (algebraMap _ _ x) = algebraMap _ _ y := hph₁.2.2.1
  have hcon : ∀ g g', twIsConj ps g g' → twIsConj ph₁ (alm g) (alm g') := by
    intro g g' hg
    have h1 := hR' g g' hg
    have hcj := deckConj₂_conj ph₁ hinv (alm g)
    have h2 := hR₁ _ _ hcj
    have heq : deckConj₂ ph₁ hinv (alm g) = alm g' := by
      apply al.injective
      apply Subtype.ext
      rw [h2, halm_apply, halm_apply, key _ (hFn.conj_mem _ (al' g).2 (f * w)), h1]
      group
    rw [← heq]
    exact hcj
  have hin : ∀ I : Subgroup (towerGaloisGroup₂ (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS a')),
      I ∈ towerInertiaGroupsOverSet l (ptS a') ↔ I.map alm.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l (ptS a) := by
    intro I
    constructor
    · rintro ⟨W', ⟨V, hVa, hV⟩, rfl⟩
      obtain ⟨i, rfl⟩ := exists_eq_pointToPlace_of_mem_cusps (a := a') hVa
      obtain ⟨W, hWb, hst⟩ := fw i W' hV
      exact ⟨W, ⟨_, pointToPlace_mem_cusps a i, hWb⟩, hst⟩
    · rintro ⟨W₂, ⟨V, hVa, hV⟩, hI⟩
      obtain ⟨i, rfl⟩ := exists_eq_pointToPlace_of_mem_cusps (a := a) hVa
      obtain ⟨W₀', hW₀', -, -⟩ := hM' i
      have hb0' := comap_eq_pointToPlace_of_over hW₀'
      obtain ⟨W₃, hW₃b, hst₃⟩ := fw i W₀' hb0'
      obtain ⟨g₀, hg₀⟩ := towerTransitiveOnPlaces_holds (kF (K := K) p) _ _ l (ptS a) hB W₃ W₂ (hW₃b.trans hV.symm)
      have h2 := towerPlace_stabilizer_eq_map_conj g₀ hg₀
      set g' := alm.symm g₀ with hg'
      refine ⟨placeTranslate g' W₀',
        ⟨_, pointToPlace_mem_cusps a' i, (towerPlace_comap_eq_of_conj g' (placeTranslate_mem g' W₀')).trans hb0'⟩, ?_⟩
      rw [towerPlace_stabilizer_eq_map_conj g' (placeTranslate_mem g' W₀')]
      apply Subgroup.map_injective (f := alm.toMulEquiv.toMonoidHom) alm.injective
      rw [hI, h2, ← hst₃, map_conj_map_mulEquiv₂ alm.toMulEquiv]
      rw [show alm.toMulEquiv g' = g₀ from ContinuousMulEquiv.apply_symm_apply alm g₀]
  have hmatch : twMatch (ptS a') (ptS a) (p ^ N) ps ph₁ alm :=
    ⟨hkc, hkc, hFun, hFun, inferInstance, inferInstance, inferInstance, inferInstance, hln, hln, hl,
      towerHypothesis_cuspPlaces_of_ptNorm hn a' ha', towerHypothesis_cuspPlaces_of_ptNorm hn a ha, hci, hci, hps, hph₁, hin, hcon⟩
  obtain ⟨th, hth1, hth2, hth3⟩ := hT p l (kF (K := K) p) _ _ (kF (K := K) p) _ _ (ptS a')
    (ptS a) (p ^ N) ps ph₁ alm hp (Ne.symm hpl) inferInstance inferInstance hmatch
  refine exists_ringEquiv_map_points_of_places hn a a' ha ha' th.symm (fun c => ?_) (fun c => ?_) (fun i x => ?_)
  · obtain ⟨c0, hc0⟩ := hth2 c
    exact ⟨c0, by rw [← hc0, RingEquiv.symm_apply_apply]⟩
  · obtain ⟨c'', hc''⟩ := hth1 c
    exact ⟨c'', by rw [← hc'', RingEquiv.symm_apply_apply]⟩
  · obtain ⟨W₀', hW₀', -, -⟩ := hM' i
    have hb0' := comap_eq_pointToPlace_of_over hW₀'
    obtain ⟨W, hWb, hst⟩ := fw i W₀' hb0'
    have h := hth3 W₀' W ⟨_, pointToPlace_mem_cusps a' i, hb0'⟩ hst
    rw [hWb, hb0'] at h
    rw [h]
    rfl

end HR
end G
end PadicSections
