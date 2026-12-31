import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.FieldIsomorphismStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConjugateStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.FrobeniusTranslate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B
open Pointwise

theorem map_conj_map_mulEquiv₂ {G H : Type} [Group G] [Group H] (φ : G ≃* H) (I : Subgroup G) (g : G) :
    (I.map (MulAut.conj g).toMonoidHom).map φ.toMonoidHom =
      (I.map φ.toMonoidHom).map (MulAut.conj (φ g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  show φ (g * x * g⁻¹) = φ g * φ x * (φ g)⁻¹
  rw [map_mul, map_mul, map_inv]

theorem subgroup_map_map_symm {G H : Type} [Group G] [Group H] (φ : G ≃* H) (I : Subgroup G) :
    (I.map φ.toMonoidHom).map φ.symm.toMonoidHom = I := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id I
  ext x
  simp

theorem charP_constantField₂ {K : Type} [Field K] {p : ℕ} (hc : CharP (HE.Cl K) p) :
    CharP (kF (K := K) p) p :=
  RingHom.charP (kF (K := K) p).subtype (kF (K := K) p).subtype.injective p

theorem primeCast_ne_zero_in_constants_of_ne_char {K : Type} [Field K] {p l : ℕ} (hc : CharP (HE.Cl K) p) (hp : p.Prime)
    (hl : l.Prime) (hpl : p ≠ l) : (l : kF (K := K) p) ≠ 0 := by
  have := charP_constantField₂ hc
  rw [Ne, CharP.cast_eq_zero_iff (kF (K := K) p) p l]
  intro h
  exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)

theorem towerPlace_comap_eq_of_over {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} {V : HPlace k L} {W : towerPlace k L A l S}
    (h : twOverSet k L {V} _ W.1) : W.1.comap (algebraMap L _) = V.1 := by
  obtain ⟨V', hV', he⟩ := h
  rw [Set.mem_singleton_iff] at hV'
  rw [he, hV']

theorem markedCurvesMatch_of_innerMatchFunctionFieldIso (hT : InnerMatchFunctionFieldIso) : MarkedCurvesMatch := by
  intro p l n g K _ hp hl hpl hc L A L' A' _ _ _ _ _ _ _ _ S S' hC hC' E _ _ _ F hFn c al al' hM hM'
    Q ph ps hph hps hK hK' e e' w f hf hR hR' hw hconj
  have : CharP (kF (K := K) p) p := charP_constantField₂ hc
  have hkc : IsAlgClosed (kF (K := K) p) := FrobeniusFixedConstants.isAlgClosed_constantField hp hc
  have hci : PadicSections.V.IsAlgebraicOverFiniteField (kF (K := K) p) := FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hc
  have hln : (l : kF (K := K) p) ≠ 0 := primeCast_ne_zero_in_constants_of_ne_char hc hp hl hpl
  have hB : twBase (kF (K := K) p) L A l := ⟨hkc, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hln⟩
  have hB' : twBase (kF (K := K) p) L' A' l := ⟨hkc, hC'.1, hC'.2.2.2.2.1, hC'.2.2.2.2.2, hl, hln⟩
  set τ := al.symm ⟨f⁻¹, F.inv_mem hf⟩ with hτ
  set ph₁ := ringEquivCompDeck ph τ with hph₁d
  have hph₁ : twFrob Q ph₁ := isFrobenius_frobeniusCompDeck τ hph
  have hR₁ : MarkingIntertwinesConj F l S ph₁ al (e * f⁻¹) := by
    have h := tower_rel_frobeniusCompDeck τ hR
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

  have fw : ∀ (i : Fin n) (W' : towerPlace (kF (K := K) p) L' A' l (Set.range S')),
      W'.1.comap (algebraMap L' _) = (S' i).1 →
      ∃ W : towerPlace (kF (K := K) p) L A l (Set.range S), W.1.comap (algebraMap L _) = (S i).1 ∧
        (twStab W').map alm.toMulEquiv.toMonoidHom = twStab W := by
    intro i W' hW'
    obtain ⟨W₀', hW₀', f₀, h₀'⟩ := hM' i
    have hb0' := towerPlace_comap_eq_of_over hW₀'
    obtain ⟨y, hy⟩ := exists_map_twStab_eq_conj_smul hB' al' _ h₀' (hW'.trans hb0'.symm)
    obtain ⟨y₂, hy₂⟩ := normalConjContinuousMulEquiv_cls F hFn f w hf _ (hw i) y
    obtain ⟨W₀, hW₀, f₁, h₀⟩ := hM i
    have hb0 := towerPlace_comap_eq_of_over hW₀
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
  have hinv : ∀ x : L, ∃ y : L, ph₁.symm (algebraMap L _ x) = algebraMap L _ y := hph₁.2.2.1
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

  have hin : ∀ I : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L' A' l (Set.range S')),
      I ∈ towerInertiaGroupsOverSet l (Set.range S') ↔ I.map alm.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l (Set.range S) := by
    intro I
    constructor
    · rintro ⟨W', ⟨V, ⟨i, rfl⟩, hV⟩, rfl⟩
      obtain ⟨W, hWb, hst⟩ := fw i W' hV
      exact ⟨W, ⟨S i, ⟨i, rfl⟩, hWb⟩, hst⟩
    · rintro ⟨W₂, ⟨V, ⟨i, rfl⟩, hV⟩, hI⟩
      obtain ⟨W₀', hW₀', -, -⟩ := hM' i
      have hb0' := towerPlace_comap_eq_of_over hW₀'
      obtain ⟨W₃, hW₃b, hst₃⟩ := fw i W₀' hb0'
      obtain ⟨g₀, hg₀⟩ := towerTransitiveOnPlaces_holds (kF (K := K) p) L A l (Set.range S) hB W₃ W₂ (hW₃b.trans hV.symm)
      have h2 := towerPlace_stabilizer_eq_map_conj g₀ hg₀
      set g' := alm.symm g₀ with hg'
      refine ⟨placeTranslate g' W₀',
        ⟨S' i, ⟨i, rfl⟩, (towerPlace_comap_eq_of_conj g' (placeTranslate_mem g' W₀')).trans hb0'⟩, ?_⟩
      rw [towerPlace_stabilizer_eq_map_conj g' (placeTranslate_mem g' W₀')]
      apply Subgroup.map_injective (f := alm.toMulEquiv.toMonoidHom) alm.injective
      rw [hI, h2, ← hst₃, map_conj_map_mulEquiv₂ alm.toMulEquiv]
      rw [show alm.toMulEquiv g' = g₀ from ContinuousMulEquiv.apply_symm_apply alm g₀]
  have hmatch : twMatch (Set.range S') (Set.range S) Q ps ph₁ alm :=
    ⟨hkc, hkc, hC'.1, hC.1, hC'.2.2.2.2.1, hC'.2.2.2.2.2, hC.2.2.2.2.1, hC.2.2.2.2.2, hln, hln, hl,
      hC'.2.2.2.1, hC.2.2.2.1, hci, hci, hps, hph₁, hin, hcon⟩
  obtain ⟨th, hth1, hth2, hth3⟩ := hT p l (kF (K := K) p) L' A' (kF (K := K) p) L A (Set.range S')
    (Set.range S) Q ps ph₁ alm hp (Ne.symm hpl) inferInstance inferInstance hmatch
  refine ⟨th, hth1, fun y => ?_, fun i => ?_⟩
  · obtain ⟨x, hx⟩ := hth2 y
    exact ⟨x, by rw [← hx, RingEquiv.symm_apply_apply]⟩
  · obtain ⟨W₀', hW₀', -, -⟩ := hM' i
    have hb0' := towerPlace_comap_eq_of_over hW₀'
    obtain ⟨W, hWb, hst⟩ := fw i W₀' hb0'
    have h := hth3 W₀' W ⟨S' i, ⟨i, rfl⟩, hb0'⟩ hst
    rw [hWb, hb0'] at h
    exact h

end HR
end G
end PadicSections
