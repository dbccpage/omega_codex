import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralLayerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GroupFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.IsomorphicGroups

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData IntermediateField

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem card_gal_quotient_eq_finrank_fixedField {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (H : Subgroup Gal(K/F)) [H.Normal] (hH : IsClosed (H : Set Gal(K/F)))
    [FiniteDimensional F (fixedField H)] :
    Nat.card (Gal(K/F) ⧸ H) = Module.finrank F (fixedField H) := by
  let HC : ClosedSubgroup Gal(K/F) := ⟨H, hH⟩
  haveI : HC.Normal := ‹H.Normal›
  rw [Nat.card_congr (InfiniteGalois.normalAutEquivQuotient HC).toEquiv, IsGalois.card_aut_eq_finrank]

theorem limitLayer_groupIso_of_eqGerms (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedGroupIsoExistsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j
  classical
  have h0 := hL0 hyp J hnu.1 s P hP (max j m)
  obtain ⟨hI, d, hd1, hd2, -⟩ := h0
  obtain ⟨-, -, -, -, -, -, -, -, hio, -⟩ := hyp
  set T : ∀ i, IntermediateField (L i) (A i) := fun i =>
    twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) with hT
  set Ts : IntermediateField Sf As := twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) with hTs
  haveI : ∀ i, IsGalois (L i) (T i) := fun i => isGalois_tower_field _ _ _ l _
  haveI : IsGalois Sf Ts := isGalois_tower_field _ _ _ l _
  set Hs : ∀ i, Subgroup Gal(T i/L i) := fun i => FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l
    (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m) with hHs
  set Hst : Subgroup Gal(Ts/Sf) := FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l
    (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m) with hHst
  have hHc : ∀ i, IsClosed (Hs i : Set Gal(T i/L i)) := fun i => isClosed_frat _ l _
  have hcard : ∀ᶠ i in (U : Filter ℕ), Nat.card (Gal(T i/L i) ⧸ Hs i) = d := by
    filter_upwards [hd1] with i hi
    haveI := hi.1
    rw [card_gal_quotient_eq_finrank_fixedField (Hs i) (hHc i)]
    exact hi.2
  have hdpos : 0 < d := by
    obtain ⟨i, hi⟩ := hd1.exists
    haveI := hi.1
    rw [← hi.2]; exact Module.finrank_pos
  obtain ⟨i0, hiso⟩ := exists_eventually_mulEquiv_of_card_eq (U := U) (fun i => Gal(T i/L i) ⧸ Hs i) d hdpos hcard
  let nbar : ∀ i, (Gal(T i/L i) ⧸ Hs i) →* (Gal(T i0/L i0) ⧸ Hs i0) := fun i =>
    if h : Nonempty ((Gal(T i/L i) ⧸ Hs i) ≃* (Gal(T i0/L i0) ⧸ Hs i0)) then h.some.toMonoidHom else 1
  have hnbar : ∀ᶠ i in (U : Filter ℕ), Function.Bijective (nbar i) := by
    filter_upwards [hiso] with i h
    simp only [nbar, dif_pos h]
    exact h.some.bijective
  let nui : ∀ i, Gal(T i/L i) →* (Gal(T i0/L i0) ⧸ Hs i0) := fun i => (nbar i).comp (QuotientGroup.mk' (Hs i))
  have hnu' : ∀ᶠ i in (U : Filter ℕ), Function.Surjective (nui i) ∧ (nui i).ker = Hs i := by
    filter_upwards [hnbar] with i h
    refine ⟨h.2.comp (QuotientGroup.mk'_surjective _), ?_⟩
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, (injective_iff_map_eq_one' (nbar i)).1 h.1,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  haveI : ∀ i, (Hs i).Normal := fun i => FrattiniFrame.frattiniSeries_normal _ l _
  haveI : Hst.Normal := FrattiniFrame.frattiniSeries_normal _ l _
  obtain ⟨nuL', hs', hk', hc'⟩ := limit_layer_group_of_closed_normal_subgroup (T := T) (Hs := Hs) hHc nui hnu' (Ts := Ts) (Hst := Hst)
    (isClosed_frat _ l _) hI (io := iota) hnu.1 hio ⟨d, hd1, hd2⟩
  let E : (Gal(Ts/Sf) ⧸ Hst) ≃* (Gal(T i0/L i0) ⧸ Hs i0) :=
    (QuotientGroup.quotientMulEquivOfEq hk').symm.trans (QuotientGroup.quotientKerEquivOfSurjective nuL' hs')
  refine ⟨fun i => E.symm.toMonoidHom.comp (nbar i), ?_, ?_⟩
  · filter_upwards [hnbar] with i h
    exact E.symm.bijective.comp h
  · intro gL gi hgi y yi hy hyi hJy
    refine hc' gL gi ?_ y yi hy hyi hJy
    filter_upwards [hgi] with i h
    have h' : (E.symm.toMonoidHom.comp (nbar i)) (QuotientGroup.mk' (Hs i) (gi i)) =
        QuotientGroup.mk' Hst gL := h
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq] at h'
    show nbar i (QuotientGroup.mk' (Hs i) (gi i)) = nuL' gL
    rw [h']
    rfl

end UltralimitFunctionField
end G
end PadicSections
