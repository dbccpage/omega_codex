import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GroupIsomorphism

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

theorem finite_of_limitLayerEqGermsGeneral (hL0 : LimitLayerEqGermsGeneral (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    LimitDatumGroupFiniteGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j
  classical
  obtain ⟨e, he⟩ := limitLayer_groupIso_of_eqGerms S nu ze Sf iota pl As hL0 hyp J nuL hnu s P hP j
  obtain ⟨-, d, hd1, -, -⟩ := hL0 hyp J hnu.1 s P hP (max j m)
  obtain ⟨i, hb, hi⟩ := (he.1.and hd1).exists
  set T : IntermediateField (L i) (A i) :=
    twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) with hT
  haveI : IsGalois (L i) T := isGalois_tower_field _ _ _ l _
  set Hs : Subgroup Gal(T/L i) := FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l
    (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m) with hHs
  haveI : Hs.Normal := FrattiniFrame.frattiniSeries_normal _ l _
  haveI := hi.1
  have hc : Nat.card (Gal(T/L i) ⧸ Hs) = d := by
    rw [card_gal_quotient_eq_finrank_fixedField Hs (isClosed_frat _ l _)]
    exact hi.2
  have hd : d ≠ 0 := by
    rw [← hi.2]; exact Module.finrank_pos.ne'
  haveI : Finite (Gal(T/L i) ⧸ Hs) := Nat.finite_of_card_ne_zero (hc ▸ hd)
  haveI : Finite (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp := ‹Finite (Gal(T/L i) ⧸ Hs)›
  exact Finite.of_surjective (e i) hb.2

end UltralimitFunctionField
end G
end PadicSections
