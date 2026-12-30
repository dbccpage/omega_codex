import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.LayerMonotone

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData FrattiniFrame

theorem inducedQuotientMapConjugate_mk_eq {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ i, Field (R i)] (a c : ∀ i, R i) :
    mk U a = mk U c ↔ ∀ᶠ i in (U : Filter ℕ), a i = c i := by
  rw [Ideal.Quotient.eq]
  show (∀ᶠ i in (U : Filter ℕ), (a - c) i = 0) ↔ _
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i => sub_eq_zero)

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem inducedQuotientMapConjugate_fam (hD : GermsDetectFrattiniGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q)
    (hnu : IsLimNu (m := m) S nu Sf iota pl As J nuL) {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i))
    (j : ℕ) (e : ∀ i, (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp →*
      (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp)
    (he : IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e)
    (gL : towerGaloisGroup₂ (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
    (gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
    (hg : ∀ᶠ i in (U : Filter ℕ), e i (QuotientGroup.mk' _ (gi i)) = QuotientGroup.mk' _ gL) :
    ∀ᶠ i in (U : Filter ℕ), nu i (res l _ _ (gi i)) = nuL (res l _ _ gL) := by
  have hSi := hyp.2.2.2.2.2.2.2.1
  obtain ⟨hemb, -, -, hcomp⟩ := hnu
  have hsubL : Sst S Sf pl ⊆ FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)) :=
    Set.subset_union_left
  have hsubI : ∀ i, (Set.range fun c => S c i) ⊆ FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i) :=
    fun i => Set.subset_union_left
  obtain ⟨hrL, -, -⟩ := FrattiniLayerQuotientMap.res_spec (A := As) l hsubL
  have hrI := fun i => (FrattiniLayerQuotientMap.res_spec (A := A i) l (hsubI i)).1
  have hmL := RestrictionExistence₂.unramifiedTower_le_of_subset (A := As) l hsubL
  have hmI := fun i => RestrictionExistence₂.unramifiedTower_le_of_subset (A := A i) l (hsubI i)
  choose h hh using fun i => (hSi i).2.2.1 (nuL (res l _ _ gL))
  let a : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) := fun i => (h i)⁻¹ * res l _ _ (gi i)
  have hdet := hD hyp J hemb a ?_
  · filter_upwards [hdet] with i hi
    rw [← (hSi i).2.2.2.1, MonoidHom.mem_ker] at hi
    have : nu i (res l _ _ (gi i)) = nu i (h i) := by
      have := congrArg (fun z => nu i (h i) * z) hi
      simpa [a, map_mul, map_inv] using this
    rw [this, hh i]
  · intro y yi hy hyi hJ
    have e1 := hcomp (res l _ _ gL) h (Filter.Eventually.of_forall fun i => hh i) y yi hy hyi hJ
    let y' : twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) := ⟨(y : As), hmL y.2⟩
    let yi' : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) :=
      fun i => ⟨(yi i : A i), hmI i (yi i).2⟩
    have hy' : y' ∈ FrattiniLayerField (UP U k) Sf As l (max j m) (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))) :=
      FrattiniLayerQuotientMap.mem_fixedField_frattini_of_mem_fixedField (A := As) l hsubL (le_max_right j m) y y' rfl hy
    have hyi' : ∀ᶠ i in (U : Filter ℕ),
        yi' i ∈ FrattiniLayerField (k i) (L i) (A i) l (max j m) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
      filter_upwards [hyi] with i hi
      exact FrattiniLayerQuotientMap.mem_fixedField_frattini_of_mem_fixedField (A := A i) l (hsubI i) (le_max_right j m) (yi i) (yi' i) rfl hi
    have e2 := he.2 gL gi hg y' yi' hy' hyi' hJ
    have e3 : ((res l _ _ gL y : twT (UP U k) Sf As l _) : As) = ((gL y' : twT (UP U k) Sf As l _) : As) :=
      hrL gL y y' rfl
    rw [e3, e2] at e1
    rw [inducedQuotientMapConjugate_mk_eq] at e1 ⊢
    filter_upwards [e1] with i hi
    have e4 : ((res l _ _ (gi i) (yi i) : twT (k i) (L i) (A i) l _) : A i) =
        ((gi i (yi' i) : twT (k i) (L i) (A i) l _) : A i) := hrI i (gi i) (yi i) (yi' i) rfl
    have e5 : h i (yi i) = res l _ _ (gi i) (yi i) := Subtype.ext (by rw [e4]; exact hi.symm)
    show ((a i (yi i) : twT (k i) (L i) (A i) l (Set.range fun c => S c i)) : A i) = (yi i : A i)
    simp only [a, AlgEquiv.mul_apply, ← e5]
    simp

end UltralimitFunctionField
end G
end PadicSections
