import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.OneFamily

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData FrattiniFrame

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem inducedQuotientMapConjugateGeneral_holds (hD : GermsDetectFrattiniGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (hF : LimitDatumGroupFiniteGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedQuotientMapConjugateGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j e he
  have hSi := hyp.2.2.2.2.2.2.2.1
  have hkL := hnu.2.2.1
  have := hF hyp J nuL hnu s P hP j
  classical
  have hsL : ∀ x : (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp, ∃ z,
      (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (UP U k) Sf As l
        (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) l (max j m)) z) = x :=
    fun x => QuotientGroup.mk'_surjective _ x
  choose gL hgL using hsL
  let gi : (LimitLayerDatum (m := m) (b := b) S ze Sf pl As nuL P j).Gp →
      ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) :=
    fun x i => if h : ∃ z, e i (QuotientGroup.mk' _ z) = x then h.choose else 1
  have hgi : ∀ x i, (∃ z, e i (QuotientGroup.mk' _ z) = x) →
      e i (QuotientGroup.mk' _ (gi x i)) = x := by
    intro x i hex
    simp only [gi, dif_pos hex]
    exact hex.choose_spec
  have hfam : ∀ x, ∀ᶠ i in (U : Filter ℕ), nu i (res l _ _ (gi x i)) = nuL (res l _ _ (gL x)) := by
    intro x
    apply inducedQuotientMapConjugate_fam S nu ze Sf iota pl As hD hyp J nuL hnu P j e he (gL x) (gi x)
    filter_upwards [he.1] with i hb
    obtain ⟨w, hw⟩ := hb.2 x
    obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l
      (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) w
    rw [hgi x i ⟨z, by rw [hz]; exact hw⟩, hgL x]
  have hall := Filter.eventually_all.2 hfam
  filter_upwards [he.1, hall] with i hb hi
  refine ⟨1, fun x => ?_⟩
  simp only [one_mul, inv_one, mul_one]
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l
    (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) l (max j m)) x
  have hq : (QuotientGroup.mk' _ (gi (e i x) i) :
      (CurveLayerDatum (l := l) (m := m) (b := b) S nu ze P j i).Gp) = x :=
    hb.1 (hgi (e i x) i ⟨z, by rw [hz]⟩)
  have e1 := FrattiniLayerQuotientMap.dat_nu (A := A i) l m b j (fun c => S c i) (nu i) (ze i) (fun a => P a i)
    (hSi i).2.2.2.1 (gi (e i x) i)
  have e2 := FrattiniLayerQuotientMap.dat_nu (A := As) l m b j (fun c => pl (S c)) nuL (mk U ze) (fun a => pl (P a))
    hkL (gL (e i x))
  rw [hgL (e i x)] at e2
  rw [hq] at e1
  exact e2.trans ((hi (e i x)).symm.trans e1.symm)

end UltralimitFunctionField
end G
end PadicSections
