import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.LayerImage

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

set_option synthInstance.maxHeartbeats 400000 in
theorem layer_genus_of_ultralimitFunFieldAE (hK2 : UniformLayerBounds)
    (hPA : ∀ (M : ℕ → Type) [∀ i, Field (M i)] [∀ i, Algebra (k i) (M i)] (g' : ℤ),
      UltralimitFunFieldAE (k := k) (L := M) U g') :
    LimitLayerGenusOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) (l := l) S nu ze Sf iota pl As := by
  intro hyp J hJ s P _hP j hL
  have std := hyp.1
  have hCI := hyp.2.2.2.1
  have hl := hyp.2.2.2.2.1
  have hl0 := hyp.2.2.2.2.2.1
  have hA := hyp.2.2.2.2.2.2.1
  obtain ⟨N, hN⟩ := hK2 g l (n + s) j hl
  have hi := fun i => hN (k i) (L i) (A i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
    (std i).1 (std i).2.1 (std i).2.2 (hCI i) (hA i).1 (hA i).2 (hl0 i)
    (ncard_range_union_range_le _ _).1 (ncard_range_union_range_le _ _).2
  let M : ℕ → Type := fun i => FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
  letI instM : ∀ i, Algebra (k i) (M i) :=
    fun i => ((algebraMap (L i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))).comp
      (algebraMap (k i) (L i))).toAlgebra
  have hFF : ∀ i, IsFunField (k i) (M i) := by
    intro i
    haveI : IsScalarTower (k i) (L i) (M i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : FiniteDimensional (L i) (M i) := (hi i).1
    haveI : IsAlgClosed (k i) := (std i).1
    exact isFunField_of_finiteDimensional₅ (std i).2.1
  have hgen : ∀ i, ∃ c : Fin (N + 1), IsGenus (k i) (M i) (c : ℤ) := by
    intro i
    obtain ⟨gM, hgN, hgM⟩ := (hi i).2.2.1
    have h0 : 0 ≤ gM := genus_nonneg₂ (hFF i) hgM
    refine ⟨⟨gM.toNat, by omega⟩, ?_⟩
    have : ((gM.toNat : ℕ) : ℤ) = gM := Int.toNat_of_nonneg h0
    simp only [this]
    exact hgM
  choose gn hgn using hgen
  obtain ⟨c, hc⟩ := ultrafilter_exists_eventually_eq_of_finite₂ U gn
  have hae : ∀ᶠ i in (U : Filter ℕ), IsGenus (k i) (M i) ((c : ℕ) : ℤ) := by
    filter_upwards [hc] with i hi'
    rw [← hi']
    exact hgn i
  obtain ⟨S', -, hS', hA2, -⟩ := hPA M ((c : ℕ) : ℤ) ⟨fun i => ⟨(std i).1, hFF i⟩, hae⟩
  letI instMs : Algebra (UP U k) (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))) :=
    ((algebraMap Sf _).comp (algebraMap (UP U k) Sf)).toAlgebra
  obtain ⟨e⟩ := boundedDegreeClasses_equiv (U := U) (k := k) (M := M) (A := A)
    (FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a))))
    (J.comp (((IntermediateField.val _).toRingHom).comp
        ((FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))).val.toRingHom)))
    (fun i => ((IntermediateField.val _).toRingHom).comp
          ((FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val.toRingHom))
    (limitLayer_range_eq_boundedDegreeGerms S Sf pl As J P j hL)
    (fun c' => by
      show J (algebraMap Sf As (algebraMap (UP U k) Sf (mk U c'))) = _
      rw [hJ, AlgHom.commutes]
      rfl)
    S' hS'
  have hG2 := hA2.2
  have hG := isGenus_of_algEquiv e hG2
  exact ⟨((c : ℕ) : ℤ), hae, hG⟩

end UltralimitFunctionField
end G
end PadicSections
