import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberSystems
noncomputable section
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.EdgeProductFormula
open ArtinSoluble ArtinSoluble.CA IsLocalRing RankInduction₂ Iwasawa
open Gal (wildLev)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {A R G : Type} [CommRing A] [IsCNL A] [PComplete p A] [CommRing R] [IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (g : A →+* R) [IsLocalHom g]

theorem measureRingMap_twist {χ : G →* Aˣ} {χ' : G →* Rˣ} (sm : ∀ x, (χ x).1 - 1 ∈ maximalIdeal A) (e : ∀ x, χ' x = g (χ x)) (θ) : measureRingMap g (tw χ θ) = tw χ' (measureRingMap g θ) := by
  have k := Det.tw_spec sm
  have k' := Det.tw_spec (χ := χ') fun x => by have := map_nonunit g _ (sm x); rwa [map_sub, map_one, ← e] at this
  have al (a) : 𝕆.map g (algebraMap A _ a) = algebraMap R _ (g a) := BoundaryRing₂.mapAlg g a
  exact .symm <| RingHom.congr_fun (g := (measureRingMap g).comp (tw χ)) (f := (tw χ').comp (measureRingMap g))
    (Det.hom_ext (fun x => by simpa [measureRingMap] using k'.2.2 x) (by simp [k.1, k'.1, measureRingMap]) (by simp [k.2.1, k'.2.1, measureRingMap, al, e])) θ

theorem measureRingMap_unit {f : Witt p →+* A} [IsLocalHom f] {f' : Witt p →+* R} [IsLocalHom f'] (e : g.comp f = f') (a b) {ω₁ ω₂ : (wildLev F).H →* Aˣ} {χ₁ χ₂ : (wildLev F).H →* Rˣ}
    (s₁ : ∀ x, residue A (ω₁ x) = 1) (s₂ : ∀ x, residue A (ω₂ x) = 1) (e₁ : ∀ x, χ₁ x = g (ω₁ x)) (e₂ : ∀ x, χ₂ x = g (ω₂ x)) :
    measureRingMap g (𝔬.unit f a b ω₁ ω₂) = 𝔬.unit f' a b χ₁ χ₂ := by
  subst e
  rw [FieldChoices.unit, FieldChoices.unit, ← MC.CoreGluing.MemberSystems.measureRingMap_measureRingMap, ← measureRingMap_twist (p := p) g (χ := ω₁.coprod ω₂) (fun x => by rw [← residue_eq_zero_iff, map_sub]; simp [s₁, s₂]) (by simp [e₁, e₂])]
  exact (push_mapCoeff ..).symm

theorem determinantAboveP_eq {P : Par F n R} {ω : (wildLev F).H →* Rˣ} (h : ∀ (v : WildPrime F) (g : Gal.Dec v.1), (ω ((wildLev F).loc v.1.place g.1)).1 = ∏ i, P.δ v g i) : determinantAboveP P = ω := by
  have k : ∀ (v : WildPrime F) (g : Gal.Dec v.1), (determinantAboveP P ((wildLev F).loc v.1.place g.1)).1 = _ :=
    Classical.epsilon_spec (p := fun ω : (wildLev F).H →* Rˣ => ∀ (v : WildPrime F) (g : Gal.Dec v.1), (ω ((wildLev F).loc v.1.place g.1)).1 = ∏ i, P.δ v g i) ⟨ω, h⟩
  refine MonoidHom.ext fun a => ?_
  rw [← (wildLev F).prod_incl_proj a, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨g, e⟩ := toCl_surjective _ _ ((wildLev F).proj v a)
  rw [← e, ← cl_coe, ← (wildLev F).loc_place]
  have w : Gal.Wild v.1 := (wildLev F).mem_primes.1 v.2
  exact Units.ext ((k ⟨v, w⟩ ⟨⟨g, g.2.2⟩, g.2.1⟩).trans (h ⟨v, w⟩ _).symm)

end ArtinAllFields.EF.MC.MainConjecturePropagation.EdgeProductFormula
