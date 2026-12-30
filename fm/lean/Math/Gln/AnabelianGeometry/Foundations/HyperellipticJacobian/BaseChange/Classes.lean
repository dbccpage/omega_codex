import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.BaseChangeStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.QuarticCoverPlaces.AffinePlaceRange

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

def FunFieldEmbeddingOverConstants : Prop := ∀ (Om Om' F F' : Type u) [Field Om] [Field Om'] [Field F] [Algebra Om F]
  [Field F'] [Algebra Om' F'] (j : Om →+* Om') (f : Om[X]) (C : K.KCurve Om F f)
  (C' : K.KCurve Om' F' (f.map j)), Squarefree f → 0 < f.natDegree →
  ∃ φ : F →+* F', (∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c)) ∧ φ C.x = C'.x ∧
    φ C.y = C'.y

def ClassMapOfEmbedding : Prop := ∀ (Om Om' F F' : Type u) [Field Om] [IsAlgClosed Om] [Field Om']
  [IsAlgClosed Om'] [Field F] [Algebra Om F] [Field F'] [Algebra Om' F'] (j : Om →+* Om')
  (f : Om[X]) (g : ℕ) (C : K.KCurve Om F f) (C' : K.KCurve Om' F' (f.map j)), K.KSmooth f g →
  ∀ φ : F →+* F', (∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c)) → φ C.x = C'.x →
    φ C.y = C'.y →
  ∃ (τ : B.HPlace Om F → B.HPlace Om' F') (bc : B.Pic Om F →+ B.Pic Om' F'),
    (∀ V, (τ V).1.comap φ = V.1) ∧
    (∀ V a b, C.IsFirstChartPoint V a b → C'.IsFirstChartPoint (τ V) (j a) (j b)) ∧
    (∀ V w, C.IsSecondChartPoint g V 0 w → C'.IsSecondChartPoint g (τ V) 0 (j w)) ∧
    ∀ V, bc (K.DivisorClass₂ (Finsupp.single V 1)) = K.DivisorClass₂ (Finsupp.single (τ V) 1)

def ClassMapInjective : Prop := ∀ (Om Om' F F' : Type u) [Field Om] [IsAlgClosed Om] [Field Om']
  [IsAlgClosed Om'] [Field F] [Algebra Om F] [Field F'] [Algebra Om' F'] (j : Om →+* Om')
  (f : Om[X]) (g : ℕ) (C : K.KCurve Om F f) (C' : K.KCurve Om' F' (f.map j)), K.KSmooth f g →
  ∀ (τ : B.HPlace Om F → B.HPlace Om' F') (bc : B.Pic Om F →+ B.Pic Om' F'),
    (∀ V a b, C.IsFirstChartPoint V a b → C'.IsFirstChartPoint (τ V) (j a) (j b)) →
    (∀ V w, C.IsSecondChartPoint g V 0 w → C'.IsSecondChartPoint g (τ V) 0 (j w)) →
    (∀ V, bc (K.DivisorClass₂ (Finsupp.single V 1)) = K.DivisorClass₂ (Finsupp.single (τ V) 1)) →
    Function.Injective bc

theorem smooth_map_of_smooth {Om Om' : Type u} [Field Om] [IsAlgClosed Om] [Field Om'] (j : Om →+* Om')
    {f : Om[X]} {g : ℕ} (h : K.KSmooth f g) : K.KSmooth (f.map j) g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : f.Separable := (PerfectField.separable_iff_squarefree).2 h3
  refine ⟨h1, ?_, (hs.map).squarefree, ?_⟩
  · intro h0
    apply h2
    have : j 2 = 0 := by rw [map_ofNat]; exact h0
    exact (map_eq_zero j).1 this
  · rw [natDegree_map_eq_of_injective j.injective]; exact h4

theorem ptDiv_eq_single_of_unique {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}
    (C : K.KCurve Om F f) {a b : Om} {V : B.HPlace Om F} (hV : C.IsFirstChartPoint V a b)
    (hu : ∀ V' : B.HPlace Om F, C.IsFirstChartPoint V' a b → V' = V) : C.ptDiv a b = Finsupp.single V 1 := by
  classical
  have hex : ∃ V, C.IsFirstChartPoint V a b := ⟨V, hV⟩
  unfold K.KCurve.ptDiv
  rw [dif_pos hex, hu _ hex.choose_spec]

theorem class_base_change_of_steps (hE : FunFieldEmbeddingOverConstants.{u}) (hH : ClassMapOfEmbedding.{u}) (hI : ClassMapInjective.{u})
    (hU : K.CurvePointPlaceUnique.{u}) : K.ClassGroupBaseChangeAtInfinity.{u} := by
  intro Om Om' F F' _ _ _ _ _ _ _ _ j f g C C' hs
  have hs' := smooth_map_of_smooth j hs
  have hd : 0 < f.natDegree := by rcases hs.2.2.2 with h | h <;> omega
  obtain ⟨φ, h1, h2, h3⟩ := hE Om Om' F F' j f C C' hs.2.2.1 hd
  obtain ⟨τ, bc, -, hA, hA2, hbc⟩ := hH Om Om' F F' j f g C C' hs φ h1 h2 h3
  refine ⟨bc, hI Om Om' F F' j f g C C' hs τ bc hA hA2 hbc, fun a b hab => ?_, fun w V V' hV hV' => ?_⟩
  · obtain ⟨V, hV⟩ := K.s4PlaceS_proof Om F f g C hs a b hab
    rw [ptDiv_eq_single_of_unique C hV (fun V' h => (hU Om F f g C hs V' V).1 a b h hV),
      ptDiv_eq_single_of_unique C' (hA V a b hV) (fun V' h => (hU Om' F' (f.map j) g C' hs' V' (τ V)).1 _ _ h
        (hA V a b hV)), hbc]
  · rw [hbc, (hU Om' F' (f.map j) g C' hs' V' (τ V)).2 _ hV' (hA2 V w hV)]

end J
end PadicSections

end
