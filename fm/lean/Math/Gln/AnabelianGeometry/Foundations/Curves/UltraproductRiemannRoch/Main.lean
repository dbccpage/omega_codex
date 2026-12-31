import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.Dimension

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

def hasBoundedDegreeUniformizers (K F : Type) [Field K] [Field F] [Algebra K F] (g : ℤ) : Prop :=
  Nonempty (B.HPlace K F) ∧ ∀ V : B.HPlace K F, ∃ t, B.IsUnif V t ∧ (functionDegree₂ K F t : ℤ) ≤ 2 * g + 1

def riemannRochElementDegreeBound (K F : Type) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ (r : ℕ) (P : Fin r → B.HPlace K F) (n : Fin r → ℤ) (f : F),
    f ∈ B.LSp (∑ j, Finsupp.single (P j) (n j)) → functionDegree₂ K F f ≤ ∑ j, (n j).natAbs

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem limit_riemannRochSpace_eq_ultraproduct {g : ℤ} (hU : ∀ i, hasBoundedDegreeUniformizers (k i) (L i) g) (hD : ∀ i, riemannRochElementDegreeBound (k i) (L i))
    (hs : Std (k := k) (L := L) g) (S : IntermediateField (UP U k) (UP U L))
    (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U)
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) (hA : A3 S pl) : A4 S pl := by
  have hne : ∀ i, Nonempty (B.HPlace (k i) (L i)) := fun i => (hU i).1
  have hu : ∀ i, ∀ q : B.HPlace (k i) (L i), ∃ t, B.IsUnif q t ∧
      functionDegree₂ (k i) (L i) t ≤ (2 * g + 1).toNat := fun i q => by
    obtain ⟨t, ht, hd⟩ := (hU i).2 q
    exact ⟨t, ht, by omega⟩
  have hfin : ∀ i, ∀ D : B.HDiv (k i) (L i), FiniteDimensional (k i) (B.LSp D) :=
    fun i D => ((hs i).2.2.1 D).1
  intro r P n
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun d hd => ?_⟩
  · obtain ⟨h, hh⟩ := ultraproduct_exists_mk_eq (U := U) (x : UP U L)
    exact ⟨h, hh, (mem_riemannRochSpace_limit_divisor hS hA hne _ hu P n x hh).1 hx⟩
  · rintro ⟨f, hf, hae⟩
    exact (mem_riemannRochSpace_limit_divisor hS hA hne _ hu P n x hf).2 hae
  · exact finrank_riemannRochSpace_limit_divisor hS hA hne _ hu hfin P n (∑ j, (n j).natAbs)
      (fun i f hf => hD i r (fun j => P j i) n f hf) d hd

theorem a4_leaf {g : ℤ} (hU : ∀ i, hasBoundedDegreeUniformizers (k i) (L i) g)
    (hD : ∀ i, riemannRochElementDegreeBound (k i) (L i)) :
    Std (k := k) (L := L) g → ∀ S : IntermediateField (UP U k) (UP U L),
      (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → ∀ pl, A3 S pl → A4 S pl :=
  fun hs S hS pl hA => limit_riemannRochSpace_eq_ultraproduct hU hD hs S hS pl hA

end UltralimitFunctionField
end G
end PadicSections
