import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzCongruence.Main
namespace ArtinAllFields.Tr
open CategoryTheory IsLocalRing HomologicalComplex

variable {W R : Type} [CommRing W] [CommRing R] {C : ChainComplex (ModuleCat.{0} W) ℕ}

structure IsTrunc (φ : W →+* R) (π : W) (j : ℕ) : Prop where
  irreducible : Irreducible π
  pos : 0 < j
  surjective : Function.Surjective φ
  ker : RingHom.ker φ = Ideal.span {π ^ j}

variable [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] [∀ i, Module.Free W (C.X i)]
  {φ : W →+* R} {π : W} {j : ℕ}

theorem IsTrunc.finiteCoh (hφ : IsTrunc φ π j) (hb : ∃ d, ∀ i, d ≤ i → Subsingleton ((coh W i).obj (.op C)))
    (h : ∀ i, Module.Finite R (((red φ).obj C).homology i)) : FiniteCoh C :=
  ArtinAllFieldsProofs.LefschetzTraceCongruence.finiteCoh_of hφ.irreducible hφ.pos hφ.surjective hφ.ker hb h

theorem IsTrunc.finite (hφ : IsTrunc φ π j) (h : FiniteCoh C) (i : ℕ) : Module.Finite R (((red φ).obj C).homology i) :=
  ArtinAllFieldsProofs.LefschetzTraceCongruence.finite_of hφ.irreducible hφ.surjective hφ.ker h i

theorem IsTrunc.pow_dvd_lef_of_nilpotent (hφ : IsTrunc φ π j) (h : FiniteCoh C) (u : C ⟶ C) {k e : ℕ} (hj : k * e ≤ j)
    (hu : ∀ i, (homologyMap ((red φ).map u) i).hom ^ e = 0) : π ^ k ∣ lefschetzNumber u :=
  ArtinAllFieldsProofs.LefschetzTraceCongruence.pow_dvd_lefschetz_of_nilpotent hφ.irreducible hφ.pos hφ.surjective hφ.ker h u hj hu

theorem IsTrunc.lef_eq_trace_of_single_degree (hφ : IsTrunc φ π j) (h : FiniteCoh C) {d : ℕ} (hd : ∀ i, i ≠ d → Subsingleton (((red φ).obj C).homology i))
    (u : C ⟶ C) : φ (lefschetzNumber u) = (-1) ^ d * LinearMap.trace R _ (homologyMap ((red φ).map u) d).hom :=
  ArtinAllFieldsProofs.LefschetzTraceCongruence.map_lefschetz_of_single_degree hφ.irreducible hφ.pos hφ.surjective hφ.ker h hd u

end ArtinAllFields.Tr
