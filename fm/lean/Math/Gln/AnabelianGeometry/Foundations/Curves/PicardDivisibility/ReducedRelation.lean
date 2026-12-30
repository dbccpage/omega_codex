import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PlaceOver

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem mapDomain_mem_principal_constantExtension (huL : ∀ V : B.HPlace k L, ∃ t : L, B.IsUnif V t)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    (hdF : ∀ a : F, a ≠ 0 → ∃ D : B.HDiv κ F, B.IsDivOf κ F a D)
    (up : B.HPlace k L → B.HPlace κ F)
    (hdiv : ∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f))
    {D : B.HDiv k L} (hD : D ∈ B.Prin k L) : (Finsupp.mapDomain up D : B.HDiv κ F) ∈ B.Prin κ F := by
  obtain ⟨f, hf0, hfD⟩ := hD
  have hD' : D = dvF k f := isDivOf_unique_of_exists_unif₂ huL hfD (isDivOf_principalDivisor hdL hf0)
  have hf0' : algebraMap L F f ≠ 0 := (map_ne_zero _).2 hf0
  refine ⟨algebraMap L F f, hf0', ?_⟩
  rw [hD', ← hdiv f hf0]
  exact isDivOf_principalDivisor hdF hf0'

theorem reduce_lift_sub_constant_relation {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (huF : ∀ V : B.HPlace κ F, ∃ t : F, B.IsUnif V t)
    (hdF : ∀ a : F, a ≠ 0 → ∃ D : B.HDiv κ F, B.IsDivOf κ F a D)
    (huL : ∀ V : B.HPlace k L, ∃ t : L, B.IsUnif V t)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    (up : B.HPlace k L → B.HPlace κ F) (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1)
    (hdiv : ∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f))
    (n g m r : ℕ) (v : Fin m → B.HPlace κ F) (u' : Fin r → B.HPlace k L) (x0 : B.HPlace k L)
    (h : n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) -
      ((∑ i, Finsupp.single (up (u' i)) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) ∈ B.Prin κ F) :
    n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - ∑ i, Finsupp.single (up (rp (v i))) (1 : ℤ)) ∈
      B.Prin κ F := by
  have hrp : ∀ y, rp (up y) = y := fun y => reduction_place_eq_of_liesOver hRd huL hdL _ _ (hup y)
  have h1 := reduction_mem_principal hRd huF hdF hdL h
  have h2 := mapDomain_mem_principal_constantExtension huL hdL hdF up hdiv h1
  simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, hrp] at h2
  have h3 := sub_mem h h2
  convert h3 using 1
  simp only [smul_sub]
  abel

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
