import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ReducedRelation
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def constantMultipleClassForcesConstant : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (up : B.HPlace k L → B.HPlace κ F),
  (∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) →
  (∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f)) →
  ∀ (n g m r : ℕ) (v : Fin m → B.HPlace κ F) (u' : Fin r → B.HPlace k L) (x0 : B.HPlace k L),
  (n : k) ≠ 0 → Function.Injective v →
  Module.finrank κ (B.LSp (∑ i, Finsupp.single (v i) (1 : ℤ))) = 1 →
  n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) -
    ((∑ i, Finsupp.single (up (u' i)) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) ∈ B.Prin κ F →
  ∀ i, ∃ y : B.HPlace k L, v i = up y

theorem constantMultipleClassForcesConstant_of (hLV : PicardDivisibilityPointCriterion) : constantMultipleClassForcesConstant := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex up hup hdiv n g m r v u' x0 hn hv hh0 hrel
  obtain ⟨-, huL, hdL, -, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨-, huF, hdF, -, -, -, -⟩ := PadicSections.V.CBaseT_base κ F hF
  obtain ⟨w, u, rd, rp, hRd, hE, hT⟩ := existsGoodReductionDivisorPoints_holds k L κ F hL hF htr hcomp htop hex
    (∑ i, Finsupp.single (v i) (1 : ℤ)) (Finset.univ.image v)
  have hinj : Function.Injective (fun i : Fin m => rp (v i)) := by
    intro i j hij
    apply hv
    exact hT (by simp) (by simp) hij
  have hE' : Module.finrank k (B.LSp (∑ i : Fin m, Finsupp.single (rp (v i)) (1 : ℤ) : B.HDiv k L)) = 1 := by
    have hmd : (Finsupp.mapDomain rp (∑ i, Finsupp.single (v i) (1 : ℤ)) : B.HDiv k L) =
        ∑ i, Finsupp.single (rp (v i)) (1 : ℤ) := by
      rw [Finsupp.mapDomain_finsetSum]
      exact Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_single
    rw [← hmd, hE, hh0]
  have hsub := reduce_lift_sub_constant_relation hRd huF hdF huL hdL up hup hdiv n g m r v u' x0 hrel
  have := hLV k L κ F hL hF htr hcomp htop hex w u rd rp up m n v hRd hn hup hdiv hinj hE' hsub
  exact fun i => ⟨rp (v i), this i⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
