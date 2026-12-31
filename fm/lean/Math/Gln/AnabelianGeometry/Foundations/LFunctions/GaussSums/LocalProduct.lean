import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.GaussSumProduct
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.LocalForms

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def localResidueGaussSum (ψ : AddChar ka (PadicAlgCl l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (v : B.HPlace ka K) : PadicAlgCl l :=
  ∑ᶠ r : (PlaceResidueField ka K v)ˣ, (ch (localUnitIdeleOfResidue v r) : PadicAlgCl l) *
    ψ (weilDifferentialLocalForm om pi K0 v (resLift v (r : PlaceResidueField ka K v)))

theorem heckeGaussSum_eq_prod_localResidueGaussSum (ψ : AddChar ka (PadicAlgCl l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K) (hfin : ∀ v : B.HPlace ka K, Finite (PlaceResidueField ka K v))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (f : Finset (B.HPlace ka K)) :
    HeckeGaussSum₂ ψ om pi K0 ch f = (ch (piE pi (-K0 - fD f)) : PadicAlgCl l) * ∏ v ∈ f, localResidueGaussSum ψ om pi K0 ch v := by
  letI : ∀ v : B.HPlace ka K, Fintype (PlaceResidueField ka K v)ˣ := fun v =>
    haveI := hfin v; Fintype.ofFinite _
  unfold HeckeGaussSum₂
  rw [finsum_eq_sum_of_fintype]
  have hterm : ∀ u : (∀ w : f, (PlaceResidueField ka K w.1)ˣ),
      (ch (piE pi (-K0 - fD f) * residueLiftIdele f u) : PadicAlgCl l) *
          ψ (om (onF f (piE pi (-K0 - fD f) * residueLiftIdele f u))) =
        (ch (piE pi (-K0 - fD f)) : PadicAlgCl l) *
          ∏ w : f, ((ch (localUnitIdeleOfResidue w.1 (u w)) : PadicAlgCl l) *
            ψ (weilDifferentialLocalForm om pi K0 w.1 (resLift w.1 (u w : PlaceResidueField ka K w.1)))) := by
    intro u
    rw [mul_residueLiftIdele_eq_sum_update, map_sum, addChar_map_finset_sum_padicAlgCl, map_mul, Units.val_mul, residueLiftIdele_eq_prod, map_prod,
      Units.coe_prod, Finset.prod_mul_distrib]
    simp only [weilDifferentialLocalForm]
    ring
  rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum]
  congr 1
  rw [← Finset.prod_coe_sort f]
  have hS : ∀ w : f, localResidueGaussSum ψ om pi K0 ch w.1 = ∑ r : (PlaceResidueField ka K w.1)ˣ,
      ((ch (localUnitIdeleOfResidue w.1 r) : PadicAlgCl l) *
        ψ (weilDifferentialLocalForm om pi K0 w.1 (resLift w.1 (r : PlaceResidueField ka K w.1)))) := fun w =>
    finsum_eq_sum_of_fintype _
  rw [Finset.prod_congr rfl (fun w _ => hS w)]
  exact (Fintype.prod_sum (κ := fun w : f => (PlaceResidueField ka K w.1)ˣ) (fun w r =>
    (ch (localUnitIdeleOfResidue w.1 r) : PadicAlgCl l) *
      ψ (weilDifferentialLocalForm om pi K0 w.1 (resLift w.1 (r : PlaceResidueField ka K w.1))))).symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
