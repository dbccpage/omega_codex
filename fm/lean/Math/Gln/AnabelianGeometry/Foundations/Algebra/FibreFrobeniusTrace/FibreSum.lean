import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.TraceMatrix
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.FixedPointTrace

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsFib3

open Polynomial FibPtsFib FibPtsFib2

variable {A0 R : Type} [CommRing A0] [CommRing R] (η : A0 →+* R) (F : A0[X])

theorem fib_finsum [IsLocalRing R] [Finite R] (hF : F.Monic)
    (σ : AdjoinRoot F →+* AdjoinRoot F)
    (hσ : ∀ c, fibreSpecialization η F (σ (AdjoinRoot.of F c)) = fibreSpecialization η F (AdjoinRoot.of F c))
    (y0 : A0) (hcl : ∀ a, a ∈ Subring.closure (Set.range σ ∪ {AdjoinRoot.of F y0}))
    (d : ℕ) (hd : F.natDegree = d) (b : AdjoinRoot F) (M : Fin d → Fin d → A0)
    (hM : ∀ l : Fin d, b * AdjoinRoot.root F ^ (l : ℕ) =
      ∑ j, AdjoinRoot.of F (M j l) * σ (AdjoinRoot.root F ^ (j : ℕ)))
    (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f)
    (hmax : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (hcard : Nat.card (IsLocalRing.ResidueField R) = (p ^ f) ^ 2)
    (hc : ∃ c, σ (AdjoinRoot.root F) - AdjoinRoot.root F ^ (p ^ f) = (p : AdjoinRoot F) * c)
    (hder : IsUnit (aeval (AdjoinRoot.root F) (derivative F))) :
    ∃ φ : AdjoinRoot (F.map η) ≃ₐ[R] AdjoinRoot (F.map η),
      (∀ a, φ (fibreSpecialization η F a) = fibreSpecialization η F (σ a)) ∧
      IsUnit (aeval (AdjoinRoot.root (F.map η)) (derivative (F.map η))) ∧
      (∃ c, φ (AdjoinRoot.root (F.map η)) - AdjoinRoot.root (F.map η) ^ (p ^ f) =
        (p : AdjoinRoot (F.map η)) * c) ∧
      ∑ l, η (M l l) = ∑ᶠ x ∈ {x : AdjoinRoot (F.map η) →ₐ[R] R | x.comp φ.toAlgHom = x},
        x (fibreSpecialization η F b) := by
  subst hd
  have hbij := phi_bij η F σ hσ hF y0 ⟨η y0, fibreSpecialization_of _ _ _⟩ hcl
  let φ := AlgEquiv.ofBijective (phi η F σ hσ) hbij
  have he : ∀ a, φ (fibreSpecialization η F a) = fibreSpecialization η F (σ a) := phi_pi _ _ _ hσ
  have hu := deriv_unit η F hder
  have hc2 := phi_cong η F σ hσ (p ^ f) p hc
  refine ⟨φ, he, hu, hc2, ?_⟩
  rw [← trace_eq η F σ hF φ he b M hM]
  exact FixedPointTrace.fixedPointFibreTrace_holds R p f 2 hp hf (by norm_num) hmax hcard
    (F.map η) (hF.map η) hu φ hc2 (fibreSpecialization η F b)

end FibPtsFib3
end G
end PadicSections
