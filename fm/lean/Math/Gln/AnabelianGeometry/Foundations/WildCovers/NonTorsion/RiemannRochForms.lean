import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.HolomorphicForm

namespace PadicSections
namespace Y

open B

def RiemannRochSerreDualityFormsCharZero : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℤ), IsAlgClosed k → CharZero k →
    IsFunField k F → IsGenus k F g → RiemannRochSerreDualityForForms k F g

def RiemannRochSerreDualityFormsAlgClosureFp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] (g : ℤ),
    IsAlgClosed k → CharP k p → (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) →
    IsFunField k F → IsGenus k F g → RiemannRochSerreDualityForForms k F g

def ResidueFieldAlgebraicOverFq : Prop :=
  ∀ (K' : Type) [Field K'] (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q]),
    (∀ x : K', IsAlgebraic ℤ x) →
    CharP (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) q ∧
      ∀ x : IsLocalRing.ResidueField ((PadicComplexInt q).comap ι), ∃ n : ℕ, 1 ≤ n ∧ x ^ (q ^ n) = x

theorem holomorphicFormExpansion_of_riemannRoch (hRq : RiemannRochSerreDualityFormsAlgClosureFp) (hF : ResidueFieldAlgebraicOverFq) (hBP : BasePointFormExists.{0})
    (hIn : BasePointHypothesesReduction.{0}) (hL : IntegralFormLift.{0}) (hU : SubOneIsUniformizer.{0}) (hEx : PlaceExpansionExists.{0})
    (hZ : IntegralFormExpansionAtBase.{0}) (hY : HolomorphicFormOnCover.{0}) :
    ∀ (K' FZ FY : Type) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
      [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
      (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
      (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
      (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
      (∀ x : K', IsAlgebraic ℤ x) → CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
      ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 → ∀ c₀ : K', c₀ ^ (q ^ m) = 1 →
        V.IsValueAtPlace Q y c₀ → ∀ φ : FY →ₐ[K'] LaurentSeries K',
        V.IsLaurentExpansionAt Q (algebraMap K' FY c₀⁻¹ * y - 1) φ →
        ∃ (ε : ℤ) (h : PowerSeries (PadicComplexInt q)) (gth : FY), (ε = 1 ∨ ε = -1) ∧
          IsUnit (PowerSeries.constantCoeff h) ∧
          PadicSections.O.FormIn 0 (gth • PadicSections.O.dd (k := K') (algebraMap K' FY c₀⁻¹ * y - 1)) ∧
          IsExpansionWithPoleBound ι φ gth 0 (OneAddXSignPow ε * h.subst ((1 + PowerSeries.X) ^ (q ^ m) - 1) *
            (((q ^ m : ℕ) : PowerSeries (PadicComplexInt q)) * (1 + PowerSeries.X) ^ (q ^ m - 1))) := by
  intro K' FZ FY _ _ _ _ _ _ τ' zs q _ ι m ζ f y D Fb _ _ G g halg hS Q hQ c₀ hc₀n hc₀ φ hφ
  have hS' := hS
  obtain ⟨hZs, -⟩ := hS'
  have hZs' := hZs
  obtain ⟨hac, -, hfunZ, -, -, -, hacb, hnh, -, -, hg2, -, -, -, -, hR, hz, hnp, -⟩ := hZs'
  obtain ⟨hfunb, hgenb, hdiv0, hzero⟩ := hIn K' FZ zs q ι m f D Fb G g hZs hR hz
  obtain ⟨hch, hfin⟩ := hF K' q ι halg
  have := hacb
  obtain ⟨j, hj, ωb, hωb, hωz⟩ := hBP _ Fb g hfunb hgenb hg2
    (hRq q _ Fb g hacb hch hfin hfunb hgenb) hnh (G.redDiv2 hR D) hdiv0 hnp (G.redPt2 hR zs hz) hzero
  obtain ⟨et, het, hred⟩ := hL K' FZ zs q ι m f D Fb G g hZs hR j hj ωb hωb
  obtain ⟨ψ, hψ⟩ := hEx K' FZ hac hfunZ zs (f - 1) (hU K' FZ zs q ι m f D Fb G g hZs)
  obtain ⟨a, h, hea, hh0, hψa⟩ := hZ K' FZ zs q ι m f D Fb G g hZs hR hz j ωb et het hred hωz ψ hψ
  obtain ⟨h', gth, hh', hform, hser⟩ :=
    hY K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ c₀ hc₀n hc₀ φ hφ ψ hψ j hj et a h het hea hh0 hψa
  exact ⟨j, h', gth, hj, hh', hform, hser⟩

end Y
end PadicSections
