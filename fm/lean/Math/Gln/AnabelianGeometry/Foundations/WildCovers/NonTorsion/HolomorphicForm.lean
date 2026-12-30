import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages

universe u

namespace PadicSections
namespace Y

open B

def RiemannRochSerreDualityFormsAlgClosed : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] (g : ℤ), IsAlgClosed k → IsFunField k F →
    IsGenus k F g → RiemannRochSerreDualityForForms k F g

def BasePointHypothesesReduction : Prop :=
  ∀ (K' FZ : Type u) [Field K'] [Field FZ] [Algebra K' FZ] (zs : HPlace K' FZ)
    (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q]) (m : ℕ) (f : FZ) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    BaseCurveData K' FZ zs q ι m f D Fb G g → ∀ (hR : G.DegreeOnePlaceReductionUnique) (hz : zs.deg = 1),
      IsFunField (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb ∧
      IsGenus (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb g ∧
      G.redDiv2 hR D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb ∧
      G.redDiv2 hR D (G.redPt2 hR zs hz) = 0

def IntegralFormLift : Prop :=
  ∀ (K' FZ : Type u) [Field K'] [Field FZ] [Algebra K' FZ] (zs : HPlace K' FZ)
    (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q]) (m : ℕ) (f : FZ) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    BaseCurveData K' FZ zs q ι m f D Fb G g → ∀ (hR : G.DegreeOnePlaceReductionUnique) (j : ℤ), (j = 1 ∨ j = -1) →
      ∀ ωb ∈ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb
          (j • G.redDiv2 hR D),
        ∃ et ∈ PadicSections.O.BoundedPoleForms K' FZ (j • D), G.FormRedTo et ωb

def SubOneIsUniformizer : Prop :=
  ∀ (K' FZ : Type u) [Field K'] [Field FZ] [Algebra K' FZ] (zs : HPlace K' FZ)
    (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q]) (m : ℕ) (f : FZ) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    BaseCurveData K' FZ zs q ι m f D Fb G g → IsUnif zs (f - 1)

def IntegralFormExpansionAtBase : Prop :=
  ∀ (K' FZ : Type u) [Field K'] [Field FZ] [Algebra K' FZ] (zs : HPlace K' FZ)
    (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q]) (m : ℕ) (f : FZ) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    BaseCurveData K' FZ zs q ι m f D Fb G g → ∀ (hR : G.DegreeOnePlaceReductionUnique) (hz : zs.deg = 1) (j : ℤ)
      (ωb : KaehlerDifferential (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb)
      (et : KaehlerDifferential K' FZ), et ∈ PadicSections.O.BoundedPoleForms K' FZ (j • D) → G.FormRedTo et ωb →
      ωb ∉ PadicSections.O.BoundedPoleForms (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb
        (j • G.redDiv2 hR D - Finsupp.single (G.redPt2 hR zs hz) 1) →
      ∀ ψ : FZ →ₐ[K'] LaurentSeries K', V.IsLaurentExpansionAt zs (f - 1) ψ →
        ∃ (a : FZ) (h : PowerSeries (PadicComplexInt q)), et = a • PadicSections.O.dd (k := K') (f - 1) ∧
          IsUnit (PowerSeries.constantCoeff h) ∧
          ∀ i : ℤ, ι ((ψ a).coeff i) =
            if 0 ≤ i then ((PowerSeries.coeff (Int.toNat i) h : PadicComplexInt q) : ℂ_[q]) else 0

def HolomorphicFormOnCover : Prop :=
  ∀ (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
    ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 → ∀ c₀ : K', c₀ ^ (q ^ m) = 1 →
      V.IsValueAtPlace Q y c₀ → ∀ φ : FY →ₐ[K'] LaurentSeries K',
      V.IsLaurentExpansionAt Q (algebraMap K' FY c₀⁻¹ * y - 1) φ →
      ∀ ψ : FZ →ₐ[K'] LaurentSeries K', V.IsLaurentExpansionAt zs (f - 1) ψ →
      ∀ (j : ℤ), (j = 1 ∨ j = -1) → ∀ (et : KaehlerDifferential K' FZ) (a : FZ)
        (h : PowerSeries (PadicComplexInt q)), et ∈ PadicSections.O.BoundedPoleForms K' FZ (j • D) →
        et = a • PadicSections.O.dd (k := K') (f - 1) → IsUnit (PowerSeries.constantCoeff h) →
        (∀ i : ℤ, ι ((ψ a).coeff i) =
          if 0 ≤ i then ((PowerSeries.coeff (Int.toNat i) h : PadicComplexInt q) : ℂ_[q]) else 0) →
        ∃ (h' : PowerSeries (PadicComplexInt q)) (gth : FY),
          IsUnit (PowerSeries.constantCoeff h') ∧
          PadicSections.O.FormIn 0 (gth • PadicSections.O.dd (k := K') (algebraMap K' FY c₀⁻¹ * y - 1)) ∧
          IsExpansionWithPoleBound ι φ gth 0 (OneAddXSignPow j * h'.subst ((1 + PowerSeries.X) ^ (q ^ m) - 1) *
            (((q ^ m : ℕ) : PowerSeries (PadicComplexInt q)) * (1 + PowerSeries.X) ^ (q ^ m - 1)))

theorem holomorphicFormExpansion_of_formOnCover (hRR : RiemannRochSerreDualityFormsAlgClosed.{u}) (hBP : BasePointFormExists.{u}) (hIn : BasePointHypothesesReduction.{u})
    (hL : IntegralFormLift.{u}) (hU : SubOneIsUniformizer.{u}) (hEx : PlaceExpansionExists.{u})
    (hZ : IntegralFormExpansionAtBase.{u}) (hY : HolomorphicFormOnCover.{u}) : HolomorphicFormExpansion.{u} := by
  intro K' FZ FY _ _ _ _ _ _ τ' zs q _ ι m ζ f y D Fb _ _ G g hS Q hQ c₀ hc₀n hc₀ φ hφ
  have hS' := hS
  obtain ⟨hZs, -⟩ := hS'
  have hZs' := hZs
  obtain ⟨hac, -, hfunZ, -, -, -, hacb, hnh, -, -, hg2, -, -, -, -, hR, hz, hnp, -⟩ := hZs'
  obtain ⟨hfunb, hgenb, hdiv0, hzero⟩ := hIn K' FZ zs q ι m f D Fb G g hZs hR hz
  have := hacb
  obtain ⟨j, hj, ωb, hωb, hωz⟩ := hBP _ Fb g hfunb hgenb hg2 (hRR _ Fb g hacb hfunb hgenb) hnh
    (G.redDiv2 hR D) hdiv0 hnp (G.redPt2 hR zs hz) hzero
  obtain ⟨et, het, hred⟩ := hL K' FZ zs q ι m f D Fb G g hZs hR j hj ωb hωb
  obtain ⟨ψ, hψ⟩ := hEx K' FZ hac hfunZ zs (f - 1) (hU K' FZ zs q ι m f D Fb G g hZs)
  obtain ⟨a, h, hea, hh0, hψa⟩ := hZ K' FZ zs q ι m f D Fb G g hZs hR hz j ωb et het hred hωz ψ hψ
  obtain ⟨h', gth, hh', hform, hser⟩ :=
    hY K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ c₀ hc₀n hc₀ φ hφ ψ hψ j hj et a h het hea hh0 hψa
  exact ⟨j, h', gth, hj, hh', hform, hser⟩

end Y
end PadicSections
