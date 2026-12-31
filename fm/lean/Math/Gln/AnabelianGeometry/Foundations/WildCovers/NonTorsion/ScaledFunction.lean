import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages

universe u

namespace PadicSections
namespace Y

open B

def RootOfUnityPadicIntegral : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (z : ℂ_[q]) (n : ℕ), 1 ≤ n → z ^ n = 1 →
    ∃ u : PadicComplexInt q, (u : ℂ_[q]) = z

def NonunitChoiceForRootOfUnity : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (π' w₁ : PadicComplexInt q) (m : ℕ), π' ≠ 0 → ¬ IsUnit π' →
    w₁ ≠ 0 → (1 + w₁) ^ (q ^ m) = 1 →
    ∃ π : PadicComplexInt q, π ≠ 0 ∧ ¬ IsUnit π ∧ π' ∈ Ideal.span {π} ∧ w₁ ∈ Ideal.span {π} ∧
      ((q ^ m : ℕ) : PadicComplexInt q) ∈ Ideal.span {π} ∧
      ∃ j : ℕ, π ^ j ∈ Ideal.span {((q ^ m : ℕ) : PadicComplexInt q)}

def ScaledFunctionIntegralExpansion : Prop :=
  ∀ (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
    ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 → ∀ c₀ : K', c₀ ^ (q ^ m) = 1 →
      V.IsValueAtPlace Q y c₀ → ∀ φ : FY →ₐ[K'] LaurentSeries K',
      V.IsLaurentExpansionAt Q (algebraMap K' FY c₀⁻¹ * y - 1) φ →
      ∀ (N : ℕ) (k : FY), 1 ≤ N →
        IsDivOf K' FY k (N • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1)) →
        ∃ (c : K') (π' : PadicComplexInt q) (K : PowerSeries (PadicComplexInt q)),
          c ≠ 0 ∧ π' ≠ 0 ∧ ¬ IsUnit π' ∧
          (∀ i : ℕ, PowerSeries.coeff i (K - PowerSeries.X ^ N) ∈ Ideal.span {π'}) ∧
          IsExpansionWithPoleBound ι φ (algebraMap K' FY c * k) N K

def ScaledFunctionZeroAtTranslate : Prop :=
  ∀ (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
    ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 → ∀ c₀ : K', c₀ ^ (q ^ m) = 1 →
      V.IsValueAtPlace Q y c₀ → ∀ φ : FY →ₐ[K'] LaurentSeries K',
      V.IsLaurentExpansionAt Q (algebraMap K' FY c₀⁻¹ * y - 1) φ →
      ∀ (N : ℕ) (k : FY), 1 ≤ N →
        IsDivOf K' FY k (N • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1)) →
        ∀ (c : K') (K : PowerSeries (PadicComplexInt q)) (w₁ : PadicComplexInt q),
          IsExpansionWithPoleBound ι φ (algebraMap K' FY c * k) N K → ((1 + w₁ : PadicComplexInt q) : ℂ_[q]) = ι ζ⁻¹ →
          ∃ ep : PowerSeries (PadicComplexInt q), K = (PowerSeries.X - PowerSeries.C w₁) ^ N * ep

theorem scaledFunctionExpansion_of_integral_of_zero (hR : RootOfUnityPadicIntegral) (hP : NonunitChoiceForRootOfUnity) (hI : ScaledFunctionIntegralExpansion.{u})
    (hZ : ScaledFunctionZeroAtTranslate.{u}) : ScaledFunctionExpansion.{u} := by
  intro K' FZ FY _ _ _ _ _ _ τ' zs q _ ι m ζ f y D Fb _ _ G g hS Q hQ c₀ hc₀n hc₀ φ hφ N k hN hk
  have hS' := hS
  obtain ⟨⟨-, -, -, hm1, -⟩, ⟨-, -, hζn, hζ0, -⟩⟩ := hS'
  obtain ⟨c, π', K, hc, hπ'0, hπ'u, hKπ', hKser⟩ :=
    hI K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ c₀ hc₀n hc₀ φ hφ N k hN hk
  have hn1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
  have hzn : (ι ζ⁻¹) ^ (q ^ m) = 1 := by rw [← map_pow, inv_pow, hζn, inv_one, map_one]
  obtain ⟨u, hu⟩ := hR q (ι ζ⁻¹) (q ^ m) hn1 hzn
  have hw : ((1 + (u - 1) : PadicComplexInt q) : ℂ_[q]) = ι ζ⁻¹ := by
    rw [add_sub_cancel]; exact hu
  obtain ⟨ep, hep⟩ := hZ K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ c₀ hc₀n hc₀ φ hφ N k hN hk
    c K (u - 1) hKser hw
  have hζ1 : ζ⁻¹ ≠ 1 := fun h1 => hζ0 (inv_eq_one.mp h1)
  have hw0 : u - 1 ≠ 0 := by
    intro h0
    apply hζ1
    apply ι.injective
    rw [← hu, sub_eq_zero.mp h0, map_one]
    rfl
  have hpow : (1 + (u - 1)) ^ (q ^ m) = 1 := by
    rw [add_sub_cancel]
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hu, hzn]
    rfl
  obtain ⟨π, hπ0, hπu, hπ'π, hwπ, hnπ, hπn⟩ := hP q π' (u - 1) m hπ'0 hπ'u hw0 hpow
  refine ⟨c, π, u - 1, K, ep, hc, hπ0, hπu, hnπ, hπn, hwπ, hw, hep, fun i => ?_, hKser⟩
  exact (Ideal.span_singleton_le_span_singleton.mpr (Ideal.mem_span_singleton.mp hπ'π)) (hKπ' i)

end Y
end PadicSections
