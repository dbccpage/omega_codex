import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.LocalData

universe u

namespace PadicSections
namespace Y

open B

theorem principalMultipleLocalData_of_curveAndCoverData (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ)
    (hS : CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g)
    (hVY : KummerValueRootOfUnity.{u}) (hEx : PlaceExpansionExists.{u}) (hTh : HolomorphicFormExpansion.{u}) (hK : ScaledFunctionExpansion.{u})
    (hRes : ResidueTheoremOnExpansion.{u}) (hPole : FormPolesAtSinglePlace.{u}) (hSA : ExpansionPowerProduct.{u})
    (hE : BinomialUnitSeriesValue.{0}) (hCC : PadicComplexIntAdicComplete) : PrincipalMultipleLocalData.{u, 0} K' FZ FY τ' zs := by
  intro Q hQ N hN hmem
  obtain ⟨k, -, hk⟩ := hmem
  have hS' := hS
  obtain ⟨⟨hac, hcz, -, hm1, -⟩, ⟨hfunY, -, hζn, hζ0, -⟩⟩ := hS'
  obtain ⟨c₀, hc₀n, hc₀, hunif⟩ := hVY K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ
  obtain ⟨φ, hφ⟩ := hEx K' FY hac hfunY Q _ hunif
  obtain ⟨ε, h, gth, hε, hh0, hform, hthser⟩ :=
    hTh K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ c₀ hc₀n hc₀ φ hφ
  obtain ⟨c, π, w₁, K, ep, -, hπ0, hπu, hnπ, hπn, hw₁, hw₁ζ, hKdef, hKπ, hKser⟩ :=
    hK K' FZ FY τ' zs q ι m ζ f y D Fb G g hS Q hQ c₀ hc₀n hc₀ φ hφ N k hN hk
  have hcpl := hCC q π hπ0 hπu
  obtain ⟨he', he0, hval⟩ := hE (PadicComplexInt q) π w₁ ε hε
  have hζ1 : ζ⁻¹ ≠ 1 := fun h1 => hζ0 (inv_eq_one.mp h1)
  have hw0 : w₁ ≠ 0 := by
    rintro rfl
    apply hζ1
    apply ι.injective
    rw [← hw₁ζ, map_one]
    simp
  obtain ⟨eζ, heζ, heζ1⟩ := hval hcpl hw₁ hw0
  have hpow : (1 + w₁) ^ (q ^ m) = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hw₁ζ, ← map_pow, inv_pow, hζn, inv_one, map_one]
    rfl
  refine ⟨⟨PadicComplexInt q⟩, π, (ε : PadicComplexInt q), w₁, eζ, q ^ m, N, OneAddXSignPow ε, h, K, ep,
    hπu, hcpl, ?_, Nat.one_le_pow _ _ (Fact.out : q.Prime).pos, hnπ, hπn, hw₁, hpow, he', he0,
    heζ, heζ1, hh0, hN, hKdef, hKπ, ?_⟩
  · rcases hε with rfl | rfl <;> norm_num
  · intro a ha
    have hser := hSA K' FY q ι φ (algebraMap K' FY c * k) gth N a K _ hKser hthser
    have hform' := hPole K' FY Q (HPlace.push τ' Q) _ k gth c N a hk hform
    have hres0 := hRes K' FY hac hcz hfunY Q _ φ hφ _ (a * N) hform'
    have h1 := hser (-1)
    have hle : -((a * N : ℕ) : ℤ) ≤ -1 := by
      have : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    rw [hres0, map_zero, if_pos hle] at h1
    have ht : Int.toNat (-1 + ((a * N : ℕ) : ℤ)) = a * N - 1 := by omega
    rw [ht] at h1
    exact Subtype.ext (by rw [← h1]; rfl)

end Y
end PadicSections
