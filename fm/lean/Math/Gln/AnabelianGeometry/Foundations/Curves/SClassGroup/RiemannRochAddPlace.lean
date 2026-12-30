import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finrank_riemannRoch_add_place_le (hF : IsFunField ka K) (B : HDiv ka K) (V : HPlace ka K)
    [FiniteDimensional ka (LSp B)] [FiniteDimensional ka (LSp (B + Finsupp.single V (1 : ℤ)))] :
    Module.finrank ka (LSp (B + Finsupp.single V (1 : ℤ))) ≤ Module.finrank ka (LSp B) + V.deg := by
  classical
  obtain ⟨⟨t, ht, -⟩, hd1⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  set n : ℤ := (B + Finsupp.single V (1 : ℤ) : HDiv ka K) V with hn
  have hmem : ∀ f : LSp (B + Finsupp.single V (1 : ℤ)), (f : K) * t ^ n ∈ V.ring := by
    intro f
    have h := DivisorDegreeElementary.inRiemannRoch_of_mem f.2 V t ht
    show (f : K) * t ^ n ∈ V.1
    rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀]
    calc V.1.valuation (f : K) * V.1.valuation t ^ n
        ≤ V.1.valuation t ^ (-n) * V.1.valuation t ^ n := mul_le_mul_of_nonneg_right h zero_le
      _ = 1 := by rw [← zpow_add₀ ht0]; simp
  let ι : LSp (B + Finsupp.single V (1 : ℤ)) →ₗ[ka] V.ring :=
    { toFun := fun f => ⟨(f : K) * t ^ n, hmem f⟩
      map_add' := fun f g => by ext; simp [add_mul]
      map_smul' := fun c f => by ext; simp }
  let Φ := ((V.max).comap V.ring.subtype).mkQ ∘ₗ ι
  haveI : Module.Finite ka (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold HPlace.deg at hd1; omega)
  have hker : ∀ f ∈ LinearMap.ker Φ, InL B (f : K) := by
    intro f hf W s hs
    have hfW := DivisorDegreeElementary.inRiemannRoch_of_mem f.2 W s hs
    by_cases hWV : W = V
    · rw [hWV] at hs ⊢
      rw [le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)]
      have h0 : V.1.valuation ((f : K) * t ^ n) < 1 := by
        have : Φ f = 0 := hf
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap] at this
        exact this
      have h1 := ht.2 _ h0
      rw [map_mul, map_zpow₀] at h1
      have h2 : V.1.valuation (f : K) ≤ V.1.valuation t * V.1.valuation t ^ (-n) := by
        calc V.1.valuation (f : K) = V.1.valuation (f : K) * V.1.valuation t ^ n * V.1.valuation t ^ (-n) := by
              rw [mul_assoc, ← zpow_add₀ ht0]; simp
          _ ≤ V.1.valuation t * V.1.valuation t ^ (-n) := mul_le_mul_of_nonneg_right h1 zero_le
      rw [← zpow_one_add₀ ht0] at h2
      convert h2 using 2
      simp [hn]
    · have : (B + Finsupp.single V (1 : ℤ) : HDiv ka K) W = B W := by
        simp [Ne.symm hWV]
      rw [this] at hfW; exact hfW
  let κ : LinearMap.ker Φ →ₗ[ka] LSp B :=
    { toFun := fun f => ⟨((f : LSp (B + Finsupp.single V (1 : ℤ))) : K),
        Submodule.subset_span (hker f f.2)⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hκ : Function.Injective κ := by
    intro f g h
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 : Module.finrank ka (LinearMap.range Φ) ≤ V.deg := Submodule.finrank_le _
  have h3 := LinearMap.finrank_le_finrank_of_injective hκ
  omega

end G
end PadicSections
