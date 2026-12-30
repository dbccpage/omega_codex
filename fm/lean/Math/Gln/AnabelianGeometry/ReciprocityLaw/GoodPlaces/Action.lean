import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Generic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open Matrix Filter Topology Layers.Classes

variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {ℓ : ℕ} [Fact ℓ.Prime]

theorem Nondegenerate.filling (h : X.Nondegenerate ℓ) {X' : Extension Y.L} (F : Y.Filling X') :
    X'.Nondegenerate ℓ := fun _ V => h _ (Weights.Filling.pullbackLayer F V)

namespace Level.Layer
variable (V : Y.Layer ℓ)

theorem matrix_eq_of_cls {A B : Matrix (Fin V.N) (Fin V.N) ℚ_[ℓ]}
    (h : ∀ x ∈ Y.geom, A *ᵥ V.cls x = B *ᵥ V.cls x) : A = B :=
  toLin'.injective (linearMap_ext_cls V h)

theorem exists_extendsTo (hX : X.IsHyperbolic) (hY : Y.geom.Normal) : ∃ ρ, V.ExtendsTo ρ := by
  have (e : X.E) : ∃ A : Matrix _ _ _, ∀ x ∈ Y.geom, V.cls (e * x * e⁻¹) = A *ᵥ V.cls x := by
    obtain ⟨g, hg⟩ := V.exists_linearMap hX (fun x => V.cls (e * x * e⁻¹))
      (V.continuousOn_cls.comp (by fun_prop) fun x hx => hY.conj_mem x hx e)
      (fun x hx y hy => by rw [← V.cls_mul (hY.conj_mem x hx e) (hY.conj_mem y hy e), conj_mul])
      fun x _ hx => V.cls_of_cuspidal (hX.conj_mem e x hx)
    exact ⟨LinearMap.toMatrix' g, by simpa using hg⟩
  choose A hA using this
  let ρ : X.E →* GL (Fin V.N) ℚ_[ℓ] := MonoidHom.toHomUnits
    { toFun := A
      map_one' := V.matrix_eq_of_cls fun x hx => by simp [← hA 1 x hx]
      map_mul' a b := V.matrix_eq_of_cls fun x hx => by
        rw [← mulVec_mulVec, ← hA _ x hx, ← hA _ x hx, ← hA _ _ (hY.conj_mem x hx b)]
        simp [mul_assoc] }
  refine ⟨⟨ρ, continuous_of_continuousAt_one ρ (ContinuousOn.continuousAt ?_ Y.R.mem_nhds_one)⟩, hA⟩
  exact continuousOn_iff_continuous_domRestrict.2
    (((map_continuous V.ρ).comp Y.continuous_proj).congr fun r =>
      Units.ext (V.matrix_eq_of_cls fun x hx => (V.cls_conj r x).symm.trans (hA r x hx)))

variable {V} {ρ : X.E →ₜ* GL (Fin V.N) ℚ_[ℓ]} (h : V.ExtendsTo ρ)
include h

theorem ExtendsTo.apply_coe (r : Y.R) : ρ r = V.ρ (Y.proj r) :=
  Units.ext (V.matrix_eq_of_cls fun x hx => (h r x hx).symm.trans (V.cls_conj r x))

theorem ExtendsTo.eq_one {x : X.E} (hx : x ∈ Y.geom) : ρ x = 1 := by
  rw [h.apply_coe ⟨x, hx.1⟩, Y.proj.mem_ker.1 ((Y.mem_ker_proj _).2 hx.2), map_one]

theorem ExtendsTo.eventually_eq_one : ∀ᶠ e in 𝓝 1, e ∈ X.Δ → ρ e = 1 :=
  eventually_of_mem Y.R.mem_nhds_one fun _ hR hΔ => h.eq_one ⟨hR, hΔ⟩

theorem ExtendsTo.exists_rootPart_iff (W : Submodule ℚ_[ℓ] (Fin V.N → ℚ_[ℓ])) :
    (∃ e, rootPart (ρ e).val = W) ↔ ∃ σ, rootPart (V.ρ σ).val = W := by
  obtain ⟨n, hn, pow⟩ := GoodPlaces.exists_forall_pow (p := (· ∈ Y.R)) Y.R.mem_nhds_one
  simp only [Y.surjective.exists, ← h.apply_coe]
  exact ⟨fun ⟨e, he⟩ => ⟨⟨_, pow e⟩, (GoodPlaces.rootPart_map_pow ρ e hn).trans he⟩,
    fun ⟨r, hr⟩ => ⟨r, hr⟩⟩

end Level.Layer
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
