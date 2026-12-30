import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.FiniteIndexPushforward
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinSoluble.Iwasawa ArtinSoluble.Iwasawa.Kernel
namespace ArtinGaloisProofs.TowerImagePushforward

variable {p : ℕ} {A B G K : Type} [CommRing A] [CommRing B] [CommGroup G] [TopologicalSpace G]
  [CommGroup K] [TopologicalSpace K]

theorem integral_push [IsFiniteZpModule p G] [IsFiniteZpModule p K] (q : G →ₜ* K) (y : Iwasawa A G) (φ : LocallyConstant K ℤ) :
    integral (push A q y) φ = integral y (φ.comap ⟨q, map_continuous q⟩) := by
  obtain ⟨U, hU⟩ := Integral.exists_inv φ
  have hU' : Integral.Inv (U.comap q.toMonoidHom q.continuous) (φ.comap ⟨q, map_continuous q⟩) := by
    intro a b e
    have e' : ((q a : K) : K ⧸ U.toSubgroup) = q b := by
      rw [QuotientGroup.eq] at e ⊢
      simpa using e
    simpa using hU (q a) (q b) e'
  rw [integral_eq hU, integral_eq hU', proj_push q _ U (mem_of_mem_comap q U)]
  induction proj (U.comap q.toMonoidHom q.continuous) y using Level.induction with
  | single g a => rw [levelMap_single, Integral.lev_single hU, Integral.lev_single hU']; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem push_surjective [IsFiniteZpModule p G] [IsFiniteZpModule p K] (q : G →ₜ* K) (hq : Function.Surjective q) :
    Function.Surjective (push A q) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_continuous_section q hq
  intro x
  obtain ⟨y, hy⟩ := (integral_bijective (B := A) (G := G)).2
    ((integral x).comp (LocallyConstant.comapAddMonoidHom s))
  refine ⟨y, (integral_bijective (B := A) (G := K)).1 (AddMonoidHom.ext fun φ => ?_)⟩
  rw [integral_push, hy, AddMonoidHom.comp_apply]
  congr 1
  ext k
  simp [hs]

theorem mapCoeff_finite [IsFiniteZpModule p G] {ι : Type} (f : A →+* B) (s : Finset ι) (gen : ι → B)
    (hs : ∀ b : B, ∃ a : ι → A, b = ∑ t ∈ s, f (a t) * gen t) : (mapCoeff G f).Finite := by
  classical
  let _ := (mapCoeff G f).toAlgebra
  refine ⟨⟨s.image (fun t => algebraMap B (Iwasawa B G) (gen t)), ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  choose a ha using fun i => hs (piEquiv B G y i)
  let μ : ι → Iwasawa A G := fun t => (piEquiv A G).symm (fun i => a i t)
  have hy : y = ∑ t ∈ s, μ t • algebraMap B (Iwasawa B G) (gen t) := by
    apply (piEquiv B G).injective
    funext i
    rw [ha i, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm (mapCoeff G f (μ t)), ← Algebra.smul_def, map_smul,
      Pi.smul_apply, smul_eq_mul, piEquiv_mapCoeff]
    simp [μ, mul_comm]
  rw [hy]
  exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht)))

theorem push_finite [IsFiniteZpModule p G] [IsFiniteZpModule p K] (ν : G →ₜ* K) (hν : ν.toMonoidHom.range.FiniteIndex) :
    (push A ν).toRingHom.Finite := by
  let N : Subgroup K := ν.toMonoidHom.range
  let ν₀ : G →ₜ* N := ⟨ν.toMonoidHom.rangeRestrict, (map_continuous ν).subtype_mk _⟩
  have hsurj : Function.Surjective ν₀ := ν.toMonoidHom.rangeRestrict_surjective
  have : IsFiniteZpModule p N := IsFiniteZpModule.of_surjective ν₀ hsurj
  have : N.FiniteIndex := hν
  have h1 := ArtinGaloisProofs.IwasawaPushforwardFinite.slices_finite (p := p) N A
  have h2 : (push A ν₀).toRingHom.Finite := RingHom.Finite.of_surjective _ (push_surjective ν₀ hsurj)
  have h3 : (push A ν).toRingHom =
      (push A (⟨N.subtype, continuous_subtype_val⟩ : N →ₜ* K)).toRingHom.comp (push A ν₀).toRingHom := by
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_push]
    rfl
  rw [h3]
  exact h1.comp h2

end ArtinGaloisProofs.TowerImagePushforward
