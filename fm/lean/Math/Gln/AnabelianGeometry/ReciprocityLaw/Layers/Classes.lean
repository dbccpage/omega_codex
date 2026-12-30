import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Matrix Extension

variable {K : Type} [Field K] {X : Extension K} {Y Y' : X.Level} {ℓ : ℕ} [Fact ℓ.Prime]
  (V : Y.Layer ℓ)

namespace Layers.Classes

theorem cls_of_mem {x : X.E} (hx : x ∈ Y.geom) :
    V.cls x = fun i => (V.basis i).1 ⟨⟨x, hx.1⟩, (Y.mem_ker_proj _).2 hx.2⟩ := by
  simp only [Level.Layer.cls, hx, ↓reduceDIte]

theorem cls_of_notMem {x : X.E} (hx : x ∉ Y.geom) : V.cls x = 0 := by
  simp only [Level.Layer.cls, hx, ↓reduceDIte]

theorem cls_coe (x : Y.proj.ker) : V.cls x.1.1 = fun i => (V.basis i).1 x :=
  cls_of_mem V ⟨x.1.2, (Y.mem_ker_proj _).1 x.2⟩

theorem apply_eq_dotProduct_cls (f : Y.H1 ℓ) (x : Y.proj.ker) :
    f.1 x = V.basis.repr f ⬝ᵥ V.cls x.1.1 := by
  conv_lhs => rw [← V.basis.sum_repr f]
  rw [cls_coe, Submodule.coe_sum, Finset.sum_apply]
  rfl

end Layers.Classes

open Layers.Classes

namespace Extension.Level.Layer

theorem cls_mul {x y : X.E} (hx : x ∈ Y.geom) (hy : y ∈ Y.geom) :
    V.cls (x * y) = V.cls x + V.cls y := by
  rw [cls_of_mem V hx, cls_of_mem V hy, cls_of_mem V (mul_mem hx hy)]
  exact funext fun i => (V.basis i).2.2.1 ⟨⟨x, hx.1⟩, _⟩ ⟨⟨y, hy.1⟩, _⟩

theorem continuousOn_cls : ContinuousOn V.cls Y.geom := by
  refine continuousOn_iff_continuous_domRestrict.2 (.congr ?_ fun x => (cls_of_mem V x.2).symm)
  exact continuous_pi fun i =>
    (V.basis i).2.1.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)

theorem cls_of_cuspidal {x : X.E} (hx : x ∈ X.cuspidal) : V.cls x = 0 := by
  by_cases h : x ∈ Y.geom
  · exact (cls_of_mem V h).trans (funext fun i => (V.basis i).2.2.2 _ hx)
  · exact cls_of_notMem V h

theorem cls_conj (r : Y.R) (x : X.E) :
    V.cls (r * x * (r : X.E)⁻¹) = (V.ρ (Y.proj r)).val *ᵥ V.cls x := by
  by_cases h : x ∈ Y.geom
  · rw [cls_of_mem V h, ← V.conj, ← cls_coe]
    rfl
  · rw [cls_of_notMem V h, mulVec_zero]
    refine cls_of_notMem V fun h' => h ⟨?_, ?_⟩
    · exact (mul_mem_cancel_left r.2).1 ((mul_mem_cancel_right (inv_mem r.2)).1 h'.1)
    · simpa using h'.2

theorem span_cls : Submodule.span ℚ_[ℓ] (V.cls '' Y.geom) = ⊤ := by
  rw [eq_top_iff, ← span_flip_eq_top_iff_linearIndependent.2
    (V.basis.linearIndependent.map' _ (Y.H1 ℓ).ker_subtype)]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1.1, ⟨x.1.2, (Y.mem_ker_proj _).1 x.2⟩, cls_coe V x⟩

theorem exists_dotProduct_cls (f : X.E → ℚ_[ℓ]) (hc : ContinuousOn f Y.geom)
    (ha : ∀ x ∈ Y.geom, ∀ y ∈ Y.geom, f (x * y) = f x + f y)
    (h0 : ∀ x ∈ Y.geom, x ∈ X.cuspidal → f x = 0) : ∃ c, ∀ x ∈ Y.geom, f x = c ⬝ᵥ V.cls x := by
  have hm (x : Y.proj.ker) : x.1.1 ∈ Y.geom := ⟨x.1.2, (Y.mem_ker_proj _).1 x.2⟩
  let g : Y.H1 ℓ := ⟨fun x => f x.1.1,
    hc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) hm,
    fun x y => ha _ (hm x) _ (hm y), fun x => h0 _ (hm x)⟩
  exact ⟨_, fun x hx => apply_eq_dotProduct_cls V g ⟨⟨x, hx.1⟩, (Y.mem_ker_proj _).2 hx.2⟩⟩

end Extension.Level.Layer

namespace Layers.Classes

theorem cls_one : V.cls 1 = 0 := by
  simpa using V.cls_mul (one_mem _) (one_mem _)

theorem cls_pow {x : X.E} (hx : x ∈ Y.geom) (n : ℕ) : V.cls (x ^ n) = n • V.cls x := by
  induction n with
  | zero => rw [pow_zero, cls_one, zero_smul]
  | succ n ih => rw [pow_succ, V.cls_mul (pow_mem hx n) hx, ih, succ_nsmul]

theorem linearMap_ext_cls {M : Type*} [AddCommGroup M] [Module ℚ_[ℓ] M]
    {f g : (Fin V.N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] M} (h : ∀ x ∈ Y.geom, f (V.cls x) = g (V.cls x)) : f = g :=
  LinearMap.ext_on V.span_cls (Set.forall_mem_image.2 h)

theorem exists_linearMap_cls (V' : Y'.Layer ℓ) (h : Y'.geom ≤ Y.geom) :
    ∃ q : (Fin V'.N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin V.N → ℚ_[ℓ], ∀ x ∈ Y'.geom, q (V'.cls x) = V.cls x := by
  choose c hc using fun i => V'.exists_dotProduct_cls (fun x => V.cls x i)
    (continuousOn_pi.1 (V.continuousOn_cls.mono h) i)
    (fun x hx y hy => congrFun (V.cls_mul (h hx) (h hy)) i)
    (fun x _ hx => congrFun (V.cls_of_cuspidal hx) i)
  exact ⟨(of c).mulVecLin, fun x hx => funext fun i => (hc i x hx).symm⟩

end Layers.Classes

namespace Extension.Level.Layer

theorem exists_surjection (V' : Y'.Layer ℓ) (h : Y'.R ≤ Y.R) :
    ∃ q : (Fin V'.N → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin V.N → ℚ_[ℓ], Function.Surjective q ∧
      (Y'.geom = Y.geom → Function.Injective q) ∧ (∀ x ∈ Y'.geom, q (V'.cls x) = V.cls x) ∧
      ∀ (r : Y'.R) v, q ((V'.ρ (Y'.proj r)).val *ᵥ v) = (V.ρ (Y.proj ⟨r, h r.2⟩)).val *ᵥ q v := by
  obtain ⟨q, hq⟩ := exists_linearMap_cls V V' fun x hx => ⟨h hx.1, hx.2⟩
  refine ⟨q, ?_, fun he => ?_, hq, fun r v => ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← V.span_cls, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, -, hxn⟩ :=
      Y'.R.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
    refine ⟨(n : ℚ_[ℓ])⁻¹ • V'.cls (x ^ n), ?_⟩
    rw [map_smul, hq _ ⟨hxn, X.Δ.pow_mem hx.2 n⟩, cls_pow V hx, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ],
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hn.ne')]
  · obtain ⟨p, hp⟩ := exists_linearMap_cls V' V he.ge
    refine LinearMap.injective_of_comp_eq_id q p (linearMap_ext_cls V' fun x hx => ?_)
    exact (congrArg p (hq x hx)).trans (hp x (he.le hx))
  · refine LinearMap.congr_fun (linearMap_ext_cls V' (f := q ∘ₗ (V'.ρ (Y'.proj r)).val.mulVecLin)
      (g := (V.ρ (Y.proj ⟨r, h r.2⟩)).val.mulVecLin ∘ₗ q) fun x hx => ?_) v
    simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [hq x hx, ← cls_conj, ← cls_conj]
    exact hq _ ⟨Y'.R.mul_mem (Y'.R.mul_mem r.2 hx.1) (Y'.R.inv_mem r.2),
      X.proj.normal_ker.conj_mem x hx.2 r⟩

theorem exists_equiv (V' : Y.Layer ℓ) : ∃ e : (Fin V.N → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Fin V'.N → ℚ_[ℓ],
    ∀ σ v, e ((V.ρ σ).val *ᵥ v) = (V'.ρ σ).val *ᵥ e v := by
  obtain ⟨q, hs, hi, -, hq⟩ := V'.exists_surjection V le_rfl
  exact ⟨.ofBijective q ⟨hi rfl, hs⟩, Y.surjective.forall.2 hq⟩

theorem charpoly_eq (V' : Y.Layer ℓ) (σ : GaloisGroup Y.L) :
    (V.ρ σ).val.charpoly = (V'.ρ σ).val.charpoly := by
  obtain ⟨e, he⟩ := V.exists_equiv V'
  have : e.conj (V.ρ σ).val.mulVecLin = (V'.ρ σ).val.mulVecLin :=
    LinearMap.ext fun v => (he σ (e.symm v)).trans (by rw [e.apply_symm_apply, mulVecLin_apply])
  rw [← charpoly_mulVecLin, ← e.charpoly_conj, this, charpoly_mulVecLin]

theorem eq_one_iff (V' : Y.Layer ℓ) (σ : GaloisGroup Y.L) : V.ρ σ = 1 ↔ V'.ρ σ = 1 := by
  obtain ⟨e, he⟩ := V.exists_equiv V'
  rw [← Units.val_eq_one, ← Units.val_eq_one, ext_iff_mulVec, ext_iff_mulVec, e.surjective.forall]
  simp only [one_mulVec, ← he, e.injective.eq_iff]

end Extension.Level.Layer

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
