import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField

universe u v

namespace PadicSections
namespace B
namespace UnivB

open UnivA

variable {K F : Type u} {K' F' : Type v} [Field K] [Field F] [Algebra K F]
  [Field K'] [Field F'] [Algebra K' F']
  (eK : K ≃+* K') (eF : F ≃+* F') (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c))

def pmap (V : HPlace K F) : HPlace K' F' :=
  ⟨V.1.comap eF.symm.toRingHom, fun c => by
      show eF.symm (algebraMap K' F' c) ∈ V.1
      rw [ringEquiv_symm_algebraMap eK eF h]; exact V.2.1 _,
    fun htop => V.2.2 (by
      refine eq_top_iff.2 (fun a _ => ?_)
      have ha : eF a ∈ V.1.comap eF.symm.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
      have ha' : eF.symm (eF a) ∈ V.1 := ha
      rwa [RingEquiv.symm_apply_apply] at ha')⟩

theorem mem_pmap (V : HPlace K F) (a : F') : a ∈ (pmap eK eF h V).1 ↔ eF.symm a ∈ V.1 := Iff.rfl

theorem pmap_inj : Function.Injective (pmap eK eF h) := by
  intro V W hVW
  apply Subtype.ext
  ext a
  have e := congrArg (fun P : HPlace K' F' => eF a ∈ P.1) hVW
  simp only [eq_iff_iff, mem_pmap, RingEquiv.symm_apply_apply] at e
  exact e

theorem pmap_surj : Function.Surjective (pmap eK eF h) := by
  intro W
  refine ⟨pmap eK.symm eF.symm (ringEquiv_symm_algebraMap eK eF h) W, ?_⟩
  apply Subtype.ext
  ext a
  rw [mem_pmap, mem_pmap, RingEquiv.symm_symm, RingEquiv.apply_symm_apply]

theorem vle_iff (V : HPlace K F) (a b : F') :
    (pmap eK eF h V).1.valuation a ≤ (pmap eK eF h V).1.valuation b ↔
      V.1.valuation (eF.symm a) ≤ V.1.valuation (eF.symm b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨eF.symm c, (mem_pmap eK eF h V c).1 c.2⟩, ?_⟩
    show eF.symm (c : F') * eF.symm b = eF.symm a
    rw [← hc, map_mul]
  · rintro ⟨c, hc⟩
    refine ⟨⟨eF c, (mem_pmap eK eF h V _).2 (by rw [RingEquiv.symm_apply_apply]; exact c.2)⟩, ?_⟩
    show eF (c : F) * b = a
    apply eF.symm.injective
    rw [map_mul, RingEquiv.symm_apply_apply]
    exact hc

theorem pmap_valuation_lt_one_iff (V : HPlace K F) (a : F') :
    (pmap eK eF h V).1.valuation a < 1 ↔ V.1.valuation (eF.symm a) < 1 := by
  have h1 := vle_iff eK eF h V 1 a
  simp only [map_one] at h1
  rw [← not_le, ← not_le, h1]

theorem isUnif_iff (V : HPlace K F) (t : F') :
    IsUnif (pmap eK eF h V) t ↔ IsUnif V (eF.symm t) := by
  unfold IsUnif
  rw [pmap_valuation_lt_one_iff eK eF h]
  refine and_congr Iff.rfl ⟨fun H a ha => ?_, fun H a ha => ?_⟩
  · have ha' : (pmap eK eF h V).1.valuation (eF a) < 1 := by
      rw [pmap_valuation_lt_one_iff eK eF h, RingEquiv.symm_apply_apply]; exact ha
    have := H (eF a) ha'
    rw [vle_iff eK eF h, RingEquiv.symm_apply_apply] at this
    exact this
  · rw [vle_iff eK eF h]
    exact H _ ((pmap_valuation_lt_one_iff eK eF h V a).1 ha)

def rmap (V : HPlace K F) : V.ring →ₛₗ[(eK : K →+* K')] (pmap eK eF h V).ring where
  toFun x := ⟨eF x, (mem_pmap eK eF h V _).2 (by rw [RingEquiv.symm_apply_apply]; exact x.2)⟩
  map_add' x y := Subtype.ext (map_add eF (x : F) (y : F))
  map_smul' c x := Subtype.ext (ringEquiv_map_smul_of_algebraMap_comm eK eF h c (x : F))

def rmap' (V : HPlace K F) : (pmap eK eF h V).ring →ₛₗ[(eK.symm : K' →+* K)] V.ring where
  toFun y := ⟨eF.symm y, (mem_pmap eK eF h V _).1 y.2⟩
  map_add' x y := Subtype.ext (map_add eF.symm (x : F') (y : F'))
  map_smul' c y := Subtype.ext (ringEquiv_map_smul_of_algebraMap_comm eK.symm eF.symm (ringEquiv_symm_algebraMap eK eF h) c (y : F'))

theorem rmap_le (V : HPlace K F) :
    (V.max).comap V.ring.subtype ≤
      ((pmap eK eF h V).max.comap (pmap eK eF h V).ring.subtype).comap (rmap eK eF h V) := by
  intro x hx
  have hx' : V.1.valuation (x : F) < 1 := hx
  show (pmap eK eF h V).1.valuation (eF (x : F)) < 1
  rw [pmap_valuation_lt_one_iff eK eF h, RingEquiv.symm_apply_apply]
  exact hx'

theorem rmap'_le (V : HPlace K F) :
    ((pmap eK eF h V).max.comap (pmap eK eF h V).ring.subtype) ≤
      ((V.max).comap V.ring.subtype).comap (rmap' eK eF h V) := by
  intro y hy
  have hy' : (pmap eK eF h V).1.valuation (y : F') < 1 := hy
  show V.1.valuation (eF.symm (y : F')) < 1
  exact (pmap_valuation_lt_one_iff eK eF h V _).1 hy'

noncomputable def residueFieldEquiv (V : HPlace K F) :
    (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((pmap eK eF h V).ring ⧸ (pmap eK eF h V).max.comap (pmap eK eF h V).ring.subtype) where
  toFun := Submodule.mapQ _ _ (rmap eK eF h V) (rmap_le eK eF h V)
  invFun := Submodule.mapQ _ _ (rmap' eK eF h V) (rmap'_le eK eF h V)
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext (eF.symm_apply_apply (x : F))
  right_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext (eF.apply_symm_apply (x : F'))
  map_add' := map_add _

theorem deg_pmap (V : HPlace K F) : (pmap eK eF h V).deg = V.deg :=
  (finrank_semi eK (residueFieldEquiv eK eF h V) (fun r m =>
    (Submodule.mapQ _ _ (rmap eK eF h V) (rmap_le eK eF h V)).map_smulₛₗ r m)).symm

end UnivB
end B
end PadicSections
