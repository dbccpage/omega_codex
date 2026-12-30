import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.ValuationSubrings

noncomputable section

namespace PadicSections.G.DivisorTransportEquiv

open PadicSections.B PadicSections.G.ValuationComapEquiv

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem he_symm (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))
    (c : k) : e.symm (algebraMap k F' c) = algebraMap k F (σ.symm c) := by
  rw [RingEquiv.symm_apply_eq, he, RingEquiv.apply_symm_apply]

def hm (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))
    (V : HPlace k F) : HPlace k F' :=
  ⟨V.1.comap e.symm.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      change e.symm (algebraMap k F' c) ∈ V.1
      rw [he_symm e σ he]; exact V.2.1 _,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : e y ∈ V.1.comap e.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1)⟩

def hq (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c)) :
    HPlace k F ≃ HPlace k F' where
  toFun := hm e σ he
  invFun := hm e.symm σ.symm (he_symm e σ he)
  left_inv V := Subtype.ext (by ext x; simp [hm, ValuationSubring.mem_comap])
  right_inv W := Subtype.ext (by ext x; simp [hm, ValuationSubring.mem_comap])

variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

theorem hq_val_eq_comap (V : HPlace k F) : (hq e σ he V).1 = V.1.comap e.symm.toRingHom := rfl

theorem unif_iff (V : HPlace k F) (t : F) : IsUnif V t ↔ IsUnif (hq e σ he V) (e t) := by
  unfold IsUnif
  rw [hq_val_eq_comap, comap_valuation_lt_one_iff₁₄]
  simp only [RingEquiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    rw [comap_valuation_lt_one_iff₁₄] at ha
    rw [vle]; simpa using h2 _ ha
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    have := h2 (e a) (by rw [comap_valuation_lt_one_iff₁₄]; simpa using ha)
    rw [vle] at this; simpa using this

theorem unif_iff' (W : HPlace k F') (s : F') :
    IsUnif W s ↔ IsUnif ((hq e σ he).symm W) (e.symm s) := by
  have := unif_iff e σ he ((hq e σ he).symm W) (e.symm s)
  simp only [Equiv.apply_symm_apply, RingEquiv.apply_symm_apply] at this
  exact this.symm

def dm (D : HDiv k F) : HDiv k F' := Finsupp.equivMapDomain (hq e σ he) D

theorem divisorMap_apply (D : HDiv k F) (W : HPlace k F') : dm e σ he D W = D ((hq e σ he).symm W) := rfl

theorem divisorMap_eq_mapDomain (D : HDiv k F) : dm e σ he D = Finsupp.mapDomain (hq e σ he) D := by
  ext W; rw [Finsupp.mapDomain_equiv_apply, divisorMap_apply]

theorem divOf_iff (f : F) (D : HDiv k F) :
    IsDivOf k F f D ↔ IsDivOf k F' (e f) (dm e σ he D) := by
  constructor
  · intro h W s hs
    obtain ⟨V, rfl⟩ := (hq e σ he).surjective W
    obtain ⟨t, rfl⟩ := e.surjective s
    rw [← unif_iff] at hs
    rw [divisorMap_apply, Equiv.symm_apply_apply, hq_val_eq_comap, comap_symm_valuation_eq_zpow_iff]
    simpa using h V t hs
  · intro h V t ht
    have := h _ _ ((unif_iff e σ he V t).1 ht)
    rw [divisorMap_apply, hq_val_eq_comap, comap_symm_valuation_eq_zpow_iff] at this
    simpa using this

theorem inRiemannRochSpace_divisorMap_iff (f : F) (D : HDiv k F) : InL D f ↔ InL (dm e σ he D) (e f) := by
  constructor
  · intro h W s hs
    obtain ⟨V, rfl⟩ := (hq e σ he).surjective W
    obtain ⟨t, rfl⟩ := e.surjective s
    rw [← unif_iff] at hs
    rw [divisorMap_apply, Equiv.symm_apply_apply, hq_val_eq_comap, comap_symm_valuation_le_zpow_iff]
    simpa using h V t hs
  · intro h V t ht
    have := h _ _ ((unif_iff e σ he V t).1 ht)
    rw [divisorMap_apply, hq_val_eq_comap, comap_symm_valuation_le_zpow_iff] at this
    simpa using this

end PadicSections.G.DivisorTransportEquiv
