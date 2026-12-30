import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.Statements
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionLiftGroup

open B HR FrobeniusDatumAction GaloisActionValuationRings

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}
  (D : Dat p l n g π c u) (tr : ∀ h : HE.GK K, HE.act h u = u → D.L ≃+* D.L)

abbrev TT : IntermediateField D.L D.A := twT (kF (K := K) p) D.L D.A l (Set.range D.S)

def LOk (h : HE.GK K) (hh : HE.act h u = u) (ψ : TT D ≃+* TT D) : Prop :=
  ∀ x : D.L, ψ (algebraMap D.L (TT D) x) = algebraMap D.L (TT D) (tr h hh x)

def LiesOverAndIntertwines (h : HE.GK K) (ψ : TT D ≃+* TT D) (e : E) : Prop :=
  π e = h ∧ ∀ τ τ' : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S), (∀ x, τ' (ψ x) = ψ (τ x)) →
    ((D.al τ' : π.ker) : E) = e * (D.al τ : E) * e⁻¹

variable {D tr}

theorem symm_alg {h : HE.GK K} {hh : HE.act h u = u} {ψ : TT D ≃+* TT D} (hψ : LOk D tr h hh ψ) (x : D.L) :
    ψ.symm (algebraMap D.L (TT D) x) = algebraMap D.L (TT D) ((tr h hh).symm x) := by
  apply ψ.injective
  rw [RingEquiv.apply_symm_apply, hψ, RingEquiv.apply_symm_apply]

def ad {h : HE.GK K} {hh : HE.act h u = u} {ψ : TT D ≃+* TT D} (hψ : LOk D tr h hh ψ)
    (τ : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S)) : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S) :=
  AlgEquiv.ofRingEquiv (f := (ψ.symm.trans τ.toRingEquiv).trans ψ) (fun x => by
    show ψ (τ (ψ.symm (algebraMap D.L (TT D) x))) = algebraMap D.L (TT D) x
    rw [symm_alg hψ, AlgEquiv.commutes, hψ, RingEquiv.apply_symm_apply])

theorem ad_apply {h : HE.GK K} {hh : HE.act h u = u} {ψ : TT D ≃+* TT D} (hψ : LOk D tr h hh ψ)
    (τ : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S)) (y : TT D) : ad hψ τ (ψ y) = ψ (τ y) := by
  show ψ (τ (ψ.symm (ψ y))) = ψ (τ y)
  rw [RingEquiv.symm_apply_apply]

theorem ad_eq {h : HE.GK K} {hh : HE.act h u = u} {ψ : TT D ≃+* TT D} (hψ : LOk D tr h hh ψ)
    (τ τ' : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S)) (hτ : ∀ x, τ' (ψ x) = ψ (τ x)) :
    τ' = ad hψ τ := by
  ext y
  have := hτ (ψ.symm y)
  rw [RingEquiv.apply_symm_apply] at this
  rw [this]; rfl

theorem transfer {h : HE.GK K} {hh hh' : HE.act h u = u} {ψ₀ ψ : TT D ≃+* TT D} {e₀ : E}
    (h₀ : LOk D tr h hh ψ₀) (hP : LiesOverAndIntertwines D h ψ₀ e₀) (h1 : LOk D tr h hh' ψ) : ∃ e', LiesOverAndIntertwines D h ψ e' := by
  let σ : towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S) :=
    AlgEquiv.ofRingEquiv (f := ψ.trans ψ₀.symm) (fun x => by
      show ψ₀.symm (ψ (algebraMap D.L (TT D) x)) = algebraMap D.L (TT D) x
      rw [h1, symm_alg h₀, RingEquiv.symm_apply_apply])
  have hσx : ∀ x, ψ₀ (σ x) = ψ x := fun x => by
    show ψ₀ (ψ₀.symm (ψ x)) = ψ x
    exact ψ₀.apply_symm_apply _
  refine ⟨e₀ * (D.al σ : E), ?_, ?_⟩
  · rw [map_mul, hP.1, (D.al σ).2, mul_one]
  · intro τ τ' hτ
    have h2 : ∀ x, τ' (ψ₀ x) = ψ₀ ((σ * τ * σ⁻¹) x) := by
      intro x
      have hx : x = σ (σ⁻¹ x) := (AlgEquiv.apply_symm_apply σ x).symm
      conv_lhs => rw [hx, hσx, hτ]
      rw [← hσx]; rfl
    rw [hP.2 _ _ h2, map_mul, map_mul, map_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

theorem tr_congr {h h' : HE.GK K} (e : h = h') (hh : HE.act h u = u) (hh' : HE.act h' u = u) (x : D.L) :
    tr h hh x = tr h' hh' x := by
  subst e; rfl

theorem inert_one : HE.InertAt (1 : HE.GK K) u :=
  ⟨fun _ => Iff.rfl, fun a _ => by simp⟩

def LiftableDecompositionSubgroup (htr : IsDecompositionActionOnCurve D tr) : Subgroup (HE.GK K) where
  carrier := {h | ∃ hh : HE.act h u = u, ∃ ψ, LOk D tr h hh ψ ∧ ∃ e, LiesOverAndIntertwines D h ψ e}
  one_mem' := by
    refine ⟨act_one u, RingEquiv.refl _, fun x => ?_, 1, map_one π, fun τ τ' hτ => ?_⟩
    · rw [htr.2.2.1 1 _ inert_one x]; rfl
    · have : τ' = τ := AlgEquiv.ext fun x => hτ x
      subst this; simp
  mul_mem' := by
    rintro h₁ h₂ ⟨hh₁, ψ₁, hψ₁, e₁, hP₁⟩ ⟨hh₂, ψ₂, hψ₂, e₂, hP₂⟩
    have hm : HE.act (h₁ * h₂) u = u := by rw [act_mul, hh₂, hh₁]
    refine ⟨hm, ψ₂.trans ψ₁, fun x => ?_, e₁ * e₂, ?_, ?_⟩
    · show ψ₁ (ψ₂ _) = _
      rw [hψ₂, hψ₁, htr.1 _ _ hh₁ hh₂ hm]
    · rw [map_mul, hP₁.1, hP₂.1]
    · intro τ τ' hτ
      have h1 : ∀ x, τ' (ψ₁ x) = ψ₁ (ad hψ₂ τ x) := by
        intro x
        rw [← ψ₂.apply_symm_apply x, ad_apply]
        exact hτ (ψ₂.symm x)
      rw [hP₁.2 _ _ h1, hP₂.2 τ (ad hψ₂ τ) (ad_apply hψ₂ τ)]
      group
  inv_mem' := by
    rintro h ⟨hh, ψ, hψ, e, hP⟩
    have hi : HE.act h⁻¹ u = u := by
      conv_lhs => rw [← hh]
      exact act_inv h u
    have hm : HE.act (h * h⁻¹) u = u := by rw [mul_inv_cancel]; exact act_one u
    refine ⟨hi, ψ.symm, fun x => ?_, e⁻¹, ?_, ?_⟩
    · rw [symm_alg hψ]
      congr 1
      apply (tr h hh).injective
      rw [RingEquiv.apply_symm_apply, ← htr.1 h h⁻¹ hh hi hm x,
        tr_congr (mul_inv_cancel h) hm (act_one u) x, htr.2.2.1 1 _ inert_one x]
    · rw [map_inv, hP.1]
    · intro τ τ' hτ
      have h1 : ∀ x, τ (ψ x) = ψ (τ' x) := by
        intro x
        have := hτ (ψ x)
        rw [RingEquiv.symm_apply_apply] at this
        rw [this, RingEquiv.apply_symm_apply]
      rw [hP.2 τ' τ h1]
      group

end DecompositionLiftGroup
end G
end PadicSections
