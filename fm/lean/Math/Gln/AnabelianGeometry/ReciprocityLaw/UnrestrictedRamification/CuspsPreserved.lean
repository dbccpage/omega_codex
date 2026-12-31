import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.CuspRanks
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.DirectProduct

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter LObject

variable {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K}

def conjCusps (e : X.E) : Set (Subgroup X.E) :=
  Subgroup.map (MulAut.conj e).toMonoidHom '' X.cuspGroups

def conjPresentation (p : Presentation X) (e : X.E) : Presentation (X.withCusps (conjCusps e)) where
  g := p.g
  n := p.n
  a := MulAut.conjNormal e ∘ p.a
  b := MulAut.conjNormal e ∘ p.b
  c := MulAut.conjNormal e ∘ p.c
  hyperbolic := p.hyperbolic
  isPresentation :=
    have h (e : X.E) : Continuous (MulAut.conjNormal (H := X.Δ) e) :=
      continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    Layers.DirectProduct.isSurfacePresentation_comp
      ⟨MulAut.conjNormal e, h e, by simpa using h e⁻¹⟩ p.isPresentation
  cuspGroups := by
    have h (i) (d : X.Δ) := Cusp.procyclicClosure_conjNormal e (d * p.c i * d⁻¹)
    simp only [map_mul, map_inv] at h
    refine Set.ext fun I => ⟨?_, ?_⟩
    · rintro ⟨I, hI, rfl⟩
      obtain ⟨i, d, rfl⟩ := p.cuspGroups.le hI
      exact ⟨i, MulAut.conjNormal e d, (h i d).symm⟩
    · rintro ⟨i, d, rfl⟩
      obtain ⟨d, rfl⟩ := (MulAut.conjNormal (H := X.Δ) e).surjective d
      exact ⟨_, p.cuspGroups.ge ⟨i, d, rfl⟩, (h i d).symm⟩

def conjModel (M : X.Model k) (e : X.E) : (X.withCusps (conjCusps e)).Model k where
  C := M.C
  θ := M.θ.comp (X.proj e).symm.toAlgHom.toRingHom
  θ_algebraMap x := by simpa using M.θ_algebraMap x
  f := (MulAut.conj e).toMonoidHom.comp M.f
  continuous := (continuous_const.mul M.continuous).mul continuous_const
  proj_apply s y := by simp [M.proj_apply]
  ker := by rw [MonoidHom.ker_comp_of_injective _ _ (MulAut.conj e).injective, M.ker]
  map := by
    rw [← Subgroup.map_map, M.map]
    exact Subgroup.Normal.conj_smul_eq_self e X.Δ
  cuspGroups := by
    refine Set.ext fun I => ⟨?_, fun ⟨V, hV, hc, hI⟩ => ?_⟩
    · rintro ⟨I, hI, rfl⟩
      obtain ⟨V, hV, hc, hI⟩ := M.cuspGroups.le hI
      exact ⟨V, hV, hc, by rw [Subgroup.coe_map, hI, MonoidHom.coe_comp, Set.image_comp]⟩
    · refine ⟨I.comap (MulAut.conj e).toMonoidHom, M.cuspGroups.ge ⟨V, hV, hc, ?_⟩,
        Subgroup.map_comap_eq_self_of_surjective (MulAut.conj e).surjective I⟩
      rw [Subgroup.coe_comap, hI, MonoidHom.coe_comp, Set.image_comp]
      exact Set.preimage_image_eq _ (MulAut.conj e).injective

theorem isHyperbolic_of_model_of (hecke : HeckeWeights) (conversion : Conversion)
    (weight : DeterminantWeight) (curve : CurveDeterminants) [NumberField K] (v : Place K)
    [Algebra (v.adicCompletion K) k] [IsScalarTower K (v.adicCompletion K) k]
    [FiniteDimensional (v.adicCompletion K) k] (hX : X.HasHyperbolicType) (M : X.Model k) {ℓ : ℕ}
    [Fact ℓ.Prime] (odd : ℓ ≠ 2) (hv : (ℓ : 𝓞 K) ∉ v.asIdeal) (hT : X.HodgeTateAt ℓ) :
    X.IsHyperbolic := by
  refine ⟨hX, fun e x ⟨I, hI, hx⟩ => ?_⟩
  obtain ⟨p⟩ : Nonempty (Presentation X) :=
    let ⟨g, n, hgn, a, b, c, h, hc⟩ := hX; ⟨g, n, a, b, c, hgn, h, hc⟩
  obtain ⟨i, d, rfl⟩ := p.cuspGroups.le hI
  have hΔ : x ∈ X.Δ := Layers.Cusps.closure_zpowers_le X.isClosed_Δ (d * p.c i * d⁻¹).2 hx
  have layer (Y : X.Level) := conversion.nonempty_layer K X hX (Y.withCusps ∅) ℓ
  let p' := conjPresentation p e
  refine cuspidal_subset_of_finrank_eq p p' i.pos i.pos layer (fun Y => ?_)
    (x := MulAut.conjNormal e ⟨x, hΔ⟩) ⟨_, ⟨_, hI, rfl⟩, x, hx, rfl⟩
  obtain ⟨V⟩ := layer Y
  obtain ⟨m, hm, hW⟩ := (curve.weilWeight K k v X hX M ℓ Y odd hv).2 V
  obtain ⟨m', hm', hW'⟩ := (curve.weilWeight K k v (X.withCusps (conjCusps e))
    ⟨_, _, p'.hyperbolic, _, _, _, p'.isPresentation, p'.cuspGroups⟩ (conjModel M e) ℓ
    (Y.withCusps _) odd hv).2 V
  choose a ha _ using fun ι => weight _ ℓ _ V.ρ ι (hT _ V ι)
  obtain rfl := (hecke _ ℓ _ a m odd (fun ι => (ha ι _).2 rfl) hW).1 m' hW'
  exact Nat.add_left_cancel (hm'.trans hm.symm)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
