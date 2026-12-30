import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FrobeniusHeckeCoefficient
open ArtinSoluble ArtinSoluble.Main Filter Topology

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem mem_K_iff_mem_GK (M : G.Model Bz) (x : 𝔾 B.p) :
    x ∈ (M.S.K : Subgroup (𝔾 B.p)) ↔ x ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := by
  exact M.fits.K x

def ι (M : G.Model Bz) : M.S.GK →* ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D :=
  Subgroup.inclusion fun x hx => (mem_K_iff_mem_GK M x).1 hx

@[simp] theorem ι_val (M : G.Model Bz) (g : M.S.GK) : (ι M g).1 = g.1 := rfl

theorem continuous_ι (M : G.Model Bz) : Continuous (ι M) :=
  continuous_subtype_val.subtype_mk _

theorem cen_eq (M : G.Model Bz) {ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ}
    (he : ∀ (g : M.S.GK) (g' : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D), g.1 = g'.1 → M.e (M.Y.central g) = ζ g') (g : M.S.GK) :
    (M.Y.central g : M.Y.𝕋) = M.e.symm (ζ (ι M g)) := by
  rw [← he g (ι M g) rfl, RingEquiv.symm_apply_apply]

theorem map_span_le (M : G.Model Bz) :
    (Ideal.span {a : G.fam.TT | G.fam.IsInMaximalIdeal a}).map M.e.symm ≤ Ring.jacobson M.Y.𝕋 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro a ha
  show M.e.symm a ∈ IsLocalRing.maximalIdeal M.Y.𝕋
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply ha
  simpa using hu.map M.e.toRingHom

theorem cont (M : G.Model Bz) {ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ}
    (hζ : ∀ k : ℕ, ∃ U : OpenSubgroup (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D), ∀ g ∈ U,
      (ζ g : G.fam.TT) - 1 ∈ Ideal.span {a | G.fam.IsInMaximalIdeal a} ^ k)
    (he : ∀ (g : M.S.GK) (g' : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D), g.1 = g'.1 → M.e (M.Y.central g) = ζ g') :
    ArtinSoluble.IsCont M.Y.𝕋 (fun g => (M.Y.central g : M.Y.𝕋)) := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩
  obtain ⟨U, hU⟩ := hζ n
  have hV : IsOpen ((ι M) ⁻¹' (U : Set (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D))) := U.isOpen.preimage (continuous_ι M)
  have h1 : ∀ᶠ t' in 𝓝 t, t⁻¹ * t' ∈ (ι M) ⁻¹' (U : Set (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D)) := by
    have := ((continuous_const (y := t⁻¹)).mul continuous_id).tendsto t
    refine this.eventually (hV.mem_nhds ?_)
    show ι M (t⁻¹ * t) ∈ U
    rw [inv_mul_cancel, map_one]; exact U.one_mem
  filter_upwards [h1] with t' ht'
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have key : (M.Y.central t' : M.Y.𝕋) - M.Y.central t =
      M.Y.central t * ((M.Y.central (t⁻¹ * t') : M.Y.𝕋) - 1) := by
    rw [map_mul, Units.val_mul, mul_sub, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, one_mul, mul_one]
  rw [key]
  refine Ideal.mul_mem_left _ _ ?_
  rw [cen_eq M he, ← map_one M.e.symm, ← map_sub]
  have hm := Ideal.mem_map_of_mem M.e.symm (hU _ ht')
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono (map_span_le M) n hm

end ArtinGaloisProofs.FrobeniusHeckeCoefficient
