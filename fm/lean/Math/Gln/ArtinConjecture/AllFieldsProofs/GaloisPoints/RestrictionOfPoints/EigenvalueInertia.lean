import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.ModuloPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {R : Type} [CommRing R] {v : F.Prime} {c : R[X]}
  {u : F.G → R[X]} {I : Ideal R}

theorem eig_one (hmul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h) (hf : frob v ∈ Dec v)
    (hfr : c ∣ u (frob v) - X) (h0 : IsUnit (c.coeff 0)) : c ∣ u 1 - 1 := by
  refine cancel_X h0 ?_
  have a := hmul _ hf 1 (one_mem _)
  rw [mul_one] at a
  have e : X * (u 1 - 1) = -(u (frob v) - u (frob v) * u 1) + (1 - u 1) * (u (frob v) - X) := by ring
  rw [e]
  exact dvd_add a.neg_right (hfr.mul_left _)

theorem eig_pow (hmul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h) (h1 : c ∣ u 1 - 1) {g : F.G}
    (hg : g ∈ Dec v) (k : ℕ) : c ∣ u (g ^ k) - u g ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have e : u (g ^ (k + 1)) - u g ^ (k + 1) = (u (g ^ k * g) - u (g ^ k) * u g) + (u (g ^ k) - u g ^ k) * u g := by
      rw [pow_succ, pow_succ]; ring
    rw [e]
    exact dvd_add (hmul _ (pow_mem hg k) _ hg) (ih.mul_right _)

theorem eig_inertia [IsNoetherianRing R] (hmul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h)
    (hcont : IsCont R fun g : Dec v => u g %ₘ c) (h1 : c ∣ u 1 - 1) (hd : v.place.IsMoving)
    (ht : v.place.IsTau F.G (tau v)) (hτ : tau v ∈ Dec v) (htau : u (tau v) - 1 ∈ VanishingModuloIdeal c I) {g : F.G}
    (hg : (g : 𝔾 p) ∈ v.place.I) : u g - 1 ∈ VanishingModuloIdeal c I := by
  let T : Subgroup (Dec v) :=
    { carrier := {x | u x.1 - 1 ∈ VanishingModuloIdeal c I}
      one_mem' := VanishingModuloIdeal.dvd h1 I
      mul_mem' := fun {a b} ha hb => by
        show u (a.1 * b.1) - 1 ∈ VanishingModuloIdeal c I
        have e : u (a.1 * b.1) - 1 = (u (a.1 * b.1) - u a.1 * u b.1) + ((u a.1 - 1) * u b.1 + (u b.1 - 1)) := by ring
        rw [e]
        exact add_mem (VanishingModuloIdeal.dvd (hmul _ a.2 _ b.2) I) (add_mem (Ideal.mul_mem_right _ _ ha) hb)
      inv_mem' := fun {a} ha => by
        show u a.1⁻¹ - 1 ∈ VanishingModuloIdeal c I
        have e : u a.1⁻¹ - 1 = -(u (a.1 * a.1⁻¹) - u a.1 * u a.1⁻¹) + (u 1 - 1) - (u a.1 - 1) * u a.1⁻¹ := by
          rw [mul_inv_cancel]; ring
        rw [e]
        exact sub_mem (add_mem (neg_mem (VanishingModuloIdeal.dvd (hmul _ a.2 _ (inv_mem a.2)) I)) (VanishingModuloIdeal.dvd h1 I)) (Ideal.mul_mem_right _ _ ha) }
  have cl : IsClosed (T : Set (Dec v)) := by
    let q := ((VanishingModuloIdeal c I).restrictScalars R).mkQ
    have e : (T : Set (Dec v)) = {x | q (u x.1 %ₘ c) = (fun _ : Dec v => q 1) x} := by
      ext x
      show u x.1 - 1 ∈ VanishingModuloIdeal c I ↔ q (u x.1 %ₘ c) = q 1
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.restrictScalars_mem,
        modByMonic_eq_sub_mul_div (u x.1) c]
      have k : c * (u x.1 /ₘ c) ∈ VanishingModuloIdeal c I := VanishingModuloIdeal.dvd (dvd_mul_right _ _) I
      rw [show u x.1 - c * (u x.1 /ₘ c) - 1 = u x.1 - 1 - c * (u x.1 /ₘ c) by ring, Submodule.sub_mem_iff_left _ k]
    rw [e]
    exact IsCont.isClosed_eq (hcont.map q) (IsCont.const _)
  let φ : Dec v →* 𝔾 p := F.G.subtype.comp (Dec v).subtype
  have clH : IsClosed ((T.map φ : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    have hF : IsClosed (F.G : Set (𝔾 p)) := Subgroup.isClosed_of_isOpen _ F.K.isOpen
    have hD : IsClosed ((Dec v : Subgroup F.G) : Set F.G) := v.place.isClosed_D.preimage continuous_subtype_val
    exact (hF.isClosedEmbedding_subtypeVal.comp hD.isClosedEmbedding_subtypeVal).isClosedMap _ cl
  have tH : (tau v : 𝔾 p) ∈ T.map φ := ⟨⟨tau v, hτ⟩, htau, rfl⟩
  obtain ⟨x, hx, e⟩ := ht.I_le hd clH tH ⟨hg, g.2⟩
  have : (x : F.G) = g := Subtype.ext e
  exact this ▸ hx

end ArtinAllFieldsProofs.YRes2
end
