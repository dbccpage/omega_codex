import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LocalEigenvalues.GeneratorDensity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YRes1
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {R : Type} [CommRing R] {c : R[X]}

theorem isUnit_root {n : ℕ} [IsLocalRing R] (hc : c.Monic) (hc1 : c.map (residue R) = (X - 1) ^ (n + 1)) :
    IsUnit (AdjoinRoot.root c) := by
  obtain ⟨hl, hroot⟩ := isLocalRing_adjoinRoot hc hc1
  by_contra hu
  refine (maximalIdeal.isMaximal (AdjoinRoot c)).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  simpa using sub_mem (show AdjoinRoot.root c ∈ maximalIdeal (AdjoinRoot c) from hu) hroot

theorem exists_hom (hc : c.Monic) (hu : IsUnit (AdjoinRoot.root c)) {v : F.Prime} (u : F.G → R[X])
    (mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h)
    (cont : IsCont R fun g : Dec v => u g %ₘ c) (hf : c ∣ u (frob v) - X) :
    ∃ U : Dec v →* AdjoinRoot c, IsCont R (fun g => U g) ∧ ∀ g : Dec v, U g = AdjoinRoot.mk c (u g) := by
  have hm : ∀ g h : Dec v, AdjoinRoot.mk c (u (g * h : Dec v)) = AdjoinRoot.mk c (u g) * AdjoinRoot.mk c (u h) := fun g h => by
    rw [← map_mul, AdjoinRoot.mk_eq_mk]
    exact mul g g.2 h h.2
  refine ⟨⟨⟨fun g => AdjoinRoot.mk c (u g), hu.mul_left_cancel ?_⟩, hm⟩, ?_, fun g => rfl⟩
  · have := hm ⟨frob v, frob_mem v⟩ 1
    rw [mul_one, show AdjoinRoot.mk c (u (frob v)) = AdjoinRoot.root c by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_mk]; exact hf] at this
    rw [mul_one]
    exact this.symm
  · refine (cont.map (AdjoinRoot.mkₐ c).toLinearMap).congr fun g => ?_
    show AdjoinRoot.mk c (u g %ₘ c) = AdjoinRoot.mk c (u g)
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨-(u g /ₘ c), by linear_combination modByMonic_add_div (u g) c⟩

end ArtinAllFieldsProofs.YRes1
