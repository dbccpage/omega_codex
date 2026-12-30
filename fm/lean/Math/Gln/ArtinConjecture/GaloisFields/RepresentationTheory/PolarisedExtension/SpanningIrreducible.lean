import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible

set_option autoImplicit false

open IsLocalRing Matrix

namespace ArtinGaloisProofs.IrreducibleOfSpanning

theorem irreducible_of_spans {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] [IsLocalRing R]
    (r : G →* Matrix n n R) (h : ArtinGalois.ReciprocityTheoremAssembly.Spans r) : (ArtinSoluble.Det.of r).Irreducible := by
  rw [ArtinSoluble.Det.irreducible_iff, ← IsLocalRing.ker_residue]
  refine ArtinSoluble.Det.irreducibleAt_of_span (r := (residue R).mapMatrix.toMonoidHom.comp r)
    (ArtinSoluble.Det.map_of r (residue R)) ?_
  refine eq_top_iff.2 fun y _ => ?_
  have hsurj : ∀ i j, ∃ a : R, residue R a = y i j := fun i j => IsLocalRing.residue_surjective _
  choose a ha using hsurj
  have hy : (Matrix.of a).map (residue R) = y := Matrix.ext fun i j => ha i j
  have hm : Matrix.of a ∈ Submodule.span R (Set.range r) := by rw [h]; trivial
  rw [← hy]
  clear hy
  revert hm
  generalize Matrix.of a = z
  intro hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact Submodule.subset_span ⟨g, by simp, rfl⟩
  | zero => simp
  | add x z _ _ h1 h2 =>
    rw [Matrix.map_add _ (map_add _)]
    exact add_mem h1 h2
  | smul c x _ hx =>
    have e : (c • x).map (residue R) = residue R c • x.map (residue R) := Matrix.ext fun i j => by simp
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem finite_maximalSpectrum (R : Type) [CommRing R] [IsLocalRing R] : Finite (MaximalSpectrum R) := by
  have : Subsingleton (MaximalSpectrum R) := ⟨fun a b => MaximalSpectrum.ext
    ((IsLocalRing.eq_maximalIdeal a.isMaximal).trans (IsLocalRing.eq_maximalIdeal b.isMaximal).symm)⟩
  infer_instance

end ArtinGaloisProofs.IrreducibleOfSpanning

namespace ArtinGalois.ReciprocityTheoremAssembly

theorem r10_2_holds : R10_2 := by
  intro G n R _ _ _ _ _ r r' hr hr' e
  have h := ArtinGaloisProofs.IrreducibleOfSpanning.irreducible_of_spans r hr
  have := ArtinGaloisProofs.IrreducibleOfSpanning.finite_maximalSpectrum R
  obtain ⟨P, hP, H⟩ := h.conj (r' := r') fun g => (e g).symm
  refine ⟨hP.unit, fun g => (H g).symm, fun y hy => ?_⟩
  have hc : ∀ g, r g * ((↑hP.unit⁻¹ : Matrix n n R) * y) = ((↑hP.unit⁻¹ : Matrix n n R) * y) * r g := by
    intro g
    apply hP.unit.isUnit.mul_left_cancel
    have h1 : (hP.unit : Matrix n n R) * r g = r' g * hP.unit := (H g).symm
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [h1, mul_assoc (r' g), Units.mul_inv, mul_one, hy g]
  obtain ⟨a, ha⟩ := h.scalar hc
  refine ⟨a, ?_⟩
  calc y = (hP.unit : Matrix n n R) * ((↑hP.unit⁻¹ : Matrix n n R) * y) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = a • (hP.unit : Matrix n n R) := by rw [ha, mul_smul_comm, mul_one]

theorem r14_2alg_holds : FiniteOrderMatrixSum := by
  intro n L _ _ _ _ f x _ hx
  split_ifs with h
  · subst h
    simp [← Nat.cast_smul_eq_nsmul L]
  · by_contra hd
    have hu : IsUnit (∑ i ∈ Finset.range f, x ^ i) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    have h0 : (x - 1) * ∑ i ∈ Finset.range f, x ^ i = 0 := by rw [mul_geom_sum, hx, sub_self]
    exact h (sub_eq_zero.1 (hu.mul_left_eq_zero.1 h0))

end ArtinGalois.ReciprocityTheoremAssembly
