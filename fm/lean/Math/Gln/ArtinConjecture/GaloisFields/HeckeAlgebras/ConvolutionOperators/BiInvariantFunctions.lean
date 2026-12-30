import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.ConvolutionOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConvolutionBiinvariantFunctions
open ArtinGalois.Fam

variable {G : Type} [Group G] {R : Type} [CommRing R]

def BiI (U : Subgroup G) (f : G → R) : Prop := ∀ g, ∀ j ∈ U, ∀ j' ∈ U, f (j' * g * j) = f g
def HasFiniteCosetSupport₂ (U : Subgroup G) (f : G → R) : Prop := Set.Finite {h : G ⧸ U | f (Quotient.out h) ≠ 0}
def SupI (S : Set G) (f : G → R) : Prop := ∀ x, f x ≠ 0 → x ∈ S
def Good (U : Subgroup G) (S : Set G) (f : G → R) : Prop := BiI U f ∧ HasFiniteCosetSupport₂ U f ∧ SupI S f

theorem out_mem (U : Subgroup G) (g : G) : g⁻¹ * (QuotientGroup.mk g : G ⧸ U).out ∈ U :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : G ⧸ U)).symm

theorem mk_smul (U : Subgroup G) (a : G) (c : G ⧸ U) : a • c = QuotientGroup.mk (a * c.out) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

theorem biInvariant_mul_left {U : Subgroup G} {f : G → R} (hf : BiI U f) {j : G} (hj : j ∈ U) (g : G) : f (j * g) = f g := by
  simpa using hf g 1 U.one_mem j hj

theorem biInvariant_mul_right {U : Subgroup G} {f : G → R} (hf : BiI U f) {j : G} (hj : j ∈ U) (g : G) : f (g * j) = f g := by
  simpa using hf g j hj 1 U.one_mem

theorem out_val {U : Subgroup G} {f : G → R} (hf : BiI U f) (g : G) : f (QuotientGroup.mk g : G ⧸ U).out = f g := by
  have h := biInvariant_mul_right hf (out_mem U g) g
  rwa [mul_inv_cancel_left] at h

theorem good_add {U : Subgroup G} {S : Set G} {f g : G → R} (hf : Good U S f) (hg : Good U S g) : Good U S (f + g) := by
  refine ⟨fun y j hj j' hj' => by simp only [Pi.add_apply, hf.1 y j hj j' hj', hg.1 y j hj j' hj'], ?_, ?_⟩
  · refine (hf.2.1.union hg.2.1).subset fun h hh => ?_
    by_contra hne
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hne
    exact hh (by simp [hne.1, hne.2])
  · intro x hx
    by_contra hne
    exact hx (by simp [show f x = 0 by by_contra h; exact hne (hf.2.2 x h), show g x = 0 by by_contra h; exact hne (hg.2.2 x h)])

theorem good_zsmul {U : Subgroup G} {S : Set G} {f : G → R} (z : ℤ) (hf : Good U S f) : Good U S (z • f) := by
  refine ⟨fun y j hj j' hj' => by simp only [Pi.smul_apply, hf.1 y j hj j' hj'], ?_, ?_⟩
  · refine hf.2.1.subset fun h hh => ?_
    by_contra hne
    simp only [Set.mem_setOf_eq, not_not] at hne
    exact hh (by simp [hne])
  · intro x hx
    by_contra hne
    exact hx (by simp [show f x = 0 by by_contra h; exact hne (hf.2.2 x h)])

theorem good_zero {U : Subgroup G} {S : Set G} : Good U S (0 : G → R) :=
  ⟨fun _ _ _ _ _ => rfl, Set.finite_empty.subset fun h hh => hh rfl, fun _ hx => (hx rfl).elim⟩

theorem conv_ne {U : Subgroup G} {f g : G → R} {y : G} (h : cosetConvolution₂ U f g y ≠ 0) :
    ∃ a : G ⧸ U, f a.out * g (a.out⁻¹ * y) ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  exact h (finsum_eq_zero_of_forall_eq_zero hne)

theorem good_conv {U : Subgroup G} {S : Set G} (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) {f g : G → R}
    (hf : Good U S f) (hg : Good U S g) : Good U S (cosetConvolution₂ U f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y j hj j' hj'
    unfold cosetConvolution₂
    refine (finsum_eq_of_bijective (fun h : G ⧸ U => j' • h) (MulAction.bijective j') fun h => ?_).symm
    show _ = f (j' • h : G ⧸ U).out * g ((j' • h : G ⧸ U).out⁻¹ * (j' * y * j))
    rw [mk_smul, out_val hf.1, biInvariant_mul_left hf.1 hj']
    congr 1
    have hu := out_mem U (j' * h.out)
    rw [← biInvariant_mul_left hg.1 (U.inv_mem hu) (h.out⁻¹ * y), ← biInvariant_mul_right hg.1 hj]
    congr 1
    group
  · refine ((hf.2.1.prod hg.2.1).image fun p : (G ⧸ U) × (G ⧸ U) => p.1.out • p.2).subset fun c hc => ?_
    obtain ⟨h, hh⟩ := conv_ne hc
    refine ⟨(h, h.out⁻¹ • c), ⟨left_ne_zero_of_mul hh, ?_⟩, smul_inv_smul _ _⟩
    show g (h.out⁻¹ • c : G ⧸ U).out ≠ 0
    rw [mk_smul, out_val hg.1]
    exact right_ne_zero_of_mul hh
  · intro y hy
    obtain ⟨a, ha⟩ := conv_ne hy
    have e := hS _ (hf.2.2 _ (left_ne_zero_of_mul ha)) _ (hg.2.2 _ (right_ne_zero_of_mul ha))
    rwa [mul_inv_cancel_left] at e

end ArtinGaloisProofs.ConvolutionBiinvariantFunctions
