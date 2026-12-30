import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.HeckeWords.CommutingOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalSumsCommute

section core
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {M : Type} [AddCommGroup M]

def convolutionSupport₂ {φ φ' : Γ → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hφ' : UnitarySimilitudeShimura.HFn K φ') : Finset (Γ ⧸ K) :=
  (UnitarySimilitudeShimura.Hk.sup hφ).biUnion fun δ => (UnitarySimilitudeShimura.Hk.sup hφ').image (δ.out • ·)

theorem zero_off {φ : Γ → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) : ∀ δ ∉ UnitarySimilitudeShimura.Hk.sup hφ, φ δ.out = 0 :=
  fun δ h => by by_contra h'; exact h ((UnitarySimilitudeShimura.Hk.mem_sup hφ).2 h')

theorem conv_zero {φ φ' : Γ → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hφ' : UnitarySimilitudeShimura.HFn K φ') (η : Γ ⧸ K) (hη : η ∉ convolutionSupport₂ hφ hφ') :
    UnitarySimilitudeShimura.conv K φ φ' η.out = 0 := by
  rw [UnitarySimilitudeShimura.Hk.conv_eq_of φ φ' _ (zero_off hφ)]
  refine Finset.sum_eq_zero fun δ hδ => ?_
  by_contra h
  exact hη (Finset.mem_biUnion.2 ⟨δ, hδ, UnitarySimilitudeShimura.Hk.mem_img hφ' _ η (right_ne_zero_of_mul h)⟩)

variable {Φ : Γ → M}

theorem out_mk (hΦ : ∀ a ∈ K, ∀ x, Φ (x * a) = Φ x) (g : Γ) : Φ (g : Γ ⧸ K).out = Φ g := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [ha, hΦ _ a.2]

theorem shift {φ' : Γ → ℤ} (hφ' : UnitarySimilitudeShimura.HFn K φ') (hΦ : ∀ a ∈ K, ∀ x, Φ (x * a) = Φ x) (b : Γ)
    (T : Finset (Γ ⧸ K)) (hT : (UnitarySimilitudeShimura.Hk.sup hφ').image (b • ·) ⊆ T) :
    ∑ η ∈ T, φ' (b⁻¹ * η.out) • Φ η.out = ∑ ε ∈ UnitarySimilitudeShimura.Hk.sup hφ', φ' ε.out • Φ (b * ε.out) := by
  rw [← Finset.sum_subset hT (fun η _ hη => by
    by_contra h; exact hη (UnitarySimilitudeShimura.Hk.mem_img hφ' b η fun h' => h (by rw [h', zero_smul])))]
  rw [Finset.sum_image (fun _ _ _ _ h => smul_left_cancel b h)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [UnitarySimilitudeShimura.Hk.smul_out, UnitarySimilitudeShimura.Hk.phi_out hφ', out_mk hΦ, inv_mul_cancel_left]

theorem double {φ φ' : Γ → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hφ' : UnitarySimilitudeShimura.HFn K φ') (hΦ : ∀ a ∈ K, ∀ x, Φ (x * a) = Φ x) :
    ∑ δ ∈ UnitarySimilitudeShimura.Hk.sup hφ, φ δ.out • ∑ ε ∈ UnitarySimilitudeShimura.Hk.sup hφ', φ' ε.out • Φ (δ.out * ε.out) =
      ∑ η ∈ convolutionSupport₂ hφ hφ', UnitarySimilitudeShimura.conv K φ φ' η.out • Φ η.out := by
  simp_rw [UnitarySimilitudeShimura.Hk.conv_eq_of φ φ' _ (zero_off hφ), Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [← Finset.smul_sum, shift hφ' hΦ δ.out (convolutionSupport₂ hφ hφ') (fun η hη => Finset.mem_biUnion.2 ⟨δ, hδ, hη⟩)]

theorem sym {φ φ' : Γ → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hφ' : UnitarySimilitudeShimura.HFn K φ') (hΦ : ∀ a ∈ K, ∀ x, Φ (x * a) = Φ x)
    (hc : UnitarySimilitudeShimura.conv K φ φ' = UnitarySimilitudeShimura.conv K φ' φ) :
    ∑ δ ∈ UnitarySimilitudeShimura.Hk.sup hφ, φ δ.out • ∑ ε ∈ UnitarySimilitudeShimura.Hk.sup hφ', φ' ε.out • Φ (δ.out * ε.out) =
      ∑ δ ∈ UnitarySimilitudeShimura.Hk.sup hφ', φ' δ.out • ∑ ε ∈ UnitarySimilitudeShimura.Hk.sup hφ, φ ε.out • Φ (δ.out * ε.out) := by
  have e1 : ∑ η ∈ convolutionSupport₂ hφ hφ', UnitarySimilitudeShimura.conv K φ φ' η.out • Φ η.out =
      ∑ η ∈ convolutionSupport₂ hφ hφ' ∪ convolutionSupport₂ hφ' hφ, UnitarySimilitudeShimura.conv K φ φ' η.out • Φ η.out :=
    Finset.sum_subset Finset.subset_union_left fun η _ hη => by rw [conv_zero hφ hφ' η hη, zero_smul]
  have e2 : ∑ η ∈ convolutionSupport₂ hφ' hφ, UnitarySimilitudeShimura.conv K φ' φ η.out • Φ η.out =
      ∑ η ∈ convolutionSupport₂ hφ hφ' ∪ convolutionSupport₂ hφ' hφ, UnitarySimilitudeShimura.conv K φ' φ η.out • Φ η.out :=
    Finset.sum_subset Finset.subset_union_right fun η _ hη => by rw [conv_zero hφ' hφ η hη, zero_smul]
  rw [double hφ hφ' hΦ, double hφ' hφ hΦ, e1, e2, hc]
end core

section place
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (v : RamanujanSelberg.Pl k) {M : Type} [AddCommGroup M]

theorem sup_ind (t : GL (Fin r) (v.adicCompletion k)) :
    UnitarySimilitudeShimura.Hk.sup (ArtinGaloisProofs.HeckeCommutativity.isHeckeFunction_doubleCosetIndicator v t) = (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t).toFinset := by
  ext δ
  rw [UnitarySimilitudeShimura.Hk.mem_sup, Set.Finite.mem_toFinset, ArtinGaloisProofs.HeckeCommutativity.ind_out]
  split_ifs with h <;> simp [h]

theorem ind_one (t : GL (Fin r) (v.adicCompletion k)) {δ : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r}
    (h : δ ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t).toFinset) : ArtinGaloisProofs.HeckeCommutativity.ind v t δ.out = 1 := by
  rw [ArtinGaloisProofs.HeckeCommutativity.ind_out, if_pos ((Set.Finite.mem_toFinset _).1 h)]

theorem orbit_comm (t t' : GL (Fin r) (v.adicCompletion k)) (Φ : GL (Fin r) (v.adicCompletion k) → M)
    (hΦ : ∀ a ∈ RamanujanSelberg.KO v r, ∀ x, Φ (x * a) = Φ x) :
    ∑ a ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t).toFinset, ∑ b ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t').toFinset,
        Φ (a.out * b.out) =
      ∑ b ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t').toFinset, ∑ a ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite v t).toFinset,
        Φ (b.out * a.out) := by
  have h := sym (ArtinGaloisProofs.HeckeCommutativity.isHeckeFunction_doubleCosetIndicator v t) (ArtinGaloisProofs.HeckeCommutativity.isHeckeFunction_doubleCosetIndicator v t') hΦ
    (ArtinGaloisProofs.HeckeCommutativity.conv_comm v t t')
  rw [sup_ind, sup_ind] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [ind_one v t ha, one_smul]
    exact Finset.sum_congr rfl fun b hb => by rw [ind_one v t' hb, one_smul]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [ind_one v t' ha, one_smul]
    exact Finset.sum_congr rfl fun b hb => by rw [ind_one v t hb, one_smul]
end place
end ArtinGaloisProofs.SphericalSumsCommute
