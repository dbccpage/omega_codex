import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.IteratedPowerSeries
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {d : ℕ}


theorem psi_k0 (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) (a : (MvPowerSeries (Fin d) (OE E))) :
    psi E t ht (k0 fd a) = MvPowerSeries.map (toE E) a := by
  have e : (psi E t ht).comp (k0 (d := d) fd) = MvPowerSeries.map (toE E) :=
    Ultrapatching.ringHom_ext_of_hausdorff (Ideal.span (Set.range X))
      (fun a => by simp [k0_C, psi_C, map_C])
      (fun i => by simp [k0_X, psi_X_inl, map_X])
      (fun i => by rw [RingHom.comp_apply, k0_X, psi_X_inl]; exact Ideal.subset_span ⟨i, rfl⟩)
  exact RingHom.congr_fun e a

def iteratedSubstitution (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) →+* MvPowerSeries (Fin d) E :=
  (psi E t ht).comp (kk fd)

theorem iteratedSubstitution_C (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) (a : (MvPowerSeries (Fin d) (OE E))) :
    iteratedSubstitution fd ht (C a) = MvPowerSeries.map (toE E) a := by
  rw [iteratedSubstitution, RingHom.comp_apply, kk_C_eq_k0, psi_k0]

theorem iteratedSubstitution_X (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) (i : Fin d) :
    iteratedSubstitution fd ht (X i) = ((p : E)⁻¹) • X i ^ t := by
  rw [iteratedSubstitution, RingHom.comp_apply, kk_X_eq_X_inr, psi_X_inr]

theorem iteratedSubstitution_toIterated (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) (g : (MvPowerSeries (Fin d ⊕ Fin d) (OE E))) :
    iteratedSubstitution fd ht (th fd g) = psi E t ht g := by
  rw [iteratedSubstitution, RingHom.comp_apply, kk_apply_th]

def IteratedPolydiscRelationIdeal (t : ℕ) : Ideal (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E))) :=
  Ideal.span (Set.range fun i : Fin d => C (X i) ^ t - (p : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E)))) * X i)

theorem ker_le_Ih (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) {F : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E)))}
    (hF : iteratedSubstitution fd ht F = 0) : F ∈ IteratedPolydiscRelationIdeal (E := E) (p := p) t := by
  have h1 := ker_le_polydiscRelationIdeal E t fd ht (g := kk fd F) hF
  have h2 := Ideal.mem_map_of_mem (th fd) h1
  rw [iteratedPowerSeries_leftInverse] at h2
  refine (Ideal.map_le_iff_le_comap.2 ?_) h2
  rw [PolydiscRelationIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_pow, map_mul, map_natCast, th_X, th_X]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem iteratedSubstitution_relation (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 0 < t) (i : Fin d) :
    iteratedSubstitution fd ht (C (X i) ^ t - (p : (MvPowerSeries (Fin d) (MvPowerSeries (Fin d) (OE E)))) * X i) = 0 := by
  rw [map_sub, map_pow, map_mul, map_natCast, iteratedSubstitution_C, iteratedSubstitution_X, map_X, smul_eq_C_mul, ← mul_assoc,
    p_C_inv, one_mul, sub_self]

theorem exists_ringHom_lift_of_mem_range₂ {S B M : Type} [CommRing S] [CommRing B] [CommRing M] (ιB : B →+* M)
    (hB : Function.Injective ιB) (f : S →+* M) (h : ∀ s, f s ∈ ιB.range) :
    ∃ Φ : S →+* B, ∀ s, ιB (Φ s) = f s := by
  let e : B ≃+* ιB.range := RingEquiv.ofBijective ιB.rangeRestrict
    ⟨fun x y hxy => hB (congrArg Subtype.val hxy), ιB.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (f.codRestrict ιB.range h),
    fun s => congrArg Subtype.val (e.apply_symm_apply _)⟩

end ArtinGaloisProofs.PointPowerSeriesRing
