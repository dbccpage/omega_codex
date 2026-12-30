import Mathlib
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.LocalCompletionFlat

theorem exists_lift_adic {R S : Type*} [CommRing R] [CommRing S] (J : Ideal R) (I : Ideal S)
    [IsAdicComplete I S] (f : R →+* S) (h : J ≤ I.comap f) :
    ∃ F : AdicCompletion J R →+* S, ∀ a, F (algebraMap R _ a) = f a := by
  have hle (n : ℕ) : J ^ n ≤ (I ^ n).comap f :=
    (Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow _ _)
  let g (n : ℕ) := (Ideal.quotientMap (I ^ n) f (hle n)).comp (AdicCompletion.evalₐ J n).toRingHom
  have hg (n a) : g n (algebraMap R _ a) = Ideal.Quotient.mk _ (f a) := by simp [g]
  refine ⟨IsAdicComplete.liftRingHom I g (fun {m n} hmn => RingHom.ext fun z => ?_), fun a => ?_⟩
  · obtain ⟨z, rfl⟩ := AdicCompletion.mk_surjective J R z
    have := congrArg (Ideal.quotientMap (I ^ m) f (hle m)) (AdicCompletion.Ideal.mk_eq_mk J hmn z)
    simpa [g] using this
  · rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
      IsAdicComplete.mk_liftRingHom, hg]

theorem isNoetherianRing_completion (A : Type*) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) := by
  obtain ⟨k, g, hg⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.1 (maximalIdeal A).fg_of_isNoetherianRing
  let R := AdicCompletion (maximalIdeal A) A
  let I := MvPolynomial.idealOfVars (Fin k) A
  let f0 : MvPolynomial (Fin k) A →+* R :=
    (algebraMap A R).comp (MvPolynomial.aeval g).toRingHom
  have hI : I.map f0 = maximalIdeal R := by
    have e : Ideal.span (Set.range g) = maximalIdeal A := hg
    rw [AdicCompletion.maximalIdeal_eq_map]
    calc Ideal.map f0 I = Ideal.map (algebraMap A R) (Ideal.span (Set.range g)) := ?_
      _ = _ := by rw [e]
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    rw [← Set.range_comp, ← Set.range_comp]
    congr 1
    funext i
    simp [f0]
  have hle : I ≤ (maximalIdeal R).comap f0 := Ideal.map_le_iff_le_comap.1 hI.le
  obtain ⟨F, hF⟩ := exists_lift_adic I (maximalIdeal R) f0 hle
  have : IsNoetherianRing (AdicCompletion I (MvPolynomial (Fin k) A)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin k) A).toRingEquiv
  have : IsPrecomplete (I.map (algebraMap _ (AdicCompletion I (MvPolynomial (Fin k) A))))
      (AdicCompletion I (MvPolynomial (Fin k) A)) :=
    (AdicCompletion.isAdicComplete_self I (MvPolynomial.idealOfVars_fg (Fin k) A)).toIsPrecomplete
  have hcomp : F.comp (algebraMap _ (AdicCompletion I (MvPolynomial (Fin k) A))) = f0 :=
    RingHom.ext hF
  have hmap : (I.map (algebraMap _ (AdicCompletion I (MvPolynomial (Fin k) A)))).map F =
      maximalIdeal R := by
    rw [Ideal.map_map, hcomp, hI]
  have : IsHausdorff ((I.map (algebraMap _ (AdicCompletion I (MvPolynomial (Fin k) A)))).map F) R := by
    rw [hmap]; infer_instance
  have hs : Function.Surjective F := by
    apply surjective_of_mk_map_comp_surjective (I := I.map (algebraMap _ (AdicCompletion I (MvPolynomial (Fin k) A))))
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a', ha'⟩ := AdicCompletion.residueField_map_bijective (R := A) |>.2 (residue R y)
    obtain ⟨a, rfl⟩ := residue_surjective a'
    refine ⟨algebraMap (MvPolynomial (Fin k) A) _ (MvPolynomial.C a), ?_⟩
    rw [RingHom.comp_apply, hF, Ideal.Quotient.eq, hmap]
    rw [ResidueField.map_residue] at ha'
    have := (Ideal.Quotient.eq (I := maximalIdeal R)).1 ha'
    simpa [f0] using this
  exact isNoetherianRing_of_surjective _ _ F hs

end ArtinGaloisProofs.LocalCompletionFlat
