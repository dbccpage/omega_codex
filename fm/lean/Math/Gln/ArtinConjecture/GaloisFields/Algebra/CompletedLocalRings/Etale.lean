import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.IdempotentFactor
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] {𝔮 : Ideal S} [𝔮.IsPrime] {𝔭 : Ideal T} [𝔭.IsPrime]

theorem part_etale (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) (Q : Ideal (Hat 𝔭)) [Q.IsPrime]
    (hQ : Algebra.IsEtaleAt S (Q.comap (toHat 𝔭))) : letI := F.toAlgebra; Algebra.IsEtaleAt (Hat 𝔮) Q := by
  obtain ⟨e, he, -, G, H', hG, -, hH'G, hGH', hHR, hHL⟩ := core F hF
  letI := F.toAlgebra
  haveI : Algebra.FormallyEtale S (Localization.AtPrime (Q.comap (toHat 𝔭))) := hQ
  let H : TensorProduct S (Hat 𝔮) T →+* Hat 𝔭 := H'.comp (Ideal.Quotient.mk _)
  have hH_alg : ∀ r, H (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r) = F r := hHL
  have hH_inc : ∀ t, H (Algebra.TensorProduct.includeRight t) = toHat 𝔭 t := hHR
  have hH_e : H e = 1 := by
    have h0 : Ideal.Quotient.mk (Ideal.span {1 - e}) (1 - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at h0
    have : Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := h0.symm
    show H' _ = 1
    rw [this, map_one]
  have hH_ker : ∀ a, H a = 0 → a * e = 0 := by
    intro a ha
    have h1 : Ideal.Quotient.mk (Ideal.span {1 - e}) a = 0 := by
      have := RingHom.congr_fun hGH' (Ideal.Quotient.mk _ a)
      rw [RingHom.comp_apply, RingHom.id_apply] at this
      rw [← this]; show G (H a) = 0; rw [ha, map_zero]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    rw [← hc, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have hH_surj : ∀ b, ∃ a, H a = b := by
    intro b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (G b)
    exact ⟨a, by show H' _ = b; rw [ha]; exact RingHom.congr_fun hH'G b⟩
  have hH_tmul : ∀ r t, H (r ⊗ₜ[S] t) = F r * toHat 𝔭 t := by
    intro r t
    have e1 : r ⊗ₜ[S] t = algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r * Algebra.TensorProduct.includeRight t := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl
    rw [e1, map_mul, hH_alg, hH_inc]
  have hunit : ∀ s : (Q.comap (toHat 𝔭)).primeCompl,
      IsUnit (((algebraMap (Hat 𝔭) (Localization.AtPrime Q)).comp (toHat 𝔭)) s) := by
    intro s
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ Q _).2 s.2
  letI : Algebra S (Localization.AtPrime Q) :=
    ((algebraMap (Hat 𝔭) (Localization.AtPrime Q)).comp ((toHat 𝔭).comp (algebraMap S T))).toAlgebra
  let f2 : Localization.AtPrime (Q.comap (toHat 𝔭)) →+* Localization.AtPrime Q := IsLocalization.lift hunit
  have hf2 : ∀ t, f2 (algebraMap T _ t) = algebraMap (Hat 𝔭) (Localization.AtPrime Q) (toHat 𝔭 t) := fun t =>
    IsLocalization.lift_eq hunit t
  let f1a : Hat 𝔮 →ₐ[S] Localization.AtPrime Q :=
    { (algebraMap (Hat 𝔭) (Localization.AtPrime Q)).comp F with
      commutes' := fun s => by
        show algebraMap (Hat 𝔭) (Localization.AtPrime Q) (F (toHat 𝔮 s)) = _
        rw [hF.2]; rfl }
  let f2a : Localization.AtPrime (Q.comap (toHat 𝔭)) →ₐ[S] Localization.AtPrime Q :=
    { f2 with
      commutes' := fun s => by
        show f2 (algebraMap S _ s) = _
        rw [IsScalarTower.algebraMap_apply S T (Localization.AtPrime (Q.comap (toHat 𝔭))), hf2]; rfl }
  let ψ : TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭))) →ₐ[S] Localization.AtPrime Q := Algebra.TensorProduct.lift f1a f2a (fun _ _ => Commute.all _ _)
  have hψ : ∀ r x, ψ (r ⊗ₜ[S] x) = algebraMap (Hat 𝔭) (Localization.AtPrime Q) (F r) * f2 x := by
    intro r x; simp [ψ, f1a, f2a]
  let ι : TensorProduct S (Hat 𝔮) T →ₐ[S] TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭))) :=
    Algebra.TensorProduct.map (AlgHom.id S (Hat 𝔮)) (IsScalarTower.toAlgHom S T (Localization.AtPrime (Q.comap (toHat 𝔭))))
  have hι : ∀ r t, ι (r ⊗ₜ[S] t) = r ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) t := fun r t => rfl
  have hψι : ∀ a, ψ (ι a) = algebraMap (Hat 𝔭) (Localization.AtPrime Q) (H a) := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul r t => rw [hι, hψ, hf2, hH_tmul, map_mul]
  have hden : ∀ w : TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭))), ∃ (a : TensorProduct S (Hat 𝔮) T) (s : (Q.comap (toHat 𝔭)).primeCompl),
      w * (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s) = ι a := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, 1, by simp⟩
    | tmul r x =>
      obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Q.comap (toHat 𝔭)).primeCompl x
      refine ⟨r ⊗ₜ[S] t, s, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, IsLocalization.mk'_spec, hι]
    | add x y hx hy =>
      obtain ⟨a1, s1, h1⟩ := hx
      obtain ⟨a2, s2, h2⟩ := hy
      refine ⟨a1 * (1 ⊗ₜ[S] (s2 : T)) + a2 * (1 ⊗ₜ[S] (s1 : T)), s1 * s2, ?_⟩
      have hm : (1 : Hat 𝔮) ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) ((s1 * s2 : (Q.comap (toHat 𝔭)).primeCompl) : T) =
          (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s1) * (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s2) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Submonoid.coe_mul, map_mul]
      rw [map_add, map_mul, map_mul, hι, hι, ← h1, ← h2, hm]
      ring
  set Q' := (maximalIdeal (Localization.AtPrime Q)).comap ψ.toRingHom with hQ'
  have hnot : ∀ w, IsUnit (ψ w) → w ∈ Q'.primeCompl := by
    intro w hw h
    exact (show ψ w ∈ maximalIdeal (Localization.AtPrime Q) from h) hw
  letI : Algebra (TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭)))) (Localization.AtPrime Q) := ψ.toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (Localization.AtPrime Q) Q' := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨w, hw⟩
      by_contra h
      exact hw (show ψ w ∈ maximalIdeal (Localization.AtPrime Q) from h)
    · intro z
      obtain ⟨⟨b, c⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
      obtain ⟨a, rfl⟩ := hH_surj b
      obtain ⟨ac, hac⟩ := hH_surj c
      have hcu : IsUnit (ψ (ι ac)) := by
        rw [hψι, hac]; exact IsLocalization.map_units (Localization.AtPrime Q) c
      refine ⟨⟨ι a, ⟨ι ac, hnot _ hcu⟩⟩, ?_⟩
      show _ * ψ (ι ac) = ψ (ι a)
      rw [hψι, hψι, hac]
      exact IsLocalization.mk'_spec _ _ _
    · intro x y hxy
      have hw : ψ (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hxy
      obtain ⟨a, s, hs⟩ := hden (x - y)
      have ha : algebraMap (Hat 𝔭) (Localization.AtPrime Q) (H a) = 0 := by
        rw [← hψι, ← hs, map_mul, hw, zero_mul]
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).1 ha
      obtain ⟨am, ham⟩ := hH_surj (m : Hat 𝔭)
      have hk : am * a * e = 0 := hH_ker _ (by rw [map_mul, ham, hm])
      have hcu : IsUnit (ψ (ι am * ι e * (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s))) := by
        rw [map_mul, map_mul, hψι, hψι, hH_e, map_one, mul_one, ham, hψ, map_one, map_one, one_mul, hf2]
        exact (IsLocalization.map_units (Localization.AtPrime Q) m).mul (hunit s)
      refine ⟨⟨_, hnot _ hcu⟩, ?_⟩
      rw [← sub_eq_zero, ← mul_sub]
      show ι am * ι e * (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s) * (x - y) = 0
      calc ι am * ι e * (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s) * (x - y)
          = ι am * ι e * ((x - y) * (1 ⊗ₜ[S] algebraMap T (Localization.AtPrime (Q.comap (toHat 𝔭))) s)) := by ring
        _ = ι (am * a * e) := by rw [hs, map_mul, map_mul]; ring
        _ = 0 := by rw [hk, map_zero]
  have hsc : ∀ r, algebraMap (Hat 𝔮) (Localization.AtPrime Q) r = ψ (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭)))) r) := by
    intro r
    rw [IsScalarTower.algebraMap_apply (Hat 𝔮) (Hat 𝔭) (Localization.AtPrime Q) r, Algebra.TensorProduct.algebraMap_apply, hψ,
      map_one, mul_one]
    rfl
  haveI : IsScalarTower (Hat 𝔮) (TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭)))) (Localization.AtPrime Q) :=
    IsScalarTower.of_algebraMap_eq (R := Hat 𝔮) (S := TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭)))) (A := Localization.AtPrime Q) hsc
  haveI : Algebra.FormallyEtale (TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭)))) (Localization.AtPrime Q) := Algebra.FormallyEtale.of_isLocalization Q'.primeCompl
  exact Algebra.FormallyEtale.comp (Hat 𝔮) (TensorProduct S (Hat 𝔮) (Localization.AtPrime (Q.comap (toHat 𝔭)))) (Localization.AtPrime Q)

end ArtinGaloisProofs.AdicCompletionFacts
