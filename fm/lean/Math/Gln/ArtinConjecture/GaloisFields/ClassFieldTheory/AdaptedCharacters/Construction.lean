import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.ResidueCharacteristic
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open scoped Valued
noncomputable section
namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGalois.Pair

theorem unit_one {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (l : ℕ)
    (hl : (l : 𝓞 L) ∈ w.asIdeal) (a : 𝓞 L) : Valued.v (1 + (l : FinitePlaceCompletion w) * algebraMap L (FinitePlaceCompletion w) (a : L)) = 1 := by
  have h1 : Valued.v ((l : FinitePlaceCompletion w) * algebraMap L (FinitePlaceCompletion w) (a : L)) < 1 := by
    rw [map_mul]
    calc Valued.v (l : FinitePlaceCompletion w) * Valued.v (algebraMap L (FinitePlaceCompletion w) (a : L)) ≤ exp (-1 : ℤ) * 1 :=
          mul_le_mul' (val_int_mem hl) (val_int_le w a)
      _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; omega
  have e := Valuation.map_add_eq_of_lt_right (v := (Valued.v : Valuation (FinitePlaceCompletion w) ℤᵐ⁰))
    (x := (l : FinitePlaceCompletion w) * algebraMap L (FinitePlaceCompletion w) (a : L)) (y := 1) (by simpa using h1)
  rw [add_comm]; simpa using e

theorem norm_one_of {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (u : (FinitePlaceCompletion w)ˣ)
    (hu : Valued.v (u : FinitePlaceCompletion w) = 1) : ‖(u : FinitePlaceCompletion w)‖ = 1 := by
  have h1 : ‖(u : FinitePlaceCompletion w)‖ ≤ 1 := nle.2 hu.le
  have h2 : ‖((u⁻¹ : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)‖ ≤ 1 := nle.2 (by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
  rw [Units.val_inv_eq_inv_val, norm_inv] at h2
  have hp : 0 < ‖(u : FinitePlaceCompletion w)‖ := norm_pos_iff.2 u.ne_zero
  have : 1 ≤ ‖(u : FinitePlaceCompletion w)‖ := by
    by_contra hc; push Not at hc
    have : 1 < ‖(u : FinitePlaceCompletion w)‖⁻¹ := (one_lt_inv₀ hp).2 hc
    linarith
  linarith

end ArtinGaloisProofs.e_adapt

namespace ArtinGaloisProofs.e_adapt
open WeilDeligneTheory.F ArtinGalois.Pair

theorem adapt_of (hD : ArtinGalois.LocalGlobalCompatibilityInputs.Dens) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hR1 : ArtinGalois.EL.R1) :
    ArtinGalois.BaseChangeIntermediate.Adapt := by
  intro K M _ _ _ _ _ _
  classical
  obtain ⟨β, hβ⟩ := exists_gen K
  set b : M := algebraMap K M (β : K) with hb
  have hbi : IsIntegral ℤ b := (RingOfIntegers.isIntegral_coe β).algebraMap
  let S : Finset (M ≃ₐ[ℚ] M) := Finset.univ.filter fun g => ∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x
  let δ : (M ≃ₐ[ℚ] M) → 𝓞 M := fun g => ⟨g b - b, (hbi.map ((g : M →ₐ[ℚ] M).restrictScalars ℤ)).sub hbi⟩
  have hδ0 : ∀ g ∈ S, δ g ≠ 0 := by
    intro g hg h0
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hg).2
    have h1 : g b - b = 0 := congrArg Subtype.val h0
    exact hx (hβ M g (sub_eq_zero.1 h1) x)
  set P : 𝓞 M := ∏ g ∈ S, δ g with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 hδ0
  obtain ⟨N, hN0, hN⟩ := std_bd (K := M)
  refine ⟨(Ideal.absNorm (Ideal.span {P}) * Ideal.absNorm (Ideal.span {N})).primeFactors, fun Sg hSg => ?_⟩
  have hnd : ∀ l ∈ Sg, ¬ l ∣ Ideal.absNorm (Ideal.span {P}) ∧ ¬ l ∣ Ideal.absNorm (Ideal.span {N}) := by
    intro l hl
    have h1 := (hSg l hl).2
    rw [Nat.mem_primeFactors, not_and_or, not_and_or] at h1
    have hne : Ideal.absNorm (Ideal.span {P}) * Ideal.absNorm (Ideal.span {N}) ≠ 0 :=
      mul_ne_zero (absNorm_ne P hP0) (absNorm_ne N hN0)
    rcases h1 with h1 | h1 | h1
    · exact absurd (hSg l hl).1 h1
    · exact ⟨fun d => h1 (d.mul_right _), fun d => h1 (d.mul_left _)⟩
    · exact absurd hne h1
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ l ∈ Sg, (l : 𝓞 K) ∈ v.asIdeal}.Finite := by
    have hr : ((∏ l ∈ Sg, l : ℕ) : 𝓞 K) ≠ 0 := by
      rw [Nat.cast_ne_zero]; exact Finset.prod_ne_zero_iff.2 fun l hl => (hSg l hl).1.ne_zero
    refine (Ideal.finite_factors (I := Ideal.span {((∏ l ∈ Sg, l : ℕ) : 𝓞 K)}) (by simpa using hr)).subset ?_
    rintro v ⟨l, hl, hv⟩
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton, ← Finset.mul_prod_erase Sg (fun l => l) hl, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hv
  set T := hfin.toFinset with hT
  let ℓ : HeightOneSpectrum (𝓞 K) → ℕ := fun v =>
    if h : ∃ l ∈ Sg, (l : 𝓞 K) ∈ v.asIdeal then h.choose else 1
  have hℓT : ∀ v ∈ T, (ℓ v : 𝓞 K) ∈ v.asIdeal ∧ ℓ v ∈ Sg := by
    intro v hv
    have h := hfin.mem_toFinset.1 hv
    have e : ℓ v = h.choose := dif_pos h
    rw [e]
    exact ⟨h.choose_spec.2, h.choose_spec.1⟩
  have hℓ0 : ∀ v, ℓ v ≠ 0 := by
    intro v
    by_cases h : ∃ l ∈ Sg, (l : 𝓞 K) ∈ v.asIdeal
    · have e : ℓ v = h.choose := dif_pos h
      rw [e]; exact (hSg _ h.choose_spec.1).1.ne_zero
    · have e : ℓ v = 1 := dif_neg h
      rw [e]; exact one_ne_zero
  let ψK : ∀ v : HeightOneSpectrum (𝓞 K), AddChar (FinitePlaceCompletion v) Circle := fun v => (exists_std v).choose
  have hψK : ∀ v, Std (ψK v) := fun v => (exists_std v).choose_spec
  obtain ⟨χ, hn, hs, hχ⟩ := exists_chi hD T ℓ (fun v hv => (hℓT v hv).1) hℓ0 ψK hψK β
  refine ⟨χ, hn, hs, ?_⟩
  intro g ξ hmove hξn hξs hct l hl w hw
  have hl' : l.Prime := (hSg l hl).1
  have hl0 : l ≠ 0 := hl'.ne_zero
  obtain ⟨h, hhn, hhs, hae⟩ := bc (K := M) hM hB χ hn hs
  set σ : M ≃+* M := (g.symm : M ≃+* M) with hσ
  obtain ⟨h', hh'n, hh's, hae'⟩ :=
    @conj_form M M _ _ _ _ σ.toRingHom.toAlgebra hM hB σ.surjective h hhn hhs
  have hprod := ae_conj g χ h h' ξ hae hae' hct
  rw [((hR1 M M).1 ξ w hξn).1]
  intro hall
  have hlw : (l : 𝓞 M) ∈ w.asIdeal := hw
  have hbelow : ∀ w' : HeightOneSpectrum (𝓞 M), (l : 𝓞 M) ∈ w'.asIdeal →
      w'.under (𝓞 K) ∈ T ∧ ℓ (w'.under (𝓞 K)) = l := by
    intro w' hw'
    have hlv : (l : 𝓞 K) ∈ (w'.under (𝓞 K)).asIdeal := by
      show (algebraMap (𝓞 K) (𝓞 M) (l : 𝓞 K)) ∈ w'.asIdeal
      rw [map_natCast]; exact hw'
    have hvT : w'.under (𝓞 K) ∈ T := hfin.mem_toFinset.2 ⟨l, hl, hlv⟩
    exact ⟨hvT, prime_eq _ (hSg _ (hℓT _ hvT).2).1 hl' (hℓT _ hvT).1 hlv⟩
  have hχl : ∀ w' : HeightOneSpectrum (𝓞 M), (l : 𝓞 M) ∈ w'.asIdeal → ∀ u : (FinitePlaceCompletion (w'.under (𝓞 K)))ˣ,
      Valued.v ((u : FinitePlaceCompletion (w'.under (𝓞 K))) - 1) ≤ Valued.v (l : FinitePlaceCompletion (w'.under (𝓞 K))) →
      ArtinGalois.EL.loc χ (w'.under (𝓞 K)) u = (ψK (w'.under (𝓞 K)) (algebraMap K _ (β : K) *
        ((u : FinitePlaceCompletion (w'.under (𝓞 K))) - 1) * ((l : FinitePlaceCompletion (w'.under (𝓞 K))) ^ 2)⁻¹) : ℂ) := by
    intro w' hw' u hu
    obtain ⟨hvT, hℓv⟩ := hbelow w' hw'
    have := hχ _ hvT u (by rw [hℓv]; exact hu)
    rw [hℓv] at this
    exact this
  obtain ⟨ψw, hψw⟩ := exists_std w
  have hgs : g.symm ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨x, hx⟩ := hmove
    refine ⟨x, fun e => hx ?_⟩
    have := congrArg g e
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hδw : δ g.symm ∉ w.asIdeal := by
    intro hin
    refine not_mem_of_coprime P l hl' (hnd l hl).1 w hlw ?_
    rw [hP, ← Finset.mul_prod_erase S δ hgs]
    exact Ideal.mul_mem_right _ _ hin
  have hNw : N ∉ w.asIdeal := not_mem_of_coprime N l hl' (hnd l hl).2 w hlw
  obtain ⟨a, ha⟩ := nondeg hψw N (fun hy => hN w ψw 1 hψw one_pos hy) hNw l hlw hl0 (δ g.symm) hδw
  have hu0 : (1 + (l : FinitePlaceCompletion w) * algebraMap M (FinitePlaceCompletion w) (a : M)) ≠ 0 := fun e => by
    have := unit_one w l hlw a
    rw [e, map_zero] at this
    exact zero_ne_one this
  set u : (FinitePlaceCompletion w)ˣ := Units.mk0 _ hu0 with hu
  have hu1 := hall u (norm_one_of w u (unit_one w l hlw a))
  have e1 := local_component_baseChange_principal_unit hR1 χ h hn hhn hae w (w.under (𝓞 K)) rfl l hl0 (ψK _) (hψK _) β (hχl w hlw) ψw hψw a u rfl
  obtain ⟨f, hf, hloc⟩ := conj_loc hR1 σ h h' hhn hh'n hae' w
  have hlw0 : (l : 𝓞 M) ∈ (placeUnderRingEquiv σ w).asIdeal := by
    show RingOfIntegers.mapRingHom σ.toRingHom (l : 𝓞 M) ∈ w.asIdeal
    rw [map_natCast]; exact hlw
  obtain ⟨ψ0, hψ0⟩ := exists_std (placeUnderRingEquiv σ w)
  have hfu : ((Units.map f.symm.toRingHom.toMonoidHom u : (FinitePlaceCompletion (placeUnderRingEquiv σ w))ˣ) : FinitePlaceCompletion (placeUnderRingEquiv σ w)) =
      1 + (l : FinitePlaceCompletion (placeUnderRingEquiv σ w)) * algebraMap M (FinitePlaceCompletion (placeUnderRingEquiv σ w)) ((RingOfIntegers.mapRingHom σ.symm.toRingHom a : 𝓞 M) : M) := by
    have h2 : f (algebraMap M (FinitePlaceCompletion (placeUnderRingEquiv σ w)) (σ.symm (a : M))) = algebraMap M (FinitePlaceCompletion w) (a : M) := by
      rw [show f (algebraMap M (FinitePlaceCompletion (placeUnderRingEquiv σ w)) (σ.symm (a : M))) =
        f.toRingHom (algebraMap M (FinitePlaceCompletion (placeUnderRingEquiv σ w)) (σ.symm (a : M))) from rfl, hf.2]
      show algebraMap M (FinitePlaceCompletion w) (σ (σ.symm (a : M))) = _
      rw [RingEquiv.apply_symm_apply]
    show f.symm (1 + (l : FinitePlaceCompletion w) * algebraMap M (FinitePlaceCompletion w) (a : M)) = _
    rw [map_add, map_one, map_mul, map_natCast, ← h2, RingEquiv.symm_apply_apply]
    rfl
  have e2 := local_component_baseChange_principal_unit hR1 χ h hn hhn hae (placeUnderRingEquiv σ w) _ rfl l hl0 (ψK _) (hψK _) β (hχl _ hlw0) ψ0 hψ0
    (RingOfIntegers.mapRingHom σ.symm.toRingHom a) _ hfu
  have htr : ∀ x : M, Algebra.trace ℚ M (σ x) = Algebra.trace ℚ M x := fun x =>
    Algebra.trace_eq_of_algEquiv g.symm x
  have hpull := Std.uniq (std_pull σ hf (over_placeUnderRingEquiv σ w) htr hψw) hψ0
  have key := (hR1 M M).2.1 h ξ h' hhn hξn hh'n hprod w u
  rw [hloc u, e2, hu1, mul_one, e1, ← hpull] at key
  simp only [AddChar.compAddMonoidHom_apply] at key
  have e3 : f.toRingHom.toAddMonoidHom (algebraMap M (FinitePlaceCompletion (placeUnderRingEquiv σ w))
      (algebraMap K M (β : K) * ((RingOfIntegers.mapRingHom σ.symm.toRingHom a : 𝓞 M) : M)) * (l : FinitePlaceCompletion (placeUnderRingEquiv σ w))⁻¹) =
      algebraMap M (FinitePlaceCompletion w) (σ b * (a : M)) * (l : FinitePlaceCompletion w)⁻¹ := by
    show f.toRingHom _ = _
    rw [map_mul, map_inv₀, map_natCast, hf.2]
    show algebraMap M (FinitePlaceCompletion w) (σ (b * σ.symm (a : M))) * _ = _
    rw [map_mul σ, RingEquiv.apply_symm_apply]
  rw [e3] at key
  have key' := Circle.coe_inj.1 key
  apply ha
  have e4 : algebraMap M (FinitePlaceCompletion w) (((δ g.symm : 𝓞 M) : M) * (a : M)) * (l : FinitePlaceCompletion w)⁻¹ =
      algebraMap M (FinitePlaceCompletion w) (σ b * (a : M)) * (l : FinitePlaceCompletion w)⁻¹ - algebraMap M (FinitePlaceCompletion w) (b * (a : M)) * (l : FinitePlaceCompletion w)⁻¹ := by
    show algebraMap M (FinitePlaceCompletion w) ((g.symm b - b) * (a : M)) * _ = _
    rw [sub_mul, map_sub, sub_mul]
    rfl
  rw [e4, AddChar.map_sub_eq_div, key', div_self']


end ArtinGaloisProofs.e_adapt
