import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PolarMeasure.TorusJet
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PolarMeasure.FiniteDifferences
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolarMeasureRelations
open ArtinAllFields ArtinAllFields.EF.BlockStep₂ ArtinSoluble Iwasawa ArtinAllFields.CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

theorem exists_polar_lift (C : Ctx F W) (𝔯 : Rings p W) {χ : F.G →* 𝔯.Λˣ} (small : ∀ g, ¬ IsUnit ((χ g : 𝔯.Λ) - 1))
    (level : ∀ g, toG C.S g = 1 → χ g = 1) (c : ℤ_[p]) {η : F.G → ZMod p} (add : ∀ g h, η (g * h) = η g + η h)
    (tor : ∀ g, toG C.S g = 1 → η g = 0) :
    ∃ (ν : DeepModulusLetter C.S 𝔯.Λ) (a b : 𝔯.Λ), IsUnit a ∧ ν.Polar χ ∧ ((∀ g, η g = 0) → b = 0) ∧ ∀ g : F.G,
      (p : 𝔯.Λ) ∣ C.bd 𝔯 χ ν.l (toG ν.T g) - (((χ g)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * (a * (padicIntHom p 𝔯.Λ c + ((η g).val : 𝔯.Λ)) + b) := by
  classical
  have cnl : CA.IsCNL ℤ_[p] := {}
  have : IsLocalHom (padicIntHom p 𝔯.Λ) := isLocalHom_padicIntHom
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p := charP_residueField ℤ_[p] (Fact.out : p.Prime)
  have hpΛ : (p : 𝔯.Λ) ∈ IsLocalRing.maximalIdeal 𝔯.Λ := PComplete.mem_maximalIdeal p 𝔯.Λ
  have mdl : IsDeepModulus C.S C.S := ⟨⟨le_rfl, fun w h h' => (h' h).elim⟩, fun w h h' => (h' h).elim⟩
  have out_eq : ∀ x : ClassGroupModTorsion C.S, toG C.S x.out = x := fun x => Function.surjInv_eq (toG_surjective C.S) x
  have hdiv : ∀ g : F.G, toG C.S (g⁻¹ * (toG C.S g).out) = 1 := fun g => by rw [map_mul, map_inv, out_eq, inv_mul_cancel]
  have hχ : ∀ g : F.G, χ (toG C.S g).out = χ g := fun g => by
    rw [← mul_inv_cancel_left g (toG C.S g).out, map_mul χ, level _ (hdiv g), mul_one]
  have hη : ∀ g : F.G, η (toG C.S g).out = η g := fun g => by
    rw [← mul_inv_cancel_left g (toG C.S g).out, add, tor _ (hdiv g), add_zero]
  have hχm : ∀ x y : ClassGroupModTorsion C.S, χ (x * y).out = χ x.out * χ y.out := fun x y => by
    rw [show x * y = toG C.S (x.out * y.out) by rw [map_mul, out_eq, out_eq], hχ, map_mul]
  have hηm : ∀ x y : ClassGroupModTorsion C.S, η (x * y).out = η x.out + η y.out := fun x y => by
    rw [show x * y = toG C.S (x.out * y.out) by rw [map_mul, out_eq, out_eq], hη, add]
  obtain ⟨r, -, cc, -⟩ := exists_coords C.S
  have hζ := zeta_not_mem_maximalIdeal_pow C.large.l2 cc (IsLocalRing.residue ℤ_[p])
  have hcard : C.S.primes.card - 1 + 1 = C.S.primes.card := Nat.sub_one_add_one fun z => hζ (by simp [z])
  obtain ⟨ℓ, hℓ, A1, A2⟩ := exists_polar_letter_padicInt cc (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta) hζ c (fun x => η x.out) hηm
  let k₀ : ClassGroupModTorsion C.S → 𝔯.Λ := fun y => padicIntHom p 𝔯.Λ (ℓ y)
  have hk₀ : IsLetter k₀ := hℓ.map (padicIntHom p 𝔯.Λ)
  let ψ : ClassGroupModTorsion C.S →* 𝔯.Λˣ :=
    { toFun := fun y => (χ y.out)⁻¹
      map_one' := by
        show (χ (1 : ClassGroupModTorsion C.S).out)⁻¹ = 1
        rw [level _ (out_eq 1), inv_one]
      map_mul' := fun x y => by
        show (χ (x * y).out)⁻¹ = (χ x.out)⁻¹ * (χ y.out)⁻¹
        rw [hχm, mul_inv] }
  have hsmall : ∀ y, (ψ y : 𝔯.Λ) - 1 ∈ IsLocalRing.maximalIdeal 𝔯.Λ := fun y => by
    have hm : (χ y.out : 𝔯.Λ) - 1 ∈ IsLocalRing.maximalIdeal 𝔯.Λ :=
      (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (small _))
    have e : ((ψ y : 𝔯.Λˣ) : 𝔯.Λ) - 1 = -(((χ y.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * ((χ y.out : 𝔯.Λ) - 1) := by
      show (((χ y.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) - 1 = _
      have hb : (((χ y.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * (χ y.out : 𝔯.Λ) = 1 := Units.inv_mul _
      linear_combination hb
    rw [e]; exact Ideal.mul_mem_left _ _ hm
  have hψl : IsLetter fun y => (ψ y : 𝔯.Λ) := isLetter_chr hpΛ ψ hsmall
  let chb : ClassGroupModTorsion C.S →* 𝔯.Λˣ :=
    { toFun := fun y => χ y.out
      map_one' := by
        show χ (1 : ClassGroupModTorsion C.S).out = 1
        exact level _ (out_eq 1)
      map_mul' := fun x y => hχm x y }
  have hchb : ∀ g, chb (toG C.S g) = χ g := hχ
  let kl : ClassGroupModTorsion C.S → 𝔯.Λ := fun y => (((χ y.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * k₀ y
  have hkl : IsLetter kl := hψl.mul hk₀
  let ν : DeepModulusLetter C.S 𝔯.Λ := ⟨C.S, mdl, kl, hkl⟩
  have polarization_condition : ν.Polar χ := by
    unfold DeepModulusLetter.Polar
    refine ⟨rfl, fun g a => ?_⟩
    have hmem : mapCoeff (ClassGroupModTorsion C.S) (IsLocalRing.residue ℤ_[p])
        (of ℤ_[p] (toG C.S g) * ∏ v, (1 - of ℤ_[p] (toG C.S (a v)))) ∈
        IsLocalRing.maximalIdeal (Iwasawa (IsLocalRing.ResidueField ℤ_[p]) (ClassGroupModTorsion C.S)) ^ (C.S.primes.card - 1 + 1) := by
      rw [hcard]
      simp only [map_mul, map_prod, map_sub, map_one, mapCoeff_of]
      refine Ideal.mul_mem_left _ _ ?_
      have := Ideal.prod_mem_prod (s := (Finset.univ : Finset C.S.primes))
        (I := fun _ => IsLocalRing.maximalIdeal (Iwasawa (IsLocalRing.ResidueField ℤ_[p]) (ClassGroupModTorsion C.S)))
        (x := fun v => 1 - of (IsLocalRing.ResidueField ℤ_[p]) (toG C.S (a v)))
        fun v _ => by rw [← neg_sub]; exact neg_mem (CyclicPatchedModules.PolarWords.of_mem _)
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at this
    have hA1 := A1 _ hmem
    rw [integ_subsets hℓ] at hA1
    have term : ∀ J : Finset C.S.primes, (∏ v ∈ J, -(χ (a v) : 𝔯.Λ)) * kl (toG C.S g * ∏ v ∈ J, toG C.S (a v)) =
        (((χ g)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * padicIntHom p 𝔯.Λ ((-1) ^ J.card * ℓ (toG C.S g * ∏ v ∈ J, toG C.S (a v))) := fun J => by
      have hU : ((∏ v ∈ J, χ (a v) : 𝔯.Λˣ) : 𝔯.Λ) * (((∏ v ∈ J, χ (a v))⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) = 1 := Units.mul_inv _
      have h1 : (∏ v ∈ J, -(χ (a v) : 𝔯.Λ)) = (-1) ^ J.card * ((∏ v ∈ J, χ (a v) : 𝔯.Λˣ) : 𝔯.Λ) := by
        rw [Finset.prod_neg, Units.coe_prod]
      have h2 : kl (toG C.S g * ∏ v ∈ J, toG C.S (a v)) = (((χ g)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) *
          (((∏ v ∈ J, χ (a v))⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * k₀ (toG C.S g * ∏ v ∈ J, toG C.S (a v)) := by
        show (((chb (toG C.S g * ∏ v ∈ J, toG C.S (a v)))⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * _ = _
        rw [map_mul chb, map_prod chb]
        simp only [hchb]
        rw [mul_inv, Units.val_mul]
      have h3 : padicIntHom p 𝔯.Λ ((-1) ^ J.card * ℓ (toG C.S g * ∏ v ∈ J, toG C.S (a v))) =
          (-1) ^ J.card * k₀ (toG C.S g * ∏ v ∈ J, toG C.S (a v)) := by
        rw [map_mul, map_pow, map_neg, map_one]
      rw [h1, h2, h3]
      linear_combination ((-1) ^ J.card * (((χ g)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * k₀ (toG C.S g * ∏ v ∈ J, toG C.S (a v))) * hU
    show (p : 𝔯.Λ) ∣ ∑ J : Finset C.S.primes, (∏ v ∈ J, -(χ (a v) : 𝔯.Λ)) * kl (toG C.S g * ∏ v ∈ J, toG C.S (a v))
    rw [Finset.sum_congr rfl fun J _ => term J, ← Finset.mul_sum, ← map_sum]
    refine dvd_mul_of_dvd_right ?_ _
    have := map_dvd (padicIntHom p 𝔯.Λ) hA1
    rwa [map_natCast] at this
  obtain ⟨u, hu⟩ := Ctx.zeta_assoc C 𝔯 mdl
  have hZ : C.zeta 𝔯 C.S = (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) *
      mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta) := by
    rw [← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]
  have hconv' : ∀ y, conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ y =
      padicIntHom p 𝔯.Λ (conv (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta) ℓ y) := fun y =>
    (ArtinAllFields.CyclicPatchedModules.LetterLinearForms.left hℓ y).integ_map _ (padicIntHom p 𝔯.Λ)
  let ηf : ClassGroupModTorsion C.S → 𝔯.Λ := fun h => ((η h.out).val : 𝔯.Λ)
  have hηp : ∀ y : ClassGroupModTorsion C.S, η (y ^ p).out = 0 := fun y => by
    have hpow : ∀ m : ℕ, η (y ^ m).out = m • η y.out := fun m => by
      induction m with
      | zero => rw [pow_zero, zero_smul]; exact tor _ (out_eq 1)
      | succ m ih => rw [pow_succ, hηm, ih, succ_nsmul]
    rw [hpow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hηf : IsLetter ηf := fun n => ⟨{ toSubgroup := (powMonoidHom (p ^ 1)).range, isOpen' := IsFiniteZpModule.isOpen_range_pow _ 1 },
    fun g h hh => by
      obtain ⟨y, rfl⟩ := hh
      show ((η (g * y ^ p ^ 1).out).val : 𝔯.Λ) - ((η g.out).val : 𝔯.Λ) ∈ _
      rw [pow_one, hηm, hηp, add_zero, sub_self]
      exact zero_mem _⟩
  have h1l : IsLetter fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ) := isLetter_const 1
  have mult : ∀ μ μ' : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S),
      integ (μ * μ') (fun _ => (1 : 𝔯.Λ)) = integ μ (fun _ => (1 : 𝔯.Λ)) * integ μ' (fun _ => (1 : 𝔯.Λ)) := fun μ μ' => by
    rw [← h1l.integ_conv]
    have e : conv μ (fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ)) = integ μ (fun _ => (1 : 𝔯.Λ)) • fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ) := by
      funext x; simp [conv]
    rw [e, h1l.integ_smul]
  have ha : IsUnit (integ (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) fun _ => (1 : 𝔯.Λ)) := by
    have hab : (integ (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) fun _ => (1 : 𝔯.Λ)) * (integ (↑u : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) fun _ => (1 : 𝔯.Λ)) = 1 := by
      rw [← mult, Units.inv_mul, ← map_one (of 𝔯.Λ), h1l.integ_of]
    exact ⟨⟨_, _, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have hbd : ∀ x : ClassGroupModTorsion C.S, C.bd 𝔯 χ kl x = (((χ x.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * conv (C.zeta 𝔯 C.S) k₀ x := fun x => by
    have e : (fun h => kl (x * h) * (χ h.out : 𝔯.Λ)) = (((χ x.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) • fun h => k₀ (x * h) := by
      funext h
      have hb : (((χ h.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * (χ h.out : 𝔯.Λ) = 1 := Units.inv_mul _
      show (((χ (x * h).out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * k₀ (x * h) * (χ h.out : 𝔯.Λ) = (((χ x.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * k₀ (x * h)
      rw [hχm, mul_inv, Units.val_mul]
      linear_combination ((((χ x.out)⁻¹ : 𝔯.Λˣ) : 𝔯.Λ) * k₀ (x * h)) * hb
    show integ (C.zeta 𝔯 C.S) (fun h => kl (x * h) * (χ h.out : 𝔯.Λ)) = _
    rw [e, (ArtinAllFields.CyclicPatchedModules.LetterLinearForms.left hk₀ x).integ_smul]
    rfl
  refine ⟨ν, integ (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) (fun _ => (1 : 𝔯.Λ)), integ (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) ηf, ha, polarization_condition,
    fun h0 => ?_, fun g => ?_⟩
  · have e : ηf = (0 : 𝔯.Λ) • fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ) := by funext h; simp [ηf, h0]
    rw [e, h1l.integ_smul, zero_mul]
  · show (p : 𝔯.Λ) ∣ C.bd 𝔯 χ kl (toG C.S g) - _
    rw [hbd, hχ]
    have hconv : conv (C.zeta 𝔯 C.S) k₀ (toG C.S g) = integ (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S))
        (fun h => conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ (toG C.S g * h)) := by
      rw [hZ, hk₀.conv_mul]; rfl
    have hL1 : IsLetter fun h => conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ (toG C.S g * h) :=
      ArtinAllFields.CyclicPatchedModules.LetterLinearForms.left (hk₀.conv_isLetter _) _
    have hL2 : IsLetter ((padicIntHom p 𝔯.Λ c + ((η (toG C.S g).out).val : 𝔯.Λ)) • (fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ)) + ηf) :=
      (h1l.smul _).add hηf
    have hm : ∀ h, (fun h => conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ (toG C.S g * h)) h -
        ((padicIntHom p 𝔯.Λ c + ((η (toG C.S g).out).val : 𝔯.Λ)) • (fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ)) + ηf) h ∈ Ideal.span {(p : 𝔯.Λ)} := fun h => by
      rw [Ideal.mem_span_singleton]
      have d1 : (p : 𝔯.Λ) ∣ conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ (toG C.S g * h) -
          (padicIntHom p 𝔯.Λ c + ((η (toG C.S g * h).out).val : 𝔯.Λ)) := by
        have := map_dvd (padicIntHom p 𝔯.Λ) (A2 (toG C.S g * h))
        rwa [map_natCast, map_sub, map_add, map_natCast, ← hconv'] at this
      have d2 := val_add_dvd (R := 𝔯.Λ) (η (toG C.S g).out) (η h.out)
      rw [← hηm] at d2
      have e : (fun h => conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ (toG C.S g * h)) h -
          ((padicIntHom p 𝔯.Λ c + ((η (toG C.S g).out).val : 𝔯.Λ)) • (fun _ : ClassGroupModTorsion C.S => (1 : 𝔯.Λ)) + ηf) h =
          (conv (mapCoeff (ClassGroupModTorsion C.S) (padicIntHom p 𝔯.Λ) (push ℤ_[p] (ClassGroupModTorsion.mk C.S) C.S.zeta)) k₀ (toG C.S g * h) -
            (padicIntHom p 𝔯.Λ c + ((η (toG C.S g * h).out).val : 𝔯.Λ))) -
          (((η (toG C.S g).out).val : 𝔯.Λ) + ((η h.out).val : 𝔯.Λ) - ((η (toG C.S g * h).out).val : 𝔯.Λ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, ηf]; ring
      rw [e]; exact dvd_sub d1 d2
    have hc := hL1.integ_congr_mod (↑u⁻¹ : Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) hL2 hm
    rw [(h1l.smul _).integ_add _ hηf, h1l.integ_smul, hη] at hc
    rw [hconv, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [← Ideal.mem_span_singleton]
    convert hc using 2
    ring

end ArtinAllFieldsProofs.PolarMeasureRelations
