import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.NormSurjectiveSteps
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cen_gen {P' P : Type} [Group P'] [Group P] [Finite P'] (q : P' →* P)
    (hP : IsPGroup p P') (hc : Nat.card q.ker = p) :
    ∃ z : P', q z = 1 ∧ orderOf z = p ∧ (∀ x, x * z = z * x) ∧
      ∀ k, q k = 1 → ∃ n : ℕ, z ^ n = k := by
  have h0 := (hP.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    q.ker (hc ▸ dvd_rfl) (a := 1) (by intro g; exact smul_one g)
  obtain ⟨b, hb, hb1⟩ := h0
  have hbp : b ^ p = 1 := by rw [← hc]; exact pow_card_eq_one'
  refine ⟨b.1, b.2, ?_, ?_, ?_⟩
  · apply orderOf_eq_prime
    · exact congrArg Subtype.val hbp
    · intro h; exact hb1 (Subtype.ext h.symm)
  · intro x
    have h1 := congrArg Subtype.val (hb (ConjAct.toConjAct x))
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  · intro k hk
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card hc (g := b) (g' := ⟨k, hk⟩) (Ne.symm hb1)
    exact ⟨n, congrArg Subtype.val hn⟩

theorem cen_lc_eval (β : PadicAlgebraicClosure p) : IsLocallyConstant (fun σ : padicAbsGaloisGroup p => σ β) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (padicAbsGaloisGroup p) β : Set (padicAbsGaloisGroup p)),
    (stabilizer_isOpen_of_isIntegral β).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simp
  · intro τ hτ
    have h1 : (σ⁻¹ * τ) β = β := hτ
    have h2 := congrArg σ h1
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h2
    exact h2

theorem cen_lc_eval' (H : Subgroup (padicInertiaSubgroup p)) (β : PadicAlgebraicClosure p) :
    IsLocallyConstant (fun h : H => ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β) :=
  (cen_lc_eval β).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)

theorem exists_rootsOfUnity_trivialisation {H : Subgroup (padicInertiaSubgroup p)} {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p)
    (hζH : ζ ∈ InertiaFixedElements₂ p H) (fv : H → PadicAlgebraicClosure p) (av : H → H → ℕ)
    (hfv : ∀ g h, ζ ^ av g h * fv (g * h) = fv g * ((g : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (fv h))
    (γ : PadicAlgebraicClosure p) (hγ0 : γ ≠ 0) (hγ : ∀ h : H, fv h ^ p * γ = ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) γ) :
    ∃ (β : PadicAlgebraicClosure p) (e : H → PadicAlgebraicClosure p), (∀ h, e h ^ p = 1) ∧
      (∀ g h, ζ ^ av g h * e (g * h) = e g * e h) ∧
      ∀ h : H, e h = fv h * β / ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq γ hp
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hβ
    exact hγ0 hβ.symm
  have hβh : ∀ h : H, ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β ≠ 0 := fun h => by
    simpa using hβ0
  have hep : ∀ h : H, (fv h * β / ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β) ^ p = 1 := by
    intro h
    rw [div_pow, mul_pow, hβ, hγ, ← map_pow, hβ]
    exact div_self (by simpa using hγ0)
  have hfix : ∀ g h : H, ((g : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
      (fv h * β / ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β) = fv h * β / ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β := by
    intro g h
    obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one (hep h)
    rw [← hi, map_pow, hζH _ g.2]
  refine ⟨β, fun h => fv h * β / ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β, hep, ?_, fun _ => rfl⟩
  intro g h
  show ζ ^ av g h * (fv (g * h) * β / (((g * h : H) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β) =
    (fv g * β / ((g : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β) * (fv h * β / ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) β)
  rw [← hfix g h, map_div₀, map_mul, ← cen_mul_apply, ← mul_div_assoc, ← mul_assoc, hfv]
  have h1 := hβh g
  have h2 := hβh (g * h)
  field_simp

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
