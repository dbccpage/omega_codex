import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions Polynomial

noncomputable section
namespace ArtinGaloisProofs.b1_b21

lemma exists_prim (q : ℕ) (hq : 0 < q) : ∃ ζ : Qb, IsPrimitiveRoot ζ q := by
  haveI : NeZero (q : Qb) := ⟨by exact_mod_cast hq.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic q Qb)
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hq).ne')
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

theorem ram_char (l q : ℕ) (hl : l.Prime) (hq : q.Prime) (hdvd : l ∣ q - 1) (P : Ideal Zb) [P.IsPrime]
    (hqP : (q : Zb) ∈ P) :
    ∃ χ : G → ZMod l, (∀ a b, χ (a * b) = χ a + χ b) ∧
      (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a, ∀ h ∈ Gal F1, χ (a * h) = χ a) ∧ ∃ g ∈ Ine P, χ g ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < l) := ⟨hl.one_lt⟩
  obtain ⟨ζ, hζ⟩ := exists_prim q hq.pos
  set N : Fld := IntermediateField.adjoin ℚ {ζ} with hNdef
  haveI : IsCyclotomicExtension {q} ℚ N := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : FiniteDimensional ℚ N :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)
  haveI : NumberField N := NumberField.mk
  haveI : IsGalois ℚ N := IsCyclotomicExtension.isGalois {q} ℚ N
  let ζN : N := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζN : IsPrimitiveRoot ζN q := IsPrimitiveRoot.of_map_of_injective (f := algebraMap N Qb)
    (show IsPrimitiveRoot (algebraMap N Qb ζN) q from hζ) (algebraMap N Qb).injective
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod l)) ∣ orderOf γ := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, orderOf_eq_card_of_forall_mem_zpowers hγ,
      Nat.card_eq_fintype_card, ZMod.card_units]
    exact hdvd
  let f : (ZMod q)ˣ →* Multiplicative (ZMod l) := monoidHomOfForallMemZpowers hγ hord
  let E := IsCyclotomicExtension.Rat.galEquivZMod q N
  let R : G →* Gal(N/ℚ) := AlgEquiv.restrictNormalHom N
  have hR : ∀ (g : G) (x : N), ((R g x : N) : Qb) = g (x : Qb) := fun g x =>
    AlgEquiv.restrictNormal_commutes g N x
  refine ⟨fun g => Multiplicative.toAdd (f (E (R g))), fun a b => by simp [map_mul], ⟨N, inferInstance,
    fun a h hh => ?_⟩, ?_⟩
  · have : R h = 1 := by
      ext x
      rw [hR]
      exact (mem_Gal.1 hh) x x.2
    simp [map_mul, this]
  · set σ : Gal(N/ℚ) := E.symm γ
    obtain ⟨g0, hg0⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := N) Qb σ
    have hRg0 : R g0 = σ := hg0
    have hsm : ∀ a : 𝓞 N, algebraMap (𝓞 N) Zb (σ • a) = g0 • algebraMap (𝓞 N) Zb a := fun a => by
      apply NumberField.RingOfIntegers.ext
      show ((σ ((a : N)) : N) : Qb) = g0 ((a : N) : Qb)
      rw [← hRg0, hR]
    let P0 : Ideal (𝓞 N) := P.comap (algebraMap (𝓞 N) Zb)
    haveI : P0.IsPrime := Ideal.comap_isPrime _ _
    set z := hζN.toInteger
    have hz1 : z - 1 ∈ P0 := by
      have ha := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime (p := q) hζN
      have hq0 : (q : 𝓞 N) ∈ P0 := by simpa [P0] using hqP
      exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ (Ideal.mem_of_dvd _ ha.symm.dvd hq0)
    have hσz : σ • z = z ^ (γ.val.val) := by
      have hE : IsCyclotomicExtension.Rat.galEquivZMod q N σ = γ := E.apply_symm_apply γ
      rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq q N σ (hζN.toInteger_isPrimitiveRoot.pow_eq_one), hE]
    have key : ∀ a : 𝓞 N, σ • a - a ∈ P0 := by
      intro a
      obtain ⟨F, hF⟩ := hζN.integralPowerBasis.exists_eq_aeval' a
      rw [IsPrimitiveRoot.integralPowerBasis_gen] at hF
      let φ : 𝓞 N →ₐ[ℤ] 𝓞 N := MulSemiringAction.toAlgHom ℤ (𝓞 N) σ
      have h1 : σ • a = aeval (z ^ γ.val.val) F := by
        rw [← hσz, hF]
        exact (Polynomial.aeval_algHom_apply φ z F).symm
      have h2 : z ^ γ.val.val - z ∣ σ • a - a := by
        rw [h1, hF, aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
        exact Polynomial.sub_dvd_eval_sub _ _ _
      have h3 : z - 1 ∣ z ^ γ.val.val - z := by
        have hm : γ.val.val ≠ 0 := by
          intro h0
          have : (γ : ZMod q) = 0 := by rw [← ZMod.val_eq_zero]; exact h0
          exact γ.ne_zero this
        obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [hm', pow_succ, show z ^ m * z - z = z * (z ^ m - 1 ^ m) by ring]
        exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow z 1 m) z
      exact Ideal.mem_of_dvd _ (h3.trans h2) hz1
    obtain ⟨h, hh, hin⟩ := exists_mul_mem_inertia₄ N P g0 (fun a => by
      rw [← hsm, ← map_sub]
      exact key a)
    refine ⟨g0 * h, hin, ?_⟩
    have hRh : R h = 1 := by
      ext x
      rw [hR]
      exact (mem_Gal.1 hh) x x.2
    simp only [map_mul, hRh, mul_one, hRg0, σ, MulEquiv.apply_symm_apply]
    rw [monoidHomOfForallMemZpowers_apply_gen]
    simp

end ArtinGaloisProofs.b1_b21
