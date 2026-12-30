import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.EtaleComponentOfUnibranch

variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X]

theorem fix_of_unram [IsNoetherianRing X] (g : X) [Algebra.FormallyUnramified A (Localization.Away g)]
    {L : Type} [Field L] (y : X →+* L) (hg : y g ≠ 0) (σ : X →ₐ[A] X) (hσ : ∀ x, y (σ x) = y x) (x : X) :
    ∃ u, y u ≠ 0 ∧ u * (σ x - x) = 0 := by
  classical
  let R := Localization.Away g
  have hgu : IsUnit (y g) := isUnit_iff_ne_zero.2 hg
  let yR : R →+* L := IsLocalization.Away.lift g hgu
  have yR_eq : ∀ a, yR (algebraMap X R a) = y a := fun a => IsLocalization.lift_eq _ _
  let P : Ideal R := RingHom.ker yR
  have hP : P.IsPrime := RingHom.ker_isPrime yR
  let S := Localization.AtPrime P
  have hPu : ∀ m : P.primeCompl, IsUnit (yR m) := fun m => isUnit_iff_ne_zero.2 m.2
  let yS : S →+* L := IsLocalization.lift (M := P.primeCompl) hPu
  have exists_satakeParameter_eq_mul_cpow : ∀ a, yS (algebraMap R S a) = yR a := fun a => IsLocalization.lift_eq _ _
  let φ : X →+* S := (algebraMap R S).comp (algebraMap X R)
  have F1 : ∀ a, yS (φ a) = y a := fun a => by
    show yS (algebraMap R S (algebraMap X R a)) = y a
    rw [exists_satakeParameter_eq_mul_cpow, yR_eq]
  have F2 : ∀ s : S, yS s ≠ 0 → IsUnit s := fun s hs => by
    obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl s
    refine (IsLocalization.AtPrime.isUnit_mk'_iff S P r m).2 fun h => hs ?_
    show yS (IsLocalization.mk' S r m) = 0
    rw [IsLocalization.lift_mk'_spec, mul_zero]
    exact RingHom.mem_ker.1 h
  have hpow : ∀ s ∈ Submonoid.powers g, y s ≠ 0 := by
    rintro _ ⟨k, rfl⟩
    rw [map_pow]
    exact pow_ne_zero _ hg
  have F3 : ∀ a, φ a = 0 → ∃ u, y u ≠ 0 ∧ u * a = 0 := fun a ha => by
    obtain ⟨⟨m, hm⟩, hma⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl S (algebraMap X R a)).1 ha
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) m
    have hma' : IsLocalization.mk' R b s * algebraMap X R a = 0 := hma
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hma'
    obtain ⟨n, hn⟩ := hma'
    have hb : y b ≠ 0 := fun h0 => hm (by
      show yR (IsLocalization.mk' R b s) = 0
      have e := congrArg yR (IsLocalization.mk'_spec R b s)
      rw [map_mul, yR_eq, yR_eq, h0] at e
      exact (mul_eq_zero.1 e).resolve_right (hpow _ s.2))
    refine ⟨n * b, by rw [map_mul]; exact mul_ne_zero (hpow _ n.2) hb, ?_⟩
    rw [← hn]
    ring
  let τ0 : X →+* S := φ.comp σ.toRingHom
  have hτ0g : IsUnit (τ0 g) := F2 _ (show yS (φ (σ g)) ≠ 0 by rw [F1, hσ]; exact hg)
  let τ1 : R →+* S := IsLocalization.Away.lift g hτ0g
  have τ1_eq : ∀ a, τ1 (algebraMap X R a) = φ (σ a) := fun a => IsLocalization.lift_eq _ _
  have yτ1 : yS.comp τ1 = yR := IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext fun a => by
    simp only [RingHom.comp_apply]
    rw [τ1_eq, F1, hσ, yR_eq])
  have hτ1u : ∀ m : P.primeCompl, IsUnit (τ1 m) := fun m => F2 _ (by
    rw [← RingHom.comp_apply yS τ1, yτ1]
    exact m.2)
  let τ : S →+* S := IsLocalization.lift (M := P.primeCompl) hτ1u
  have τ_eq : ∀ a, τ (algebraMap R S a) = τ1 a := fun a => IsLocalization.lift_eq _ _
  have τφ : ∀ a, τ (φ a) = φ (σ a) := fun a => (τ_eq _).trans (τ1_eq a)
  have yτ : ∀ s, yS (τ s) = yS s := by
    have : yS.comp τ = yS := IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun a => by
      simp only [RingHom.comp_apply]
      rw [τ_eq, ← RingHom.comp_apply yS τ1, yτ1, exists_satakeParameter_eq_mul_cpow])
    exact fun s => RingHom.congr_fun this s
  have hA : ∀ a : A, algebraMap A S a = φ (algebraMap A X a) := fun a => by
    show _ = algebraMap R S (algebraMap X R (algebraMap A X a))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hcomm : ∀ a : A, τ (algebraMap A S a) = algebraMap A S a := fun a => by
    rw [hA, τφ, AlgHom.commutes]
  let τA : S →ₐ[A] S := { toRingHom := τ, commutes' := hcomm }
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers g) R inferInstance
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing P.primeCompl S inferInstance
  have hI : ⨅ i : ℕ, (RingHom.ker yS) ^ i = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing _ (fun h => by
    have h1 : (1 : S) ∈ RingHom.ker yS := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1)
  have e : τA = AlgHom.id A S := Algebra.FormallyUnramified.ext_of_iInf (RingHom.ker yS) hI (fun s => by
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact yτ s)
  have hx : φ (σ x - x) = 0 := by
    have h := AlgHom.congr_fun e (φ x)
    rw [AlgHom.id_apply] at h
    rw [map_sub, ← τφ, sub_eq_zero]
    exact h
  exact F3 _ hx

end ArtinGaloisProofs.EtaleComponentOfUnibranch
