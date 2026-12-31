import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.FiniteGaloisExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial groupCohomology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem pow_zmod_val_add {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n] {e : M} (he : e ^ n = 1)
    (a b : ZMod n) : e ^ (a + b).val = e ^ a.val * e ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ he, pow_add]

theorem hilbert90_rootsOfUnity_character {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {n : ℕ}
    [NeZero n] (e : K) (he1 : e ^ n = 1) (χ : Gal(L/K) → ZMod n)
    (hχ : ∀ g h, χ (g * h) = χ g + χ h) :
    ∃ β : L, β ≠ 0 ∧ ∀ g : Gal(L/K), g β = algebraMap K L e ^ (χ g).val * β := by
  have he0 : algebraMap K L e ≠ 0 := by
    intro h0
    have : e = 0 := (algebraMap K L).injective (h0.trans (map_zero _).symm)
    rw [this, zero_pow (NeZero.ne n)] at he1; exact zero_ne_one he1
  have he1' : algebraMap K L e ^ n = 1 := by rw [← map_pow, he1, map_one]
  let f : Gal(L/K) → Lˣ := fun g => Units.mk0 (algebraMap K L e ^ (χ g).val) (pow_ne_zero _ he0)
  have hfix : ∀ (g : Gal(L/K)) (m : ℕ), g (algebraMap K L e ^ m) = algebraMap K L e ^ m := by
    intro g m; rw [map_pow, AlgEquiv.commutes]
  have hf : IsMulCocycle₁ f := by
    intro g h
    apply Units.ext
    simp only [f, AlgEquiv.smul_units_def, Units.val_mul, Units.coe_map, Units.val_mk0,
      MonoidHom.coe_coe, hfix, hχ, pow_zmod_val_add he1', mul_comm]
  obtain ⟨β, hβ⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨β, β.ne_zero, fun g => ?_⟩
  have h1 := hβ g
  rw [div_eq_iff_eq_mul] at h1
  have h2 := congrArg Units.val h1
  simpa only [AlgEquiv.smul_units_def, Units.val_mul, Units.coe_map, Units.val_mk0,
    MonoidHom.coe_coe, f] using h2

theorem exists_kummer_resolvent (hE : ExtensionStatement) (S : gaussFieldSetting p CC) (ε : ℕ → CC)
    (hε : isCompatibleRootsOfUnity p ε) (P : isometricAutFixing S.FF → ℤ_[p]) (hP : Hom S.FF P) (k : ℕ) :
    ∃ al : CC, al ≠ 0 ∧ al ^ (p ^ k) ∈ S.FF ∧
      ∀ σ : isometricAutFixing S.FF, σ.1 al = ε k ^ (PadicInt.toZModPow k (P σ)).val * al := by
  classical
  have hp := (Fact.out : p.Prime)
  have hnz : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨T, hT, hfac⟩ := hP.2 k
  obtain ⟨N, hfin, hgal, hTN⟩ := exists_finite_galois_containing_finset₂ S.FF T hT
  have hnor : Normal S.FF N := hgal.to_normal
  choose L hL using fun τ : N ≃ₐ[S.FF] N => exists_isometricAutFixing_extending hE S N τ
  let χ : (N ≃ₐ[S.FF] N) → ZMod (p ^ k) := fun τ => PadicInt.toZModPow k (P (L τ))
  have hres : ∀ σ : isometricAutFixing S.FF, χ (restrictIsometricAutNormal S.FF N σ) = PadicInt.toZModPow k (P σ) := by
    intro σ
    exact hfac _ _ fun s hs => (hL _ ⟨s, hTN s hs⟩).trans (coe_restrictIsometricAutNormal_apply _ _ σ _)
  have hhom : ∀ g h : N ≃ₐ[S.FF] N, χ (g * h) = χ g + χ h := by
    intro g h
    have e1 : PadicInt.toZModPow k (P (L (g * h))) = PadicInt.toZModPow k (P (L g * L h)) := by
      refine hfac _ _ fun s hs => ?_
      rw [hL _ ⟨s, hTN s hs⟩, isometricAutFixing_mul_apply, hL h ⟨s, hTN s hs⟩, hL g]
      rfl
    show PadicInt.toZModPow k (P (L (g * h))) = _
    rw [e1, hP.1, map_add]
  have hεK : ε k ∈ S.FF := constants_mem_FF S _ (eps_mem_C' S hε k)
  have he1 : (⟨ε k, hεK⟩ : S.FF) ^ (p ^ k) = 1 := Subtype.ext (isCompatibleRootsOfUnity_pow_eq_one hε k)
  obtain ⟨β, hβ0, hβg⟩ := hilbert90_rootsOfUnity_character (L := N) ⟨ε k, hεK⟩ he1 χ hhom
  let e : N := algebraMap S.FF N ⟨ε k, hεK⟩
  have he1' : e ^ (p ^ k) = 1 := by rw [← map_pow, he1, map_one]
  refine ⟨((β : N) : CC), fun h0 => hβ0 (Subtype.ext h0), ?_, fun σ => ?_⟩
  · have hb : (β : N) ^ (p ^ k) ∈ (⊥ : IntermediateField S.FF N) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro g
      rw [map_pow, hβg, mul_pow, ← pow_mul, mul_comm (χ g).val, pow_mul, he1', one_pow, one_mul]
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hb
    have h3 : (((β : N) ^ (p ^ k) : N) : CC) = ((β : N) : CC) ^ (p ^ k) :=
      by rw [IntermediateField.coe_pow]
    rw [← h3, ← ha]
    exact a.2
  · rw [← coe_restrictIsometricAutNormal_apply S.FF N σ, hβg, ← hres σ]
    rfl

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
