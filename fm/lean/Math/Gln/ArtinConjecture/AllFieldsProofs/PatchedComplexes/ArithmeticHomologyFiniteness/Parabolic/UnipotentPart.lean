import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.UnipotentFiltration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finHom_unip {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S)
    {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) (g : GA K N) :
    FinHom R ((flagUnipotentRadical σ).comap ((flagStabilizer σ).subtype.comp (lvl X S J (flagStabilizer σ) g).subtype)) := by
  set U := (flagUnipotentRadical σ).comap ((flagStabilizer σ).subtype.comp (lvl X S J (flagStabilizer σ) g).subtype) with hU
  let ι : U →* GeneralLinearOver K N := (flagStabilizer σ).subtype.comp ((lvl X S J (flagStabilizer σ) g).subtype.comp U.subtype)
  have inj : Function.Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨m, hm, hb⟩ := bound_lvl X h (flagStabilizer σ) g
  have hint : ∀ u : U, ∀ i j, ∃ a : NumberField.RingOfIntegers K,
      (a : K) = m * (ι u : Matrix (Fin N) (Fin N) K) i j := by
    intro u i j
    have h2 := hb (u⁻¹ : U).1
    have e : (((u⁻¹ : U).1 : flagStabilizer σ) : GeneralLinearOver K N) = (ι u)⁻¹ := map_inv ι u
    rw [e] at h2
    exact exists_integer_eq_mul_entry X (hb u.1) h2 i j
  let L : Matrix (Fin N) (Fin N) (NumberField.RingOfIntegers K) →ₗ[ℤ] Matrix (Fin N) (Fin N) K :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun A => ((m : K)⁻¹) • A.map (algebraMap (NumberField.RingOfIntegers K) K)
        map_zero' := by ext; simp
        map_add' := fun A B => by ext; simp [mul_add] }
  have fg : (LinearMap.range L).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map L
  have bd : ∀ u : U, ((ι u : Matrix (Fin N) (Fin N) K) - 1) ∈ LinearMap.range L := by
    intro u
    choose a ha using hint u
    refine ⟨fun i j => a i j - (m : NumberField.RingOfIntegers K) *
      (1 : Matrix (Fin N) (Fin N) (NumberField.RingOfIntegers K)) i j, ?_⟩
    ext i j
    have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
    show (m : K)⁻¹ * algebraMap (NumberField.RingOfIntegers K) K (a i j - (m : NumberField.RingOfIntegers K) *
      (1 : Matrix (Fin N) (Fin N) (NumberField.RingOfIntegers K)) i j) = (ι u : Matrix (Fin N) (Fin N) K) i j - (1 : Matrix (Fin N) (Fin N) K) i j
    rw [map_sub, map_mul, map_natCast]
    have ha' : algebraMap (NumberField.RingOfIntegers K) K (a i j) = m * (ι u : Matrix (Fin N) (Fin N) K) i j := ha i j
    rw [ha', Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> field_simp <;> simp
  exact finHom_filt (flagFiltration σ) (flagFiltration_mono σ) (flagFiltration_bot σ) N (flagFiltration_top σ) _ fg N 1 (by omega) le_rfl U ι inj
    (fun u => flagFiltration_low σ (γ := ι u) u.2) bd

end ArtinAllFieldsProofs.NeatLevelResolution
