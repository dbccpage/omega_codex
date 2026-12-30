import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GenericFibreSmoothness.FormallySmoothPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FormallySmoothPoint
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath IsLocalRing
variable {p : ℕ} [Fact p.Prime] {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

def integersToField (E : PField p) : IntegerSubring₂ E →+* E :=
  (Subring.subtype (IntegerSubring₂ E)).codRestrict E fun a => a.2.1

theorem integersToField_apply₂ (a : IntegerSubring₂ E) : integersToField E a = ofIntegers a := rfl

theorem isFractionRing_ints (E : PField p) : @IsFractionRing (IntegerSubring₂ E) _ E _ (integersToField E).toAlgebra := by
  let := (integersToField E).toAlgebra
  have hv : ∀ a : IntegerSubring₂ E, ((algebraMap (IntegerSubring₂ E) E a : E) : PadicAlgCl p) = (a : PadicAlgCl p) := fun _ => rfl
  refine ⟨fun y => ?_, fun x => ?_, fun {a b} h => ⟨1, ?_⟩⟩
  · refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero y (Subtype.ext ?_)
    exact (hv _).symm.trans (congrArg (fun z : E => (z : PadicAlgCl p)) h)
  · rcases le_total ‖(x : PadicAlgCl p)‖ 1 with h | h
    · exact ⟨(⟨x.1, x.2, h⟩, 1), Subtype.ext (by simp [hv])⟩
    · have h0 : (x : PadicAlgCl p) ≠ 0 := fun e => by simp [e] at h; linarith
      refine ⟨(1, ⟨⟨(x : PadicAlgCl p)⁻¹, inv_mem x.2, by rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩,
        mem_nonZeroDivisors_of_ne_zero fun e => inv_ne_zero h0 (congrArg Subtype.val e)⟩), Subtype.ext ?_⟩
      simp [hv, h0]
  · rw [Subtype.ext (((hv a).symm.trans (congrArg (fun z : E => (z : PadicAlgCl p)) h)).trans (hv b))]

theorem kSmooth_of_hasArtinianLifting (_hE : FiniteDimensional ℚ_[p] E) (kr : KisinCrystallineLiftingRing 𝒦 n m E) (hl : HasArtinianLifting kr) : KSmooth kr := by
  intro L hLf f hfL
  let := (integersToField E).toAlgebra
  have := isFractionRing_ints E
  have hEL : E ≤ L := fun e he => by
    have hi : ∀ c : IntegerSubring₂ E, (c : PadicAlgCl p) ∈ L := fun c => by
      have := hfL (algebraMap _ kr.R c)
      rw [f.commutes] at this
      exact this
    rcases le_total ‖e‖ 1 with h | h
    · exact hi ⟨e, he, h⟩
    · have := inv_mem (hi ⟨e⁻¹, inv_mem he, by rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩)
      simpa using this
  let : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ_[p] E L
  let fL : kr.R →+* L := (f : kr.R →+* PadicAlgCl p).codRestrict L hfL
  have hfc : ∀ a : IntegerSubring₂ E, fL (algebraMap _ kr.R a) = algebraMap E L (ofIntegers a) := fun a =>
    Subtype.ext (f.commutes a)
  have := RingHom.ker_isPrime f
  let M := (RingHom.ker f).primeCompl
  let S := Localization.AtPrime (RingHom.ker f)
  have hu : ∀ o : nonZeroDivisors (IntegerSubring₂ E), IsUnit (algebraMap (IntegerSubring₂ E) S o) := fun o => by
    rw [IsScalarTower.algebraMap_apply (IntegerSubring₂ E) kr.R S]
    refine IsLocalization.map_units S (⟨_, fun h => nonZeroDivisors.coe_ne_zero o (Subtype.ext ?_)⟩ : M)
    exact (f.commutes _).symm.trans h
  let : Algebra E S := (IsLocalization.lift (S := E) hu).toAlgebra
  have hES : ∀ o : IntegerSubring₂ E, algebraMap E S (ofIntegers o) = algebraMap kr.R S (algebraMap _ _ o) := fun o =>
    (IsLocalization.lift_eq (S := E) hu o).trans (IsScalarTower.algebraMap_apply (IntegerSubring₂ E) kr.R S o)
  have ext : ∀ (B : Type) [CommRing B] [Algebra E B] (g : kr.R →+* B),
      (∀ o : IntegerSubring₂ E, g (algebraMap _ kr.R o) = algebraMap E B (ofIntegers o)) → (∀ y : M, IsUnit (g y)) →
      ∃ G : S →ₐ[E] B, ∀ a, G (algebraMap kr.R S a) = g a := fun B _ _ g h1 h2 =>
    ⟨⟨IsLocalization.lift h2, fun z => RingHom.congr_fun (IsLocalization.ringHom_ext
      (nonZeroDivisors (IntegerSubring₂ E)) (j := (IsLocalization.lift h2).comp (algebraMap E S))
      (k := algebraMap E B) (RingHom.ext fun o => (congrArg (IsLocalization.lift h2) (hES o)).trans
        ((IsLocalization.lift_eq h2 _).trans (h1 o)))) z⟩, IsLocalization.lift_eq h2⟩
  obtain ⟨x, hx⟩ := ext L fL hfc fun y => IsUnit.mk0 _ fun h => y.2 (congrArg Subtype.val h)
  have hlocal : ∀ s, x s ≠ 0 → IsUnit s := fun s hs => by
    obtain ⟨a, y, rfl⟩ := IsLocalization.exists_mk'_eq M s
    refine (IsLocalization.AtPrime.isUnit_mk'_iff S (RingHom.ker f) a y).2 fun ha => hs ?_
    have h1 := congrArg x (IsLocalization.mk'_spec S a y)
    rw [map_mul, hx, hx, show fL a = 0 from Subtype.ext ha] at h1
    exact (mul_eq_zero.1 h1).resolve_right fun h => y.2 (congrArg Subtype.val h)
  have hS : ALifts E S := fun B C _ _ _ _ _ _ _ _ _ _ φ hφ g => by
    obtain ⟨g', h1, h2⟩ := hl B C φ hφ ((g : S →+* C).comp (algebraMap kr.R S)) fun o =>
      (congrArg g (hES o).symm).trans (g.commutes _)
    have := IsLocalHom.of_surjective (φ : B →+* C) hφ
    obtain ⟨G, hG⟩ := ext B g' h1 fun y => (isUnit_map_iff (φ : B →+* C) _).1 (by
      rw [← RingHom.comp_apply, h2]
      exact (IsLocalization.map_units S y).map g)
    exact ⟨G, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext M
      (RingHom.ext fun a => (congrArg φ (hG a)).trans (RingHom.congr_fun h2 a)))⟩
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  obtain ⟨d, ψ, hψ, hc⟩ := ps_of_point x hlocal hS
  have : IsDomain (MvPowerSeries (Fin d) L) := NoZeroDivisors.to_isDomain _
  let χ : kr.R →+* MvPowerSeries (Fin d) L := ψ.comp (algebraMap kr.R S)
  have hχ : ∀ a, ((MvPowerSeries.constantCoeff (χ a) : L) : PadicAlgCl p) = f a := fun a =>
    congrArg Subtype.val ((hc _).trans (hx a))
  have hle : RingHom.ker χ ≤ RingHom.ker f := fun a ha => by
    refine RingHom.mem_ker.2 ((hχ a).symm.trans ?_)
    simp [RingHom.mem_ker.1 ha]
  refine ⟨d, χ, fun 𝔮 h𝔮 => ⟨fun h => ?_, fun h => h ▸ hle⟩, hχ⟩
  have := RingHom.ker_isPrime χ
  have h𝔮' : RingHom.ker χ ≤ 𝔮 := fun a ha => by
    have h0 : algebraMap kr.R S a = 0 := hψ ((RingHom.mem_ker.1 ha).trans (map_zero ψ).symm)
    obtain ⟨y, hy⟩ := (IsLocalization.map_eq_zero_iff M S a).1 h0
    exact (h𝔮.1.1.mem_or_mem (hy ▸ 𝔮.zero_mem)).resolve_left fun hm => y.2 (h hm)
  exact le_antisymm (h𝔮.2 ⟨inferInstance, bot_le⟩ h𝔮') h𝔮'

end ArtinAllFieldsProofs.FormallySmoothPoint
