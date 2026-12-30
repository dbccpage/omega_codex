import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.CrystallineQuotient
import Mathlib.RingTheory.Etale.Field
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

section

theorem max_nil (E : LocalLiftingRing.Cf p) (A : Type) [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsLocalRing A] :
    ∃ n, maximalIdeal A ^ n = ⊥ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite E A
  have := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this

theorem res_zero (E : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsLocalRing A]
    {K : Type} [Field K] (π : A →+* K) {a : A} (ha : a ∈ maximalIdeal A) : π a = 0 := by
  obtain ⟨n, hn⟩ := max_nil E A
  have h1 : a ^ n = 0 := by
    have := Ideal.pow_mem_pow ha n
    rwa [hn, Ideal.mem_bot] at this
  have h2 := congrArg π h1
  rw [map_pow, map_zero] at h2
  exact pow_eq_zero_iff'.1 h2 |>.1

theorem unit_of (E : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsLocalRing A]
    {K : Type} [Field K] (π : A →+* K) {a : A} (h : π a ≠ 0) : IsUnit a := by
  by_contra hu
  exact h (res_zero E π ((mem_maximalIdeal a).2 hu))

variable {E : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsLocalRing A]

def residueIntermediateField (π : A →ₐ[E] PadicAlgClosure p) : LocalLiftingRing.Cf p :=
  ((π.range).restrictScalars ℚ_[p]).toIntermediateField (fun x hx => by
    obtain ⟨a, rfl⟩ := π.mem_range.1 hx
    by_cases h : π a = 0
    · rw [h, _root_.inv_zero]; exact zero_mem _
    · obtain ⟨u, rfl⟩ := unit_of E π.toRingHom h
      refine π.mem_range.2 ⟨↑u⁻¹, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.inv_mul, map_one])

theorem mem_residueIntermediateField (π : A →ₐ[E] PadicAlgClosure p) (a : A) : π a ∈ residueIntermediateField π := π.mem_range.2 ⟨a, rfl⟩

theorem le_residueIntermediateField (π : A →ₐ[E] PadicAlgClosure p) : E ≤ residueIntermediateField π := fun x hx =>
  π.mem_range.2 ⟨algebraMap E A ⟨x, hx⟩, by rw [π.commutes]; rfl⟩

theorem reduce (π : A →ₐ[E] PadicAlgClosure p) {m ℓ : ℕ} (b : Basis (Fin ℓ) E A) (H : Subgroup (Γ p)) (W : Γ p → GL (Fin m) A)
    (σ : LocalGaloisMatrixFunction p (m * ℓ)) (hσ : ∀ g ∈ H, (σ g).val = rl E b (W g).val) (hc : IsCrystallineRep H σ) :
    ∃ (k : LocalLiftingRing.Cf p) (s : k →+* A), (∀ c, π (s c) = c) ∧ (∀ a, π a ∈ k) ∧
      letI : Algebra k A := s.toAlgebra
      ∃ (ℓk : ℕ) (bk : Basis (Fin ℓk) k A) (σk : LocalGaloisMatrixFunction p (m * ℓk)),
        (∀ g ∈ H, (σk g).val = rl k bk (W g).val) ∧ IsCrystallineRep H σk := by
  let k := residueIntermediateField π
  have hle : E ≤ k := le_residueIntermediateField π
  letI : Algebra E k := (IntermediateField.inclusion hle).toAlgebra
  let ψ0 : A →ₐ[E] k :=
    { toFun := fun a => ⟨π a, mem_residueIntermediateField π a⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a a' => Subtype.ext (map_mul π a a')
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a a' => Subtype.ext (map_add π a a')
      commutes' := fun e => Subtype.ext (π.commutes e) }
  have surj : Function.Surjective ψ0 := fun c => by
    obtain ⟨a, ha⟩ := π.mem_range.1 c.2
    exact ⟨a, Subtype.ext ha⟩
  have : Module.Finite E k := Module.Finite.of_surjective ψ0.toLinearMap surj
  have : Algebra.FormallyEtale E k := Algebra.FormallyEtale.of_isSeparable E k
  have nil : IsNilpotent (RingHom.ker ψ0) := by
    obtain ⟨n, hn⟩ := max_nil E A
    refine ⟨n, le_bot_iff.1 (hn ▸ Ideal.pow_right_mono ?_ n)⟩
    intro a ha
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h0 : ψ0 a = 0 := ha
    have := hu.map ψ0
    rw [h0] at this
    exact not_isUnit_zero this
  let g0 : k →ₐ[E] A ⧸ RingHom.ker ψ0 := (Ideal.quotientKerAlgEquivOfSurjective surj).symm.toAlgHom
  let s0 : k →ₐ[E] A := Algebra.FormallySmooth.lift (RingHom.ker ψ0) nil g0
  have hs0 : ∀ c, ψ0 (s0 c) = c := fun c => by
    have h1 := Algebra.FormallySmooth.mk_lift (RingHom.ker ψ0) nil g0 c
    have h2 := congrArg (Ideal.quotientKerAlgEquivOfSurjective surj) h1
    rw [Ideal.quotientKerAlgEquivOfSurjective_mk] at h2
    rw [h2]
    exact (Ideal.quotientKerAlgEquivOfSurjective surj).apply_symm_apply c
  refine ⟨k, s0.toRingHom, fun c => congrArg Subtype.val (hs0 c), fun a => mem_residueIntermediateField π a, ?_⟩
  letI : Algebra k A := s0.toRingHom.toAlgebra
  have : IsScalarTower E k A := IsScalarTower.of_algebraMap_eq (fun e => (s0.commutes e).symm)
  have : FiniteDimensional E A := inferInstance
  have : Module.Finite k A := Module.Finite.of_restrictScalars_finite E k A
  let bk := Module.finBasis k A
  refine ⟨_, bk, fun g => Units.map (rl k bk).toMonoidHom (W g), fun g _ => rfl, ?_⟩
  exact quot_crys (fun e => rfl) b bk H W σ hσ hc _ (fun g _ => rfl)

end

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
