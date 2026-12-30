import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.RegularFunctions

noncomputable section

open Classical

namespace PadicSections.G

open Cardinal

theorem prime_eq_ker_of_finite_trdeg : PrimeIsKernelOfMapToField := by
  intro Ω _ _ L₀ R hL₀R _ _ 𝔭 h𝔭
  have : IsDomain (R ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  let ι : L₀ →+* R :=
    { toFun := fun c => ⟨c, hL₀R c c.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra L₀ R := ι.toAlgebra
  have hinjD : Function.Injective (algebraMap L₀ (R ⧸ 𝔭)) := (algebraMap L₀ (R ⧸ 𝔭)).injective
  haveI hfs : FaithfulSMul L₀ (R ⧸ 𝔭) := (faithfulSMul_iff_algebraMap_injective L₀ (R ⧸ 𝔭)).mpr hinjD
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L₀ (R ⧸ 𝔭)
  choose y hy using fun d : s => Ideal.Quotient.mk_surjective (I := 𝔭) (d : R ⧸ 𝔭)
  let mkA : R →ₐ[L₀] R ⧸ 𝔭 := Ideal.Quotient.mkₐ L₀ 𝔭
  have hyR : AlgebraicIndependent L₀ y := by
    apply AlgebraicIndependent.of_comp mkA
    have : (mkA ∘ y) = ((↑) : s → R ⧸ 𝔭) := funext fun d => hy d
    rw [this]; exact hs.1
  let sub : R →ₐ[L₀] Ω := { R.subtype with commutes' := fun _ => rfl }
  have hyΩ : AlgebraicIndependent L₀ (sub ∘ y) := hyR.map' Subtype.val_injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis L₀ Ω
  have hcard : #s ≤ #b := by
    rw [hb.cardinalMk_eq_trdeg]
    exact hyΩ.cardinalMk_le_trdeg
  obtain ⟨emb⟩ := Cardinal.le_def _ _ |>.mp hcard
  let z : s → Ω := fun d => (emb d : Ω)
  have hz : AlgebraicIndependent L₀ z := hb.1.comp emb emb.injective
  let x : s → R ⧸ 𝔭 := (↑)
  let A := Algebra.adjoin L₀ (Set.range x)
  let ψ0 : A →ₐ[L₀] Ω := (MvPolynomial.aeval z).comp hs.1.aevalEquiv.symm.toAlgHom
  have hψ0 : Function.Injective ψ0 :=
    (algebraicIndependent_iff_injective_aeval.mp hz).comp hs.1.aevalEquiv.symm.injective
  letI : Algebra A Ω := ψ0.toRingHom.toAlgebra
  have hsc : IsScalarTower L₀ A Ω := IsScalarTower.of_algebraMap_eq (fun c => (ψ0.commutes c).symm)
  have halg : Algebra.IsAlgebraic A (R ⧸ 𝔭) := hs.isAlgebraic
  haveI hdomA : IsDomain A := inferInstance
  haveI htf1 : Module.IsTorsionFree A (R ⧸ 𝔭) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Subtype.val_injective
  haveI htf2 : Module.IsTorsionFree A Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ0
  let φ : (R ⧸ 𝔭) →ₐ[A] Ω := IsAlgClosed.lift (R := A) (S := R ⧸ 𝔭) (M := Ω)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hne
    have h1 := Ideal.comap_ne_bot_of_algebraic_mem hne (show d ∈ RingHom.ker φ.toRingHom from hd)
      (halg.isAlgebraic d)
    apply h1
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker] at ha
    have h2 : φ (algebraMap A (R ⧸ 𝔭) a) = 0 := ha
    rw [AlgHom.commutes] at h2
    have h3 : ψ0 a = 0 := h2
    exact (Ideal.mem_bot).mpr (hψ0 (by rw [h3, map_zero]))
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk 𝔭), ⊤, ?_, fun _ => trivial, ?_, ?_⟩
  · exact IsAlgClosed.of_ringEquiv Ω _ Subfield.topEquiv.symm
  · ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, ← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h; exact hφ (by rw [map_zero]; exact h)
    · intro h; rw [h, map_zero]
  · intro c hc
    have hcR : c = ι ⟨c, hc⟩ := Subtype.ext rfl
    have hsc2 : IsScalarTower L₀ A (R ⧸ 𝔭) := inferInstance
    have := (φ.restrictScalars L₀).commutes ⟨c, hc⟩
    rw [hcR]
    exact this

end PadicSections.G
