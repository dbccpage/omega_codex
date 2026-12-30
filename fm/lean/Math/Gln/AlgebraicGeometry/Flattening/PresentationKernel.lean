import Gln.AlgebraicGeometry.Flattening.AlgebraDefs

open scoped nonZeroDivisors TensorProduct
open MvPolynomial

universe u

namespace FlatteningTheory

namespace Alg

variable {n : ℕ} {A B E D : Type u} [CommRing A] [CommRing B] [CommRing E] [CommRing D]

noncomputable def kerSub [Algebra E D] (ρ : MvPolynomial (Fin n) E →ₐ[E] D) : Sub n 1 E :=
  Submodule.comap (LinearEquiv.funUnique (Fin 1) (MvPolynomial (Fin n) E) _).toLinearMap
    (RingHom.ker ρ.toRingHom)

lemma mem_kerSub [Algebra E D] (ρ : MvPolynomial (Fin n) E →ₐ[E] D) (w : Fr n 1 E) :
    w ∈ kerSub ρ ↔ ρ (w 0) = 0 := Iff.rfl

lemma fine_iff [Algebra E D] (ρ : MvPolynomial (Fin n) E →ₐ[E] D) (h : Function.Surjective ρ) :
    Fine (kerSub ρ) ↔ Module.Flat E D ∧ Algebra.FinitePresentation E D := by
  let g : Fr n 1 E →ₗ[E] D := ρ.toLinearMap ∘ₗ LinearMap.proj 0
  have hg : Function.Surjective g := fun d => (h d).elim fun p hp => ⟨fun _ => p, hp⟩
  have e : (Fr n 1 E ⧸ kerSub ρ) ≃ₗ[E] D :=
    (Submodule.Quotient.restrictScalarsEquiv E (kerSub ρ)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ (LinearMap.ker g) (by ext w; rfl) ≪≫ₗ
      g.quotKerEquivOfSurjective hg
  have h1 : (kerSub ρ).FG ↔ (RingHom.ker ρ.toRingHom).FG := by
    rw [kerSub, Submodule.comap_equiv_eq_map_symm]
    exact ⟨fun hh => Submodule.fg_of_fg_map_injective _ (LinearEquiv.injective _) hh,
      fun hh => Submodule.FG.map _ hh⟩
  rw [Fine, FlatQ, and_comm, h1]
  refine and_congr (Module.Flat.equiv_iff e) ⟨fun hh => ⟨n, ρ, h, hh⟩, fun _ => ?_⟩
  exact Algebra.FinitePresentation.ker_fg_of_mvPolynomial ρ h

variable [Algebra A B] [Algebra A E] [Algebra A D] [Algebra B D] [Algebra E D]
  [IsScalarTower A B D] [IsScalarTower A E D] (π : MvPolynomial (Fin n) A →ₐ[A] B)

variable (E D) in
noncomputable def pres : MvPolynomial (Fin n) E →ₐ[E] D :=
  aeval fun i => algebraMap B D (π (X i))

lemma pres_map (p : MvPolynomial (Fin n) A) :
    pres E D π (map (algebraMap A E) p) = algebraMap B D (π p) := by
  have : aeval (fun i => algebraMap B D (π (X i))) = (IsScalarTower.toAlgHom A B D).comp π := by
    ext i; simp
  rw [pres, aeval_map_algebraMap, this]
  rfl

variable [H : Algebra.IsPushout A B E D] (hπ : Function.Surjective π)
include hπ

lemma pres_surj : Function.Surjective (pres E D π) := by
  intro x
  induction x using H.out.inductionOn with
  | tmul m => exact ⟨C m, by simp [pres]⟩
  | smul s x hx =>
    obtain ⟨p, rfl⟩ := hπ s
    obtain ⟨q, rfl⟩ := hx
    exact ⟨map (algebraMap A E) p * q, by rw [map_mul, pres_map, Algebra.smul_def]⟩
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩

lemma ker_le (𝔟 : Ideal (MvPolynomial (Fin n) E))
    (h : ∀ p, π p = 0 → map (algebraMap A E) p ∈ 𝔟) (q) (hq : pres E D π q = 0) : q ∈ 𝔟 := by
  let m : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) E ⧸ 𝔟 :=
    (Ideal.Quotient.mkₐ A 𝔟).comp (mapAlgHom (Algebra.ofId A E))
  let f : B →ₐ[A] MvPolynomial (Fin n) E ⧸ 𝔟 :=
    (Ideal.Quotient.liftₐ (RingHom.ker π) m fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (h p hp)).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hf (p) : f (π p) = m p := by
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) = Ideal.Quotient.mk _ p :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    exact congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) m fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (h p hp)) this
  let d := Algebra.pushoutDesc D f (IsScalarTower.toAlgHom A E _) fun _ _ => mul_comm _ _
  have : d.toRingHom.comp (pres E D π).toRingHom = Ideal.Quotient.mk 𝔟 := by
    refine ringHom_ext (fun r => ?_) fun i => ?_
    · have := Algebra.pushoutDesc_right D f (IsScalarTower.toAlgHom A E _)
        (fun _ _ => mul_comm _ _) r
      refine Eq.trans ?_ this
      simp [pres, d]
    · have := Algebra.pushoutDesc_left D f (IsScalarTower.toAlgHom A E _)
        (fun _ _ => mul_comm _ _) (π (X i))
      rw [hf] at this
      simpa [pres, m, d] using this
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← this]
  exact (congrArg d hq).trans (map_zero _)

variable (D) in
lemma baseChange_kerSub_eq : bc (algebraMap A E) (kerSub π) = kerSub (pres E D π) := by
  apply le_antisymm
  · rw [bc, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact (pres_map π (w 0)).trans (by rw [(mem_kerSub π w).1 hw, map_zero])
  · intro w hw
    have := ker_le π hπ (Submodule.comap (LinearMap.pi fun _ : Fin 1 => LinearMap.id)
      (bc (algebraMap A E) (kerSub π)))
      (fun p hp => Submodule.subset_span ⟨fun _ => p, hp, rfl⟩) (w 0) hw
    convert Submodule.mem_comap.1 this
    funext i
    rw [Subsingleton.elim i 0]
    rfl

end Alg

open Alg in
theorem rowAlg (hC : RowCore.{u}) : RowAlg.{u} := by
  intro A B _ _ _ hft I hI hf
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  obtain ⟨J, h1, h2, h3, h4⟩ := hC n 1 A I (kerSub π) hI fun f hfI => by
    let E := Localization.Away f
    let D := Localization.Away (algebraMap A B f)
    have hu : IsUnit (algebraMap A D f) := by
      rw [IsScalarTower.algebraMap_apply A B D]
      exact IsLocalization.Away.algebraMap_isUnit _
    let : Algebra E D := (IsLocalization.Away.lift f hu).toAlgebra
    have : IsScalarTower A E D :=
      .of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq f hu r).symm
    have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers f)) D := by
      rw [Algebra.algebraMapSubmonoid_powers]; infer_instance
    have : Algebra.IsPushout A B E D :=
      Algebra.isPushout_of_isLocalization (Submonoid.powers f) E B D
    obtain ⟨a1, a2⟩ := hf f hfI
    have : Algebra.FinitePresentation A E := IsLocalization.Away.finitePresentation f
    rw [baseChange_kerSub_eq D π hπ, fine_iff _ (pres_surj π hπ)]
    exact ⟨(Module.flat_iff_of_isLocalization E (Submonoid.powers f) D).2 a1,
      Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A E D⟩
  refine ⟨J, h1, h2, h3, fun E D _ _ _ _ _ _ _ _ _ hJ K hK => ?_⟩
  rw [← fine_iff ((Ideal.Quotient.mkₐ E K).comp (pres E D π))
    ((Ideal.Quotient.mkₐ_surjective E K).comp (pres_surj π hπ))]
  refine h4 E _ hJ _ fun w => ?_
  rw [baseChange_kerSub_eq D π hπ, mem_kerSub, Set.forall_mem_image]
  refine Ideal.Quotient.eq_zero_iff_mem.trans ((hK _).trans ?_)
  refine forall₂_congr fun f _ => exists_congr fun k => ?_
  rw [mem_kerSub, Pi.smul_apply, map_smul, Algebra.smul_def, map_pow,
    ← IsScalarTower.algebraMap_apply]
  rfl

end FlatteningTheory
