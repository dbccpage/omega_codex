import Gln.AlgebraicGeometry.Flattening.ModulePresentation.Basic

open scoped nonZeroDivisors TensorProduct
open MvPolynomial Function

universe u

namespace FlatteningTheory

namespace Module

variable {n r : ℕ} {A B M : Type u} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
  [Module B M] [Module A M] [IsScalarTower A B M] (π : MvPolynomial (Fin n) A →ₐ[A] B)
  (m : Fin r → M)

section
variable (E D : Type u) [CommRing E] [CommRing D] [Algebra A E] [Algebra A D] [Algebra B D]
  [Algebra E D] [IsScalarTower A B D] [IsScalarTower A E D]

noncomputable def pb : MvPolynomial (Fin n) E →ₐ[E] D := aeval fun i => algebraMap B D (π (X i))

lemma baseChangePresentation_map (p : MvPolynomial (Fin n) A) :
    pb π E D (map (algebraMap A E) p) = algebraMap B D (π p) := by
  rw [pb, aeval_map_algebraMap]
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext (f := aeval _)
    (g := (IsScalarTower.toAlgHom A B D).comp π) fun i => by simp) p

lemma surjective_baseChange_of_isPushout [h : Algebra.IsPushout A B E D] (hπ : Surjective π) : Surjective (pb π E D) := by
  intro d
  refine h.symm.out.inductionOn d (motive := fun d => d ∈ (pb π E D).range) (fun b => ?_)
    (fun s d hd => Subalgebra.smul_mem _ hd s) (fun _ _ => add_mem)
  obtain ⟨p, rfl⟩ := hπ b
  exact ⟨_, baseChangePresentation_map π E D p⟩

variable [SMulCommClass B E D]

lemma presentationMap_freeMap (w : Fr n r A) : pm (pb π E D) (fun i => (1 : D) ⊗ₜ[B] m i)
    (fmap (algebraMap A E) w) = (1 : D) ⊗ₜ[B] pm π m w := by
  simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, fmap_apply, baseChangePresentation_map, algebraMap_smul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]

variable [h : Algebra.IsPushout A B E D]

lemma presentationMap_baseChange_surjective (hπ : Surjective π) (hm : Surjective (pm π m)) :
    Surjective (pm (pb π E D) fun i => (1 : D) ⊗ₜ[B] m i) := by
  intro y
  induction y with
  | tmul d z =>
    obtain ⟨p, rfl⟩ := surjective_baseChange_of_isPushout π E D hπ d
    obtain ⟨w, rfl⟩ := hm z
    exact ⟨p • fmap _ w, by rw [presentationMap_smul, presentationMap_freeMap, TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
  | add a b ha hb =>
    obtain ⟨v, rfl⟩ := ha
    obtain ⟨w, rfl⟩ := hb
    exact ⟨v + w, map_add _ _ _⟩

lemma baseChange_relations (hBC : RowBC.{u}) (hm : Surjective (pm π m)) :
    bc (algebraMap A E) (rel π m) = rel (pb π E D) fun i => (1 : D) ⊗ₜ[B] m i := by
  refine le_antisymm (baseChange_le_iff₂.2 fun w hw => ?_) fun v hv => ?_
  · exact (presentationMap_freeMap π m E D w).trans (by rw [show pm π m w = 0 from hw, TensorProduct.tmul_zero])
  have := h.symm
  obtain ⟨q, -, hq⟩ := hBC n r A E (rel π m)
  have e : ((q ∘ₗ (eqv π m hm).symm.toLinearMap).liftBaseChange E ∘ₗ
      (Algebra.IsPushout.cancelBaseChange A E B D M).toLinearMap) ∘ₗ
      pm (pb π E D) (fun i => (1 : D) ⊗ₜ[B] m i) =
      (bc (algebraMap A E) (rel π m)).mkQ.restrictScalars E :=
    ext_fmap (algebraMap A E) fun w => by
      simp only [LinearMap.comp_apply, presentationMap_freeMap, LinearEquiv.coe_coe,
        Algebra.IsPushout.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul]
      rw [← eqv_mk π m hm, LinearEquiv.symm_apply_apply, hq]; rfl
  have e' := LinearMap.congr_fun e v
  rw [LinearMap.comp_apply, show pm _ _ v = 0 from hv, map_zero] at e'
  exact (Submodule.Quotient.mk_eq_zero _).1 e'.symm

end

lemma away (hBC : RowBC.{u}) (hπ : Surjective π) (hm : Surjective (pm π m))
    [Algebra.FinitePresentation A B] (f : A)
    (h1 : Module.Flat A (LocalizedModule (Submonoid.powers f) M))
    (h2 : Module.FinitePresentation (Localization.Away (algebraMap A B f))
      (LocalizedModule (Submonoid.powers (algebraMap A B f)) M)) :
    Fine (bc (algebraMap A (Localization.Away f)) (rel π m)) := by
  let E := Localization.Away f
  let D := Localization.Away (algebraMap A B f)
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers f)) D := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]; infer_instance
  let _ : Algebra E D := localizationAlgebra (Submonoid.powers f) B
  have : IsScalarTower A E D := isScalarTower_localizationAlgebra (Submonoid.powers f) B
  have hp : Algebra.IsPushout A B E D := by
    apply Algebra.isPushout_of_isLocalization (Submonoid.powers f)
  have := hp.symm
  have : SMulCommClass B E D := ⟨fun b e d => by simp only [Algebra.smul_def]; ring⟩
  have : Algebra.FinitePresentation B D := IsLocalization.Away.finitePresentation (algebraMap A B f)
  have : Algebra.FinitePresentation A E := IsLocalization.Away.finitePresentation f
  have : Algebra.FinitePresentation A D := .trans A B D
  have : Algebra.FinitePresentation E D := .of_restrict_scalars_finitePresentation A E D
  have : Module.FinitePresentation D (D ⊗[B] M) := .of_equiv (IsLocalizedModule.isBaseChange
    (Submonoid.powers (algebraMap A B f)) D (LocalizedModule.mkLinearMap
      (Submonoid.powers (algebraMap A B f)) M)).equiv.symm
  have := (Module.flat_iff_of_isLocalization E (Submonoid.powers f) _).2 h1
  have hs := presentationMap_baseChange_surjective π m E D hπ hm
  rw [baseChange_relations π m E D hBC hm]
  exact ⟨fg_of_fp _ _ (surjective_baseChange_of_isPushout π E D hπ) hs, Module.Flat.of_linearEquiv (eqv _ _ hs ≪≫ₗ
    Algebra.IsPushout.cancelBaseChange A E B D M ≪≫ₗ (IsLocalizedModule.isBaseChange
      (Submonoid.powers f) E (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).equiv)⟩

end Module

theorem headModule (hCore : RowCore.{u}) (hBC : RowBC.{u}) : HeadModule.{u} := by
  intro A B M _ _ _ hfp _ _ _ _ _ I hI H
  obtain ⟨n, π, hπ, -⟩ := hfp.out
  obtain ⟨r, m, hm⟩ := Module.Finite.exists_fin (R := B) (M := M)
  have hΦ : Surjective (Module.pm π m) := fun y => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1
      (hm ▸ Submodule.mem_top : y ∈ Submodule.span B (Set.range m))
    choose w hw using fun i => hπ (c i)
    exact ⟨w, by simp only [Module.pm, LinearMap.coe_mk, AddHom.coe_mk, hw]⟩
  obtain ⟨J, h1, h2, h3, h4⟩ := hCore n r A I (Module.rel π m) hI fun f hf =>
    Module.away π m hBC hπ hΦ f (H f hf).1 (H f hf).2
  refine ⟨J, h1, h2, h3, fun E D _ _ _ _ _ _ _ _ _ _ hJ => ?_⟩
  set N := powTors (algebraMap A D '' I) (D ⊗[B] M)
  have hs : Surjective (Module.pm (Module.pb π E D) fun i => N.mkQ ((1 : D) ⊗ₜ[B] m i)) := by
    intro y
    obtain ⟨z, rfl⟩ := N.mkQ_surjective y
    obtain ⟨w, rfl⟩ := Module.presentationMap_baseChange_surjective π m E D hπ hΦ z
    exact ⟨w, Module.presentationMap_mkQ _ _ N w⟩
  obtain ⟨g1, g2⟩ := h4 E (algebraMap A E) hJ
    (Module.rel (Module.pb π E D) fun i => N.mkQ ((1 : D) ⊗ₜ[B] m i)) fun w => by
      rw [Module.baseChange_relations π m E D hBC hΦ]
      change Module.pm _ _ w = 0 ↔ ∀ f ∈ _, ∃ k : ℕ, Module.pm _ _ (f ^ k • w) = 0
      rw [Module.presentationMap_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Module.mem_powTors]
      simp only [Set.forall_mem_image, map_smul, ← map_pow, algebraMap_smul]
  have : Module.Flat E _ := g2
  exact ⟨Module.Flat.of_linearEquiv (Module.eqv _ _ hs).symm,
    Module.fp_of_fg _ _ (Module.surjective_baseChange_of_isPushout π E D hπ) hs g1⟩

end FlatteningTheory
