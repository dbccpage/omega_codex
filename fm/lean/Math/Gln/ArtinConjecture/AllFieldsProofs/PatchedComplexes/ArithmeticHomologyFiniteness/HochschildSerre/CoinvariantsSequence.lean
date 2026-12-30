import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.ProjectiveRepresentations
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.OneColumnDoubleComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreOneColumnComplex

section Fin
variable {R : Type} [CommRing R]

theorem fin_of_epi {X Y : ModuleCat.{0} R} (f : X ⟶ Y) [Epi f] (h : Module.Finite R X) :
    Module.Finite R Y :=
  Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 inferInstance)

theorem fin_of_iso {X Y : ModuleCat.{0} R} (e : X ≅ Y) (h : Module.Finite R X) :
    Module.Finite R Y := fin_of_epi e.hom h

theorem fin_mid [IsNoetherianRing R] {S : ShortComplex (ModuleCat.{0} R)} (hS : S.Exact)
    (h1 : Module.Finite R S.X₁) (h3 : Module.Finite R S.X₃) : Module.Finite R S.X₂ := by
  have hex := hS.moduleCat_range_eq_ker
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker S.g.hom ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← hex, LinearMap.range_eq_map]
    exact h1.fg_top.map _

end Fin

theorem finHom_of_equiv {R Q Q' : Type} [CommRing R] [Group Q] [Group Q'] (e : Q' ≃* Q)
    (hq : ∀ A : Rep.{0} R Q, Module.Finite R A → ∀ n : ℕ, Module.Finite R (groupHomology A n)) :
    ∀ A : Rep.{0} R Q', Module.Finite R A → ∀ n : ℕ, Module.Finite R (groupHomology A n) := by
  intro A fa n
  let B : Rep.{0} R Q := Rep.of (A.ρ.comp e.symm.toMonoidHom)
  have fb : Module.Finite R B := fa
  refine fin_of_iso (groupHomology.mapIso (A := A) (B := B) e (LinearEquiv.refl R A.V) ?_ n).symm
    (hq B fb n)
  intro g
  ext x
  simp [B]

section Ext
variable {R G : Type} [CommRing R] [Group G]

def syz (A : Rep.{0} R G) : ℕ → Rep.{0} R G
  | 0 => A
  | k + 1 => kernel (Projective.π (syz A k))

def sc (X : Rep.{0} R G) : ShortComplex (Rep.{0} R G) :=
  ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X) (kernel.condition _)

theorem coinvariantsSequence_shortExact (X : Rep.{0} R G) : (sc X).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := by dsimp [sc]; infer_instance
  epi_g := by dsimp [sc]; infer_instance

instance (X : Rep.{0} R G) : Projective (sc X).X₂ := by dsimp [sc]; infer_instance

variable (K : Subgroup G) [K.Normal]

theorem coinv_exact {S : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact) :
    (S.map (Rep.resFunctor K.subtype ⋙ Rep.coinvariantsFunctor R K)).Exact := by
  have hS' := (Rep.shortExact_res K.subtype).2 hS
  refine (ShortComplex.exact_iff_of_iso ?_).1 (groupHomology.mapShortComplex₂_exact hS' 0)
  exact ShortComplex.isoMk (groupHomology.H0Iso _) (groupHomology.H0Iso _) (groupHomology.H0Iso _)
    (groupHomology.map_id_comp_H0Iso_hom _).symm (groupHomology.map_id_comp_H0Iso_hom _).symm

theorem coinv_ker {S : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact)
    (x : (Rep.coinvariantsFunctor R K).obj ((Rep.resFunctor K.subtype).obj S.X₁))
    (hx : ((Rep.coinvariantsFunctor R K).map ((Rep.resFunctor K.subtype).map S.f)).hom x = 0) :
    ∃ y : groupHomology ((Rep.resFunctor K.subtype).obj S.X₃) 1,
      (groupHomology.H0Iso ((Rep.resFunctor K.subtype).obj S.X₁)).hom.hom
        ((groupHomology.δ ((Rep.shortExact_res K.subtype).2 hS) 1 0 rfl).hom y) = x := by
  have hS' := (Rep.shortExact_res K.subtype).2 hS
  have hex := (ShortComplex.moduleCat_exact_iff _).1 (groupHomology.mapShortComplex₁_exact hS' (rfl : 0 + 1 = 1))
  have hsq := groupHomology.map_id_comp_H0Iso_hom ((Rep.resFunctor K.subtype).map S.f)
  obtain ⟨y, hy⟩ := hex ((groupHomology.H0Iso _).inv.hom x) (by
    have := congrArg (fun φ => φ.hom ((groupHomology.H0Iso _).inv.hom x)) hsq
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    have h2 : (groupHomology.H0Iso _).hom.hom ((groupHomology.H0Iso _).inv.hom x) = x := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]; rfl
    rw [h2, hx] at this
    have h3 := congrArg (groupHomology.H0Iso ((Rep.resFunctor K.subtype).obj S.X₂)).inv.hom this
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, map_zero] at h3
    exact h3)
  refine ⟨y, ?_⟩
  have hy' : (groupHomology.δ hS' 1 0 rfl).hom y =
      (groupHomology.H0Iso ((Rep.resFunctor K.subtype).obj S.X₁)).inv.hom x := hy
  rw [hy']
  exact Iso.inv_hom_id_apply (groupHomology.H0Iso ((Rep.resFunctor K.subtype).obj S.X₁)) x

variable [IsNoetherianRing R]

theorem fin_K (A : Rep.{0} R G) (fa : Module.Finite R A)
    (hk : ∀ B : Rep.{0} R K, Module.Finite R B → ∀ n : ℕ, Module.Finite R (groupHomology B n))
    (k m : ℕ) : Module.Finite R (groupHomology (Rep.res K.subtype (syz A k)) (m + 1)) := by
  induction k generalizing m with
  | zero => exact hk _ fa (m + 1)
  | succ k ih =>
    have hse := (Rep.shortExact_res K.subtype).2 (coinvariantsSequence_shortExact (syz A k))
    haveI : Projective ((sc (syz A k)).map (Rep.resFunctor K.subtype)).X₂ :=
      Functor.PreservesProjectiveObjects.projective_obj (F := Rep.resFunctor K.subtype)
        (inferInstance : Projective (sc (syz A k)).X₂)
    exact fin_of_iso (@asIso _ _ _ _ (groupHomology.δ hse (m + 1 + 1) (m + 1) rfl)
      (groupHomology.isIso_δ_of_isZero hse (m + 1) (isZero_proj _ (m + 1)) (isZero_proj _ m)))
      (ih (m + 1))

theorem fin_Q (A : Rep.{0} R G) (fa : Module.Finite R A)
    (hk : ∀ B : Rep.{0} R K, Module.Finite R B → ∀ n : ℕ, Module.Finite R (groupHomology B n))
    (hq : ∀ B : Rep.{0} R (G ⧸ K), Module.Finite R B → ∀ n : ℕ, Module.Finite R (groupHomology B n))
    (k i : ℕ) :
    Module.Finite R (groupHomology ((Rep.quotientToCoinvariantsFunctor R K).obj (syz A k)) (i + 1)) := by
  induction k generalizing i with
  | zero =>
    haveI : Module.Finite R A.V := fa
    exact hq _ (inferInstanceAs (Module.Finite R (Representation.Coinvariants (A.ρ.comp K.subtype)))) (i + 1)
  | succ k ih =>
    let X := syz A k
    let F := Rep.quotientToCoinvariantsFunctor R K
    let p := F.map (Projective.π X)
    let ι' := F.map (kernel.ι (Projective.π X))
    have hp : Epi p := by
      rw [Rep.epi_iff_surjective]
      have hπ : Function.Surjective (Projective.π X).hom := (Rep.epi_iff_surjective _).1 inferInstance
      intro z
      obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ z
      obtain ⟨w, rfl⟩ := hπ x
      exact ⟨Representation.Coinvariants.mk _ w, rfl⟩
    have hex := (ShortComplex.moduleCat_exact_iff _).1 (coinv_exact K (coinvariantsSequence_shortExact X))
    have hι'p : ι' ≫ p = 0 := by
      ext z
      have h := congrArg (fun f => f.hom z)
        ((sc X).map (Rep.resFunctor K.subtype ⋙ Rep.coinvariantsFunctor R K)).zero
      exact h
    let φ := kernel.lift p ι' hι'p
    have hlift : ∀ v, (kernel.ι p).hom (φ.hom v) = ι'.hom v := fun v => by
      exact congrArg (fun t => t.hom v) (kernel.lift_ι p ι' hι'p)
    have hφ : Epi φ := by
      rw [Rep.epi_iff_surjective]
      intro u
      have hu : p.hom ((kernel.ι p).hom u) = 0 := by
        have := congrArg (fun t => t.hom u) (kernel.condition p)
        simpa using this
      obtain ⟨v, hv⟩ := hex ((kernel.ι p).hom u) hu
      refine ⟨v, ?_⟩
      apply (Rep.mono_iff_injective (kernel.ι p)).1 inferInstance
      exact (hlift v).trans hv
    let T : Rep.{0} R (G ⧸ K) := kernel φ
    have hT : Module.Finite R T := by
      let M' : Submodule R (F.obj (syz A (k + 1))) := LinearMap.range
        ((groupHomology.H0Iso ((Rep.resFunctor K.subtype).obj (sc X).X₁)).hom.hom ∘ₗ
          (groupHomology.δ ((Rep.shortExact_res K.subtype).2 (coinvariantsSequence_shortExact X)) 1 0 rfl).hom)
      haveI : Module.Finite R (groupHomology ((sc X).map (Rep.resFunctor K.subtype)).X₃ 1) :=
        fin_K K A fa hk k 0
      haveI : Module.Finite R M' := Module.Finite.range _
      let t := kernel.ι φ
      have ht : ∀ z, t.hom z ∈ M' := by
        intro z
        have h3 : φ.hom (t.hom z) = 0 := congrArg (fun s => s.hom z) (kernel.condition φ)
        have h0 : ι'.hom (t.hom z) = 0 := (hlift _).symm.trans (by rw [h3, map_zero])
        obtain ⟨y, hy⟩ := coinv_ker K (coinvariantsSequence_shortExact X) (t.hom z) h0
        exact ⟨y, hy⟩
      exact Module.Finite.of_injective (LinearMap.codRestrict M' t.hom.toLinearMap ht) (by
        intro a b hab
        apply (Rep.mono_iff_injective t).1 inferInstance
        exact congrArg Subtype.val hab)
    have hU : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
        mono_f := inferInstance
        epi_g := hp }
    have hTse : (ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
        mono_f := inferInstance
        epi_g := hφ }
    haveI : Projective (F.obj (Projective.over X)) := projective_quotientToCoinvariants K _
    have e1 : Epi (groupHomology.δ hU (i + 1 + 1) (i + 1) rfl) :=
      groupHomology.epi_δ_of_isZero hU (i + 1) (isZero_proj _ i)
    have fU : Module.Finite R (groupHomology (kernel p) (i + 1)) :=
      @fin_of_epi R _ _ _ (groupHomology.δ hU (i + 1 + 1) (i + 1) rfl) e1 (ih (i + 1))
    have fT : Module.Finite R (groupHomology T (i + 1)) := hq _ hT (i + 1)
    exact fin_mid (groupHomology.mapShortComplex₂_exact hTse (i + 1)) fT fU

theorem fin_G (A : Rep.{0} R G) (fa : Module.Finite R A)
    (hk : ∀ B : Rep.{0} R K, Module.Finite R B → ∀ n : ℕ, Module.Finite R (groupHomology B n))
    (hq : ∀ B : Rep.{0} R (G ⧸ K), Module.Finite R B → ∀ n : ℕ, Module.Finite R (groupHomology B n))
    (n : ℕ) : Module.Finite R (groupHomology A n) := by
  have h1 : ∀ k, Module.Finite R (groupHomology (syz A k) 1) := fun k =>
    fin_mid (groupHomology.H1CoresCoinf_exact (syz A k) K) (fin_K K A fa hk k 0)
      (fin_Q K A fa hk hq k 0)
  have hs : ∀ m k, Module.Finite R (groupHomology (syz A k) (m + 1)) := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih =>
      intro k
      have hse := coinvariantsSequence_shortExact (syz A k)
      exact fin_of_iso (@asIso _ _ _ _ (groupHomology.δ hse (m + 1 + 1) (m + 1) rfl)
        (groupHomology.isIso_δ_of_isZero hse (m + 1) (isZero_proj _ (m + 1)) (isZero_proj _ m))).symm
        (ih (k + 1))
  cases n with
  | zero =>
    haveI : Module.Finite R A.V := fa
    exact fin_of_iso (groupHomology.H0Iso A).symm
      (inferInstanceAs (Module.Finite R (Representation.Coinvariants A.ρ)))
  | succ n => exact hs n 0

end Ext

end ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreOneColumnComplex
