import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.Reduced
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronFiniteEtaleEnlargement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronFiniteEtaleDescent
section
namespace FermatProofs.NeronMulExtensionOfDenseFibres

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

namespace MultiplicationExtension

section FibreMax

def FibMax {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∀ x' : X, x' ⤳ x → f.base x' = f.base x → x' = x

theorem fibMax_of_maximal {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} (h : ∀ x' : X, x' ⤳ x → x' = x) :
    FibMax f x := fun x' h' _ => h x' h'

theorem maximal_of_generalizingMap {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap f.base) {x : X}
    (h : ∀ x' : X, x' ⤳ x → x' = x) : ∀ y' : Y, y' ⤳ f.base x → y' = f.base x := by
  intro y' hy'
  obtain ⟨x', hx', rfl⟩ := hf hy'
  rw [h x' hx']

theorem fibMax_comp_of_injective {A B C : Scheme.{u}} (e : A ⟶ B) (β : B ⟶ C) (he : Function.Injective e.base)
    {q : A} (h : FibMax β (e.base q)) : FibMax (e ≫ β) q := by
  intro q' hq' hf
  apply he
  refine h _ (hq'.map e.continuous) ?_
  simpa only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] using hf

theorem fibMax_of_isOpenImmersion {A B C : Scheme.{u}} (e : A ⟶ B) [IsOpenImmersion e] (β : B ⟶ C)
    {q : A} (h : FibMax (e ≫ β) q) : FibMax β (e.base q) := by
  intro x' hx' hf
  have hx'r : x' ∈ Set.range e.base := hx'.mem_open e.isOpenEmbedding.isOpen_range ⟨q, rfl⟩
  obtain ⟨q', rfl⟩ := hx'r
  have hq' : q' ⤳ q := (e.isOpenEmbedding.isEmbedding.isInducing.specializes_iff).mp hx'
  rw [h q' hq' (by simpa only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] using hf)]

theorem maximal_of_dominated {A B B'' : Scheme.{u}} (G : A ⟶ B) (H : B'' ⟶ A) (π : B'' ⟶ B)
    (hπ : GeneralizingMap π.base) (hGH : H ≫ G = π) {b : B''} {x : A} (hx : H.base b = x)
    (h : ∀ x' : A, x' ⤳ x → x' = x) : ∀ y' : B, y' ⤳ G.base x → y' = G.base x := by
  intro y' hy'
  have hGx : G.base x = π.base b := by rw [← hx, ← Scheme.Hom.comp_apply, hGH]
  rw [hGx] at hy' ⊢
  obtain ⟨b', hb', rfl⟩ := hπ hy'
  have h1 : H.base b' ⤳ x := hx ▸ hb'.map H.continuous
  have h2 : H.base b' = x := h _ h1
  rw [← hGH, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h2, hx]

theorem fibMax_fst_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) {ω : P} (hω : FibMax snd ω) : FibMax f (fst.base ω) := by

  obtain ⟨φ, hφflat, hφι⟩ : ∃ φ : snd.fiber (snd.base ω) ⟶ f.fiber (g.base (snd.base ω)),
      Flat φ ∧ φ ≫ f.fiberι (g.base (snd.base ω)) = snd.fiberι (snd.base ω) ≫ fst := by
    haveI : Flat (Spec.map (g.residueFieldMap (snd.base ω))) := by
      haveI : Subsingleton ↥(Spec (Z.residueField (g.base (snd.base ω)))) :=
        inferInstanceAs (Subsingleton (PrimeSpectrum (Z.residueField (g.base (snd.base ω)))))
      infer_instance
    exact ⟨_, MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback h (snd.base ω)).flip
      inferInstance, pullback.lift_fst _ _ _⟩
  haveI := hφflat
  have hgen : GeneralizingMap φ.base := Flat.generalizingMap φ

  let ξ : ↥(snd.fiber (snd.base ω)) := snd.asFiber ω
  have hξ : (snd.fiberι (snd.base ω)).base ξ = ω := snd.fiberι_asFiber ω
  have hfstω : (f.fiberι (g.base (snd.base ω))).base (φ.base ξ) = fst.base ω := by
    have := congrArg (fun k => k.base ξ) hφι
    simpa only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply, hξ] using this
  intro x' hx' hfx'
  have hfω : f.base (fst.base ω) = g.base (snd.base ω) := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  have hx'mem : x' ∈ Set.range (f.fiberι (g.base (snd.base ω))).base := by
    rw [Scheme.Hom.range_fiberι]; simpa [hfω] using hfx'
  obtain ⟨χ, rfl⟩ := hx'mem
  rw [← hfstω] at hx' ⊢
  have hχ : χ ⤳ φ.base ξ :=
    ((f.fiberι (g.base (snd.base ω))).isEmbedding.isInducing.specializes_iff).mp hx'
  obtain ⟨ξ', hξ', hξ'χ⟩ := hgen hχ
  have h1 : (snd.fiberι (snd.base ω)).base ξ' ⤳ ω := by
    have := hξ'.map (snd.fiberι (snd.base ω)).continuous
    rwa [hξ] at this
  have h2 : snd.base ((snd.fiberι (snd.base ω)).base ξ') = snd.base ω := by
    have : (snd.fiberι (snd.base ω)).base ξ' ∈ snd.base ⁻¹' {snd.base ω} := by
      rw [← Scheme.Hom.range_fiberι]; exact ⟨ξ', rfl⟩
    simpa using this
  have h3 : (snd.fiberι (snd.base ω)).base ξ' = (snd.fiberι (snd.base ω)).base ξ := (hω _ h1 h2).trans hξ.symm
  have h4 : ξ' = ξ := (snd.fiberι (snd.base ω)).isEmbedding.injective h3
  rw [← hξ'χ, h4]

theorem exists_fibMax {X Y : Scheme.{u}} (f : X ⟶ Y) (t : Y) (ht : t ∈ Set.range f.base) :
    ∃ ω : X, f.base ω = t ∧ FibMax f ω := by
  have hne : Nonempty ↥(f.fiber t) := by
    obtain ⟨x, hx⟩ := ht
    have : x ∈ Set.range (f.fiberι t).base := by rw [Scheme.Hom.range_fiberι]; simpa using hx
    obtain ⟨ξ, _⟩ := this
    exact ⟨ξ⟩
  obtain ⟨ξ₀⟩ := hne
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := ξ₀)) isClosed_irreducibleComponent
  have hξmax : ∀ x' : ↥(f.fiber t), x' ⤳ ξ → x' = ξ := by
    intro x' hx'
    have h1 : irreducibleComponent ξ₀ ⊆ closure {x'} := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hx')) isClosed_closure
    have h2 : closure {x'} = irreducibleComponent ξ₀ :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h1
    exact IsGenericPoint.eq (isGenericPoint_def.mpr h2) hξ
  refine ⟨(f.fiberι t).base ξ, ?_, ?_⟩
  · have : (f.fiberι t).base ξ ∈ f.base ⁻¹' {t} := by rw [← Scheme.Hom.range_fiberι]; exact ⟨ξ, rfl⟩
    simpa using this
  · intro ω' hω' hfω'
    have hmem : ω' ∈ Set.range (f.fiberι t).base := by
      rw [Scheme.Hom.range_fiberι]
      have : (f.fiberι t).base ξ ∈ f.base ⁻¹' {t} := by rw [← Scheme.Hom.range_fiberι]; exact ⟨ξ, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at this ⊢
      rw [hfω', this]
    obtain ⟨ξ', rfl⟩ := hmem
    rw [hξmax ξ' (((f.fiberι t).isEmbedding.isInducing.specializes_iff).mp hω')]

theorem mem_of_dense_of_maximal {T : Type*} [TopologicalSpace T] [QuasiSober T]
    [TopologicalSpace.NoetherianSpace T] {O : Set T} (hO : Dense O) (hO' : IsOpen O) {ξ : T}
    (hξ : ∀ x : T, x ⤳ ξ → x = ξ) : ξ ∈ O := by
  classical
  let F : Set (Set T) := {C ∈ irreducibleComponents T | ξ ∉ C}
  have hFfin : F.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun C hC => hC.1)
  let N : Set T := (⋃₀ F)ᶜ
  have hN : IsOpen N := by
    rw [isOpen_compl_iff, Set.sUnion_eq_biUnion]
    exact hFfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1
  have hξN : ξ ∈ N := fun ⟨C, hC, hξC⟩ => hC.2 hξC
  have hNsub : N ⊆ closure {ξ} := by
    intro p hp
    have hC := irreducibleComponent_mem_irreducibleComponents p
    have hξC : ξ ∈ irreducibleComponent p := by
      by_contra hcon
      exact hp (Set.mem_sUnion.mpr ⟨_, ⟨hC, hcon⟩, mem_irreducibleComponent⟩)
    obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := p)) isClosed_irreducibleComponent
    have hηξ : η ⤳ ξ := hη.specializes hξC
    have := hξ η hηξ
    subst this
    rw [hη.def]
    exact mem_irreducibleComponent
  obtain ⟨p, hpN, hpO⟩ := hO.inter_open_nonempty N hN ⟨ξ, hξN⟩
  exact (specializes_iff_mem_closure.mpr (hNsub hpN)).mem_open hO' hpO

theorem mem_of_dense_fibre_of_fibMax {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (S : X.Opens)
    (x₀ : Y) (hd : Dense ((Subtype.val : {q : X // f.base q = x₀} → X) ⁻¹' (S : Set X)))
    {q : X} (hq : f.base q = x₀) (hmax : FibMax f q) : q ∈ S := by

  let F : Scheme.{u} := f.fiber x₀
  let ι : F ⟶ X := f.fiberι x₀
  haveI : IsLocallyNoetherian F := by
    change IsLocallyNoetherian (pullback f (Y.fromSpecResidueField x₀)); infer_instance
  have hrange : Set.range ι.base = f.base ⁻¹' {x₀} := Scheme.Hom.range_fiberι f x₀
  obtain ⟨ξ, hξ⟩ : q ∈ Set.range ι.base := by rw [hrange]; simpa using hq

  have hξmax : ∀ x : F, x ⤳ ξ → x = ξ := by
    intro x hx
    apply ι.isEmbedding.injective
    rw [hξ]
    refine hmax _ (hξ ▸ hx.map ι.continuous) ?_
    have : ι.base x ∈ f.base ⁻¹' {x₀} := hrange ▸ ⟨x, rfl⟩
    rw [hq]; simpa using this

  have hO : Dense ((ι ⁻¹ᵁ S : F.Opens) : Set F) := by
    rw [ι.isEmbedding.isInducing.dense_iff]
    intro x
    have hx : ι.base x ∈ f.base ⁻¹' {x₀} := hrange ▸ ⟨x, rfl⟩
    have h1 := (IsInducing.subtypeVal.dense_iff).mp hd ⟨ι.base x, by simp at hx; exact hx⟩
    refine closure_mono ?_ h1
    rintro _ ⟨⟨z, hz⟩, hzS, rfl⟩
    obtain ⟨w, rfl⟩ : z ∈ Set.range ι.base := by rw [hrange]; (simp at hz; exact hz)
    exact ⟨w, hzS, rfl⟩

  obtain ⟨_, ⟨A, hA, rfl⟩, hξA, -⟩ := F.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  haveI : IsNoetherianRing Γ(F, A) := IsLocallyNoetherian.component_noetherian ⟨A, hA⟩
  haveI : TopologicalSpace.NoetherianSpace ↥A := noetherianSpace_of_isAffineOpen A hA
  have hOA : Dense ((Scheme.Opens.ι A).base ⁻¹' ((ι ⁻¹ᵁ S : F.Opens) : Set F)) :=
    hO.preimage (Scheme.Opens.ι A).isOpenEmbedding.isOpenMap
  have hξ' : ∀ x : ↥A, x ⤳ (⟨ξ, hξA⟩ : ↥A) → x = ⟨ξ, hξA⟩ := by
    intro x hx
    apply Subtype.ext
    exact hξmax _ (hx.map continuous_subtype_val)
  haveI : TopologicalSpace.NoetherianSpace ↥((A : F.Opens) : Scheme.{u}) := this
  have key := mem_of_dense_of_maximal (T := ↥((A : F.Opens) : Scheme.{u})) hOA
    ((ι ⁻¹ᵁ S).isOpen.preimage (Scheme.Opens.ι A).continuous) hξ'
  change ι.base ((Scheme.Opens.ι A).base ⟨ξ, hξA⟩) ∈ S at key
  rwa [Scheme.Opens.ι_apply, hξ] at key

theorem dense_of_forall_dense_fibre {X Y : Scheme.{u}} (f : X ⟶ Y) (S : Set X)
    (h : ∀ x : Y, Dense ((Subtype.val : {q : X // f.base q = x} → X) ⁻¹' S)) : Dense S := by
  intro q
  have := (IsInducing.subtypeVal.dense_iff).mp (h (f.base q)) ⟨q, rfl⟩
  exact closure_mono (Set.image_preimage_subset _ _) this

theorem dense_of_forall_maximal_mem {X : Scheme.{u}} {S : Set X}
    (h : ∀ x : X, (∀ x' : X, x' ⤳ x → x' = x) → x ∈ S) : Dense S := by
  intro x
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x)) isClosed_irreducibleComponent
  have hξx : ξ ⤳ x := hξ.specializes mem_irreducibleComponent
  have hξmax : ∀ x' : X, x' ⤳ ξ → x' = ξ := by
    intro x' hx'
    have h1 : irreducibleComponent x ⊆ closure {x'} := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hx')) isClosed_closure
    have h2 : closure {x'} = irreducibleComponent x :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h1
    exact IsGenericPoint.eq (isGenericPoint_def.mpr h2) hξ
  exact hξx.mem_closed isClosed_closure (subset_closure (h ξ hξmax))

theorem maximal_of_injective {A B : Scheme.{u}} (e : A ⟶ B) (he : Function.Injective e.base) {q : A}
    (h : ∀ x' : B, x' ⤳ e.base q → x' = e.base q) (q' : A) (hq' : q' ⤳ q) : q' = q :=
  he (h _ (hq'.map e.continuous))

end FibreMax

section Descent

theorem exists_extension_of_descent {S Z Z' Yt : Scheme.{u}} (s : Z ⟶ S) (yS : Yt ⟶ S) [IsSeparated yS]
    [IsReduced Z] (V : Z.Opens) (f : (V : Scheme.{u}) ⟶ Yt) (hf : f ≫ yS = V.ι ≫ s)
    (p : Z' ⟶ Z) [Flat p] [LocallyOfFinitePresentation p] [Surjective p] [IsReduced (pullback p p)]
    (f' : Z' ⟶ Yt) (hf' : f' ≫ yS = p ≫ s)
    (Ω : Z'.Opens) (hΩ : Dense (Ω : Set Z')) (hΩV : Ω ≤ p ⁻¹ᵁ V)
    (hagree : Ω.ι ≫ f' = p.resLE V Ω hΩV ≫ f) :
    ∃ F : Z ⟶ Yt, p ≫ F = f' ∧ V.ι ≫ F = f ∧ F ≫ yS = s := by

  have key : pullback.fst p p ≫ f' = pullback.snd p p ≫ f' := by
    let Ω₂ : (pullback p p).Opens := pullback.fst p p ⁻¹ᵁ Ω ⊓ pullback.snd p p ⁻¹ᵁ Ω
    haveI : IsDominant Ω₂.ι := by
      refine ⟨?_⟩
      rw [DenseRange, Scheme.Opens.range_ι]
      simp only [Ω₂, TopologicalSpace.Opens.coe_inf]
      exact (hΩ.preimage (pullback.fst p p).isOpenMap).inter_of_isOpen_left
        (hΩ.preimage (pullback.snd p p).isOpenMap) (pullback.fst p p ⁻¹ᵁ Ω).isOpen
    refine ext_of_isDominant_of_isSeparated yS ?_ Ω₂.ι ?_
    · rw [Category.assoc, hf', Category.assoc, hf', pullback.condition_assoc]
    · let r₁ : (Ω₂ : Scheme.{u}) ⟶ Ω := (pullback.fst p p).resLE Ω Ω₂ inf_le_left
      let r₂ : (Ω₂ : Scheme.{u}) ⟶ Ω := (pullback.snd p p).resLE Ω Ω₂ inf_le_right
      have e₁ : r₁ ≫ Ω.ι = Ω₂.ι ≫ pullback.fst p p := Scheme.Hom.resLE_comp_ι _ _
      have e₂ : r₂ ≫ Ω.ι = Ω₂.ι ≫ pullback.snd p p := Scheme.Hom.resLE_comp_ι _ _
      have e₃ : r₁ ≫ p.resLE V Ω hΩV = r₂ ≫ p.resLE V Ω hΩV := by
        rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, reassoc_of% e₁,
          reassoc_of% e₂, pullback.condition]
      rw [← reassoc_of% e₁, ← reassoc_of% e₂, hagree, reassoc_of% e₃]

  have hdesc : ∀ {T : Scheme.{u}} (g₁ g₂ : T ⟶ Z'), g₁ ≫ p = g₂ ≫ p → g₁ ≫ f' = g₂ ≫ f' := by
    intro T g₁ g₂ h
    rw [← pullback.lift_fst g₁ g₂ h, Category.assoc, key, pullback.lift_snd_assoc]
  let F : Z ⟶ Yt := EffectiveEpi.desc p f' hdesc
  have hF : p ≫ F = f' := EffectiveEpi.fac p f' hdesc
  have hFs : F ≫ yS = s := by
    haveI : Epi p := inferInstance
    rw [← cancel_epi p, reassoc_of% hF, hf']
  refine ⟨F, hF, ?_, hFs⟩

  let ρ : (Ω : Scheme.{u}) ⟶ V := p.resLE V Ω hΩV
  have hρ : ρ ≫ V.ι = Ω.ι ≫ p := Scheme.Hom.resLE_comp_ι _ _
  haveI : IsDominant ρ := by
    refine ⟨?_⟩
    have hd : Dense (V.ι.base ⁻¹' (p.base '' (Ω : Set Z'))) :=
      (p.surjective.denseRange.dense_image p.continuous hΩ).preimage V.ι.isOpenMap
    rw [DenseRange]
    refine hd.mono ?_
    rintro v ⟨z, hz, hv⟩
    refine ⟨⟨z, hz⟩, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hρ, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hv]
  refine ext_of_isDominant_of_isSeparated yS ?_ ρ ?_
  · rw [Category.assoc, hFs, hf]
  · rw [reassoc_of% hρ, hF, hagree]

end Descent

structure Chunk (R : Type u) [CommRing R] where

  Y : Scheme.{u}

  P : Scheme.{u}

  y : Y ⟶ Spec (CommRingCat.of R)

  π₁ : P ⟶ Y

  π₂ : P ⟶ Y
  hP : IsPullback π₁ π₂ y y

  U : P.Opens

  m : (U : Scheme.{u}) ⟶ Y
  hm : m ≫ y = U.ι ≫ π₁ ≫ y

  Φ : (U : Scheme.{u}) ⟶ P

  Ψ : (U : Scheme.{u}) ⟶ P
  Φ_fst : Φ ≫ π₁ = U.ι ≫ π₁
  Φ_snd : Φ ≫ π₂ = m
  Ψ_fst : Ψ ≫ π₁ = m
  Ψ_snd : Ψ ≫ π₂ = U.ι ≫ π₂
  Φ_open : IsOpenImmersion Φ
  Ψ_open : IsOpenImmersion Ψ
  y_smooth : Smooth y
  y_sep : IsSeparated y
  π₁_smooth : Smooth π₁
  π₂_smooth : Smooth π₂
  π₁_surj : Surjective π₁
  π₂_surj : Surjective π₂

attribute [scoped instance] Chunk.Φ_open Chunk.Ψ_open Chunk.y_smooth Chunk.y_sep Chunk.π₁_smooth Chunk.π₂_smooth
  Chunk.π₁_surj Chunk.π₂_surj

namespace Chunk

variable {R : Type u} [CommRing R] (D : Chunk R)

attribute [reassoc] hm Φ_fst Φ_snd Ψ_fst Ψ_snd

def flip : Chunk R where
  Y := D.Y
  P := D.P
  y := D.y
  π₁ := D.π₂
  π₂ := D.π₁
  hP := D.hP.flip
  U := D.U
  m := D.m
  hm := by rw [D.hm, D.hP.w]
  Φ := D.Ψ
  Ψ := D.Φ
  Φ_fst := D.Ψ_snd
  Φ_snd := D.Ψ_fst
  Ψ_fst := D.Φ_snd
  Ψ_snd := D.Φ_fst
  Φ_open := D.Ψ_open
  Ψ_open := D.Φ_open
  y_smooth := D.y_smooth
  y_sep := D.y_sep
  π₁_smooth := D.π₂_smooth
  π₂_smooth := D.π₁_smooth
  π₁_surj := D.π₂_surj
  π₂_surj := D.π₁_surj

def Assoc : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (u v p q : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y)),
    u.1 ≫ D.U.ι ≫ D.π₂ = v.1 ≫ D.U.ι ≫ D.π₁ →
    p.1 ≫ D.U.ι ≫ D.π₁ = u.1 ≫ D.m → p.1 ≫ D.U.ι ≫ D.π₂ = v.1 ≫ D.U.ι ≫ D.π₂ →
    q.1 ≫ D.U.ι ≫ D.π₁ = u.1 ≫ D.U.ι ≫ D.π₁ → q.1 ≫ D.U.ι ≫ D.π₂ = v.1 ≫ D.m →
    p.1 ≫ D.m = q.1 ≫ D.m

def FibDense (π : D.P ⟶ D.Y) (S : Set D.P) : Prop :=
  ∀ x : D.Y, Dense ((Subtype.val : {q : D.P // π.base q = x} → D.P) ⁻¹' S)

def MaxMem (Y₀ : D.Y.Opens) : Prop :=
  ∀ p : D.Y, (∀ p' : D.Y, p' ⤳ p → D.y.base p' = D.y.base p → p' = p) → p ∈ Y₀

def SqSub (Y₀ : D.Y.Opens) : Prop :=
  ∀ q : D.P, D.π₁.base q ∈ Y₀ → D.π₂.base q ∈ Y₀ → q ∈ D.U

theorem assoc_flip (h : D.Assoc) : D.flip.Assoc := by
  intro T t u v p q h1 h2 h3 h4 h5
  change _ ≫ D.m = _ ≫ D.m
  have e : D.U.ι ≫ D.π₁ ≫ D.y = D.U.ι ≫ D.π₂ ≫ D.y := by rw [D.hP.w]
  let c : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₂ ≫ D.y) → NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    fun w => ⟨w.1, by rw [e]; exact w.2⟩
  exact (h t (c v) (c u) (c q) (c p) h1.symm h5 h4 h3 h2).symm

theorem sqSub_flip {Y₀ : D.Y.Opens} (h : D.SqSub Y₀) : D.flip.SqSub Y₀ := fun q h₁ h₂ => h q h₂ h₁

theorem isReduced_P [IsDomain R] [IsDiscreteValuationRing R] : IsReduced D.P :=
  AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (D.π₁ ≫ D.y)

abbrev Y3 : Scheme.{u} := pullback D.π₂ D.π₁

abbrev P12 : D.Y3 ⟶ D.P := pullback.fst D.π₂ D.π₁

abbrev P23 : D.Y3 ⟶ D.P := pullback.snd D.π₂ D.π₁

def outer : D.Y3 ⟶ D.P :=
  D.hP.lift (D.P12 ≫ D.π₁) (D.P23 ≫ D.π₂)
    (by rw [Category.assoc, Category.assoc, D.hP.w, pullback.condition_assoc, D.hP.w])

@[reassoc (attr := simp)]
theorem outer_fst : D.outer ≫ D.π₁ = D.P12 ≫ D.π₁ := D.hP.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem outer_snd : D.outer ≫ D.π₂ = D.P23 ≫ D.π₂ := D.hP.lift_snd _ _ _

theorem isPullback_proj12_outer : IsPullback D.P12 D.outer D.π₁ D.π₁ := by
  have s : IsPullback (D.P23 ≫ D.π₂) D.P12 D.y (D.π₁ ≫ D.y) := by
    have := (IsPullback.of_hasPullback D.π₂ D.π₁).flip.paste_horiz D.hP.flip
    rwa [← D.hP.w] at this
  have h : IsPullback D.outer D.P12 D.π₁ D.π₁ :=
    IsPullback.of_right (h₁₂ := D.π₂) (v₁₃ := D.y) (h₂₂ := D.y) (by rwa [outer_snd]) D.outer_fst D.hP.flip
  exact h.flip

theorem isPullback_proj23_outer : IsPullback D.P23 D.outer D.π₂ D.π₂ := by
  have s : IsPullback (D.P12 ≫ D.π₁) D.P23 D.y (D.π₂ ≫ D.y) := by
    have := (IsPullback.of_hasPullback D.π₂ D.π₁).paste_horiz D.hP
    rwa [D.hP.w] at this
  have h : IsPullback D.outer D.P23 D.π₂ D.π₂ :=
    IsPullback.of_right (h₁₂ := D.π₁) (v₁₃ := D.y) (h₂₂ := D.y) (by rwa [outer_fst]) D.outer_snd D.hP
  exact h.flip

scoped instance smooth_outer : Smooth D.outer := MorphismProperty.of_isPullback D.isPullback_proj12_outer inferInstance

scoped instance surjective_outer : Surjective D.outer :=
  MorphismProperty.of_isPullback D.isPullback_proj12_outer inferInstance

abbrev V : D.P.Opens := D.Φ.opensRange

theorem coe_V : (D.V : Set D.P) = Set.range D.Φ.base := Scheme.Hom.coe_opensRange D.Φ

abbrev linv : (D.V : Scheme.{u}) ⟶ D.U := D.Φ.isoOpensRange.inv

@[reassoc]
theorem linv_comp_Phi_eq_incl : D.linv ≫ D.Φ = D.V.ι := D.Φ.isoOpensRange_inv_comp

@[reassoc]
theorem linv_comp_incl_comp_fst : D.linv ≫ D.U.ι ≫ D.π₁ = D.V.ι ≫ D.π₁ := by rw [← D.Φ_fst, linv_comp_Phi_eq_incl_assoc]

@[reassoc]
theorem linv_comp_mul : D.linv ≫ D.m = D.V.ι ≫ D.π₂ := by rw [← D.Φ_snd, linv_comp_Phi_eq_incl_assoc]

def divl : (D.V : Scheme.{u}) ⟶ D.Y := D.linv ≫ D.U.ι ≫ D.π₂

abbrev ZM : Scheme.{u} := pullback (D.U.ι ≫ D.π₂) (D.V.ι ≫ D.π₁)

def jM : D.ZM ⟶ D.Y3 :=
  pullback.map (D.U.ι ≫ D.π₂) (D.V.ι ≫ D.π₁) D.π₂ D.π₁ D.U.ι D.V.ι (𝟙 D.Y)
    ((Category.comp_id _).trans rfl) ((Category.comp_id _).trans rfl)

scoped instance : IsOpenImmersion D.jM :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl

@[reassoc (attr := simp)]
theorem jM_P12 : D.jM ≫ D.P12 = pullback.fst _ _ ≫ D.U.ι := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem jM_P23 : D.jM ≫ D.P23 = pullback.snd _ _ ≫ D.V.ι := pullback.lift_snd _ _ _

def FM : D.ZM ⟶ D.P :=
  D.hP.lift (pullback.fst _ _ ≫ D.m) (pullback.snd _ _ ≫ D.divl)
    (by
      rw [Category.assoc, D.hm, Category.assoc, D.hP.w,
        reassoc_of% (pullback.condition (f := D.U.ι ≫ D.π₂) (g := D.V.ι ≫ D.π₁)), divl, Category.assoc,
        Category.assoc, ← D.hP.w, D.linv_comp_incl_comp_fst_assoc])

@[reassoc (attr := simp)]
theorem FM_comp_fst : D.FM ≫ D.π₁ = pullback.fst _ _ ≫ D.m := D.hP.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem FM_comp_snd : D.FM ≫ D.π₂ = pullback.snd _ _ ≫ D.divl := D.hP.lift_snd _ _ _

def ΩM : D.ZM.Opens := D.FM ⁻¹ᵁ D.U

def pM : (D.ΩM : Scheme.{u}) ⟶ D.P := D.ΩM.ι ≫ D.jM ≫ D.outer

def ppM : (D.ΩM : Scheme.{u}) ⟶ D.U := D.FM.resLE D.U _ le_rfl

@[reassoc]
theorem mulChartLift_comp_inclusion : D.ppM ≫ D.U.ι = D.ΩM.ι ≫ D.FM := Scheme.Hom.resLE_comp_ι _ _

def fM : (D.ΩM : Scheme.{u}) ⟶ D.Y := D.ppM ≫ D.m

@[reassoc]
theorem componentMap_fst : D.pM ≫ D.π₁ = D.ΩM.ι ≫ pullback.fst _ _ ≫ D.U.ι ≫ D.π₁ := by
  rw [pM, Category.assoc, Category.assoc, outer_fst, jM_P12_assoc]

@[reassoc]
theorem componentMap_snd : D.pM ≫ D.π₂ = D.ΩM.ι ≫ pullback.snd _ _ ≫ D.V.ι ≫ D.π₂ := by
  rw [pM, Category.assoc, Category.assoc, outer_snd, jM_P23_assoc]

scoped instance smooth_pM : Smooth D.pM := by rw [pM]; infer_instance

theorem surjective_mulChartProjection (hU₁ : D.FibDense D.π₁ D.U) (hV₂ : D.FibDense D.π₂ (Set.range D.Φ.base))
    (Y₀ : D.Y.Opens) (hY₀ : D.MaxMem Y₀) (hY₀U : D.SqSub Y₀) : Surjective D.pM := by
  refine ⟨fun t => ?_⟩

  obtain ⟨ω, hωt, hω⟩ := exists_fibMax D.outer t (D.outer.surjective.range_eq ▸ trivial)

  have h12 : FibMax D.π₁ (D.P12.base ω) := fibMax_fst_of_isPullback D.isPullback_proj12_outer hω
  have h23 : FibMax D.π₂ (D.P23.base ω) := fibMax_fst_of_isPullback D.isPullback_proj23_outer hω
  have hU : D.P12.base ω ∈ D.U := mem_of_dense_fibre_of_fibMax D.π₁ D.U _ (hU₁ _) rfl h12
  have hV : D.P23.base ω ∈ D.V :=
    mem_of_dense_fibre_of_fibMax D.π₂ D.V _ (by rw [coe_V]; exact hV₂ _) rfl h23

  obtain ⟨ζ, hζ⟩ : ω ∈ Set.range D.jM.base := by
    rw [jM, Scheme.Pullback.range_map]
    exact ⟨by rw [Scheme.Opens.range_ι]; exact hU, by rw [Scheme.Opens.range_ι]; exact hV⟩

  have hsq := D.hP.flip
  have hu : D.U.ι.base (pullback.fst (D.U.ι ≫ D.π₂) (D.V.ι ≫ D.π₁) ζ) = D.P12.base ω := by
    rw [← Scheme.Hom.comp_apply, ← jM_P12, Scheme.Hom.comp_apply, hζ]
  have hv : D.V.ι.base (pullback.snd (D.U.ι ≫ D.π₂) (D.V.ι ≫ D.π₁) ζ) = D.P23.base ω := by
    rw [← Scheme.Hom.comp_apply, ← jM_P23, Scheme.Hom.comp_apply, hζ]
  have h1 : D.π₁.base (D.FM.base ζ) ∈ Y₀ := by
    rw [← Scheme.Hom.comp_apply, FM_comp_fst, Scheme.Hom.comp_apply]
    apply hY₀
    have k1 : FibMax (D.U.ι ≫ D.π₁) (pullback.fst (D.U.ι ≫ D.π₂) (D.V.ι ≫ D.π₁) ζ) :=
      fibMax_comp_of_injective D.U.ι D.π₁ D.U.ι.isOpenEmbedding.injective (hu ▸ h12)
    rw [← D.Φ_fst] at k1
    have k2 := fibMax_of_isOpenImmersion D.Φ D.π₁ k1
    have k3 := fibMax_fst_of_isPullback hsq k2
    rwa [← Scheme.Hom.comp_apply, D.Φ_snd] at k3
  have h2 : D.π₂.base (D.FM.base ζ) ∈ Y₀ := by
    rw [← Scheme.Hom.comp_apply, FM_comp_snd, Scheme.Hom.comp_apply, divl, Scheme.Hom.comp_apply]
    apply hY₀
    have k0 : FibMax D.π₂ (D.Φ.base (D.linv.base (pullback.snd (D.U.ι ≫ D.π₂) (D.V.ι ≫ D.π₁) ζ))) := by
      rw [← Scheme.Hom.comp_apply, linv_comp_Phi_eq_incl, hv]; exact h23
    have k1 := fibMax_comp_of_injective D.Φ D.π₂ D.Φ.isOpenEmbedding.injective k0
    rw [D.Φ_snd, ← D.Ψ_fst] at k1
    have k2 := fibMax_of_isOpenImmersion D.Ψ D.π₁ k1
    have k3 := fibMax_fst_of_isPullback hsq k2
    rwa [← Scheme.Hom.comp_apply, D.Ψ_snd] at k3
  have hζΩ : ζ ∈ D.ΩM := hY₀U _ h1 h2
  refine ⟨⟨ζ, hζΩ⟩, ?_⟩
  rw [pM, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hζ, hωt]

theorem fM_restrict_eq_mul_of_assoc (hassoc : D.Assoc) :
    (D.pM ⁻¹ᵁ D.U).ι ≫ D.fM = D.pM.resLE D.U _ le_rfl ≫ D.m := by
  set Ω' := D.pM ⁻¹ᵁ D.U
  let t : (Ω' : Scheme.{u}) ⟶ Spec (CommRingCat.of R) := Ω'.ι ≫ D.ΩM.ι ≫ pullback.fst _ _ ≫ D.U.ι ≫ D.π₁ ≫ D.y
  have hcond : Ω'.ι ≫ D.ΩM.ι ≫ pullback.fst _ _ ≫ D.U.ι ≫ D.π₂ =
      Ω'.ι ≫ D.ΩM.ι ≫ pullback.snd _ _ ≫ D.V.ι ≫ D.π₁ := by
    rw [pullback.condition]
  let uu : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨Ω'.ι ≫ D.ΩM.ι ≫ pullback.fst _ _, by simp only [t, Category.assoc]⟩
  let vv : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨Ω'.ι ≫ D.ΩM.ι ≫ pullback.snd _ _ ≫ D.linv, by
      simp only [t, Category.assoc]
      rw [D.linv_comp_incl_comp_fst_assoc]
      conv_rhs => rw [D.hP.w]
      rw [reassoc_of% hcond]⟩
  let pp : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨Ω'.ι ≫ D.ppM, by
      simp only [t, Category.assoc]
      rw [D.mulChartLift_comp_inclusion_assoc, FM_comp_fst_assoc, D.hm]⟩
  let qq : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨D.pM.resLE D.U _ le_rfl, by
      simp only [t, Category.assoc]
      rw [Scheme.Hom.resLE_comp_ι_assoc, componentMap_fst_assoc]⟩
  have key := hassoc t uu vv pp qq
    (by simp only [uu, vv, Category.assoc]; rw [D.linv_comp_incl_comp_fst, hcond])
    (by simp only [pp, uu, Category.assoc]; rw [D.mulChartLift_comp_inclusion_assoc, FM_comp_fst])
    (by simp only [pp, vv, Category.assoc]; rw [D.mulChartLift_comp_inclusion_assoc, FM_comp_snd, divl])
    (by simp only [qq, uu, Category.assoc]; rw [Scheme.Hom.resLE_comp_ι_assoc, componentMap_fst])
    (by simp only [qq, vv, Category.assoc]; rw [Scheme.Hom.resLE_comp_ι_assoc, componentMap_snd, D.linv_comp_mul])
  simpa only [pp, qq, fM, Category.assoc] using key

theorem exists_M [IsDomain R] [IsDiscreteValuationRing R] (hassoc : D.Assoc) (hU₁ : D.FibDense D.π₁ D.U)
    (hV₂ : D.FibDense D.π₂ (Set.range D.Φ.base)) (Y₀ : D.Y.Opens) (hY₀ : D.MaxMem Y₀) (hY₀U : D.SqSub Y₀) :
    ∃ M : D.P ⟶ D.Y, D.U.ι ≫ M = D.m ∧ M ≫ D.y = D.π₁ ≫ D.y := by
  haveI := D.isReduced_P
  haveI := D.surjective_mulChartProjection hU₁ hV₂ Y₀ hY₀ hY₀U
  haveI : IsReduced (pullback D.pM D.pM) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
      (pullback.fst D.pM D.pM ≫ D.ΩM.ι ≫ pullback.fst _ _ ≫ D.U.ι ≫ D.π₁ ≫ D.y)
  have hUd : Dense (D.U : Set D.P) := dense_of_forall_dense_fibre D.π₁ _ hU₁
  have hf' : D.fM ≫ D.y = D.pM ≫ D.π₁ ≫ D.y := by
    rw [fM, Category.assoc, D.hm, D.mulChartLift_comp_inclusion_assoc, FM_comp_fst_assoc, D.hm, componentMap_fst_assoc]
  obtain ⟨M, -, hMm, hMy⟩ := exists_extension_of_descent (D.π₁ ≫ D.y) D.y D.U D.m D.hm D.pM D.fM hf'
    (D.pM ⁻¹ᵁ D.U) (hUd.preimage D.pM.isOpenMap) le_rfl (D.fM_restrict_eq_mul_of_assoc hassoc)
  exact ⟨M, hMm, hMy⟩

section Division

variable (M : D.P ⟶ D.Y) (hMm : D.U.ι ≫ M = D.m) (hMy : M ≫ D.y = D.π₁ ≫ D.y)

abbrev ZD : Scheme.{u} := pullback D.m (D.U.ι ≫ D.π₁)

def jD : D.ZD ⟶ D.Y3 :=
  pullback.map D.m (D.U.ι ≫ D.π₁) D.π₂ D.π₁ D.Φ D.Φ (𝟙 D.Y)
    ((Category.comp_id _).trans D.Φ_snd.symm) ((Category.comp_id _).trans D.Φ_fst.symm)

scoped instance : IsOpenImmersion D.jD :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance D.Φ_snd.symm D.Φ_fst.symm

@[reassoc (attr := simp)]
theorem jD_P12 : D.jD ≫ D.P12 = pullback.fst _ _ ≫ D.Φ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem jD_P23 : D.jD ≫ D.P23 = pullback.snd _ _ ≫ D.Φ := pullback.lift_snd _ _ _

def FD : D.ZD ⟶ D.P :=
  D.hP.lift (pullback.fst _ _ ≫ D.U.ι ≫ D.π₂) (pullback.snd _ _ ≫ D.U.ι ≫ D.π₂)
    (by
      simp only [Category.assoc]
      conv_lhs => rw [← D.hP.w, ← D.hm]
      rw [pullback.condition_assoc, Category.assoc, D.hP.w])

@[reassoc (attr := simp)]
theorem FD_fst : D.FD ≫ D.π₁ = pullback.fst _ _ ≫ D.U.ι ≫ D.π₂ := D.hP.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem FD_snd : D.FD ≫ D.π₂ = pullback.snd _ _ ≫ D.U.ι ≫ D.π₂ := D.hP.lift_snd _ _ _

def ΩD : D.ZD.Opens := D.FD ⁻¹ᵁ D.U

def pD : (D.ΩD : Scheme.{u}) ⟶ D.P := D.ΩD.ι ≫ D.jD ≫ D.outer

def ppD : (D.ΩD : Scheme.{u}) ⟶ D.U := D.FD.resLE D.U _ le_rfl

@[reassoc]
theorem divChartLift_comp_inclusion : D.ppD ≫ D.U.ι = D.ΩD.ι ≫ D.FD := Scheme.Hom.resLE_comp_ι _ _

def fD : (D.ΩD : Scheme.{u}) ⟶ D.Y := D.ppD ≫ D.m

@[reassoc]
theorem pD_fst : D.pD ≫ D.π₁ = D.ΩD.ι ≫ pullback.fst _ _ ≫ D.U.ι ≫ D.π₁ := by
  rw [pD, Category.assoc, Category.assoc, outer_fst, jD_P12_assoc, D.Φ_fst]

@[reassoc]
theorem pD_comp_snd : D.pD ≫ D.π₂ = D.ΩD.ι ≫ pullback.snd _ _ ≫ D.m := by
  rw [pD, Category.assoc, Category.assoc, outer_snd, jD_P23_assoc, D.Φ_snd]

scoped instance smooth_auxProjection : Smooth D.pD := by rw [pD]; infer_instance

theorem divChartMap_structureMap : D.fD ≫ D.y = D.pD ≫ D.π₁ ≫ D.y := by
  rw [fD, Category.assoc, D.hm, D.divChartLift_comp_inclusion_assoc, FD_fst_assoc, ← D.hP.w, pD_fst_assoc]

def GD : (D.ΩD : Scheme.{u}) ⟶ D.P :=
  D.hP.lift (D.pD ≫ D.π₁) D.fD (by rw [Category.assoc, divChartMap_structureMap])

@[reassoc (attr := simp)]
theorem GD_comp_fst : D.GD ≫ D.π₁ = D.pD ≫ D.π₁ := D.hP.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem GD_comp_snd : D.GD ≫ D.π₂ = D.fD := D.hP.lift_snd _ _ _

def ΩD' : (D.ΩD : Scheme.{u}).Opens := D.pD ⁻¹ᵁ D.V ⊓ D.GD ⁻¹ᵁ D.U

theorem surjective_divChartProjection (hV₁ : D.FibDense D.π₁ (Set.range D.Φ.base))
    (hV₂ : D.FibDense D.π₂ (Set.range D.Φ.base))
    (Y₀ : D.Y.Opens) (hY₀ : D.MaxMem Y₀) (hY₀U : D.SqSub Y₀) : Surjective D.pD := by
  refine ⟨fun t => ?_⟩
  obtain ⟨ω, hωt, hω⟩ := exists_fibMax D.outer t (D.outer.surjective.range_eq ▸ trivial)
  have h12 : FibMax D.π₁ (D.P12.base ω) := fibMax_fst_of_isPullback D.isPullback_proj12_outer hω
  have h23 : FibMax D.π₂ (D.P23.base ω) := fibMax_fst_of_isPullback D.isPullback_proj23_outer hω
  have hV12 : D.P12.base ω ∈ Set.range D.Φ.base :=
    mem_of_dense_fibre_of_fibMax D.π₁ D.V _ (by rw [coe_V]; exact hV₁ _) rfl h12
  have hV23 : D.P23.base ω ∈ Set.range D.Φ.base :=
    mem_of_dense_fibre_of_fibMax D.π₂ D.V _ (by rw [coe_V]; exact hV₂ _) rfl h23
  obtain ⟨ζ, hζ⟩ : ω ∈ Set.range D.jD.base := by
    rw [jD, Scheme.Pullback.range_map]; exact ⟨hV12, hV23⟩
  have hsq := D.hP.flip
  have hu : D.Φ.base (pullback.fst D.m (D.U.ι ≫ D.π₁) ζ) = D.P12.base ω := by
    rw [← Scheme.Hom.comp_apply, ← jD_P12, Scheme.Hom.comp_apply, hζ]
  have hv : D.Φ.base (pullback.snd D.m (D.U.ι ≫ D.π₁) ζ) = D.P23.base ω := by
    rw [← Scheme.Hom.comp_apply, ← jD_P23, Scheme.Hom.comp_apply, hζ]
  have h1 : D.π₁.base (D.FD.base ζ) ∈ Y₀ := by
    rw [← Scheme.Hom.comp_apply, FD_fst, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    apply hY₀
    have k1 := fibMax_comp_of_injective D.Φ D.π₁ D.Φ.isOpenEmbedding.injective (hu ▸ h12)
    rw [D.Φ_fst] at k1
    exact fibMax_fst_of_isPullback hsq (fibMax_of_isOpenImmersion D.U.ι D.π₁ k1)
  have h2 : D.π₂.base (D.FD.base ζ) ∈ Y₀ := by
    rw [← Scheme.Hom.comp_apply, FD_snd, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    apply hY₀
    have k1 := fibMax_comp_of_injective D.Φ D.π₂ D.Φ.isOpenEmbedding.injective (hv ▸ h23)
    rw [D.Φ_snd] at k1
    have k1' : FibMax (D.Ψ ≫ D.π₁) (pullback.snd D.m (D.U.ι ≫ D.π₁) ζ) := by rw [D.Ψ_fst]; exact k1
    have k3 := fibMax_fst_of_isPullback hsq (fibMax_of_isOpenImmersion D.Ψ D.π₁ k1')
    rwa [← Scheme.Hom.comp_apply, D.Ψ_snd, Scheme.Hom.comp_apply] at k3
  have hζΩ : ζ ∈ D.ΩD := hY₀U _ h1 h2
  refine ⟨⟨ζ, hζΩ⟩, ?_⟩
  rw [pD, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hζ, hωt]

theorem divChartMap_eq_leftDiv (hassoc : D.Assoc) :
    D.ΩD'.ι ≫ D.fD = D.pD.resLE D.V D.ΩD' inf_le_left ≫ D.divl := by
  set Ω' := D.ΩD'
  let t : (Ω' : Scheme.{u}) ⟶ Spec (CommRingCat.of R) := Ω'.ι ≫ D.ΩD.ι ≫ pullback.fst _ _ ≫ D.U.ι ≫ D.π₁ ≫ D.y
  have hcond : Ω'.ι ≫ D.ΩD.ι ≫ pullback.fst _ _ ≫ D.m = Ω'.ι ≫ D.ΩD.ι ≫ pullback.snd _ _ ≫ D.U.ι ≫ D.π₁ := by
    rw [pullback.condition]
  let uu : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨Ω'.ι ≫ D.ΩD.ι ≫ pullback.fst _ _, by simp only [t, Category.assoc]⟩
  let vv : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨Ω'.ι ≫ D.ppD, by
      simp only [t, Category.assoc]
      rw [D.divChartLift_comp_inclusion_assoc, FD_fst_assoc, ← D.hP.w]⟩
  let pp : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨Ω'.ι ≫ D.ΩD.ι ≫ pullback.snd _ _, by
      simp only [t, Category.assoc]
      rw [← reassoc_of% hcond, D.hm]⟩
  let qq : NeronModelInfra.SchemeHomOver t (D.U.ι ≫ D.π₁ ≫ D.y) :=
    ⟨D.GD.resLE D.U _ inf_le_right, by
      simp only [t, Category.assoc]
      rw [Scheme.Hom.resLE_comp_ι_assoc, GD_comp_fst_assoc, pD_fst_assoc]⟩
  have key := hassoc t uu vv pp qq
    (by simp only [uu, vv, Category.assoc]; rw [D.divChartLift_comp_inclusion_assoc, FD_fst])
    (by simp only [pp, uu, Category.assoc]; rw [hcond])
    (by simp only [pp, vv, Category.assoc]; rw [D.divChartLift_comp_inclusion_assoc, FD_snd])
    (by simp only [qq, uu, Category.assoc]; rw [Scheme.Hom.resLE_comp_ι_assoc, GD_comp_fst, pD_fst])
    (by simp only [qq, vv, Category.assoc]; rw [Scheme.Hom.resLE_comp_ι_assoc, GD_comp_snd, fD])

  have hqΦ : qq.1 ≫ D.Φ = Ω'.ι ≫ D.pD := by
    refine D.hP.hom_ext ?_ ?_
    · rw [Category.assoc, D.Φ_fst, Scheme.Hom.resLE_comp_ι_assoc, GD_comp_fst, Category.assoc]
    · rw [Category.assoc, D.Φ_snd, ← key]
      simp only [pp, Category.assoc]
      rw [pD_comp_snd]
  have hρ : D.pD.resLE D.V Ω' inf_le_left ≫ D.linv = qq.1 := by
    rw [← cancel_mono D.Φ, Category.assoc, D.linv_comp_Phi_eq_incl, Scheme.Hom.resLE_comp_ι, hqΦ]
  rw [divl, reassoc_of% hρ]
  simp only [qq]
  rw [Scheme.Hom.resLE_comp_ι_assoc, GD_comp_snd]

abbrev BD : Scheme.{u} := pullback (D.U.ι ≫ D.π₂) D.π₁

def KD : D.BD ⟶ D.P :=
  D.hP.lift (pullback.fst _ _ ≫ D.m) (pullback.snd _ _ ≫ D.π₂)
    (by
      rw [Category.assoc, D.hm, Category.assoc, D.hP.w,
        reassoc_of% (pullback.condition (f := D.U.ι ≫ D.π₂) (g := D.π₁)), D.hP.w])

@[reassoc (attr := simp)]
theorem KD_comp_fst : D.KD ≫ D.π₁ = pullback.fst _ _ ≫ D.m := D.hP.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem KD_comp_snd : D.KD ≫ D.π₂ = pullback.snd _ _ ≫ D.π₂ := D.hP.lift_snd _ _ _

def BD' : D.BD.Opens := D.KD ⁻¹ᵁ D.U

def HD : (D.BD' : Scheme.{u}) ⟶ D.ZD :=
  pullback.lift (D.BD'.ι ≫ pullback.fst _ _) (D.KD.resLE D.U _ le_rfl)
    (by rw [Category.assoc, Scheme.Hom.resLE_comp_ι_assoc, KD_comp_fst])

theorem HD_comp_FD : D.HD ≫ D.FD = D.BD'.ι ≫ pullback.snd _ _ := by
  refine D.hP.hom_ext ?_ ?_
  · rw [Category.assoc, FD_fst, HD, pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
  · rw [Category.assoc, FD_snd, HD, pullback.lift_snd_assoc, Scheme.Hom.resLE_comp_ι_assoc, KD_comp_snd,
      Category.assoc]

def LD : D.ZD ⟶ D.BD := pullback.lift (pullback.fst _ _) D.FD (by rw [FD_fst])

theorem LD_comp_KD : D.LD ≫ D.KD = pullback.snd _ _ ≫ D.U.ι := by
  refine D.hP.hom_ext ?_ ?_
  · rw [Category.assoc, KD_comp_fst, LD, pullback.lift_fst_assoc, Category.assoc, pullback.condition]
  · rw [Category.assoc, KD_comp_snd, LD, pullback.lift_snd_assoc, FD_snd, Category.assoc]

theorem range_auxMap_subset_range_incl : Set.range D.LD.base ⊆ Set.range D.BD'.ι.base := by
  rintro _ ⟨ζ, rfl⟩
  rw [Scheme.Opens.range_ι]
  change D.KD.base (D.LD.base ζ) ∈ D.U
  rw [← Scheme.Hom.comp_apply, LD_comp_KD, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  exact (pullback.snd D.m (D.U.ι ≫ D.π₁) ζ).2

def LD' : D.ZD ⟶ D.BD' := IsOpenImmersion.lift D.BD'.ι D.LD D.range_auxMap_subset_range_incl

theorem auxLift_comp_eq_id : D.LD' ≫ D.HD = 𝟙 _ := by
  have e : D.LD' ≫ D.BD'.ι = D.LD := IsOpenImmersion.lift_fac _ _ _
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, HD, pullback.lift_fst, reassoc_of% e, LD, pullback.lift_fst, Category.id_comp]
  · rw [← cancel_mono D.U.ι, Category.assoc, Category.assoc, HD, pullback.lift_snd_assoc,
      Scheme.Hom.resLE_comp_ι, reassoc_of% e, LD_comp_KD, Category.id_comp]

theorem maximal_FD {ζ : D.ZD} (hζ : ∀ x', x' ⤳ ζ → x' = ζ) (q' : D.P) (hq' : q' ⤳ D.FD.base ζ) :
    q' = D.FD.base ζ := by
  revert q' hq'

  refine maximal_of_dominated D.FD D.HD (D.BD'.ι ≫ pullback.snd _ _)
    (Flat.generalizingMap _) D.HD_comp_FD (b := D.LD'.base ζ) ?_ hζ
  rw [← Scheme.Hom.comp_apply, auxLift_comp_eq_id]; rfl

theorem dense_ΩD' (Y₀ : D.Y.Opens) (hY₀ : D.MaxMem Y₀) (hY₀U : D.SqSub Y₀)
    (hV₁ : D.FibDense D.π₁ (Set.range D.Φ.base)) : Dense (D.ΩD' : Set D.ΩD) := by
  have hVd : Dense (D.V : Set D.P) := by rw [coe_V]; exact dense_of_forall_dense_fibre D.π₁ _ hV₁
  have h1 : Dense ((D.pD ⁻¹ᵁ D.V : (D.ΩD : Scheme.{u}).Opens) : Set D.ΩD) := hVd.preimage D.pD.isOpenMap
  have h2 := h1.inter_of_isOpen_left
    (dense_of_forall_maximal_mem (X := D.ΩD) (S := {x | ∀ x', x' ⤳ x → x' = x}) fun x hx => hx)
    (D.pD ⁻¹ᵁ D.V).isOpen
  refine h2.mono ?_
  rintro ζ ⟨hζV, hζmax⟩
  refine ⟨hζV, ?_⟩
  change D.GD.base ζ ∈ D.U
  apply hY₀U
  · rw [← Scheme.Hom.comp_apply, GD_comp_fst, Scheme.Hom.comp_apply]
    apply hY₀
    exact fibMax_of_maximal _ (maximal_of_generalizingMap D.π₁ (Flat.generalizingMap _)
      (maximal_of_generalizingMap D.pD (Flat.generalizingMap _) hζmax))
  · rw [← Scheme.Hom.comp_apply, GD_comp_snd, fD, Scheme.Hom.comp_apply]
    apply hY₀
    apply fibMax_of_maximal
    have hm : GeneralizingMap D.m.base := by
      rw [← D.Ψ_fst]; exact (Flat.generalizingMap D.Ψ).comp (Flat.generalizingMap D.π₁)
    apply maximal_of_generalizingMap D.m hm
    apply maximal_of_injective D.U.ι D.U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, divChartLift_comp_inclusion, Scheme.Hom.comp_apply]
    exact D.maximal_FD (maximal_of_generalizingMap D.ΩD.ι (Flat.generalizingMap _) hζmax)

theorem exists_extension_leftDiv [IsDomain R] [IsDiscreteValuationRing R] (hassoc : D.Assoc)
    (hV₁ : D.FibDense D.π₁ (Set.range D.Φ.base)) (hV₂ : D.FibDense D.π₂ (Set.range D.Φ.base))
    (Y₀ : D.Y.Opens) (hY₀ : D.MaxMem Y₀) (hY₀U : D.SqSub Y₀) :
    ∃ Dv : D.P ⟶ D.Y, D.V.ι ≫ Dv = D.divl ∧ Dv ≫ D.y = D.π₁ ≫ D.y := by
  haveI := D.isReduced_P
  haveI := D.surjective_divChartProjection hV₁ hV₂ Y₀ hY₀ hY₀U
  haveI : IsReduced (pullback D.pD D.pD) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
      (pullback.fst D.pD D.pD ≫ D.ΩD.ι ≫ pullback.fst D.m (D.U.ι ≫ D.π₁) ≫ D.U.ι ≫ D.π₁ ≫ D.y)
  have hf : D.divl ≫ D.y = D.V.ι ≫ D.π₁ ≫ D.y := by
    rw [divl, Category.assoc, Category.assoc, ← D.hP.w, D.linv_comp_incl_comp_fst_assoc]
  obtain ⟨Dv, -, hDv, hDy⟩ := exists_extension_of_descent (D.π₁ ≫ D.y) D.y D.V D.divl hf D.pD D.fD D.divChartMap_structureMap
    D.ΩD' (D.dense_ΩD' Y₀ hY₀ hY₀U hV₁) inf_le_left (D.divChartMap_eq_leftDiv hassoc)
  exact ⟨Dv, hDv, hDy⟩

include hMm hMy in

theorem isIso_translation [IsDomain R] [IsDiscreteValuationRing R] (hassoc : D.Assoc)
    (hV₁ : D.FibDense D.π₁ (Set.range D.Φ.base)) (hV₂ : D.FibDense D.π₂ (Set.range D.Φ.base))
    (Y₀ : D.Y.Opens) (hY₀ : D.MaxMem Y₀) (hY₀U : D.SqSub Y₀) :
    IsIso (D.hP.lift D.π₁ M (by rw [hMy])) := by
  haveI := D.isReduced_P
  haveI : IsSeparated D.π₁ := MorphismProperty.of_isPullback D.hP.flip inferInstance
  obtain ⟨Dv, hDv, hDy⟩ := D.exists_extension_leftDiv hassoc hV₁ hV₂ Y₀ hY₀ hY₀U
  set ΦM := D.hP.lift D.π₁ M (by rw [hMy])
  let N : D.P ⟶ D.P := D.hP.lift D.π₁ Dv (by rw [hDy])
  have hUΦM : D.U.ι ≫ ΦM = D.Φ := by
    refine D.hP.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, D.Φ_fst]
    · rw [Category.assoc, IsPullback.lift_snd, hMm, D.Φ_snd]
  have hVN : D.V.ι ≫ N = D.linv ≫ D.U.ι := by
    refine D.hP.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, D.linv_comp_incl_comp_fst]
    · rw [Category.assoc, IsPullback.lift_snd, hDv, divl, Category.assoc]

  have hVd : Dense (D.V : Set D.P) := by rw [coe_V]; exact dense_of_forall_dense_fibre D.π₁ _ hV₁
  have hUd : Dense (D.U : Set D.P) := by
    refine dense_of_forall_maximal_mem fun q hq => hY₀U q ?_ ?_
    · exact hY₀ _ (fibMax_of_maximal _ (maximal_of_generalizingMap D.π₁ (Flat.generalizingMap _) hq))
    · exact hY₀ _ (fibMax_of_maximal _ (maximal_of_generalizingMap D.π₂ (Flat.generalizingMap _) hq))
  haveI : IsDominant D.U.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hUd⟩
  haveI : IsDominant D.V.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hVd⟩
  refine ⟨N, ?_, ?_⟩
  · refine ext_of_isDominant_of_isSeparated (D.π₁ ≫ D.y) ?_ D.U.ι ?_
    · rw [Category.assoc, IsPullback.lift_fst_assoc, IsPullback.lift_fst_assoc, Category.id_comp]
    · rw [Category.comp_id, reassoc_of% hUΦM, ← D.Φ.isoOpensRange_hom_ι, Category.assoc, hVN,
        Iso.hom_inv_id_assoc]
  · refine ext_of_isDominant_of_isSeparated (D.π₁ ≫ D.y) ?_ D.V.ι ?_
    · rw [Category.assoc, IsPullback.lift_fst_assoc, IsPullback.lift_fst_assoc, Category.id_comp]
    · rw [Category.comp_id, reassoc_of% hVN, hUΦM, D.linv_comp_Phi_eq_incl]

end Division

end Chunk
p2m_reactivate "FermatProofs.NeronMulExtensionOfDenseFibres.MultiplicationExtension.Chunk"

end MultiplicationExtension
p2m_reactivate "FermatProofs.NeronMulExtensionOfDenseFibres.MultiplicationExtension.Chunk FermatProofs.NeronMulExtensionOfDenseFibres.MultiplicationExtension"

open NeronModelInfra GoodReductionJacobian

set_option linter.unusedVariables false in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ → (pullback.snd y y).base q ∈ Y₀ → q ∈ U) :
    ∃ M : SchemeHomOver (pullback.fst y y ≫ y) y,
      U.ι ≫ M.1 = m.1 ∧
      IsIso (pullback.lift (f := y) (g := y) (pullback.fst y y) M.1 M.2.symm) ∧
      IsIso (pullback.lift (f := y) (g := y) M.1 (pullback.snd y y) (M.2.trans pullback.condition)) := by

  haveI : Surjective y := ⟨fun s => ⟨a.base s, by rw [← Scheme.Hom.comp_apply, ha]; rfl⟩⟩
  haveI := hΦ
  haveI := hΨ

  let D : MultiplicationExtension.Chunk R :=
    { Y := Y, P := pullback y y, y := y, π₁ := pullback.fst y y, π₂ := pullback.snd y y,
      hP := IsPullback.of_hasPullback y y, U := U, m := m.1, hm := m.2,
      Φ := pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1 ((Category.assoc _ _ _).trans m.2.symm),
      Ψ := pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
        (m.2.trans (by rw [Category.assoc, pullback.condition])),
      Φ_fst := pullback.lift_fst _ _ _, Φ_snd := pullback.lift_snd _ _ _,
      Ψ_fst := pullback.lift_fst _ _ _, Ψ_snd := pullback.lift_snd _ _ _,
      Φ_open := hΦ, Ψ_open := hΨ, y_smooth := inferInstance, y_sep := inferInstance,
      π₁_smooth := inferInstance, π₂_smooth := inferInstance, π₁_surj := inferInstance, π₂_surj := inferInstance }
  have level_mul_assoc : D.Assoc := fun t u v p q => hassoc t u v p q
  have hU₁' : D.FibDense D.π₁ D.U := hU₁
  have hV₁' : D.FibDense D.π₁ (Set.range D.Φ.base) := hΦ₁
  have hV₂' : D.FibDense D.π₂ (Set.range D.Φ.base) := hΦ₂
  have hW₁' : D.flip.FibDense D.flip.π₂ (Set.range D.flip.Φ.base) := hΨ₁
  have hW₂' : D.flip.FibDense D.flip.π₁ (Set.range D.flip.Φ.base) := hΨ₂
  have hY₀' : D.MaxMem Y₀ := hY₀
  have hY₀U' : D.SqSub Y₀ := hY₀U

  obtain ⟨M, hMm, hMy⟩ := D.exists_M level_mul_assoc hU₁' hV₂' Y₀ hY₀' hY₀U'
  have h1 := D.isIso_translation M hMm hMy level_mul_assoc hV₁' hV₂' Y₀ hY₀' hY₀U'
  have hMy' : M ≫ D.flip.y = D.flip.π₁ ≫ D.flip.y := hMy.trans pullback.condition
  have h2 := D.flip.isIso_translation M hMm hMy' (D.assoc_flip level_mul_assoc) hW₂' hW₁' Y₀ hY₀' (D.sqSub_flip hY₀U')
  refine ⟨⟨M, hMy⟩, hMm, ?_, ?_⟩
  · have e : pullback.lift (f := y) (g := y) (pullback.fst y y) M hMy.symm = D.hP.lift D.π₁ M hMy.symm := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact (D.hP.lift_fst _ _ _).symm
      · rw [pullback.lift_snd]; exact (D.hP.lift_snd _ _ _).symm
    rw [e]; exact h1
  · have e : pullback.lift (f := y) (g := y) M (pullback.snd y y) (hMy.trans pullback.condition) =
        D.flip.hP.lift D.flip.π₁ M hMy'.symm := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact (D.flip.hP.lift_snd _ _ _).symm
      · rw [pullback.lift_snd]; exact (D.flip.hP.lift_fst _ _ _).symm
    rw [e]; exact h2
end
end NeronMulExtensionOfDenseFibres
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_mul_extension_isIso_lift_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ → (pullback.snd y y).base q ∈ Y₀ → q ∈ U) :
    ∃ M : SchemeHomOver (pullback.fst y y ≫ y) y,
      U.ι ≫ M.1 = m.1 ∧
      IsIso (pullback.lift (f := y) (g := y) (pullback.fst y y) M.1 M.2.symm) ∧
      IsIso (pullback.lift (f := y) (g := y) M.1 (pullback.snd y y) (M.2.trans pullback.condition)) := by p2m_exact_reverting @_root_.FermatProofs.NeronMulExtensionOfDenseFibres.solution
end
section
namespace FermatProofs.NeronGroupLawOfDenseFibres

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GroupLawFromBirationalLaw

section Algebra

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))

def pair {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) : T ⟶ pullback y y :=
  pullback.lift b.1 c.1 (b.2.trans c.2.symm)

@[scoped simp]
theorem pair_fst {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    pair y b c ≫ pullback.fst y y = b.1 :=
  pullback.lift_fst _ _ _

@[scoped simp]
theorem pair_snd {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    pair y b c ≫ pullback.snd y y = c.1 :=
  pullback.lift_snd _ _ _

theorem comp_pair {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (b c : SchemeHomOver t y) :
    ψ ≫ pair y b c =
      pair y (GoodReductionJacobian.schemeHomOverComp ψ hψ b) (GoodReductionJacobian.schemeHomOverComp ψ hψ c) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pair_fst, pair_fst, GoodReductionJacobian.schemeHomOverComp_coe]
  · rw [Category.assoc, pair_snd, pair_snd, GoodReductionJacobian.schemeHomOverComp_coe]

theorem eq_pair_of {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y)
    (q : T ⟶ pullback y y) (h₁ : q ≫ pullback.fst y y = b.1) (h₂ : q ≫ pullback.snd y y = c.1) :
    q = pair y b c := by
  apply pullback.hom_ext
  · rw [h₁, pair_fst]
  · rw [h₂, pair_snd]

variable (M : SchemeHomOver (pullback.fst y y ≫ y) y)

def mulPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) : SchemeHomOver t y :=
  ⟨pair y b c ≫ M.1, by rw [Category.assoc, M.2, ← Category.assoc, pair_fst, b.2]⟩

@[scoped simp]
theorem mulPt_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    (mulPt y M b c).1 = pair y b c ≫ M.1 :=
  rfl

theorem mulPt_natural {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (b c : SchemeHomOver t y) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (mulPt y M b c) =
      mulPt y M (GoodReductionJacobian.schemeHomOverComp ψ hψ b)
        (GoodReductionJacobian.schemeHomOverComp ψ hψ c) := by
  apply Subtype.ext
  rw [GoodReductionJacobian.schemeHomOverComp_coe, mulPt_coe, mulPt_coe, ← Category.assoc, comp_pair]

abbrev PhiM : pullback y y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (pullback.fst y y) M.1 M.2.symm

abbrev PsiM : pullback y y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) M.1 (pullback.snd y y) (M.2.trans pullback.condition)

theorem pair_leftShear {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    pair y b c ≫ PhiM y M = pair y b (mulPt y M b c) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pair_fst, pair_fst]
  · rw [Category.assoc, pullback.lift_snd, pair_snd, mulPt_coe]

theorem pair_rightShear {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    pair y b c ≫ PsiM y M = pair y (mulPt y M b c) c := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pair_fst, mulPt_coe]
  · rw [Category.assoc, pullback.lift_snd, pair_snd, pair_snd]

section DivisionLeft

variable [IsIso (PhiM y M)]

theorem inv_leftShear_fst : inv (PhiM y M) ≫ pullback.fst y y = pullback.fst y y := by
  rw [← cancel_epi (PhiM y M), IsIso.hom_inv_id_assoc, pullback.lift_fst]

theorem inv_leftShear_mul : inv (PhiM y M) ≫ M.1 = pullback.snd y y := by
  rw [← cancel_epi (PhiM y M), IsIso.hom_inv_id_assoc, pullback.lift_snd]

def divL {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) : SchemeHomOver t y :=
  ⟨(pair y b c ≫ inv (PhiM y M)) ≫ pullback.snd y y, by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (inv (PhiM y M)), inv_leftShear_fst,
      ← Category.assoc, pair_fst, b.2]⟩

@[scoped simp]
theorem divLeft_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    (divL y M b c).1 = (pair y b c ≫ inv (PhiM y M)) ≫ pullback.snd y y :=
  rfl

theorem mulPt_divLeft {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    mulPt y M b (divL y M b c) = c := by
  apply Subtype.ext
  have hq : pair y b c ≫ inv (PhiM y M) = pair y b (divL y M b c) := by
    apply eq_pair_of
    · rw [Category.assoc, inv_leftShear_fst, pair_fst]
    · rfl
  rw [mulPt_coe, ← hq, Category.assoc, inv_leftShear_mul, pair_snd]

theorem divLeft_mulPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c : SchemeHomOver t y) :
    divL y M b (mulPt y M b c) = c := by
  apply Subtype.ext
  rw [divLeft_coe, ← pair_leftShear, Category.assoc (pair y b c), IsIso.hom_inv_id, Category.comp_id, pair_snd]

end DivisionLeft

section DivisionRight

variable [IsIso (PsiM y M)]

theorem inv_rightShear_snd : inv (PsiM y M) ≫ pullback.snd y y = pullback.snd y y := by
  rw [← cancel_epi (PsiM y M), IsIso.hom_inv_id_assoc, pullback.lift_snd]

theorem inv_rightShear_mul : inv (PsiM y M) ≫ M.1 = pullback.fst y y := by
  rw [← cancel_epi (PsiM y M), IsIso.hom_inv_id_assoc, pullback.lift_fst]

def divRightPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (c b : SchemeHomOver t y) : SchemeHomOver t y :=
  ⟨(pair y c b ≫ inv (PsiM y M)) ≫ pullback.fst y y, by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (inv (PsiM y M)), inv_rightShear_snd,
      ← Category.assoc, pair_snd, b.2]⟩

@[scoped simp]
theorem divRightPt_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (c b : SchemeHomOver t y) :
    (divRightPt y M c b).1 = (pair y c b ≫ inv (PsiM y M)) ≫ pullback.fst y y :=
  rfl

theorem mulPt_divRightPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (c b : SchemeHomOver t y) :
    mulPt y M (divRightPt y M c b) b = c := by
  apply Subtype.ext
  have hq : pair y c b ≫ inv (PsiM y M) = pair y (divRightPt y M c b) b := by
    apply eq_pair_of
    · rfl
    · rw [Category.assoc, inv_rightShear_snd, pair_snd]
  rw [mulPt_coe, ← hq, Category.assoc, inv_rightShear_mul, pair_fst]

theorem divRightPt_mulPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (c b : SchemeHomOver t y) :
    divRightPt y M (mulPt y M c b) b = c := by
  apply Subtype.ext
  rw [divRightPt_coe, ← pair_rightShear, Category.assoc (pair y c b), IsIso.hom_inv_id, Category.comp_id, pair_fst]

end DivisionRight

section Group

variable [IsIso (PhiM y M)] [IsIso (PsiM y M)]
variable (hM : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b c d : SchemeHomOver t y),
  mulPt y M (mulPt y M b c) d = mulPt y M b (mulPt y M c d))
variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

def basePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : SchemeHomOver t y :=
  ⟨t ≫ a, by rw [Category.assoc, ha, Category.comp_id]⟩

def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : SchemeHomOver t y :=
  divL y M (basePt y a ha t) (basePt y a ha t)

include hM in

theorem mulPt_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b : SchemeHomOver t y) :
    mulPt y M b (onePt y M a ha t) = b := by
  conv_lhs => rw [← mulPt_divRightPt y M b (basePt y a ha t)]
  rw [hM, onePt, mulPt_divLeft, mulPt_divRightPt]

include hM in

theorem mulPt_divRightPt_basePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b : SchemeHomOver t y) :
    mulPt y M (divRightPt y M (basePt y a ha t) (basePt y a ha t)) b = b := by
  conv_lhs => rw [← mulPt_divLeft y M (basePt y a ha t) b]
  rw [← hM, mulPt_divRightPt, mulPt_divLeft]

include hM in
theorem onePt_eq {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    onePt y M a ha t = divRightPt y M (basePt y a ha t) (basePt y a ha t) := by
  rw [← mulPt_divRightPt_basePt y M hM a ha t (onePt y M a ha t), mulPt_onePt y M hM a ha]

include hM in

theorem onePt_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b : SchemeHomOver t y) :
    mulPt y M (onePt y M a ha t) b = b := by
  rw [onePt_eq y M hM a ha, mulPt_divRightPt_basePt y M hM a ha]

def law : RelativeGroupLaw R y where
  mul _ b c := mulPt y M b c
  one t := onePt y M a ha t
  inv t b := divRightPt y M (onePt y M a ha t) b
  mul_assoc t b c d := hM t b c d
  one_mul t b := onePt_mulPt y M hM a ha t b
  mul_one t b := mulPt_onePt y M hM a ha t b
  inv_mul_cancel _ b := mulPt_divRightPt y M _ b
  mul_natural _ _ ψ hψ b c := mulPt_natural y M ψ hψ b c

@[scoped simp]
theorem law_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b c : SchemeHomOver t y) :
    (law y M hM a ha).mul t b c = mulPt y M b c :=
  rfl

end Group

end Algebra

section Topology

theorem dense_of_forall_maximal_mem {X : Scheme.{u}} {S : Set X}
    (h : ∀ x : X, (∀ x' : X, x' ⤳ x → x' = x) → x ∈ S) : Dense S := by
  intro x
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x)) isClosed_irreducibleComponent
  have hξx : ξ ⤳ x := hξ.specializes mem_irreducibleComponent
  have hξmax : ∀ x' : X, x' ⤳ ξ → x' = ξ := by
    intro x' hx'
    have h1 : irreducibleComponent x ⊆ closure {x'} := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hx')) isClosed_closure
    have h2 : closure {x'} = irreducibleComponent x :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h1
    exact IsGenericPoint.eq (isGenericPoint_def.mpr h2) hξ
  exact hξx.mem_closed isClosed_closure (subset_closure (h ξ hξmax))

end Topology

section Geometry

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (M : SchemeHomOver (pullback.fst y y ≫ y) y)

abbrev Y3 : Scheme.{u} := pullback (pullback.snd y y) (pullback.fst y y)

abbrev P12 : Y3 y ⟶ pullback y y := pullback.fst (pullback.snd y y) (pullback.fst y y)

abbrev P23 : Y3 y ⟶ pullback y y := pullback.snd (pullback.snd y y) (pullback.fst y y)

@[reassoc]
theorem proj12_snd_eq_proj23_fst : P12 y ≫ pullback.snd y y = P23 y ≫ pullback.fst y y := pullback.condition

@[reassoc]
theorem fst_y : pullback.fst y y ≫ y = pullback.snd y y ≫ y := pullback.condition

def mulFst : Y3 y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (P12 y ≫ M.1) (P23 y ≫ pullback.snd y y)
    (by rw [Category.assoc, M.2, Category.assoc, fst_y, proj12_snd_eq_proj23_fst_assoc, fst_y])

def mulSnd : Y3 y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (P12 y ≫ pullback.fst y y) (P23 y ≫ M.1)
    (by rw [Category.assoc, Category.assoc, M.2, fst_y, proj12_snd_eq_proj23_fst_assoc, fst_y])

@[reassoc (attr := simp)]
theorem mulFst_fst : mulFst y M ≫ pullback.fst y y = P12 y ≫ M.1 := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mulFst_snd : mulFst y M ≫ pullback.snd y y = P23 y ≫ pullback.snd y y := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem mulSnd_fst : mulSnd y M ≫ pullback.fst y y = P12 y ≫ pullback.fst y y := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mulSnd_snd : mulSnd y M ≫ pullback.snd y y = P23 y ≫ M.1 := pullback.lift_snd _ _ _

def triple {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c d : SchemeHomOver t y) : T ⟶ Y3 y :=
  pullback.lift (pair y b c) (pair y c d) (by rw [pair_snd, pair_fst])

theorem triple_mulFst {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c d : SchemeHomOver t y) :
    triple y b c d ≫ mulFst y M = pair y (mulPt y M b c) d := by
  apply pullback.hom_ext
  · rw [Category.assoc, mulFst_fst, ← Category.assoc, triple, pullback.lift_fst, pair_fst, mulPt_coe]
  · rw [Category.assoc, mulFst_snd, ← Category.assoc, triple, pullback.lift_snd, pair_snd, pair_snd]

theorem triple_mulSnd {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (b c d : SchemeHomOver t y) :
    triple y b c d ≫ mulSnd y M = pair y b (mulPt y M c d) := by
  apply pullback.hom_ext
  · rw [Category.assoc, mulSnd_fst, ← Category.assoc, triple, pullback.lift_fst, pair_fst, pair_fst]
  · rw [Category.assoc, mulSnd_snd, ← Category.assoc, triple, pullback.lift_snd, pair_snd, mulPt_coe]

theorem mulPt_assoc_of (hA : mulFst y M ≫ M.1 = mulSnd y M ≫ M.1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b c d : SchemeHomOver t y) :
    mulPt y M (mulPt y M b c) d = mulPt y M b (mulPt y M c d) := by
  apply Subtype.ext
  rw [mulPt_coe, mulPt_coe, ← triple_mulFst, ← triple_mulSnd, Category.assoc, Category.assoc, hA]

def assocLocus (Y₀ : Y.Opens) : (Y3 y).Opens :=
  (P12 y ≫ pullback.fst y y) ⁻¹ᵁ Y₀ ⊓ (P12 y ≫ pullback.snd y y) ⁻¹ᵁ Y₀ ⊓ (P23 y ≫ pullback.snd y y) ⁻¹ᵁ Y₀ ⊓
    (P12 y ≫ M.1) ⁻¹ᵁ Y₀ ⊓ (P23 y ≫ M.1) ⁻¹ᵁ Y₀

theorem mem_assocLocus (Y₀ : Y.Opens) (x : Y3 y) :
    x ∈ assocLocus y M Y₀ ↔
      (pullback.fst y y).base ((P12 y).base x) ∈ Y₀ ∧ (pullback.snd y y).base ((P12 y).base x) ∈ Y₀ ∧
      (pullback.snd y y).base ((P23 y).base x) ∈ Y₀ ∧ M.1.base ((P12 y).base x) ∈ Y₀ ∧
      M.1.base ((P23 y).base x) ∈ Y₀ := by
  simp only [assocLocus, TopologicalSpace.Opens.mem_inf, Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply,
    and_assoc]

theorem universallyOpen_M [Smooth y] [IsIso (PhiM y M)] : UniversallyOpen M.1 := by
  have h : M.1 = PhiM y M ≫ pullback.snd y y := (pullback.lift_snd _ _ _).symm
  rw [h]
  infer_instance

theorem dense_assocLocus [Smooth y] [IsIso (PhiM y M)] (Y₀ : Y.Opens) (hd : Dense (Y₀ : Set Y)) :
    Dense (assocLocus y M Y₀ : Set (Y3 y)) := by
  haveI := universallyOpen_M y M
  have h1 : Dense ((P12 y ≫ pullback.fst y y) ⁻¹ᵁ Y₀ : Set (Y3 y)) := hd.preimage (Scheme.Hom.isOpenMap _)
  have h2 : Dense ((P12 y ≫ pullback.snd y y) ⁻¹ᵁ Y₀ : Set (Y3 y)) := hd.preimage (Scheme.Hom.isOpenMap _)
  have h3 : Dense ((P23 y ≫ pullback.snd y y) ⁻¹ᵁ Y₀ : Set (Y3 y)) := hd.preimage (Scheme.Hom.isOpenMap _)
  have h4 : Dense ((P12 y ≫ M.1) ⁻¹ᵁ Y₀ : Set (Y3 y)) := hd.preimage (Scheme.Hom.isOpenMap _)
  have h5 : Dense ((P23 y ≫ M.1) ⁻¹ᵁ Y₀ : Set (Y3 y)) := hd.preimage (Scheme.Hom.isOpenMap _)
  simp only [assocLocus, TopologicalSpace.Opens.coe_inf]
  exact (((h1.inter_of_isOpen_left h2 (TopologicalSpace.Opens.isOpen _)).inter_of_isOpen_right h3
    (TopologicalSpace.Opens.isOpen _)).inter_of_isOpen_right h4
    (TopologicalSpace.Opens.isOpen _)).inter_of_isOpen_right h5 (TopologicalSpace.Opens.isOpen _)

variable [IsDomain R] [IsDiscreteValuationRing R] [Smooth y] [IsSeparated y]
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
variable (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
variable (hMm : U.ι ≫ M.1 = m.1) [IsIso (PhiM y M)]
variable (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ → (pullback.snd y y).base q ∈ Y₀ → q ∈ U)

include hassoc hMm hY₀ hY₀U in

theorem mulFst_M_eq_mulSnd_M : mulFst y M ≫ M.1 = mulSnd y M ≫ M.1 := by

  haveI : IsReduced (Y3 y) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (P12 y ≫ pullback.fst y y ≫ y)

  let L : (Y3 y).Opens := assocLocus y M Y₀
  haveI : IsDominant L.ι := by
    refine ⟨?_⟩
    rw [DenseRange, Scheme.Opens.range_ι]
    exact dense_assocLocus y M Y₀ (dense_of_forall_maximal_mem fun x hx => hY₀ x fun x' h _ => hx x' h)
  refine ext_of_isDominant_of_isSeparated y ?_ L.ι ?_
  · simp only [Category.assoc, M.2, mulFst_fst_assoc, mulSnd_fst_assoc]
  have memL : ∀ x : L, (pullback.fst y y).base ((P12 y).base x.1) ∈ Y₀ ∧
      (pullback.snd y y).base ((P12 y).base x.1) ∈ Y₀ ∧ (pullback.snd y y).base ((P23 y).base x.1) ∈ Y₀ ∧
      M.1.base ((P12 y).base x.1) ∈ Y₀ ∧ M.1.base ((P23 y).base x.1) ∈ Y₀ := fun x =>
    (mem_assocLocus y M Y₀ x.1).mp x.2
  have hc : ∀ x : Y3 y, (pullback.fst y y).base ((P23 y).base x) = (pullback.snd y y).base ((P12 y).base x) :=
    fun x => by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, proj12_snd_eq_proj23_fst]
  have hrU : Set.range U.ι.base = (U : Set ↑(pullback y y)) := Scheme.Opens.range_ι U

  have hr₁ : Set.range (L.ι ≫ P12 y).base ⊆ Set.range U.ι.base := by
    rw [hrU]; rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact hY₀U _ (memL x).1 (memL x).2.1
  have hr₂ : Set.range (L.ι ≫ P23 y).base ⊆ Set.range U.ι.base := by
    rw [hrU]; rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    exact hY₀U _ ((hc x.1).symm ▸ (memL x).2.1) (memL x).2.2.1
  have hr₃ : Set.range (L.ι ≫ mulFst y M).base ⊆ Set.range U.ι.base := by
    rw [hrU]; rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    refine hY₀U _ ?_ ?_
    · rw [← Scheme.Hom.comp_apply, mulFst_fst, Scheme.Hom.comp_apply]; exact (memL x).2.2.2.1
    · rw [← Scheme.Hom.comp_apply, mulFst_snd, Scheme.Hom.comp_apply]; exact (memL x).2.2.1
  have hr₄ : Set.range (L.ι ≫ mulSnd y M).base ⊆ Set.range U.ι.base := by
    rw [hrU]; rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
    refine hY₀U _ ?_ ?_
    · rw [← Scheme.Hom.comp_apply, mulSnd_fst, Scheme.Hom.comp_apply]; exact (memL x).1
    · rw [← Scheme.Hom.comp_apply, mulSnd_snd, Scheme.Hom.comp_apply]; exact (memL x).2.2.2.2
  let t : (L : Scheme.{u}) ⟶ Spec (CommRingCat.of R) := L.ι ≫ P12 y ≫ pullback.fst y y ≫ y
  have e₁ := IsOpenImmersion.lift_fac U.ι (L.ι ≫ P12 y) hr₁
  have e₂ := IsOpenImmersion.lift_fac U.ι (L.ι ≫ P23 y) hr₂
  have e₃ := IsOpenImmersion.lift_fac U.ι (L.ι ≫ mulFst y M) hr₃
  have e₄ := IsOpenImmersion.lift_fac U.ι (L.ι ≫ mulSnd y M) hr₄
  let uu : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨IsOpenImmersion.lift U.ι (L.ι ≫ P12 y) hr₁, by rw [reassoc_of% e₁]⟩
  let vv : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨IsOpenImmersion.lift U.ι (L.ι ≫ P23 y) hr₂, by rw [reassoc_of% e₂, ← proj12_snd_eq_proj23_fst_assoc, ← fst_y]⟩
  let pp : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨IsOpenImmersion.lift U.ι (L.ι ≫ mulFst y M) hr₃, by rw [reassoc_of% e₃, mulFst_fst_assoc, M.2]⟩
  let qq : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨IsOpenImmersion.lift U.ι (L.ι ≫ mulSnd y M) hr₄, by rw [reassoc_of% e₄, mulSnd_fst_assoc]⟩
  have key := hassoc t uu vv pp qq
    (by rw [reassoc_of% e₁, reassoc_of% e₂, proj12_snd_eq_proj23_fst])
    (by rw [← hMm, reassoc_of% e₁, reassoc_of% e₃, mulFst_fst])
    (by rw [reassoc_of% e₃, reassoc_of% e₂, mulFst_snd])
    (by rw [reassoc_of% e₄, reassoc_of% e₁, mulSnd_fst])
    (by rw [← hMm, reassoc_of% e₂, reassoc_of% e₄, mulSnd_snd])
  rw [← hMm, reassoc_of% e₃, reassoc_of% e₄] at key
  simpa only [Category.assoc] using key

include hassoc hMm hY₀ hY₀U in

theorem mulPt_assoc {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (b c d : SchemeHomOver t y) :
    mulPt y M (mulPt y M b c) d = mulPt y M b (mulPt y M c d) :=
  mulPt_assoc_of y M (mulFst_M_eq_mulSnd_M y M U m hassoc hMm Y₀ hY₀ hY₀U) t b c d

end Geometry

end GroupLawFromBirationalLaw
p2m_reactivate "FermatProofs.NeronGroupLawOfDenseFibres.GroupLawFromBirationalLaw"

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ → (pullback.snd y y).base q ∈ Y₀ → q ∈ U) :
    ∃ L : RelativeGroupLaw R y,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y))
        (b c d : SchemeHomOver t y),
        b.1 = w.1 ≫ U.ι ≫ pullback.fst y y → c.1 = w.1 ≫ U.ι ≫ pullback.snd y y → d.1 = w.1 ≫ m.1 →
        L.mul t b c = d := by
  obtain ⟨M, hMm, hΦM, hΨM⟩ :=
    NeronModelInfra.exists_mul_extension_isIso_lift_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
      y U m hU₁ hU₂ hΦ hΦ₁ hΦ₂ hΨ hΨ₁ hΨ₂ hassoc a ha Y₀ hY₀ hY₀U
  haveI : IsIso (GroupLawFromBirationalLaw.PhiM y M) := hΦM
  haveI : IsIso (GroupLawFromBirationalLaw.PsiM y M) := hΨM
  refine ⟨GroupLawFromBirationalLaw.law y M (GroupLawFromBirationalLaw.mulPt_assoc y M U m hassoc hMm Y₀ hY₀ hY₀U) a ha, ?_⟩
  intro T t w b c d hb hc hd
  apply Subtype.ext
  rw [GroupLawFromBirationalLaw.law_mul, GroupLawFromBirationalLaw.mulPt_coe, hd, ← hMm]
  have hw : GroupLawFromBirationalLaw.pair y b c = w.1 ≫ U.ι := by
    apply pullback.hom_ext
    · rw [GroupLawFromBirationalLaw.pair_fst, hb, Category.assoc]
    · rw [GroupLawFromBirationalLaw.pair_snd, hc, Category.assoc]
  rw [hw, Category.assoc]
end
end NeronGroupLawOfDenseFibres
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_relativeGroupLaw_mul_eq_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ → (pullback.snd y y).base q ∈ Y₀ → q ∈ U) :
    ∃ L : RelativeGroupLaw R y,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y))
        (b c d : SchemeHomOver t y),
        b.1 = w.1 ≫ U.ι ≫ pullback.fst y y → c.1 = w.1 ≫ U.ι ≫ pullback.snd y y → d.1 = w.1 ≫ m.1 →
        L.mul t b c = d := by p2m_exact_reverting @_root_.FermatProofs.NeronGroupLawOfDenseFibres.solution
end
section
namespace FermatProofs.NeronFiniteEtaleGroupLawOfDenseFibres

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (B' : Scheme.{u}) (g' : B' ⟶ Spec (CommRingCat.of R')) (LB' : RelativeGroupLaw R' g')
      (jY' : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R')))) g'),
      Smooth g' ∧ IsSeparated g' ∧ LocallyOfFiniteType g' ∧ QuasiCompact g' ∧
      IsOpenImmersion jY'.1 ∧
      (∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base) ∧
      (∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
        (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range jY'.1.base) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫ pullback.fst f f ≫ f))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫ f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c) jY' =
          LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a) jY')
            (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b) jY')) := by
  classical

  obtain ⟨R', instCommRing₂, instDom, instDVR, instAlg, instFin, instEt, instFF, Y', y', ι, U', m',
      hsm, hsep, hloft, hqc, hιo, hgen, hmax, hU'₁, hU'₂, hΦ', hΦ'₁, hΦ'₂, hΨ', hΨ'₁, hΨ'₂, level_mul_assoc,
      hext, ⟨a', ha'⟩, hsq⟩ :=
    NeronModelInfra.exists_finite_etale_isOpenImmersion_forall_mem_of_mem_range_of_forall_dense_preimage_fibre_of_henselianLocalRing
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃
  haveI : Smooth y' := hsm
  haveI : IsSeparated y' := hsep
  haveI : LocallyOfFiniteType y' := hloft
  haveI : QuasiCompact y' := hqc
  haveI : IsOpenImmersion ι.1 := hιo

  obtain ⟨L, hL⟩ :=
    NeronModelInfra.exists_relativeGroupLaw_mul_eq_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
      y' U' m' hU'₁ hU'₂ hΦ' hΦ'₁ hΦ'₂ hΨ' hΨ'₁ hΨ'₂ (fun t u v p q => level_mul_assoc t u v p q) a' ha'
      (Scheme.Hom.opensRange ι.1)
      (fun p hp => (Scheme.Hom.mem_opensRange).2 (hmax p hp))
      (fun q h₁ h₂ => hsq q ((Scheme.Hom.mem_opensRange).1 h₁) ((Scheme.Hom.mem_opensRange).1 h₂))

  refine ⟨R', instCommRing₂, instDom, instDVR, instAlg, instFin, instEt, instFF, Y', y', L, ι,
    hsm, hsep, hloft, hqc, hιo, hgen, ?_, ?_⟩
  ·
    intro b hb hbmax
    exact hmax b (fun p' hp' hy => hbmax p' hp' (hy.trans hb))
  ·
    intro T t' w a b c ha hb hc
    obtain ⟨w', h₁, h₂, h₃⟩ := hext t' w a b c ha hb hc
    have key := hL t' w'
      (NeronModelInfra.schemeHomOverComp
        (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a) ι)
      (NeronModelInfra.schemeHomOverComp
        (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b) ι)
      (NeronModelInfra.schemeHomOverComp
        (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c) ι)
      (by rw [NeronModelInfra.schemeHomOverComp_coe, h₁])
      (by rw [NeronModelInfra.schemeHomOverComp_coe, h₂])
      (by rw [NeronModelInfra.schemeHomOverComp_coe, h₃])
    exact key.symm
end NeronFiniteEtaleGroupLawOfDenseFibres
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_finite_etale_relativeGroupLaw_isOpenImmersion_of_forall_dense_preimage_fibre_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (B' : Scheme.{u}) (g' : B' ⟶ Spec (CommRingCat.of R')) (LB' : RelativeGroupLaw R' g')
      (jY' : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R')))) g'),
      Smooth g' ∧ IsSeparated g' ∧ LocallyOfFiniteType g' ∧ QuasiCompact g' ∧
      IsOpenImmersion jY'.1 ∧
      (∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base) ∧
      (∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
        (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range jY'.1.base) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫ pullback.fst f f ≫ f))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫ f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c) jY' =
          LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a) jY')
            (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b) jY')) := by p2m_exact_reverting @_root_.FermatProofs.NeronFiniteEtaleGroupLawOfDenseFibres.solution
end
section
namespace FermatProofs.NeronHenselianGroupLawOfDenseFibres
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] AlgebraicGeometry.DescentAction.toTriple_fst_assoc AlgebraicGeometry.DescentAction.invol_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst AlgebraicGeometry.DescentAction.flipMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst_assoc AlgebraicGeometry.DescentAction.unitMap_snd AlgebraicGeometry.DescentAction.eRel_snd AlgebraicGeometry.DescentAction.toTriple_fst AlgebraicGeometry.DescentAction.invol_invol AlgebraicGeometry.DescentAction.proj₁₃_snd AlgebraicGeometry.DescentAction.eRel_snd_assoc AlgebraicGeometry.DescentAction.invol_invol_assoc AlgebraicGeometry.DescentAction.invol_act AlgebraicGeometry.DescentAction.actMap_fst_assoc AlgebraicGeometry.DescentAction.flipMap_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst AlgebraicGeometry.DescentAction.invol_act_assoc AlgebraicGeometry.DescentAction.invol_fst_assoc AlgebraicGeometry.DescentAction.proj₁₃_snd_assoc AlgebraicGeometry.DescentAction.mk.injEq AlgebraicGeometry.DescentAction.flipMap_fst AlgebraicGeometry.DescentAction.proj₁₃_fst AlgebraicGeometry.DescentAction.invol_fst AlgebraicGeometry.DescentAction.unitMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_fst AlgebraicGeometry.DescentAction.toTriple_snd_assoc AlgebraicGeometry.DescentAction.invol_snd AlgebraicGeometry.DescentAction.actMap_snd AlgebraicGeometry.DescentAction.flipMap_snd AlgebraicGeometry.DescentAction.proj₁₃_fst_assoc AlgebraicGeometry.DescentAction.mk.sizeOf_spec AlgebraicGeometry.DescentAction.toTriple_snd RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~DescentAction NeronModelInfra GoodReductionJacobian"

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (jY : SchemeHomOver (X'.ι ≫ f) g) (e' : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsOpenImmersion jY.1 ∧
      (∀ b : B, g.base b ≠ IsLocalRing.closedPoint R → b ∈ Set.range jY.1.base) ∧
      (∀ b : B, g.base b = IsLocalRing.closedPoint R →
        (∀ y : B, y ⤳ b → g.base y = IsLocalRing.closedPoint R → y = b) → b ∈ Set.range jY.1.base) ∧
      IsIso e'.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e' =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e') (NeronModelInfra.schemeHomOverComp y e')) ∧
      NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g (X'.ι ≫ f) jY) e' =
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (a b c : SchemeHomOver t (X'.ι ≫ f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp c jY =
          LB.mul t (NeronModelInfra.schemeHomOverComp a jY) (NeronModelInfra.schemeHomOverComp b jY)) := by

  obtain ⟨R', _, _, _, _, _, _, _, B', g', LB', jY', hg'₁, hg'₂, hg'₃, hg'₄, hjY', hjY'₁, hjY'₂, hres'⟩ :=
    NeronModelInfra.exists_finite_etale_relativeGroupLaw_isOpenImmersion_of_forall_dense_preimage_fibre_of_henselianLocalRing
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃
  haveI := hg'₁; haveI := hg'₂; haveI := hg'₃; haveI := hg'₄; haveI := hjY'

  exact
    NeronModelInfra.exists_relativeGroupLaw_isOpenImmersion_opens_of_finite_etale_relativeGroupLaw_isOpenImmersion_of_henselianLocalRing
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃ R' g' LB' jY' hjY'₁ hjY'₂ hres'
end NeronHenselianGroupLawOfDenseFibres
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] AlgebraicGeometry.DescentAction.toTriple_fst_assoc AlgebraicGeometry.DescentAction.invol_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst AlgebraicGeometry.DescentAction.flipMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_snd_assoc AlgebraicGeometry.DescentAction.unitMap_fst_assoc AlgebraicGeometry.DescentAction.unitMap_snd AlgebraicGeometry.DescentAction.eRel_snd AlgebraicGeometry.DescentAction.toTriple_fst AlgebraicGeometry.DescentAction.invol_invol AlgebraicGeometry.DescentAction.proj₁₃_snd AlgebraicGeometry.DescentAction.eRel_snd_assoc AlgebraicGeometry.DescentAction.invol_invol_assoc AlgebraicGeometry.DescentAction.invol_act AlgebraicGeometry.DescentAction.actMap_fst_assoc AlgebraicGeometry.DescentAction.flipMap_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst_assoc AlgebraicGeometry.DescentAction.eRel_fst AlgebraicGeometry.DescentAction.invol_act_assoc AlgebraicGeometry.DescentAction.invol_fst_assoc AlgebraicGeometry.DescentAction.proj₁₃_snd_assoc AlgebraicGeometry.DescentAction.mk.injEq AlgebraicGeometry.DescentAction.flipMap_fst AlgebraicGeometry.DescentAction.proj₁₃_fst AlgebraicGeometry.DescentAction.invol_fst AlgebraicGeometry.DescentAction.unitMap_snd_assoc AlgebraicGeometry.DescentAction.actMap_fst AlgebraicGeometry.DescentAction.toTriple_snd_assoc AlgebraicGeometry.DescentAction.invol_snd AlgebraicGeometry.DescentAction.actMap_snd AlgebraicGeometry.DescentAction.flipMap_snd AlgebraicGeometry.DescentAction.proj₁₃_fst_assoc AlgebraicGeometry.DescentAction.mk.sizeOf_spec AlgebraicGeometry.DescentAction.toTriple_snd RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_relativeGroupLaw_isOpenImmersion_opens_of_forall_dense_preimage_fibre_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (jY : SchemeHomOver (X'.ι ≫ f) g) (e' : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsOpenImmersion jY.1 ∧
      (∀ b : B, g.base b ≠ IsLocalRing.closedPoint R → b ∈ Set.range jY.1.base) ∧
      (∀ b : B, g.base b = IsLocalRing.closedPoint R →
        (∀ y : B, y ⤳ b → g.base y = IsLocalRing.closedPoint R → y = b) → b ∈ Set.range jY.1.base) ∧
      IsIso e'.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e' =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e') (NeronModelInfra.schemeHomOverComp y e')) ∧
      NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g (X'.ι ≫ f) jY) e' =
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (a b c : SchemeHomOver t (X'.ι ≫ f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp c jY =
          LB.mul t (NeronModelInfra.schemeHomOverComp a jY) (NeronModelInfra.schemeHomOverComp b jY)) := by p2m_exact_reverting @_root_.FermatProofs.NeronHenselianGroupLawOfDenseFibres.solution
end
