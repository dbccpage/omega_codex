import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_mem_preimage_le_of_directed_subalgebra

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

open scoped TensorProduct

namespace DirectedSubalgebraOpenBasis

section Chart

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (C : CommRingCat.{u}) (uC : Spec C ⟶ X) [IsOpenImmersion uC]

@[reducible] noncomputable def chartAlgebra : Algebra R C := (Spec.preimage (uC ≫ f)).hom.toAlgebra

theorem comp_eq_SpecMap :
    letI := chartAlgebra f C uC
    uC ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  letI := chartAlgebra f C uC
  have : CommRingCat.ofHom (algebraMap R C) = Spec.preimage (uC ≫ f) := rfl
  rw [this, Spec.map_preimage]

variable (T : Type u) [CommRing T] [Algebra R T]

noncomputable def chartMap :
    letI := chartAlgebra f C uC
    Spec (CommRingCat.of (C ⊗[R] T)) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
  letI := chartAlgebra f C uC
  (pullbackSpecIso R C T).inv ≫ (pullback.congrHom (comp_eq_SpecMap f C uC) rfl).inv ≫
    pullback.map (uC ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R T))) f
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) uC (𝟙 _) (𝟙 _) (by simp) (by simp)

theorem chartMap_fst :
    letI := chartAlgebra f C uC
    chartMap f C uC T ≫ pullback.fst f _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := T))) ≫ uC := by
  letI := chartAlgebra f C uC
  simp only [chartMap, Category.assoc, pullback.lift_fst, pullback.congrHom_inv, pullback.lift_fst_assoc,
    Category.comp_id]
  rw [← Category.assoc, pullbackSpecIso_inv_fst]

theorem chartMap_snd :
    letI := chartAlgebra f C uC
    chartMap f C uC T ≫ pullback.snd f _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := T)).toRingHom) := by
  letI := chartAlgebra f C uC
  simp only [chartMap, Category.assoc, pullback.lift_snd, pullback.congrHom_inv,
    Category.comp_id]
  exact pullbackSpecIso_inv_snd R C T

scoped instance chartMap_isOpenImmersion :
    letI := chartAlgebra f C uC
    IsOpenImmersion (chartMap f C uC T) := by
  letI := chartAlgebra f C uC
  unfold chartMap
  infer_instance

theorem mem_range_chartMap (p : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T)))))
    (hp : pullback.fst f _ p ∈ Set.range uC) :
    letI := chartAlgebra f C uC
    p ∈ Set.range (chartMap f C uC T) := by
  letI := chartAlgebra f C uC
  have h1 : p ∈ Set.range (pullback.map (uC ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R T))) f
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) uC (𝟙 _) (𝟙 _) (by simp) (by simp)) := by
    rw [Scheme.Pullback.range_map]
    exact ⟨hp, by simp⟩
  obtain ⟨p₁, rfl⟩ := h1
  refine ⟨(pullbackSpecIso R C T).hom ((pullback.congrHom (comp_eq_SpecMap f C uC) rfl).hom p₁), ?_⟩
  change ((pullback.congrHom (comp_eq_SpecMap f C uC) rfl).hom ≫ (pullbackSpecIso R C T).hom ≫
    chartMap f C uC T) p₁ = _
  simp only [chartMap, Iso.hom_inv_id_assoc]

end Chart

section Transition

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (C : CommRingCat.{u}) (uC : Spec C ⟶ X) [IsOpenImmersion uC]

noncomputable def τ : letI := chartAlgebra f C uC; C ⊗[R] ↥S →ₐ[R] C ⊗[R] A :=
  letI := chartAlgebra f C uC
  Algebra.TensorProduct.map (AlgHom.id R C) S.val

theorem chartMap_comp_q
    (q : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S))))
    (hq₁ : q ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : q ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S A))) :
    letI := chartAlgebra f C uC
    chartMap f C uC A ≫ q = Spec.map (CommRingCat.ofHom (τ S f C uC).toRingHom) ≫ chartMap f C uC ↥S := by
  letI := chartAlgebra f C uC
  have e1 : (τ S f C uC).toRingHom.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := ↥S)) =
      Algebra.TensorProduct.includeLeftRingHom := RingHom.ext fun c => by
    change (τ S f C uC) (c ⊗ₜ 1) = c ⊗ₜ 1
    simp [τ]
  have e2 : (τ S f C uC).toRingHom.comp (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := ↥S)).toRingHom =
      (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := A)).toRingHom.comp (algebraMap ↥S A) :=
    RingHom.ext fun s => by
      change (τ S f C uC) (1 ⊗ₜ s) = (1 : C) ⊗ₜ[R] (algebraMap ↥S A s)
      simp [τ]
  apply pullback.hom_ext
  · rw [Category.assoc, hq₁, chartMap_fst, Category.assoc, chartMap_fst, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, e1]
  · rw [Category.assoc, hq₂, ← Category.assoc, chartMap_snd, Category.assoc, chartMap_snd, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, e2]

end Transition

theorem mem_preimage_basicOpen {T T' : Type u} [CommRing T] [CommRing T'] (φ : T →+* T') (t : T)
    (x : ↥(Spec (CommRingCat.of T'))) :
    (Spec.map (CommRingCat.ofHom φ)) x ∈ (PrimeSpectrum.basicOpen t : (Spec (CommRingCat.of T)).Opens) ↔
      x ∈ (PrimeSpectrum.basicOpen (φ t) : (Spec (CommRingCat.of T')).Opens) :=
  Iff.rfl

end DirectedSubalgebraOpenBasis
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_mem_preimage_le_of_directed_subalgebra.DirectedSubalgebraOpenBasis"

open DirectedSubalgebraOpenBasis in
theorem solution
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type v} (S : ι → Subalgebra R A) (hdir : Directed (· ≤ ·) S) (hS : ∀ a : A, ∃ i, a ∈ S i)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (q : ∀ i, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i)))))
    (hq₁ : ∀ i, q i ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : ∀ i, q i ≫ pullback.snd f _ =
      pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(S i) A)))
    (U : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Opens)
    (w : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))))) (hw : w ∈ U) :
    ∃ (i : ι) (W : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i))))).Opens),
      w ∈ (q i) ⁻¹ᵁ W ∧ (q i) ⁻¹ᵁ W ≤ U := by
  classical
  haveI : Nonempty ι := by obtain ⟨i, -⟩ := hS 0; exact ⟨i⟩

  let 𝒰 := X.affineOpenCover
  let k := 𝒰.idx (pullback.fst f _ w)
  let C : CommRingCat := 𝒰.X k
  let uC : Spec C ⟶ X := 𝒰.f k
  haveI : IsOpenImmersion uC := 𝒰.map_prop k
  letI := chartAlgebra f C uC
  obtain ⟨w₀, hw₀⟩ := mem_range_chartMap f C uC A w (𝒰.covers _)

  have hw₀U : w₀ ∈ (chartMap f C uC A) ⁻¹ᵁ U := by
    change (chartMap f C uC A) w₀ ∈ U; rw [hw₀]; exact hw
  obtain ⟨_, ⟨s, rfl⟩, hws, hsU⟩ :=
    (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := C ⊗[R] A))) hw₀U

  obtain ⟨F, hF⟩ := TensorProduct.exists_finset s
  choose j hj using hS
  obtain ⟨i, hi⟩ := hdir.finset_le (F.image fun p => j p.2)
  have hmem : ∀ p ∈ F, p.2 ∈ S i := fun p hp => hi _ (Finset.mem_image_of_mem _ hp) (hj p.2)
  let s' : C ⊗[R] ↥(S i) := ∑ p ∈ F.attach, p.1.1 ⊗ₜ (⟨p.1.2, hmem p.1 p.2⟩ : ↥(S i))
  have hs' : (τ (S i) f C uC) s' = s := by
    rw [hF, map_sum, ← Finset.sum_attach F]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [τ]

  refine ⟨i, (chartMap f C uC ↥(S i)) ''ᵁ (PrimeSpectrum.basicOpen s'), ?_, ?_⟩
  ·
    change (q i) w ∈ (chartMap f C uC ↥(S i)) ''ᵁ (PrimeSpectrum.basicOpen s')
    rw [← hw₀, ← Scheme.Hom.comp_apply, chartMap_comp_q (S i) f C uC (q i) (hq₁ i) (hq₂ i), Scheme.Hom.comp_apply]
    refine ⟨(Spec.map (CommRingCat.ofHom (τ (S i) f C uC).toRingHom)) w₀, ?_, rfl⟩
    rw [SetLike.mem_coe]
    refine (mem_preimage_basicOpen (τ (S i) f C uC).toRingHom s' w₀).mpr ?_
    change w₀ ∈ PrimeSpectrum.basicOpen ((τ (S i) f C uC) s')
    rw [hs']; exact hws
  ·
    intro p hp
    change (q i) p ∈ (chartMap f C uC ↥(S i)) ''ᵁ (PrimeSpectrum.basicOpen s') at hp
    rw [← SetLike.mem_coe, Scheme.Hom.coe_image] at hp
    obtain ⟨y, hy, hyp⟩ := hp

    have hpfst : pullback.fst f _ p ∈ Set.range uC := by
      rw [← hq₁ i, Scheme.Hom.comp_apply, ← hyp, ← Scheme.Hom.comp_apply, chartMap_fst, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    obtain ⟨p₀, rfl⟩ := mem_range_chartMap f C uC A p hpfst

    have hq' : (chartMap f C uC ↥(S i)) ((Spec.map (CommRingCat.ofHom (τ (S i) f C uC).toRingHom)) p₀) =
        (chartMap f C uC ↥(S i)) y := by
      rw [hyp, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chartMap_comp_q (S i) f C uC (q i) (hq₁ i) (hq₂ i)]
    have hy' := (chartMap f C uC ↥(S i)).isOpenEmbedding.injective hq'
    have hp₀ : p₀ ∈ (PrimeSpectrum.basicOpen s : (Spec (CommRingCat.of (C ⊗[R] A))).Opens) := by
      rw [← hs']
      exact (mem_preimage_basicOpen (τ (S i) f C uC).toRingHom s' p₀).mp (by rw [hy']; exact hy)
    exact hsU hp₀
end S_AlgebraicGeometry_Scheme_exists_mem_preimage_le_of_directed_subalgebra
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_mem_preimage_le_of_directed_subalgebra
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type v} (S : ι → Subalgebra R A) (hdir : Directed (· ≤ ·) S) (hS : ∀ a : A, ∃ i, a ∈ S i)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (q : ∀ i, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i)))))
    (hq₁ : ∀ i, q i ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : ∀ i, q i ≫ pullback.snd f _ =
      pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(S i) A)))
    (U : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Opens)
    (w : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))))) (hw : w ∈ U) :
    ∃ (i : ι) (W : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i))))).Opens),
      w ∈ (q i) ⁻¹ᵁ W ∧ (q i) ⁻¹ᵁ W ≤ U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_mem_preimage_le_of_directed_subalgebra.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isClosedMap_pullback_snd_of_directed_subalgebra

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace ClosedMapDirectedLimit

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

noncomputable def trans (S S' : Subalgebra R A) (h : S ≤ S') :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S'))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S))) :=
  pullback.lift (pullback.fst f _)
    (pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom))
    (by
      rw [pullback.condition, Category.assoc, ← Spec.map_comp]
      rfl)

theorem q_eq_comp_trans (S S' : Subalgebra R A) (h : S ≤ S')
    (q : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S))))
    (hq₁ : q ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : q ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S A)))
    (q' : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S'))))
    (hq'₁ : q' ≫ pullback.fst f _ = pullback.fst f _)
    (hq'₂ : q' ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S' A))) :
    q = q' ≫ trans f S S' h := by
  apply pullback.hom_ext
  · rw [hq₁, Category.assoc, trans, pullback.lift_fst, hq'₁]
  · rw [hq₂, Category.assoc, trans, pullback.lift_snd, ← Category.assoc, hq'₂, Category.assoc, ← Spec.map_comp]
    rfl

theorem exists_lift (S : Subalgebra R A)
    (q : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S))))
    (hq₁ : q ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : q ≫ pullback.snd f _ = pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S A)))
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S)))))
    (t : ↥(Spec (CommRingCat.of A)))
    (hzt : pullback.snd f _ z = Spec.map (CommRingCat.ofHom (algebraMap ↥S A)) t) :
    ∃ w : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
      q w = z ∧ pullback.snd f _ w = t := by
  obtain ⟨w', hw'₁, hw'₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S))))
    (g := Spec.map (CommRingCat.ofHom (algebraMap ↥S A))) z t hzt
  let φ : pullback (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R ↥S))))
      (Spec.map (CommRingCat.ofHom (algebraMap ↥S A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst f _) (pullback.snd _ _)
      (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
          ← Spec.map_comp]
        rfl)
  have hφq : φ ≫ q = pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hq₁, pullback.lift_fst]
    · rw [Category.assoc, hq₂, ← Category.assoc, pullback.lift_snd, pullback.condition]
  refine ⟨φ w', ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hφq, hw'₁]
  · rw [← Scheme.Hom.comp_apply, pullback.lift_snd, hw'₂]

end ClosedMapDirectedLimit

open ClosedMapDirectedLimit in
theorem solution
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type v} (S : ι → Subalgebra R A) (hdir : Directed (· ≤ ·) S) (hS : ∀ a : A, ∃ i, a ∈ S i)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]
    (q : ∀ i, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i)))))
    (hq₁ : ∀ i, q i ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : ∀ i, q i ≫ pullback.snd f _ =
      pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(S i) A)))
    (H : ∀ i, IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i))))).base) :
    IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).base := by
  classical
  haveI : Nonempty ι := by obtain ⟨i, -⟩ := hS 0; exact ⟨i⟩
  set fA := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A))) with hfA
  change IsClosedMap fA
  rw [isClosedMap_iff_specializingMap, specializingMap_iff_closure_singleton_subset]
  intro x t' ht'

  have hstage : ∀ i, ∃ w, q i w ∈ closure {q i x} ∧ fA w = t' := by
    intro i
    have hsp := (H i).specializingMap
    rw [specializingMap_iff_closure_singleton_subset] at hsp
    have ht'i : Spec.map (CommRingCat.ofHom (algebraMap ↥(S i) A)) t' ∈
        closure {pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i)))) (q i x)} := by
      rw [← Scheme.Hom.comp_apply, hq₂ i, Scheme.Hom.comp_apply, ← Set.image_singleton]
      exact image_closure_subset_closure_image (Scheme.Hom.continuous _) ⟨t', ht', rfl⟩
    obtain ⟨z, hz, hzt⟩ := hsp (q i x) ht'i
    obtain ⟨w, hwq, hwt⟩ := exists_lift f (S i) (q i) (hq₁ i) (hq₂ i) z t' (by rw [hzt])
    exact ⟨w, hwq.symm ▸ hz, hwt⟩

  have hF : IsCompact (fA.base ⁻¹' {t'} : Set _) := by
    rw [← Scheme.Hom.range_fiberι]
    exact isCompact_range (Scheme.Hom.continuous _)

  let C : ι → Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :=
    fun i => (q i).base ⁻¹' closure {q i x}
  have hC : ∀ i, IsClosed (C i) := fun i => isClosed_closure.preimage (Scheme.Hom.continuous _)
  have hmono : ∀ i i', S i ≤ S i' → C i' ⊆ C i := by
    intro i i' hle z hz
    change q i z ∈ closure {q i x}
    rw [q_eq_comp_trans f (S i) (S i') hle (q i) (hq₁ i) (hq₂ i) (q i') (hq₁ i') (hq₂ i'),
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Set.image_singleton]
    exact image_closure_subset_closure_image (Scheme.Hom.continuous _) ⟨_, hz, rfl⟩
  have hfip : ∀ u : Finset ι, (fA.base ⁻¹' {t'} ∩ ⋂ i ∈ u, C i).Nonempty := by
    intro u
    obtain ⟨i₀, hi₀⟩ := hdir.finset_le u
    obtain ⟨w, hw, hwt⟩ := hstage i₀
    refine ⟨w, hwt, ?_⟩
    simp only [Set.mem_iInter]
    exact fun i hi => hmono i i₀ (hi₀ i hi) hw
  obtain ⟨z, hzt, hzC⟩ := hF.inter_iInter_nonempty C hC hfip

  have hzx : z ∈ closure {x} := by
    by_contra hcon
    let U : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Opens :=
      ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
    obtain ⟨i, W, hzW, hWU⟩ :=
      AlgebraicGeometry.Scheme.exists_mem_preimage_le_of_directed_subalgebra S hdir hS f q hq₁ hq₂ U z hcon
    have hqz : q i z ∈ closure {q i x} := Set.mem_iInter.mp hzC i
    have hxi : q i x ∈ (W : Set _) := by
      obtain ⟨y, hyW, hyx⟩ := mem_closure_iff.mp hqz W W.isOpen hzW
      rw [Set.mem_singleton_iff.mp hyx] at hyW
      exact hyW
    have : x ∈ (U : Set _) := hWU hxi
    exact this (subset_closure (Set.mem_singleton x))
  exact ⟨z, hzx, hzt⟩
end S_AlgebraicGeometry_isClosedMap_pullback_snd_of_directed_subalgebra
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isClosedMap_pullback_snd_of_directed_subalgebra
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type v} (S : ι → Subalgebra R A) (hdir : Directed (· ≤ ·) S) (hS : ∀ a : A, ∃ i, a ∈ S i)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]
    (q : ∀ i, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i)))))
    (hq₁ : ∀ i, q i ≫ pullback.fst f _ = pullback.fst f _)
    (hq₂ : ∀ i, q i ≫ pullback.snd f _ =
      pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(S i) A)))
    (H : ∀ i, IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S i))))).base) :
    IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).base := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isClosedMap_pullback_snd_of_directed_subalgebra.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_universallyClosed_of_forall_finite_isClosedMap_pullback_snd_mvPolynomial

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace UniversallyClosedAffineSpace

theorem coe_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) : ⇑(a ≫ b).base = ⇑b.base ∘ ⇑a.base :=
  funext fun x => Scheme.Hom.comp_apply a b x

theorem isClosedMap_comp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (ha : IsClosedMap a.base) (hb : IsClosedMap b.base) : IsClosedMap (a ≫ b).base := by
  rw [coe_comp]; exact hb.comp ha

theorem isClosedMap_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] : IsClosedMap e.base :=
  (Scheme.homeoOfIso (asIso e)).isClosedMap

theorem surjective_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] : Function.Surjective e.base :=
  (Scheme.homeoOfIso (asIso e)).surjective

theorem isClosedMap_of_iso_comp {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (b : Y ⟶ Z)
    (h : IsClosedMap (e ≫ b).base) : IsClosedMap b.base := by
  rw [coe_comp] at h
  exact IsClosedMap.of_comp_surjective (surjective_of_isIso e) e.base.hom.continuous h

theorem isClosedMap_of_comp_closedImmersion {X Y Z : Scheme.{u}} (a : X ⟶ Y) (c : Y ⟶ Z) [IsClosedImmersion c]
    (h : IsClosedMap (a ≫ c).base) : IsClosedMap a.base := by
  intro S hS
  have h1 := h S hS
  rw [coe_comp, Set.image_comp] at h1
  rw [← c.isClosedEmbedding.injective.preimage_image (a.base '' S)]
  exact h1.preimage c.base.hom.continuous

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

theorem isClosedMap_of_surjective {T T' : Type u} [CommRing T] [CommRing T'] [Algebra R T] [Algebra R T']
    (ψ : T' →ₐ[R] T) (hψ : Function.Surjective ψ)
    (hT' : IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R T')))).base) :
    IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R T)))).base := by
  let c : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of T') := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  haveI : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ hψ
  have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap R T')) = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun r => ψ.commutes r
  let gT' := Spec.map (CommRingCat.ofHom (algebraMap R T'))

  have hQ : IsClosedMap (pullback.snd (pullback.snd f gT') c).base := by
    apply isClosedMap_of_comp_closedImmersion _ c
    rw [← pullback.condition]
    exact isClosedMap_comp _ _ (pullback.fst (pullback.snd f gT') c).isClosedEmbedding.isClosedMap hT'
  let E : pullback (pullback.snd f gT') c ≅ pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
    pullbackLeftPullbackSndIso f gT' c ≪≫ pullback.congrHom rfl hc
  have hE : E.hom ≫ pullback.snd f _ = pullback.snd (pullback.snd f gT') c := by
    simp only [E, Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
    exact pullbackLeftPullbackSndIso_hom_snd _ _ _
  apply isClosedMap_of_iso_comp E.hom
  rw [hE]; exact hQ

theorem isClosedMap_of_algebra [QuasiCompact f]
    (H : ∀ (ι : Type u) [Finite ι], IsClosedMap
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))))).base)
    (A : Type u) [CommRing A] [Algebra R A] :
    IsClosedMap (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R A)))).base := by
  classical
  let S : Finset A → Subalgebra R A := fun F => Algebra.adjoin R (F : Set A)
  have hdir : Directed (· ≤ ·) S := fun F G =>
    ⟨F ∪ G, Algebra.adjoin_mono (by simp [Finset.coe_union]), Algebra.adjoin_mono (by simp [Finset.coe_union])⟩
  have hS : ∀ a : A, ∃ F, a ∈ S F := fun a => ⟨{a}, Algebra.subset_adjoin (by simp)⟩
  let q : ∀ F, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap R ↥(S F)))) := fun F =>
    pullback.lift (pullback.fst f _) (pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(S F) A)))
      (by rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq])
  refine AlgebraicGeometry.isClosedMap_pullback_snd_of_directed_subalgebra S hdir hS f q
    (fun F => pullback.lift_fst _ _ _) (fun F => pullback.lift_snd _ _ _) fun F => ?_

  haveI : Finite ↥((F : Finset A) : Set A) := F.finite_toSet.to_subtype
  let ψ : MvPolynomial ↥((F : Finset A) : Set A) R →ₐ[R] A := MvPolynomial.aeval Subtype.val
  have hrange : S F = ψ.range := Algebra.adjoin_eq_range R _
  let ψ' : MvPolynomial ↥((F : Finset A) : Set A) R →ₐ[R] ↥(S F) :=
    (Subalgebra.equivOfEq _ _ hrange.symm).toAlgHom.comp ψ.rangeRestrict
  have hψ' : Function.Surjective ψ' :=
    (Subalgebra.equivOfEq _ _ hrange.symm).surjective.comp ψ.rangeRestrict_surjective
  exact isClosedMap_of_surjective f ψ' hψ' (H _)

theorem isClosedMap_of_isAffine [QuasiCompact f]
    (H : ∀ (ι : Type u) [Finite ι], IsClosedMap
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))))).base)
    (T : Scheme.{u}) [IsAffine T] (t : T ⟶ Spec (CommRingCat.of R)) :
    IsClosedMap (pullback.snd f t).base := by
  let φ := Spec.preimage (T.isoSpec.inv ≫ t)
  letI : Algebra R Γ(T, ⊤) := φ.hom.toAlgebra
  have e : T.isoSpec.inv ≫ t = Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, ⊤))) := by
    have : CommRingCat.ofHom (algebraMap R Γ(T, ⊤)) = φ := rfl
    rw [this, Spec.map_preimage]
  have h0 := isClosedMap_of_algebra f H Γ(T, ⊤)
  have h1 : IsClosedMap (pullback.snd f (T.isoSpec.inv ≫ t)).base := by
    apply isClosedMap_of_iso_comp (pullback.congrHom rfl e).inv
    have : (pullback.congrHom (rfl : f = f) e).inv ≫ pullback.snd f (T.isoSpec.inv ≫ t) = pullback.snd f _ := by
      simp only [pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]
    rw [this]
    exact h0
  let m := pullback.map f (T.isoSpec.inv ≫ t) f t (𝟙 X) T.isoSpec.inv (𝟙 _) (by simp) (by simp)
  have hm : m ≫ pullback.snd f t = pullback.snd f _ ≫ T.isoSpec.inv := pullback.lift_snd _ _ _
  apply isClosedMap_of_iso_comp m
  rw [hm]
  exact isClosedMap_comp _ _ h1 (isClosedMap_of_isIso _)

theorem isClosedMap_pullback_snd [QuasiCompact f]
    (H : ∀ (ι : Type u) [Finite ι], IsClosedMap
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))))).base)
    (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)) :
    IsClosedMap (pullback.snd f t).base := by
  have hcov : TopologicalSpace.IsOpenCover (fun V : T.affineOpens => (V : T.Opens)) := iSup_affineOpens_eq_top T
  rw [hcov.isClosedMap_iff_restrictPreimage]
  intro V
  haveI : IsAffine (V : T.Opens) := V.2
  have h := isClosedMap_of_isAffine f H (V : T.Opens) ((V : T.Opens).ι ≫ t)
  have h2 : IsClosedMap (pullback.snd (pullback.snd f t) (V : T.Opens).ι).base := by
    rw [← pullbackLeftPullbackSndIso_hom_snd f t (V : T.Opens).ι]
    exact isClosedMap_comp _ _ (isClosedMap_of_isIso _) h
  have h3 : IsClosedMap (pullback.snd f t ∣_ (V : T.Opens)).base := by
    delta morphismRestrict
    exact isClosedMap_comp _ _ (isClosedMap_of_isIso _) h2
  rwa [morphismRestrict_base] at h3

end UniversallyClosedAffineSpace

open UniversallyClosedAffineSpace in
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]
    (H : ∀ (ι : Type u) [Finite ι], IsClosedMap
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))))).base) :
    UniversallyClosed f := by
  haveI : (topologically @IsClosedMap).RespectsIso :=
    topologically_respectsIso _ (fun e => e.isClosedMap) (fun _ _ hf hg => hg.comp hf)
  rw [universallyClosed_iff]
  apply MorphismProperty.universally_mk'
  intro T t _
  show IsClosedMap (pullback.fst t f).base
  rw [← pullbackSymmetry_hom_comp_snd]
  exact isClosedMap_comp _ _ (isClosedMap_of_isIso _) (isClosedMap_pullback_snd f H T t)
end S_AlgebraicGeometry_universallyClosed_of_forall_finite_isClosedMap_pullback_snd_mvPolynomial
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.universallyClosed_of_forall_finite_isClosedMap_pullback_snd_mvPolynomial
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]
    (H : ∀ (ι : Type u) [Finite ι], IsClosedMap
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))))).base) :
    UniversallyClosed f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_universallyClosed_of_forall_finite_isClosedMap_pullback_snd_mvPolynomial.solution
end
