import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.ContainmentLocusClosedFactors
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.AbelianSchemeClosedConditions
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
theorem zero_res {T A : Type} [CommRing T] [CommRing A] {g : ℕ} (X : AbS T g) (σ : T →+* A) :
    (0 : X.Pt (𝟙 (Sp A) ≫ spm σ)).1 = spm σ ≫ (0 : X.Pt (𝟙 (Sp T))).1 := by
  have := congrArg Subtype.val
    (map_zero (Pt.res X (spm σ) (by simp : spm σ ≫ 𝟙 (Sp T) = 𝟙 (Sp A) ≫ spm σ)))
  rw [Pt.res_val] at this; exact this.symm
theorem section_eq_zero_iff_le_ker {T : Type} [CommRing T] {g : ℕ} (X : AbS T g) (x : X.Pt (𝟙 _)) :
    ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' : AbS A g) (gX : X'.A ⟶ X.A)
    (x' : X'.Pt (𝟙 _)), IsBC σ X X' gX → x'.1 ≫ gX = spm σ ≫ x.1 → (x' = 0 ↔ J ≤ RingHom.ker σ) := by
  have := X.bundle.proper
  obtain ⟨J, hJ⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq X.f x.1 (0 : X.Pt (𝟙 _)).1 (by rw [x.2, (0 : X.Pt (𝟙 _)).2])
  refine ⟨J, fun A _ σ X' gX x' hb hx => Iff.trans ?_ (hJ A σ)⟩
  show x' = 0 ↔ spm σ ≫ x.1 = spm σ ≫ (0 : X.Pt (𝟙 _)).1
  rw [← (UnitaryShimuraModels.Md.push_inj hb (𝟙 _)).eq_iff, map_zero]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := congrArg Subtype.val e
    rw [UnitaryShimuraModels.Cl.push_val, hx, zero_res] at this; exact this
  · apply Subtype.ext; rw [UnitaryShimuraModels.Cl.push_val, hx, zero_res]; exact e
theorem zero_hom_baseChange {T A : Type} [CommRing T] [CommRing A] {g : ℕ} {σ : T →+* A} {X Z : AbS T g} {X' Z' : AbS A g}
    {gX : X'.A ⟶ X.A} {gZ : Z'.A ⟶ Z.A} (hX : IsBC σ X X' gX) (hZ : IsBC σ Z Z' gZ) :
    Hom.m (0 : Hom X' Z') ≫ gZ = gX ≫ Hom.m (0 : Hom X Z) := by
  show (0 : Z'.Pt X'.f).1 ≫ gZ = gX ≫ (0 : Z.Pt X.f).1
  have e1 := congrArg Subtype.val (map_zero (UnitaryShimuraModels.Cl.push hZ X'.f))
  have e2 := congrArg Subtype.val (map_zero (Pt.res Z gX hX.pb.w))
  rw [UnitaryShimuraModels.Cl.push_val] at e1; rw [Pt.res_val] at e2
  exact e1.trans e2.symm
theorem exists_ideal_hom_eq_zero_iff_le_ker {T : Type} [CommRing T] {g : ℕ} {X Z : AbS T g} (f : Hom X Z) (hs : UnitaryShimuraModels.Hf.HomScheme X Z) :
    ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Z' : AbS A g) (gX : X'.A ⟶ X.A) (gZ : Z'.A ⟶ Z.A)
    (f' : Hom X' Z'), IsBC σ X X' gX → IsBC σ Z Z' gZ → Hom.m f' ≫ gZ = gX ≫ Hom.m f →
    (f' = 0 ↔ J ≤ RingHom.ker σ) := by
  have := hs.sep
  obtain ⟨z, hz⟩ := hs.r3 (IsBC.id X) (IsBC.id Z) f
  obtain ⟨z0, hz0⟩ := hs.r3 (IsBC.id X) (IsBC.id Z) 0
  obtain ⟨J, hJ⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq hs.π z z0 ((hs.ovr hz).trans (hs.ovr hz0).symm)
  refine ⟨J, fun A _ σ X' Z' gX gZ f' hX hZ hf => Iff.trans ?_ (hJ A σ)⟩
  show f' = 0 ↔ spm σ ≫ z = spm σ ≫ z0
  have e1 := hs.r5 (IsBC.id X) hX hf hz
  have e0 := hs.r5 (IsBC.id X) hX (zero_hom_baseChange hX hZ) hz0
  exact (hs.r4 ((IsBC.id X).comp hX) ((IsBC.id Z).comp hZ) e1 e0).symm
end MiddleDegreeVanishing.AbelianSchemeClosedConditions
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
set_option linter.style.haveILetI false
namespace MiddleDegreeVanishing.ZeroSectionKernelAffine
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
abbrev zeroSec {T : Type} [CommRing T] {g : ℕ} (Y : AbS T g) : Sp T ⟶ Y.A := (0 : Y.Pt (𝟙 (Sp T))).1
theorem zero_val {T : Type} [CommRing T] {g : ℕ} (Y : AbS T g) {S : SmallScheme₄} (t : S ⟶ Sp T) :
    (0 : Y.Pt t).1 = t ≫ zeroSec Y := by
  have := congrArg Subtype.val (map_zero (Pt.res Y t (Category.comp_id t) : Y.Pt (𝟙 (Sp T)) →+ Y.Pt t))
  rw [Pt.res_val] at this; exact this.symm
theorem pt_zero_iff {T A : Type} [CommRing T] [CommRing A] {g : ℕ} {σ : T →+* A} {Y : AbS T g} {Y' : AbS A g}
    {gY : Y'.A ⟶ Y.A} (hY : IsBC σ Y Y' gY) {S : SmallScheme₄} (t' : S ⟶ Sp A) (y : Y'.Pt t') :
    y = 0 ↔ y.1 ≫ gY = (t' ≫ spm σ) ≫ zeroSec Y := by
  rw [← (UnitaryShimuraModels.Md.push_inj hY t').eq_iff, map_zero, ← zero_val]
  refine ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
theorem ker_aff {T : Type} [CommRing T] [IsNoetherianRing T] {g : ℕ} {X Y : AbS T g} (φ : Hom X Y)
    [IsFinite (Hom.m φ)] [Flat (Hom.m φ)] (z : Sp T ⟶ Y.A) (hzY : z ≫ Y.f = 𝟙 _) :
    ∃ (K : Type) (_ : CommRing K) (_ : Algebra T K) (k : Sp K ⟶ X.A), Module.Finite T K ∧
      Module.Projective T K ∧ k ≫ X.f = spm (algebraMap T K) ∧ k ≫ Hom.m φ = spm (algebraMap T K) ≫ z ∧
      ∀ (A' : Type) [CommRing A'] (x : Sp A' ⟶ X.A), x ≫ Hom.m φ = (x ≫ X.f) ≫ z →
        ∃ u : K →+* A', spm u ≫ k = x := by
  haveI : IsAffine (pullback (Hom.m φ) z) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) z)
  let φ₀ : CommRingCat.of T ⟶ Γ(pullback (Hom.m φ) z, ⊤) :=
    Spec.preimage ((pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z)
  have hφ₀ : Spec.map φ₀ = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := Spec.map_preimage _
  letI : Algebra T Γ(pullback (Hom.m φ) z, ⊤) := φ₀.hom.toAlgebra
  have hspm : spm (algebraMap T Γ(pullback (Hom.m φ) z, ⊤)) =
      (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := hφ₀
  have hfin : Module.Finite T Γ(pullback (Hom.m φ) z, ⊤) := by
    have : IsFinite (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact (IsFinite.SpecMap_iff φ₀).1 this
  have hflat : Module.Flat T Γ(pullback (Hom.m φ) z, ⊤) := by
    have : Flat (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact Flat.SpecMap_iff.1 this
  haveI := hfin
  haveI := hflat
  haveI : Module.FinitePresentation T Γ(pullback (Hom.m φ) z, ⊤) := Module.finitePresentation_of_finite T _
  have hfstX : pullback.fst (Hom.m φ) z ≫ X.f = pullback.snd (Hom.m φ) z := by
    rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, hzY, Category.comp_id]
  refine ⟨Γ(pullback (Hom.m φ) z, ⊤), inferInstance, inferInstance,
    (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _, hfin, Module.Flat.projective_of_finitePresentation,
    by rw [Category.assoc, hfstX, hspm], by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hspm],
    fun A' _ x hx => ?_⟩
  have hr : Spec.map (Spec.preimage (pullback.lift x (x ≫ X.f) hx ≫ (pullback (Hom.m φ) z).isoSpec.hom)) =
      pullback.lift x (x ≫ X.f) hx ≫ (pullback (Hom.m φ) z).isoSpec.hom := Spec.map_preimage _
  refine ⟨(Spec.preimage (pullback.lift x (x ≫ X.f) hx ≫ (pullback (Hom.m φ) z).isoSpec.hom)).hom, ?_⟩
  change Spec.map (CommRingCat.ofHom (Spec.preimage (pullback.lift x (x ≫ X.f) hx ≫
    (pullback (Hom.m φ) z).isoSpec.hom)).hom) ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _ = x
  rw [CommRingCat.ofHom_hom, hr, Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _
theorem exists_ideal_baseChange_le_ker_iff {T B : Type} [CommRing T] [IsNoetherianRing T] [CommRing B] [Algebra T B] [Module.Finite T B]
    [Module.Projective T B] (JB : Ideal B) : ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A),
      (∀ (A' : Type) [CommRing A'] (β : B →+* A') (α : A →+* A'), β.comp (algebraMap T B) = α.comp σ →
        JB ≤ RingHom.ker β) ↔ J ≤ RingHom.ker σ := by
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing T B
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian JB : JB.FG)
  choose I hI using fun b : B => Module.Projective.exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot T B b
  refine ⟨⨆ b ∈ s, I b, fun A _ σ => ⟨fun H => ?_, fun H A' _ β α hc => ?_⟩⟩
  · letI : Algebra T A := σ.toAlgebra
    have hc : (Algebra.TensorProduct.includeRight : B →ₐ[T] A ⊗[T] B).toRingHom.comp (algebraMap T B) =
        (Algebra.TensorProduct.includeLeft : A →ₐ[T] A ⊗[T] B).toRingHom.comp σ := RingHom.ext fun t =>
      (Algebra.TensorProduct.includeRight.commutes t).trans (Algebra.TensorProduct.includeLeft.commutes t).symm
    have H' := H (A ⊗[T] B) _ _ hc
    refine iSup₂_le fun b hb => ?_
    rw [← Ideal.map_eq_bot_iff_le_ker, ← (hI b).2 A σ]
    have := H' (hs ▸ Submodule.subset_span hb : b ∈ JB)
    rwa [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeRight_apply] at this
  · rw [← hs, Submodule.span_le]
    intro b hb
    letI : Algebra T A := σ.toAlgebra
    have h1 : (1 : A) ⊗ₜ[T] b = 0 := ((hI b).2 A σ).2 ((Ideal.map_eq_bot_iff_le_ker σ).2
      (le_trans (le_iSup₂ (f := fun b _ => I b) b hb) H))
    letI : Algebra T A' := (α.comp σ).toAlgebra
    let α' : A →ₐ[T] A' := { α with commutes' := fun _ => rfl }
    let β' : B →ₐ[T] A' := { β with commutes' := fun t => RingHom.congr_fun hc t }
    have := congrArg (Algebra.TensorProduct.productMap α' β') h1
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, map_zero] at this
    exact this
end MiddleDegreeVanishing.ZeroSectionKernelAffine
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
set_option linter.style.haveILetI false
namespace MiddleDegreeVanishing.KillsKernelCriterion
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.ZeroSectionKernelAffine
theorem kills_iff {T A : Type} [CommRing T] [CommRing A] {g : ℕ} {σ : T →+* A} {X Y Z : AbS T g}
    {X' Y' Z' : AbS A g} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A} {gZ : Z'.A ⟶ Z.A} (hX : IsBC σ X X' gX)
    (hY : IsBC σ Y Y' gY) (hZ : IsBC σ Z Z' gZ) {h : Hom X Y} {f : Hom X Z} {h' : Hom X' Y'} {f' : Hom X' Z'}
    (eh : Hom.m h' ≫ gY = gX ≫ Hom.m h) (ef : Hom.m f' ≫ gZ = gX ≫ Hom.m f) {K : Type} [CommRing K]
    [Algebra T K] (k : Sp K ⟶ X.A) (hkX : k ≫ X.f = spm (algebraMap T K))
    (hkh : k ≫ Hom.m h = spm (algebraMap T K) ≫ zeroSec Y)
    (univ : ∀ (A' : Type) [CommRing A'] (x : Sp A' ⟶ X.A), x ≫ Hom.m h = (x ≫ X.f) ≫ zeroSec Y →
      ∃ u : K →+* A', spm u ≫ k = x) :
    HeckeCorrespondence.Kills h' f' ↔ ∀ (A' : Type) [CommRing A'] (β : K →+* A') (α : A →+* A'),
      β.comp (algebraMap T K) = α.comp σ → spm β ≫ k ≫ Hom.m f = spm β ≫ spm (algebraMap T K) ≫ zeroSec Z := by
  constructor
  · intro H A' _ β α hc
    letI : Algebra A A' := α.toAlgebra
    have hy : (spm β ≫ k) ≫ X.f = spm (algebraMap A A') ≫ spm σ := by
      rw [Category.assoc, hkX, ← UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hc, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
    obtain ⟨x, hx⟩ := UnitaryShimuraModels.Cl.push_surj hX (spm (algebraMap A A')) ⟨spm β ≫ k, hy⟩
    have hx1 : x.1 ≫ gX = spm β ≫ k := congrArg Subtype.val hx
    have h0 : Hom.app h' _ x = 0 := by
      rw [pt_zero_iff hY, Hom.app_val, Category.assoc, eh, ← Category.assoc, hx1, ← hy]
      simp only [Category.assoc, hkh, hkX]
    have := H A' x h0
    rw [pt_zero_iff hZ, Hom.app_val, Category.assoc, ef, ← Category.assoc, hx1, ← hy] at this
    simpa only [Category.assoc, hkX] using this
  · intro H A' _ _ x hx
    rw [pt_zero_iff hY, Hom.app_val, Category.assoc, eh] at hx
    have hxX : (x.1 ≫ gX) ≫ X.f = spm (algebraMap A A') ≫ spm σ := by
      rw [Category.assoc, hX.pb.w, ← Category.assoc, x.2]
    obtain ⟨u, hu⟩ := univ A' (x.1 ≫ gX) (by rw [hxX]; simpa only [Category.assoc] using hx)
    have hc : u.comp (algebraMap T K) = (algebraMap A A').comp σ := by
      apply UnitaryShimuraModels.Hf.specMap_injective₇
      rw [UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, ← hkX, ← Category.assoc, hu, hxX]
    have e := H A' u _ hc
    rw [pt_zero_iff hZ, Hom.app_val, Category.assoc, ef, ← Category.assoc, ← hu, Category.assoc, e,
      ← Category.assoc, ← UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hc, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
theorem kill_part {T : Type} [CommRing T] [IsNoetherianRing T] {g : ℕ} (X Y Z : AbS T g) (h : Hom X Y)
    (f : Hom X Z) (hh : IsIsog h) : ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Y' Z' : AbS A g)
    (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (gZ : Z'.A ⟶ Z.A) (h' : Hom X' Y') (f' : Hom X' Z'), IsBC σ X X' gX →
    IsBC σ Y Y' gY → IsBC σ Z Z' gZ → Hom.m h' ≫ gY = gX ≫ Hom.m h → Hom.m f' ≫ gZ = gX ≫ Hom.m f →
    (HeckeCorrespondence.Kills h' f' ↔ J ≤ RingHom.ker σ) := by
  obtain ⟨hfin, hfl, -⟩ := hh
  haveI := hfin
  haveI := hfl
  obtain ⟨K, _, _, k, hKf, hKp, hkX, hkh, univ⟩ := ker_aff h (zeroSec Y) (0 : Y.Pt (𝟙 _)).2
  have := Z.bundle.proper
  obtain ⟨JB, hJB⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq Z.f (k ≫ Hom.m f) (spm (algebraMap T K) ≫ zeroSec Z) (by
    rw [Category.assoc, Hom.over, hkX, Category.assoc, (0 : Z.Pt (𝟙 _)).2, Category.comp_id])
  haveI := hKf
  haveI := hKp
  obtain ⟨J, hJ⟩ := exists_ideal_baseChange_le_ker_iff (T := T) JB
  refine ⟨J, fun A _ σ X' Y' Z' gX gY gZ h' f' hX hY hZ eh ef => ?_⟩
  rw [kills_iff hX hY hZ eh ef k hkX hkh univ, ← hJ A σ]
  exact ⟨fun H A' _ β α hc => (hJB A' β).1 (H A' β α hc), fun H A' _ β α hc => (hJB A' β).2 (H A' β α hc)⟩
end MiddleDegreeVanishing.KillsKernelCriterion
namespace MiddleDegreeVanishing.HeckeCorrespondence
theorem killsKernelIsClosed_holds₂ : KillsKernelIsClosed := by
  intro T _ _ g X Y Z h f
  refine ⟨fun hh => KillsKernelCriterion.kill_part X Y Z h f hh, fun L N hL hN hL' hN' => ?_, fun x => AbelianSchemeClosedConditions.section_eq_zero_iff_le_ker X x⟩
  obtain ⟨hs⟩ := UnitaryShimuraModels.Hf.exists_homScheme X Z L hL hL' N hN hN'
  exact AbelianSchemeClosedConditions.exists_ideal_hom_eq_zero_iff_le_ker f hs
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
