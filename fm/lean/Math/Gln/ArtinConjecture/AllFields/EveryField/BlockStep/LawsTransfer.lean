import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.ProductOfStages.Laws
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.GradedMaps.SemilinearFunctor
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.MirrorMatrixIdentity.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules
variable {A A' ι I : Type} [CommRing A] [CommRing A'] {r p : ℕ} {g : ℤ} {own polar : Set ι} {b : ℤ → ℕ}

section
variable {Y : BoundarySequence A} (Φ : Maps r Y) (f : A →+* A') (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A') [G.Additive]

def Maps.map : Maps r (Y.map (Sh.onComplexes G)) :=
  ⟨functorGradedMap G Φ.aug, functorGradedMap G Φ.Θ, functorGradedMap G Φ.m, functorGradedMap G Φ.i₀, fun c => functorGradedMap G (Φ.capB c), fun c => functorGradedMap G (Φ.capW c), fun c => functorGradedMap G (Φ.capX c), f ∘ Φ.c⟩

variable {Φ f G} (lin : ∀ {M N : ModuleCat A} (a : A) (u : M ⟶ N), G.map (a • u) = f a • G.map u) {𝔟 : Ideal A} {𝔟' : Ideal A'} (le : 𝔟 ≤ 𝔟'.comap f)
  {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {B E : CyclicPatchedModules.Cx A}
include lin

theorem IsKos.map {t : Fin r → A} {φ : _ → Mat B E} (h : IsKos g t φ) : IsKos g (f ∘ t) fun J => functorGradedMap G (φ J) := by
  intro J i j e
  have := congrArg (ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.fh G) (h J i j e)
  rw [map_sum] at this
  simp only [← ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comm, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_apply]
  refine this.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorMap_smul₂ lin, map_mul, map_pow, map_neg, map_one]
  rfl

include le

theorem null_map {u : B ⟶ E} (h : Null 𝔟 0 (mat u)) : Null 𝔟' 0 (mat ((Sh.onComplexes G).map u)) := by
  rw [← ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat]
  exact ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.null_functorGradedMap lin le h

theorem Maps.Core.map (h : Φ.Core p 𝔟 g Z dZ op own) :
    (Φ.map f G).Core p 𝔟' g ((Sh.onComplexes G).map Z) (fun a => (Sh.onComplexes G).map (dZ a)) (fun ν => (op ν).map _) own := by
  have nm := @ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.null_functorGradedMap
  have im := @ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.inter_map
  constructor
  · refine ⟨by rw [← Functor.map_comp, h.split.1, Functor.map_zero], fun i => ?_⟩
    obtain ⟨u, v, h₁, h₂, h₃⟩ := h.split.2 i
    refine ⟨G.map u, G.map v, ?_, ?_, ?_⟩
    · exact ((G.map_comp _ _).symm.trans (congrArg G.map h₁)).trans (G.map_id _)
    · exact ((G.map_comp _ _).symm.trans (congrArg G.map h₂)).trans (G.map_id _)
    · refine Eq.trans ?_ ((congrArg G.map h₃).trans (G.map_id _))
      rw [G.map_add, G.map_comp, G.map_comp]; rfl
  · exact ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le h.augmentation_compatibility
  · exact ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le h.Theta_isChainMap
  · exact ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le h.m_isChainMap
  · exact ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le h.iZero_isChainMap
  · exact fun c => ⟨ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le (h.cap_isChainMap c).1, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le (h.cap_isChainMap c).2.1,
      ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le (h.cap_isChainMap c).2.2⟩
  · intro c
    have := nm lin le (h.cap_incl c)
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · intro c
    have := nm lin le (h.cap_proj c)
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · have := nm lin le h.Θ_incl
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · have := nm lin le h.proj_m
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · have := nm lin le h.i₀_Z
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · intro η hη
    have := nm lin le (h.mirror η hη)
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_word,
      ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sum, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_zsmul, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · intro b
    have := le (h.root b)
    simpa only [Maps.map, Function.comp_apply, Ideal.mem_comap, map_sub, map_pow, map_one] using this
  · intro ν
    have := im lin le (h.op_aug ν)
    rw [ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.complexFunctor_map_smul lin] at this
    exact this
  · exact fun ν c => im lin le (h.op_capB ν c)
  · intro ν hν
    have := im lin le (h.op_i₀ ν hν)
    rw [ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.complexFunctor_map_smul lin] at this
    exact this
  · exact fun ν hν c => im lin le (h.op_capX ν hν c)

theorem Maps.Laws.map {φ} (h : Φ.Laws p 𝔟 g Z dZ op own polar b φ) :
    (Φ.map f G).Laws p 𝔟' g ((Sh.onComplexes G).map Z) (fun a => (Sh.onComplexes G).map (dZ a)) (fun ν => (op ν).map _) own polar b fun J => functorGradedMap G (φ J) := by
  have nm := @ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.null_functorGradedMap
  have dies : ∀ k (u : Mat Y.B Y.E), Φ.VanishesOnCommonKernel 𝔟 g k u → (Φ.map f G).VanishesOnCommonKernel 𝔟' g k (functorGradedMap G u) := by
    rintro k u ⟨N, Θ', hN, hΘ, hu⟩
    refine ⟨functorGradedMap G N, functorGradedMap G Θ', ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le hN, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le hΘ, ?_⟩
    have := nm lin le hu
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  refine ⟨Maps.Core.map lin le h.toCore, fun c c' => ?_, fun J => ?_, fun ν hν => ?_, fun ν hν ν' hν' => ?_, fun ν hν => ?_, fun ν hν => ?_⟩
  · have := nm lin le (h.cap_comm c c')
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_units_zsmul, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp] using this
  · obtain ⟨u, hu⟩ := h.kos J
    refine ⟨Units.map f.toMonoidHom u, ?_⟩
    have := nm lin le hu
    simpa only [Maps.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_units_smul lin, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp,
      ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_word] using this
  · obtain ⟨k, hk, hn⟩ := h.ends ν hν
    refine ⟨fun η => functorGradedMap G (k η), fun η => ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le (hk η), ?_⟩
    have := nm lin le hn
    simpa only [Maps.map, BoundarySequence.SequenceOperator.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sum_fun, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp,
      ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_word, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
  · obtain ⟨k, hk, hn⟩ := h.pole ν hν ν' hν'
    refine ⟨fun η => functorGradedMap G (k η), fun η => ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.isCh_functorGradedMap lin le (hk η), ?_⟩
    have := nm lin le hn
    simpa only [Maps.map, BoundarySequence.SequenceOperator.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sub, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sum_fun, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp,
      ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_word, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat, Functor.map_comp] using this
  · have := dies _ _ (h.one ν hν)
    simpa only [Maps.map, BoundarySequence.SequenceOperator.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_sum, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat,
      ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_smul] using this
  · have := dies _ _ (h.two ν hν)
    simpa only [Maps.map, BoundarySequence.SequenceOperator.map, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_comp, ArtinAllFieldsProofs.GradedMapsSemilinearFunctor.functorGradedMap_mat] using this
end

section
open ArtinAllFields.OperatorCalculus (piMap piMod)
variable {R : I → Type} [∀ i, CommRing (R i)] {B E : ∀ i, CyclicPatchedModules.Cx (R i)}

def piMat (u : ∀ i, Mat (B i) (E i)) : Mat (ArtinAllFields.OperatorCalculus.pi B) (ArtinAllFields.OperatorCalculus.pi E) := fun j k =>
  (piMod.map (X := fun i => (B i).X j) (Y := fun i => (E i).X k) fun i => ModuleCat.ofHom (u i j k)).hom

abbrev BoundarySequence.pi (Y : ∀ i, BoundarySequence (R i)) : BoundarySequence (∀ i, R i) := ⟨ArtinAllFields.OperatorCalculus.pi fun i => (Y i).E, _, _, _, piMap fun i => (Y i).incl, piMap fun i => (Y i).proj⟩

variable {Y : ∀ i, BoundarySequence (R i)}

def BoundarySequence.SequenceOperator.pi (f : ∀ i, (Y i).SequenceOperator) : (BoundarySequence.pi Y).SequenceOperator := ⟨piMap fun i => (f i).E, piMap fun i => (f i).B, piMap fun i => (f i).W, piMap fun i => (f i).X,
  congrArg piMap (funext fun i => (f i).incl), congrArg piMap (funext fun i => (f i).proj)⟩

theorem IsKos.pi {t : Fin r → ∀ i, R i} {φ : ∀ i, _ → Mat (B i) (E i)} (h : ∀ i, IsKos g (t · i) (φ i)) : IsKos g t fun J => piMat (φ · J) :=
  ArtinAllFieldsProofs.StageProductLaws.isKos h

variable {σ : Type} [Finite σ] {c : σ → ∀ i, R i} {Z : ∀ i, (Y i).E ⟶ (Y i).E} {dZ : Fin (r + 1) → ∀ i, (Y i).E ⟶ (Y i).E} {op : ι → ∀ i, (Y i).SequenceOperator}
  (sp : ∀ i, IsSplit (Y i).incl (Y i).proj)
include sp

theorem core_pi (h : ∀ i, (∀ a, c a i ≠ 1) → ∃ Φ : Maps r (Y i), Φ.Core p (.span (.range (c · i))) g (Z i) (dZ · i) (op · i) own) :
    ∃ Φ : Maps r (.pi Y), Φ.Core p (.span (.range c)) g (piMap Z) (fun a => piMap (dZ a)) (fun ν => .pi (op ν)) own :=
  ArtinAllFieldsProofs.StageProductLaws.core_exists sp h

theorem laws_pi {φ : ∀ i, _ → Mat (Y i).B (Y i).E}
    (h : ∀ i, (∀ a, c a i ≠ 1) → ∃ Φ : Maps r (Y i), Φ.Laws p (.span (.range (c · i))) g (Z i) (dZ · i) (op · i) own polar b (φ i)) :
    ∃ Φ : Maps r (.pi Y), Φ.Laws p (.span (.range c)) g (piMap Z) (fun a => piMap (dZ a)) (fun ν => .pi (op ν)) own polar b fun J => piMat (φ · J) :=
  ArtinAllFieldsProofs.StageProductLaws.laws_exists sp h
end

theorem Maps.Core.matrices {Y : BoundarySequence A} {Φ : Maps r Y} {Z dZ} {op : ι → Y.SequenceOperator} (core : Φ.Core p ⊥ g Z dZ op .univ) (hp : 1 < p) {h : ℕ}
    (e : DirectSum ℤ (fun i => cyc Y.E ⊥ i) →ₗ[A] Fin h → A) (su : Function.Surjective e) (ker : ∀ v, e v = 0 ↔ ∀ i, (v i).1 ∈ boundary₂ Y.E ⊥ i)
    (m : (Y.E ⟶ Y.E) → Matrix (Fin h) (Fin h) A) (hm : ∀ (u : Y.E ⟶ Y.E) (v w : DirectSum ℤ fun i => cyc Y.E ⊥ i), (∀ i, (w i).1 = (u.f i).hom (v i).1) → e w = (m u).mulVec (e v))
    (c : Fin (r + 1) → A) : ∃ a b : List ι → Matrix (Fin h) (Fin h) A, ∀ x y, p - 1 ∣ x.length →
      ((∑ k, c k • m (dZ k)) * (x.map fun ν => m (op ν).E).prod + m Z * a x) * (y.map fun ν => m (op ν).E).prod * m Z = m Z * (x.map fun ν => m (op ν).E).prod * b y :=
  ArtinAllFieldsProofs.MirrorMatrixIdentity.matrices core hp (fun η hη => comp_assoc (n := -g - r) (m := r) (k := -g) (word Φ.capW η) Φ.m Φ.Θ (by omega) ▸ core.mirror η hη) e su ker m hm c

end ArtinAllFields.EF.BlockStep₂
