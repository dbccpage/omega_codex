import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.DerivationStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullFreeOfMaximalDepth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.KrullDepthEqDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullAssociatedPrimeBound
set_option autoImplicit false
noncomputable section
open RingTheory RingTheory.Sequence IsLocalRing
namespace ArtinGaloisProofs.RegularSequenceSyzygy

variable {B : Type} [CommRing B]

lemma isWeaklyRegular_flat {N : Type} [AddCommGroup N] [Module B N] [Module.Flat B N] {rs : List B}
    (h : IsWeaklyRegular B rs) : IsWeaklyRegular N rs :=
  ((TensorProduct.lid B N).isWeaklyRegular_congr rs).mp (h.isWeaklyRegular_rTensor (M₂ := N))

lemma step {N₁ N₂ N₃ : Type} [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂]
    [AddCommGroup N₃] [Module B N₃] (f : N₁ →ₗ[B] N₂) (g : N₂ →ₗ[B] N₃) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) {rs : List B} {y : B}
    (h₃ : IsWeaklyRegular N₃ rs) (h₂ : IsWeaklyRegular N₂ (rs ++ [y])) (h₁ : IsWeaklyRegular N₁ rs) :
    IsWeaklyRegular N₁ (rs ++ [y]) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h₂ ⊢
  refine ⟨h₁, ?_⟩
  have h0 : Function.Exact (0 : PUnit.{1} →ₗ[B] N₁) f := fun x => by
    simp [map_eq_zero_iff f hf, eq_comm]
  have h := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last h0 hfg hg h₃
  refine h₂.2.of_injective (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (Ideal.ofList rs) f))
    ((injective_iff_map_eq_zero _).mpr fun x hx => ?_)
  obtain ⟨z, rfl⟩ := (h x).mp hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp

lemma take_regular (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)]
    (F : ℕ → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module B (F i)] [∀ i, Module.Free B (F i)]
    (p : ∀ i, F i →ₗ[B] M i) (q : ∀ i, M (i + 1) →ₗ[B] F i) (hp : ∀ i, Function.Surjective (p i))
    (hq : ∀ i, Function.Injective (q i)) (hpq : ∀ i, Function.Exact (q i) (p i))
    {s : List B} (hs : IsWeaklyRegular B s) :
    ∀ k, k ≤ s.length → ∀ i, k ≤ i → IsWeaklyRegular (M i) (s.take k) := by
  intro k
  induction k with
  | zero => exact fun _ i _ => by simp [IsWeaklyRegular.nil B (M i)]
  | succ k ih =>
    intro hk i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hF : IsWeaklyRegular B (s.take (k + 1)) :=
      ((isWeaklyRegular_append_iff B _ (s.drop (k + 1))).mp
        (by rw [List.take_append_drop]; exact hs)).1
    rw [List.take_succ_eq_append_getElem (by omega)] at hF ⊢
    exact step (q i) (p i) (hq i) (hpq i) (hp i) (ih (by omega) i (by omega))
      (isWeaklyRegular_flat hF) (ih (by omega) (i + 1) (by omega))

lemma exists_seq (B : Type) [CommRing B] [IsRegularLocalRing B] :
    ∃ d : ℕ, ringKrullDim B = (d : ℕ∞) ∧ ∃ s : List B,
      IsWeaklyRegular B s ∧ (∀ r ∈ s, r ∈ maximalIdeal B) ∧ d ≤ s.length := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim B = (d : ℕ∞) :=
    ⟨_, ((IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance).symm⟩
  refine ⟨d, hd, ?_⟩
  have hdep : Module.depth B B = d :=
    WithBot.coe_injective ((IsRegularLocalRing.depth_self_eq_ringKrullDim B).trans hd)
  by_contra hne
  push Not at hne
  have h0 : 0 < d := by simpa using hne [] (IsWeaklyRegular.nil B B) (by simp)
  have : (d : ℕ∞) ≤ ((d - 1 : ℕ) : ℕ∞) := by
    rw [← hdep, Module.depth]
    refine sSup_le ?_
    rintro _ ⟨s, hs, hs', rfl⟩
    have := hne s hs hs'
    exact ENat.natCast_le_natCast.mpr (by omega)
  have := ENat.natCast_le_natCast.mp this
  omega

end ArtinGaloisProofs.RegularSequenceSyzygy

namespace ArtinGalois.FA
open ArtinGaloisProofs.RegularSequenceSyzygy

theorem regularLocalSyzygyFree_holds : ArtinGalois.FA.RegularLocalSyzygyFree := by
  intro B _ _
  obtain ⟨d, hd, s, hs, hsm, hlen⟩ := exists_seq B
  refine ⟨d, ?_⟩
  intro M _ _ _ F _ _ _ _ p q hp hq hpq
  rcases subsingleton_or_nontrivial (M d) with hM | hM
  · infer_instance
  have hr := take_regular M F p q hp hq hpq hs d hlen d le_rfl
  apply Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP⟩ := associatedPrimes.nonempty B (M d)
    have : P.IsPrime := hP.isPrime
    exact (Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes (M d) hP).trans
      (ringKrullDim_quotient_le P)
  rw [hd]
  refine WithBot.coe_le_coe.mpr (le_sSup ⟨s.take d, hr, fun r h => hsm r (List.mem_of_mem_take h), ?_⟩)
  simp [List.length_take, hlen]

end ArtinGalois.FA
