import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.BoundedAbove
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ComplexQuotientBaseChange
open CategoryTheory IsLocalRing ArtinAllFields.CyclicPatchedModules TensorProduct
open Ideal (span)

section alg
variable {B B' M : Type} [CommRing B] [CommRing B'] [Algebra B B'] [AddCommGroup M] [Module B M]

theorem tmul_surj (hf : Function.Surjective (algebraMap B B')) (y : B' ⊗[B] M) : ∃ m : M, (1 : B') ⊗ₜ[B] m = y := by
  induction y with
  | zero => exact ⟨0, by simp⟩
  | tmul b m =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a • m, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m + n, by rw [TensorProduct.tmul_add]⟩

theorem tmul_small {𝔟 : Ideal B} (ker : RingHom.ker (algebraMap B B') = 𝔟) {m : M} (h : m ∈ 𝔟 • (⊤ : Submodule B M)) :
    (1 : B') ⊗ₜ[B] m = 0 := by
  refine Submodule.smul_induction_on h (fun a ha x _ => ?_) fun x y hx hy => by rw [TensorProduct.tmul_add, hx, hy, add_zero]
  rw [← ker] at ha
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, RingHom.mem_ker.1 ha, zero_mul, TensorProduct.zero_tmul]

theorem tmul_eq_zero [Module.Free B M] {𝔟 : Ideal B} (ker : RingHom.ker (algebraMap B B') = 𝔟) (m : M) :
    (1 : B') ⊗ₜ[B] m = 0 ↔ m ∈ 𝔟 • (⊤ : Submodule B M) := by
  refine ⟨fun h => ?_, tmul_small ker⟩
  let b := Module.Free.chooseBasis B M
  have c : ∀ k, b.repr m k ∈ 𝔟 := fun k => by
    have := congrArg (fun y => (Algebra.TensorProduct.basis B' b).repr y k) h
    simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← ker]
    exact this
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (c k) trivial

end alg

variable {B B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') {P : Cx B} {j : ℤ}

def one (P : Cx B) (i : ℤ) (p : P.X i) : ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P).X i :=
  letI := f.toAlgebra
  (1 : B') ⊗ₜ[B] p

theorem one_surj (su : Function.Surjective f) {i : ℤ} (y : ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P).X i) : ∃ p, one f P i p = y :=
  letI := f.toAlgebra
  tmul_surj (M := P.X i) su y

theorem dif_one (i k : ℤ) (p : P.X i) : dif ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P) i k (one f P i p) = one f P k (dif P i k p) := rfl

theorem map_one' {Φ : P ⟶ P} (i : ℤ) (p : P.X i) : (((ArtinAllFields.OperatorCalculus.tens f).cx.map Φ).f i).hom (one f P i p) = one f P i ((Φ.f i).hom p) := rfl

theorem one_sub {i : ℤ} (p q : P.X i) : one f P i (p - q) = one f P i p - one f P i q :=
  letI := f.toAlgebra
  TensorProduct.tmul_sub (1 : B') p q

theorem one_add {i : ℤ} (p q : P.X i) : one f P i (p + q) = one f P i p + one f P i q :=
  letI := f.toAlgebra
  TensorProduct.tmul_add (1 : B') p q

theorem one_smul' {i : ℤ} (a : B) (p : P.X i) : f a • one f P i p = one f P i (a • p) := by
  let _ := f.toAlgebra
  change (algebraMap B B' a) • ((1 : B') ⊗ₜ[B] p) = (1 : B') ⊗ₜ[B] (a • p)
  rw [algebraMap_smul, TensorProduct.tmul_smul]

theorem one_eq_zero {𝔟 : Ideal B} (ker : RingHom.ker f = 𝔟) {i : ℤ} [Module.Free B (P.X i)] (p : P.X i) :
    one f P i p = 0 ↔ p ∈ 𝔟 • (⊤ : Submodule B (P.X i)) :=
  letI := f.toAlgebra
  tmul_eq_zero (M := P.X i) ker p

theorem isTermwiseFiniteFree_tens (ff : IsTermwiseFiniteFree P) : IsTermwiseFiniteFree ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P) := fun i => by
  let _ := f.toAlgebra
  obtain ⟨_, _⟩ := ff i
  exact ⟨inferInstanceAs (Module.Finite B' (B' ⊗[B] P.X i)), inferInstanceAs (Module.Free B' (B' ⊗[B] P.X i))⟩

theorem bd_tens (bd : ∀ i > j, Subsingleton (P.X i)) : ∀ i > j, Subsingleton (((ArtinAllFields.OperatorCalculus.tens f).cx.obj P).X i) := fun i h => by
  let _ := f.toAlgebra
  have := bd i h
  exact inferInstanceAs (Subsingleton (B' ⊗[B] P.X i))

theorem minimal_tens [IsLocalRing B] [IsLocalRing B'] (su : Function.Surjective f) (min : ArtinAllFields.OperatorCalculus.Minimal P) :
    ArtinAllFields.OperatorCalculus.Minimal ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P) := fun i k => by
  rintro _ ⟨y, rfl⟩
  obtain ⟨p, rfl⟩ := one_surj f su y
  have hp : dif P i k p ∈ maximalIdeal B • (⊤ : Submodule B (P.X k)) := min i k ⟨p, rfl⟩
  have e := map_maximalIdeal_of_surjective f su
  change dif ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P) i k (one f P i p) ∈ _
  rw [dif_one]
  refine Submodule.smul_induction_on hp (fun a ha x _ => ?_) fun x y hx hy => ?_
  · rw [← one_smul']
    exact Submodule.smul_mem_smul (e ▸ Ideal.mem_map_of_mem f ha) trivial
  · rw [one_add]
    exact add_mem hx hy

theorem hasVal_tens (su : Function.Surjective f) (bd : ∀ i > j, Subsingleton (P.X i)) {Φ : P ⟶ P} {φ : B} (v : HasVal ⊥ j Φ φ) :
    HasVal ⊥ j ((ArtinAllFields.OperatorCalculus.tens f).cx.map Φ) (f φ) := fun y _ => by
  obtain ⟨p, rfl⟩ := one_surj f su y
  obtain ⟨z, hz⟩ := (ArtinAllFields.CyclicPatchedModules.CommonCurve.mem_boundaries_bot_iff₃ (sub_add_cancel j 1)).1 (v p (Compression₂.all_cyc bd p))
  refine (ArtinAllFields.CyclicPatchedModules.CommonCurve.mem_boundaries_bot_iff₃ (P := (ArtinAllFields.OperatorCalculus.tens f).cx.obj P) (sub_add_cancel j 1)).2 ⟨one f P _ z, ?_⟩
  rw [dif_one, hz, one_sub, ← one_smul']
  rfl

variable {𝔟 𝔞 : Ideal B}

theorem isLine_tens (su : Function.Surjective f) (ker : RingHom.ker f = 𝔟) (le : 𝔟 ≤ 𝔞) (ff : IsTermwiseFiniteFree P)
    (bd : ∀ i > j, Subsingleton (P.X i)) (h : IsLine P 𝔟 j 𝔞) : IsLine ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P) ⊥ j (𝔞.map f) := by
  have bd' := bd_tens f bd
  have cy : ∀ i (p : P.X i), one f P i p ∈ cyc _ ⊥ i ↔ p ∈ cyc P 𝔟 i := fun i p => by
    rw [mem_cyc_iff rfl, mem_cyc_iff rfl, Submodule.bot_smul, Submodule.mem_bot, dif_one]
    have := (ff (i + 1)).2
    exact one_eq_zero f ker _
  have bo : ∀ i (p : P.X i), one f P i p ∈ boundary₂ _ ⊥ i ↔ p ∈ boundary₂ P 𝔟 i := fun i p => by
    rw [mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1), mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1), Submodule.bot_smul]
    have := (ff i).2
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨q, rfl⟩ := one_surj f su y
      refine ⟨q, (one_eq_zero f ker _).1 ?_⟩
      rw [one_sub, ← dif_one]
      exact (Submodule.mem_bot B').1 hy
    · rintro ⟨q, hq⟩
      refine ⟨one f P _ q, (Submodule.mem_bot B').2 ?_⟩
      rw [dif_one, ← one_sub]
      exact (one_eq_zero f ker _).2 hq
  obtain ⟨v, hv, gen, ann⟩ := h.gen
  refine ⟨⟨fun i l y _ => (bd' i l).elim y 0 ▸ zero_mem _, one f P j v, (cy j v).2 hv, fun y hy => ?_, fun b => ?_⟩, fun i l y hy => ?_⟩
  · obtain ⟨p, rfl⟩ := one_surj f su y
    obtain ⟨a, ha⟩ := gen p ((cy j p).1 hy)
    refine ⟨f a, ?_⟩
    rw [one_smul', ← one_sub]
    exact (bo j _).2 ha
  · obtain ⟨a, rfl⟩ := su b
    rw [one_smul', bo, ann, Ideal.mem_map_iff_of_surjective f su]
    refine ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨x, hx, e⟩ => ?_⟩
    have : a - x ∈ 𝔞 := le (ker ▸ RingHom.mem_ker.2 (by rw [map_sub, e, sub_self]))
    simpa using add_mem this hx
  · obtain ⟨p, rfl⟩ := one_surj f su y
    exact (bo i p).2 (h.below i l ((cy i p).1 hy))

theorem baseChange_map_act {Ω : Type*} (X : ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts B Ω) (e : Ω →₀ B) :
    (ArtinAllFields.OperatorCalculus.tens f).cx.map (X.act e) = (X.bc f).act (ArtinAllFields.EF.RankInduction₂.Ex.emap f e) := by
  unfold ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts.act ArtinAllFields.EF.RankInduction₂.Ex.emap
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun T c => c • (X.bc f).op T) (fun _ => zero_smul _ _),
    Finsupp.sum, Finsupp.sum, Functor.map_sum]
  exact Finset.sum_congr rfl fun T _ => ArtinAllFields.CyclicPatchedModules.cx_smul (ArtinAllFields.OperatorCalculus.tens f) _ _

end ArtinAllFieldsProofs.ComplexQuotientBaseChange
