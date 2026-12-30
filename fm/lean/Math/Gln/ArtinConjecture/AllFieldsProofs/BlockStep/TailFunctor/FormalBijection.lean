import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

open CategoryTheory

variable (𝔒 : Type) [CommRing 𝔒]

section Formal
variable {𝔒}
variable {N N' : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] [AddCommGroup N'] [Module (DiscRing₂ 𝔒) N']

theorem lTensor_quot_mk (K : Ideal (DiscRing₂ 𝔒)) (g : N →ₗ[DiscRing₂ 𝔒] N') (n : N) :
    TensorProduct.quotTensorEquivQuotSMul N' K
      (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ K) g
        ((TensorProduct.quotTensorEquivQuotSMul N K).symm (Submodule.Quotient.mk n))) =
      Submodule.Quotient.mk (g n) := by
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk, LinearMap.lTensor_tmul,
    ← TensorProduct.quotTensorEquivQuotSMul_symm_mk, LinearEquiv.apply_symm_apply]

theorem mem_of_map_mem_of_injective {K : Ideal (DiscRing₂ 𝔒)} {g : N →ₗ[DiscRing₂ 𝔒] N'}
    (hg : Function.Injective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ K) g)) {n : N}
    (hn : g n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N')) : n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
  have h := lTensor_quot_mk K g n
  rw [(Submodule.Quotient.mk_eq_zero _).2 hn, LinearEquiv.map_eq_zero_iff] at h
  have h2 := hg (h.trans (map_zero _).symm)
  rw [LinearEquiv.map_eq_zero_iff] at h2
  exact (Submodule.Quotient.mk_eq_zero _).1 h2

theorem exists_sub_map_mem_of_surjective {K : Ideal (DiscRing₂ 𝔒)} {g : N →ₗ[DiscRing₂ 𝔒] N'}
    (hg : Function.Surjective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ K) g)) (n' : N') :
    ∃ n, n' - g n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N') := by
  obtain ⟨z, hz⟩ := hg ((TensorProduct.quotTensorEquivQuotSMul N' K).symm (Submodule.Quotient.mk n'))
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (TensorProduct.quotTensorEquivQuotSMul N K z)
  refine ⟨n, ?_⟩
  have h := lTensor_quot_mk K g n
  rw [hn, LinearEquiv.symm_apply_apply, hz, LinearEquiv.apply_symm_apply] at h
  exact (Submodule.Quotient.eq _).1 h

theorem mem_of_map_mem_of_le {L K : Ideal (DiscRing₂ 𝔒)} (hLK : L ≤ K) {g : N →ₗ[DiscRing₂ 𝔒] N'}
    (hg : Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ L) g)) {n : N}
    (hn : g n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N')) : n ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
  have key : ∀ y ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N'),
      ∃ p ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N), y - g p ∈ L • (⊤ : Submodule (DiscRing₂ 𝔒) N') := by
    intro y hy
    refine Submodule.smul_induction_on (p := fun y =>
      ∃ p ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) N), y - g p ∈ L • (⊤ : Submodule (DiscRing₂ 𝔒) N')) hy ?_ ?_
    · intro r hr n' _
      obtain ⟨p, hp⟩ := exists_sub_map_mem_of_surjective hg.2 n'
      refine ⟨r • p, mem_smul_of_mem hr p, ?_⟩
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ r hp
    · rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
      refine ⟨p + q, add_mem hp hq, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem hx hy
  obtain ⟨p, hp, h⟩ := key _ hn
  rw [← map_sub] at h
  have h2 := mem_smul_of_le hLK (mem_of_map_mem_of_injective hg.1 h)
  simpa using add_mem h2 hp

theorem levelLinearMap_bijective (a : ℕ) (g : N →ₗ[DiscRing₂ 𝔒] N')
    (hg : ∀ k : ℕ, Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ DiscRing₂.I 𝔒 ^ k) g)) :
    Function.Bijective (levelLinearMap a g) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext <| funext fun b => ?_, fun y => ?_⟩
  · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    have h : (levelLinearMap a g x).1 b = 0 := by rw [hx]; rfl
    rw [levelLinearMap_mk a g x b hm.symm, Submodule.Quotient.mk_eq_zero] at h
    rw [← hm]
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_of_map_mem_of_le (I_pow_le a b) (hg _) h)
  · have hpre : ∀ b, ∃ m : N, y.1 b = Submodule.Quotient.mk (g m) := by
      intro b
      obtain ⟨n', hn'⟩ := Submodule.Quotient.mk_surjective _ (y.1 b)
      obtain ⟨m, hm⟩ := exists_sub_map_mem_of_surjective (hg (a + b)).2 n'
      exact ⟨m, hn'.symm.trans ((Submodule.Quotient.eq _).2 (mem_smul_of_le (I_pow_le a b) hm))⟩
    choose m hm using hpre
    let x : C 𝔒 N a := ⟨fun b => Submodule.Quotient.mk (m b), fun b => by
      show πQ 𝔒 N a b (Submodule.Quotient.mk (m (b + 1))) = Submodule.Quotient.mk (m b)
      rw [πQ_mk, Submodule.Quotient.eq]
      refine mem_of_map_mem_of_le (I_pow_le a b) (hg _) ?_
      rw [map_sub, ← Submodule.Quotient.eq, ← hm b]
      have h := level_compat_succ y b
      rw [hm (b + 1), πQ_mk] at h
      exact h⟩
    exact ⟨x, Subtype.ext <| funext fun b => by rw [levelLinearMap_mk a g x b rfl, hm b]⟩

theorem tailFunctorMap_bijective (g : N →ₗ[DiscRing₂ 𝔒] N')
    (hg : ∀ k : ℕ, Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ DiscRing₂.I 𝔒 ^ k) g)) :
    Function.Bijective (Gmap g) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨a, x, rfl⟩ := exists_toDirectLimit_eq z
    rw [tailMap_of] at hz
    obtain ⟨j, hj, h⟩ := exists_transition_eq_zero_of_toDirectLimit_eq_zero hz
    rw [← levelLinearMap_transition hj g x] at h
    rw [← toDirectLimit_transition hj x, (injective_iff_map_eq_zero _).1 (levelLinearMap_bijective j g hg).1 _ h, map_zero]
  · obtain ⟨a, y, rfl⟩ := exists_toDirectLimit_eq z
    obtain ⟨x, hx⟩ := (levelLinearMap_bijective a g hg).2 y
    exact ⟨ofG 𝔒 N a x, by rw [tailMap_of, hx]⟩

end Formal

theorem G_formal (N N' : ModuleCat.{0} (DiscRing₂ 𝔒)) (f : N ⟶ N')
    (hf : ∀ k : ℕ, Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ DiscRing₂.I 𝔒 ^ k) (ModuleCat.Hom.hom f))) :
    IsIso ((TailFunctor 𝔒).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact tailFunctorMap_bijective f.hom hf

end ArtinAllFieldsProofs.AdicTailFunctor
