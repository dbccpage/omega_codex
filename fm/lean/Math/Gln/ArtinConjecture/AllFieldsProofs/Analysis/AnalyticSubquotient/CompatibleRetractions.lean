import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped TensorProduct
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubAlgRet

theorem exists_lift_of_free {Λ W P Q : Type*} [CommRing Λ] [AddCommGroup W] [Module Λ W] [AddCommGroup P] [Module Λ P]
    [AddCommGroup Q] [Module Λ Q] (I : Ideal Λ) [Module.Free (Λ ⧸ I) ((Λ ⧸ I) ⊗[Λ] W)]
    (p : P →ₗ[Λ] Q) (hp : Function.Surjective p) (hP : ∀ a ∈ I, ∀ x : P, a • x = 0) (f : W →ₗ[Λ] Q) :
    ∃ g : W →ₗ[Λ] P, p ∘ₗ g = f := by
  let b := Module.Free.chooseBasis (Λ ⧸ I) ((Λ ⧸ I) ⊗[Λ] W)
  let f₀ : (Λ ⧸ I) ⊗[Λ] W →ₗ[Λ] Q :=
    TensorProduct.lift (Submodule.liftQ I (LinearMap.toSpanSingleton Λ (W →ₗ[Λ] Q) f) fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      ext x
      obtain ⟨y, hy⟩ := hp (f x)
      rw [LinearMap.smul_apply, ← hy, ← map_smul, hP a ha, map_zero, LinearMap.zero_apply])
  choose q hq using fun i => hp (f₀ (b i))
  let G : (Λ ⧸ I) ⊗[Λ] W →ₗ[Λ] P :=
    (Finsupp.lsum Λ fun i => Submodule.liftQ I (LinearMap.toSpanSingleton Λ P (q i)) fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hP a ha]) ∘ₗ b.repr.toLinearMap.restrictScalars Λ
  have hG : p ∘ₗ G = f₀ := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨l, rfl⟩ := b.repr.symm.surjective t
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have e : b.repr.symm (Finsupp.single i (Ideal.Quotient.mk I c)) = c • b i := by
        rw [Module.Basis.repr_symm_single, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      have e' : G (b i) = q i := by
        simp only [G, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
          Module.Basis.repr_self, Finsupp.lsum_single]
        exact one_smul Λ (q i)
      rw [e, LinearMap.comp_apply, map_smul, map_smul, map_smul, e', hq]
  refine ⟨G ∘ₗ TensorProduct.mk Λ (Λ ⧸ I) W (Submodule.Quotient.mk 1), ?_⟩
  rw [← LinearMap.comp_assoc, hG]
  refine LinearMap.ext fun x => ?_
  exact one_smul Λ (f x)

theorem exists_map_eq {Λ W P : Type*} [CommRing Λ] [AddCommGroup W] [Module Λ W] [AddCommGroup P] [Module Λ P]
    (I : Ideal Λ) [I.IsMaximal] {w : W} (h : w ∉ I • (⊤ : Submodule Λ W)) (e : P) (he : ∀ a ∈ I, a • e = 0) :
    ∃ g : W →ₗ[Λ] P, g w = e := by
  let := Ideal.Quotient.field I
  have hv : (Submodule.Quotient.mk w : W ⧸ I • (⊤ : Submodule Λ W)) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (Λ ⧸ I) hv
  refine ⟨Submodule.liftQ I (LinearMap.toSpanSingleton Λ P e) (fun a ha => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, he a ha]) ∘ₗ
    ((φ (Submodule.Quotient.mk w))⁻¹ • φ).restrictScalars Λ ∘ₗ (I • (⊤ : Submodule Λ W)).mkQ, ?_⟩
  have h1 : (φ (Submodule.Quotient.mk w))⁻¹ * φ (Submodule.Quotient.mk w) = Submodule.Quotient.mk (1 : Λ) :=
    inv_mul_cancel₀ hφ
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h1]
  exact one_smul Λ e

theorem isNilpotent_maximalIdeal_quotient {Λ : Type*} [CommRing Λ] [IsLocalRing Λ] (n : ℕ)
    [IsLocalRing (Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1))] :
    IsNilpotent (IsLocalRing.maximalIdeal (Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1))) := by
  have hm : IsLocalRing.maximalIdeal (Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1)) ≤
      (IsLocalRing.maximalIdeal Λ).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Λ ^ (n + 1))) := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ (by_contra fun hy =>
      (IsLocalRing.mem_maximalIdeal _).1 hx ((IsLocalRing.notMem_maximalIdeal.1 hy).map _))
  refine ⟨n + 1, le_bot_iff.1 ((Ideal.pow_right_mono hm _).trans ?_)⟩
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

theorem exists_compatible {Λ W : Type*} [CommRing Λ] [IsLocalRing Λ] [AddCommGroup W] [Module Λ W]
    (hfree : ∀ n : ℕ, Module.Free (Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1)) ((Λ ⧸ IsLocalRing.maximalIdeal Λ ^ (n + 1)) ⊗[Λ] W))
    {w : W} (h : w ∉ IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ W)) :
    ∃ r : ∀ n : ℕ, W →ₗ[Λ] Λ ⧸ (IsLocalRing.maximalIdeal Λ ^ n • ⊤ : Submodule Λ Λ),
      (∀ n, r n w = Submodule.Quotient.mk 1) ∧
      ∀ {m n : ℕ} (hle : m ≤ n), AdicCompletion.transitionMap (IsLocalRing.maximalIdeal Λ) Λ hle ∘ₗ r n = r m := by
  set 𝔪 := IsLocalRing.maximalIdeal Λ
  have kill : ∀ (n : ℕ) (a : Λ), a ∈ 𝔪 ^ n → ∀ x : Λ ⧸ (𝔪 ^ n • ⊤ : Submodule Λ Λ), a • x = 0 := by
    intro n a ha x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul ha trivial
  have step : ∀ (n : ℕ) (f : {f : W →ₗ[Λ] Λ ⧸ (𝔪 ^ n • ⊤ : Submodule Λ Λ) // f w = Submodule.Quotient.mk 1}),
      ∃ g : {g : W →ₗ[Λ] Λ ⧸ (𝔪 ^ (n + 1) • ⊤ : Submodule Λ Λ) // g w = Submodule.Quotient.mk 1},
        AdicCompletion.transitionMap 𝔪 Λ n.le_succ ∘ₗ g.1 = f.1 := by
    rintro (_ | n) ⟨f, hf⟩
    · obtain ⟨g, hg⟩ := exists_map_eq 𝔪 h (Submodule.Quotient.mk 1 : Λ ⧸ (𝔪 ^ (0 + 1) • ⊤ : Submodule Λ Λ))
        (fun a ha => kill _ a (by simpa using ha) _)
      refine ⟨⟨g, hg⟩, LinearMap.ext fun x => ?_⟩
      have : Subsingleton (Λ ⧸ (𝔪 ^ 0 • ⊤ : Submodule Λ Λ)) :=
        Submodule.Quotient.subsingleton_iff.2 (by simp)
      exact Subsingleton.elim _ _
    · have := hfree (n + 1)
      have hsurj : Function.Surjective (AdicCompletion.transitionMap 𝔪 Λ (n + 1).le_succ) := fun y => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨Submodule.Quotient.mk y, rfl⟩
      obtain ⟨g, hg⟩ := exists_lift_of_free (𝔪 ^ (n + 1 + 1)) _ hsurj (kill _) f
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (g w)
      have hu1 : u - 1 ∈ 𝔪 ^ (n + 1) := by
        have h2 := LinearMap.congr_fun hg w
        rw [LinearMap.comp_apply, ← hu, hf] at h2
        have h3 : (Submodule.Quotient.mk u : Λ ⧸ (𝔪 ^ (n + 1) • ⊤ : Submodule Λ Λ)) = Submodule.Quotient.mk 1 := h2
        simpa using (Submodule.Quotient.eq _).1 h3
      have hunit : IsUnit u := by
        refine IsLocalRing.notMem_maximalIdeal.1 fun hm => ?_
        refine (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
        have h4 := 𝔪.sub_mem hm (Ideal.pow_le_self n.succ_ne_zero hu1)
        rwa [sub_sub_cancel] at h4
      obtain ⟨v, rfl⟩ := hunit
      refine ⟨⟨(↑v⁻¹ : Λ) • g, ?_⟩, ?_⟩
      · rw [LinearMap.smul_apply, ← hu, ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk v.inv_mul
      · refine LinearMap.ext fun x => ?_
        rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, ← LinearMap.comp_apply, hg]
        have h5 := kill _ _ hu1 (f x)
        rw [sub_smul, one_smul, sub_eq_zero] at h5
        nth_rewrite 1 [← h5]
        rw [← mul_smul, Units.inv_mul, one_smul]
  choose s hs using step
  let zero' : {f : W →ₗ[Λ] Λ ⧸ (𝔪 ^ 0 • ⊤ : Submodule Λ Λ) // f w = Submodule.Quotient.mk 1} :=
    ⟨0, by
      have : Subsingleton (Λ ⧸ (𝔪 ^ 0 • ⊤ : Submodule Λ Λ)) := Submodule.Quotient.subsingleton_iff.2 (by simp)
      exact Subsingleton.elim _ _⟩
  let r : ∀ n, {f : W →ₗ[Λ] Λ ⧸ (𝔪 ^ n • ⊤ : Submodule Λ Λ) // f w = Submodule.Quotient.mk 1} :=
    fun n => Nat.rec zero' (fun k f => s k f) n
  refine ⟨fun n => (r n).1, fun n => (r n).2, fun {m n} hle => ?_⟩
  induction n, hle using Nat.le_induction with
  | base =>
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ ((r m).1 x)
    rw [← hy]
    rfl
  | succ n hle ih =>
    have comp : AdicCompletion.transitionMap 𝔪 Λ (hle.trans n.le_succ) =
        AdicCompletion.transitionMap 𝔪 Λ hle ∘ₗ AdicCompletion.transitionMap 𝔪 Λ n.le_succ := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rfl
    rw [comp, LinearMap.comp_assoc]
    rw [show AdicCompletion.transitionMap 𝔪 Λ n.le_succ ∘ₗ (r (n + 1)).1 = (r n).1 from hs n (r n), ih]

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubAlgRet
