import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.FiniteTypeTowerStage
open CategoryTheory ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Sh

section
variable {B B' M M' : Type} [CommRing B] [CommRing B'] {φ : B →+* B'} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M']

theorem ker_le_smul (surj : Function.Surjective φ) {f : M →ₛₗ[φ] M'} (U : PatchedBaseChange.Univ f) {v : M} (hv : f v = 0) :
    v ∈ RingHom.ker φ • (⊤ : Submodule B M) := by
  letI := φ.toAlgebra
  let g : M →ₛₗ[algebraMap B B'] TensorProduct B B' M := ⟨⟨(1 ⊗ₜ ·), TensorProduct.tmul_add _⟩, by simp⟩
  obtain ⟨g', hg'⟩ := U.lift g
  have h1 : (1 : B') ⊗ₜ[B] v = 0 := by
    have := hg' v
    rw [hv, map_zero] at this
    exact this.symm
  let ψ : B →ₐ[B] B' := Algebra.ofId B B'
  have hψ : Function.Surjective ψ := fun b => by obtain ⟨a, rfl⟩ := surj b; exact ⟨a, rfl⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective hψ
  have h2 := congrArg (fun t => TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker ψ)
    (TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl B M) t)) h1
  simp only [TensorProduct.congr_tmul, map_zero, LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_apply, map_one] at h2
  rw [← map_one (Ideal.Quotient.mk (RingHom.ker ψ)), TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
    Submodule.Quotient.mk_eq_zero] at h2
  have hk : RingHom.ker ψ = RingHom.ker φ := by ext a; rfl
  rwa [hk] at h2
end

theorem mem_smul_top_of_proj {B : Type} [CommRing B] {I : Ideal B} (fg : I.FG) {M : ModuleCat.{0} B} [Module.Projective B M] (Δ : M ⟶ M)
    (h : ∀ v, Δ.hom v ∈ I • (⊤ : Submodule B M)) : Δ ∈ I • (⊤ : Submodule B (M ⟶ M)) := by
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  let S : (Fin m → M) →ₗ[B] M := ∑ k, g k • (LinearMap.proj k : (Fin m → M) →ₗ[B] M)
  have hS : ∀ v, Δ.hom v ∈ LinearMap.range S := by
    intro v
    have hv := h v
    rw [← hg] at hv
    refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => add_mem hx hy)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hr
    refine ⟨fun k => c k • n, ?_⟩
    simp [S, Finset.sum_smul, smul_smul, mul_comm]
  obtain ⟨L, hL⟩ := Module.projective_lifting_property S.rangeRestrict (Δ.hom.codRestrict _ hS) S.surjective_rangeRestrict
  have hL' (v : M) : S (L v) = Δ.hom v := congrArg Subtype.val (LinearMap.congr_fun hL v)
  have e : Δ = ∑ k, g k • ModuleCat.ofHom (LinearMap.proj k ∘ₗ L) := by
    ext v
    rw [← hL' v]
    simp [S, ModuleCat.hom_sum]
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hg ▸ Submodule.subset_span ⟨k, rfl⟩) trivial

theorem rankAt_lift {B B' : Type} [CommRing B] [CommRing B'] {φ : B →+* B'} (surj : Function.Surjective φ) (fg : (RingHom.ker φ).FG)
    {top : ℤ} {κ : Type 1} {Y : ArtinAllFields.OperatorCalculus.Cx B} {Y' : ArtinAllFields.OperatorCalculus.Cx B'} {t : κ → (Y ⟶ Y)} {t' : κ → (Y' ⟶ Y')}
    (h : PatchedBaseChange.IsOver φ top Y Y' t t') (T : κ) (w : B) (j : ℤ) (r : ArtinAllFields.OperatorCalculus.RankAt (.id B') (φ w • t' T) j 0) :
    ArtinAllFields.OperatorCalculus.RankAt φ (w • t T) j 0 := by
  haveI : RingHomSurjective φ := ⟨surj⟩
  obtain ⟨⟨proj, -⟩, m, U, sq⟩ := h
  obtain ⟨h', hu, a', b', s', t'', e'⟩ := r
  have hk : RingHom.ker (RingHom.id B') = ⊥ := (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id
  rw [hk, Submodule.bot_smul, Submodule.mem_bot] at e'
  have st0 : s' ≫ t'' = 0 := by
    ext v
    have : s'.hom v = 0 := Subsingleton.elim _ _
    simp [this]
  rw [st0, sub_zero] at e'
  obtain ⟨hh, rfl⟩ := surj h'
  have msurj (n : ℤ) : Function.Surjective (m.f n) := fun v' =>
    (U n).mem (LinearMap.range (m.f n)) (fun v => LinearMap.mem_range_self _ v) v'
  letI inst : ∀ n, Module B (Y'.X n) := fun n => Module.compHom _ φ
  let mf (n : ℤ) : Y.X n →ₗ[B] Y'.X n :=
    { toFun := m.f n, map_add' := (m.f n).map_add, map_smul' := fun c v => (m.f n).map_smulₛₗ c v }
  let ga : Y.X j →ₗ[B] Y'.X (j - 1) :=
    { toFun := fun v => a'.hom (m.f j v), map_add' := fun x y => by simp, map_smul' := fun c v =>
        show a'.hom (m.f j (c • v)) = φ c • a'.hom (m.f j v) by rw [map_smulₛₗ, map_smul] }
  let gb : Y.X (j + 1) →ₗ[B] Y'.X j :=
    { toFun := fun v => b'.hom (m.f (j + 1) v), map_add' := fun x y => by simp, map_smul' := fun c v =>
        show b'.hom (m.f (j + 1) (c • v)) = φ c • b'.hom (m.f (j + 1) v) by rw [map_smulₛₗ, map_smul] }
  obtain ⟨a, ha⟩ := Module.projective_lifting_property (mf (j - 1)) ga (msurj _)
  obtain ⟨b, hb⟩ := Module.projective_lifting_property (mf j) gb (msurj _)
  have ha' (v : Y.X j) : m.f (j - 1) (a v) = a'.hom (m.f j v) := LinearMap.congr_fun ha v
  have hb' (v : Y.X (j + 1)) : m.f j (b v) = b'.hom (m.f (j + 1) v) := LinearMap.congr_fun hb v
  refine ⟨hh, hu, ModuleCat.ofHom a, ModuleCat.ofHom b, 0, 0, ?_⟩
  rw [Limits.comp_zero, sub_zero]
  haveI := proj j
  refine mem_smul_top_of_proj fg _ fun v => ker_le_smul surj (U j) ?_
  have E := congr(($e').hom (m.f j v))
  simp only [ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, HomologicalComplex.smul_f_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at E ⊢
  rw [map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, ← sq, ← m.d, ha', hb', ← m.d]
  exact E

end ArtinAllFieldsProofs.FiniteTypeTowerStage
