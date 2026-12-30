import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.GroupChains
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.FreeComplex
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.Koszul
noncomputable section
open CategoryTheory MonoidalCategory
namespace ArtinAllFields.Top
open HomotopyCayleyHamilton
variable {Λ Γ : Type} [CommRing Λ] [Group Γ] {P P' P'' : Rep.{0} Λ Γ} {k : ℕ}

theorem Null.zero : Null (0 : P ⟶ P') k := null_iff.2 ⟨0, 0, fun x => by
  rw [show cm (0 : P ⟶ P') k x = 0 by ext; rfl]; simp⟩
theorem Null.add {φ ψ : P ⟶ P'} (h : Null φ k) (h' : Null ψ k) : Null (φ + ψ) k := by
  obtain ⟨a, a', e⟩ := null_iff.1 h
  obtain ⟨b, b', e'⟩ := null_iff.1 h'
  refine null_iff.2 ⟨a + b, a' + b', fun x => ?_⟩
  rw [show cm (φ + ψ) k x = cm φ k x + cm ψ k x by ext; rfl, e, e']
  simp; abel
theorem Null.comp_right {φ : P ⟶ P'} (h : Null φ k) (ψ : P' ⟶ P'') : Null (φ ≫ ψ) k := by
  obtain ⟨a, a', e⟩ := null_iff.1 h
  exact null_iff.2 ⟨cm ψ _ ∘ₗ a, cm ψ _ ∘ₗ a', by simp [cm_comp, e, chainMap_groupBoundary]⟩
theorem Null.comp_left {ψ : P' ⟶ P''} (h : Null ψ k) (φ : P ⟶ P') : Null (φ ≫ ψ) k := by
  obtain ⟨a, a', e⟩ := null_iff.1 h
  exact null_iff.2 ⟨a ∘ₗ cm φ _, a' ∘ₗ cm φ _, by simp [cm_comp, e, chainMap_groupBoundary]⟩
theorem Null.whiskerRight {φ : P ⟶ P'} (h : Null φ k) (M : Type) [AddCommGroup M] [Module Λ M] :
    Null (φ ▷ Rep.trivial Λ Γ M) k := by
  obtain ⟨a, a', e⟩ := null_iff.1 h
  refine null_iff.2 ⟨(te P' M _).toLinearMap ∘ₗ a.rTensor M ∘ₗ (te P M _).symm.toLinearMap,
    (te P' M _).toLinearMap ∘ₗ a'.rTensor M ∘ₗ (te P M _).symm.toLinearMap, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := (te P M k).surjective x
  have e : cm φ k = a ∘ₗ dd P.ρ _ _ + dd P'.ρ _ _ ∘ₗ a' := LinearMap.ext e
  simp only [chainMap_tensorChains, dd_te_eq_te_rTensor, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, e, LinearMap.rTensor_add,
    LinearMap.rTensor_comp, LinearMap.add_apply, map_add]
theorem Null.homology {φ : P ⟶ P'} (h : Null φ k) : (groupHomology.functor Λ Γ k).map φ = 0 := homologyMap_eq_zero_of_isNullHomotopicInDegree h

theorem Small.exists_null [Finite Λ] [IsLocalRing Λ] [Module.Flat Λ P.V] {I : Ideal Λ} {T : End P} {g : ℕ} (h : Small I P T k g) :
    ∃ f, Distinguished I g f ∧ Null (Polynomial.aeval T f : End P) k := by
  have : Module.Free Λ P.V := free_of_flat
  have hK : Kills (dd P.ρ (k + 1) k) (dd P.ρ k (k - 1)) I (cmAlg P k T) := fun M _ _ _ hM => tensor_boundary (h.kills M hM)
  obtain ⟨ι, _, v, hg, hv⟩ := tensor_reps h.card (α := {x // dd P.ρ k (k - 1) x ∈ IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ _)})
    (fun x => x.1 ⊗ₜ 1) fun x => (tmul_one_eq_zero _ _).2 x.2
  obtain ⟨f, hf, a, a', e⟩ := hK.exists_polynomial_aeval_mem_nul (mem_chn_of_commutes (cm T _) (cm T _) (chainMap_groupBoundary T _ _) fun x => (chainMap_groupBoundary T _ _ x).symm) (groupBoundary_groupBoundary _ _ _ _)
    (fun i => (v i).1) hg fun x hx => by
      obtain ⟨i, y, e⟩ := hv ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (TensorProduct.comm Λ _ _).surjective y
      obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective Λ _ (IsLocalRing.ResidueField Λ) Ideal.Quotient.mk_surjective y
      refine ⟨i, y, (tmul_one_eq_zero _ _).1 ?_⟩
      rw [TensorProduct.sub_tmul, TensorProduct.sub_tmul]
      exact sub_eq_zero.2 e.symm
  rw [Polynomial.aeval_algHom_apply] at e
  exact ⟨f, hf, null_iff.2 ⟨a, a', LinearMap.congr_fun e⟩⟩

theorem null_pow_of_restrict {J V : Type} [Fintype J] [AddCommGroup V] [Module Λ V] [Module (AddMonoidAlgebra Λ (J → ℤ)) V]
    [IsScalarTower Λ (AddMonoidAlgebra Λ (J → ℤ)) V] [Module.Projective (AddMonoidAlgebra Λ (J → ℤ)) V]
    {ρ : Representation (AddMonoidAlgebra Λ (J → ℤ)) Γ V} {ρ' : Representation Λ Γ V} (hρ : ∀ γ v, ρ' γ v = ρ γ v)
    (φ : End (Rep.of ρ)) (φ' : End (Rep.of ρ')) (hφ : ∀ v : V, φ'.hom v = φ.hom v) (h : ∀ i ≤ Fintype.card J, Null φ' (k + i)) :
    Null (φ ^ 2 ^ Fintype.card J : End _) (k + Fintype.card J) := by
  classical
  have (n : ℕ) : Module.Projective (AddMonoidAlgebra Λ (J → ℤ)) ((Fin n → Γ) →₀ V) :=
    .of_equiv (finsuppLequivDFinsupp (AddMonoidAlgebra Λ (J → ℤ))).symm
  let n := k + Fintype.card J
  let q := (LinearMap.range (dd ρ (n + 1) n)).mkQ
  obtain ⟨l, hl, e⟩ := koszul (C := fun n => (Fin n → Γ) →₀ V) (dd ρ) (fun i => cmAlg _ i φ) (groupBoundary_groupBoundary ρ) (chainMap_groupBoundary φ) k (fun m h1 h2 => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨a, a', e⟩ := null_iff.1 (h i (by omega))
      refine ⟨a, a', fun x => ?_⟩
      rw [← groupBoundary_congr hρ, ← groupBoundary_congr hρ]
      refine Eq.trans ?_ (e x)
      exact Finsupp.ext fun g => (hφ (x g)).symm)
    Finset.univ n le_rfl le_rfl (q.restrictScalars Λ) (fun j _ x => q.map_smul _ x)
    (fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩) _ rfl
  simp only [← map_pow] at e
  obtain ⟨a, ha⟩ := exists_lift ⟨l.toAddHom, hl.map_smul⟩ q fun _ => Submodule.mkQ_surjective _ _
  obtain ⟨a', ha'⟩ := exists_lift (cm (φ ^ 2 ^ Fintype.card J : End _) n - a ∘ₗ dd ρ n (n - 1)) (dd ρ (n + 1) n) fun x =>
    LinearMap.mem_range.1 ((Submodule.Quotient.eq _).1 ((ha _).trans (e x)).symm)
  exact null_iff.2 ⟨a, a', fun x => sub_eq_iff_eq_add'.1 (ha' x).symm⟩
end ArtinAllFields.Top
