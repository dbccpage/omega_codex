import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

open scoped ChangeOfRings


set_option backward.isDefEq.respectTransparency false
section ES
variable {W S : Type} [CommRing W] [CommRing S] (f : W →+* S)

theorem one_tmul_smul {M : ModuleCat.{0} W} (a : W) (m : M) :
    ((1 : S) ⊗ₜ[W,f] (a • m) : (ModuleCat.extendScalars f).obj M) =
      (f a • ((1 : S) ⊗ₜ[W,f] m : (ModuleCat.extendScalars f).obj M)) := by
  rw [ModuleCat.ExtendScalars.smul_tmul, mul_one, ← TensorProduct.smul_tmul]
  congr 1
  exact mul_one (f a)

theorem exists_one_tmul (hf : Function.Surjective f) {M : ModuleCat.{0} W} (y : (ModuleCat.extendScalars f).obj M) :
    ∃ m : M, ((1 : S) ⊗ₜ[W,f] m : (ModuleCat.extendScalars f).obj M) = y := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | tmul s m =>
    obtain ⟨a, rfl⟩ := hf s
    refine ⟨a • m, ?_⟩
    rw [one_tmul_smul, ModuleCat.ExtendScalars.smul_tmul, mul_one]
  | add y z hy hz =>
    obtain ⟨m, rfl⟩ := hy
    obtain ⟨n, rfl⟩ := hz
    exact ⟨m + n, TensorProduct.tmul_add _ _ _⟩

theorem one_tmul_add {M : ModuleCat.{0} W} (x y : M) :
    ((1 : S) ⊗ₜ[W,f] (x + y) : (ModuleCat.extendScalars f).obj M) =
      ((1 : S) ⊗ₜ[W,f] x : (ModuleCat.extendScalars f).obj M) + ((1 : S) ⊗ₜ[W,f] y : (ModuleCat.extendScalars f).obj M) :=
  TensorProduct.tmul_add _ _ _

theorem one_tmul_zero {M : ModuleCat.{0} W} :
    ((1 : S) ⊗ₜ[W,f] (0 : M) : (ModuleCat.extendScalars f).obj M) = 0 :=
  TensorProduct.tmul_zero _ _
end ES

section ES2
variable {W S : Type} [CommRing W] [CommRing S] (f : W →+* S)

theorem exists_lift_extendScalars (hf : Function.Surjective f) {M N : ModuleCat.{0} W} [Module.Free W M]
    (α : (ModuleCat.extendScalars f).obj M ⟶ (ModuleCat.extendScalars f).obj N) :
    ∃ ℓ : M ⟶ N, (ModuleCat.extendScalars f).map ℓ = α := by
  classical
  let b := Module.Free.chooseBasis W M
  have hn : ∀ β, ∃ n : N, ((1 : S) ⊗ₜ[W,f] n : (ModuleCat.extendScalars f).obj N) =
      α ((1 : S) ⊗ₜ[W,f] (b β : M)) := fun β => exists_one_tmul f hf _
  choose n hn using hn
  refine ⟨ModuleCat.ofHom (b.constr W n), ?_⟩
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  rw [ModuleCat.ExtendScalars.map_tmul]
  have hm : m ∈ Submodule.span W (Set.range b) := by rw [b.span_eq]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    change ((1 : S) ⊗ₜ[W,f] (b.constr W n (b β)) : (ModuleCat.extendScalars f).obj N) = _
    rw [Module.Basis.constr_basis, hn]
  | zero =>
    rw [map_zero, one_tmul_zero, one_tmul_zero, map_zero]
  | add x y _ _ hx hy =>
    rw [map_add, one_tmul_add, one_tmul_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, one_tmul_smul, one_tmul_smul, map_smul, hx]

theorem one_tmul_eq_zero_of_mem (J : Ideal W) {M : ModuleCat.{0} W} (m : M) (hm : m ∈ J • (⊤ : Submodule W M)) :
    ((1 : W ⧸ J) ⊗ₜ[W,Ideal.Quotient.mk J] m : (ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj M) = 0 := by
  refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) (fun x y hx hy => ?_)
  · rw [one_tmul_smul, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]
  · rw [one_tmul_add, hx, hy, add_zero]

theorem mem_of_one_tmul_eq_zero (J : Ideal W) {M : ModuleCat.{0} W} (m : M)
    (h : ((1 : W ⧸ J) ⊗ₜ[W,Ideal.Quotient.mk J] m : (ModuleCat.extendScalars (Ideal.Quotient.mk J)).obj M) = 0) :
    m ∈ J • (⊤ : Submodule W M) := by
  have h2 : (1 : W ⧸ J) ⊗ₜ[W] m = (0 : (W ⧸ J) ⊗[W] M) := h
  have h3 := congrArg (TensorProduct.quotTensorEquivQuotSMul M J) h2
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at h3
  exact (Submodule.Quotient.mk_eq_zero _).1 h3
end ES2

section Main
open HomologicalComplex

theorem homotopy_zero_of_eq_nullHomotopicMap {V : Type*} [Category* V] [Preadditive V]
    {K : ChainComplex V ℕ} (hom : ∀ i j, K.X i ⟶ K.X j) (h : 𝟙 K = Homotopy.nullHomotopicMap hom) :
    Nonempty (Homotopy (𝟙 K) 0) := by
  classical
  have e : Homotopy.nullHomotopicMap hom =
      Homotopy.nullHomotopicMap' (fun i j (_ : (ComplexShape.down ℕ).Rel j i) => hom i j) := by
    ext n
    simp only [Homotopy.nullHomotopicMap', Homotopy.nullHomotopicMap, dNext, prevD,
      AddMonoidHom.mk'_apply]
    congr 1
    · by_cases hr : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
      · rw [dif_pos hr]
      · rw [K.shape _ _ hr, zero_comp, zero_comp]
    · by_cases hr : (ComplexShape.down ℕ).Rel ((ComplexShape.down ℕ).prev n) n
      · rw [dif_pos hr]
      · rw [K.shape _ _ hr, comp_zero, comp_zero]
  exact ⟨(Homotopy.ofEq (h.trans e)).trans (Homotopy.nullHomotopy' _)⟩

theorem eq_nullHomotopicMap_of_homotopy {V : Type*} [Category* V] [Preadditive V]
    {K L : ChainComplex V ℕ} {φ ψ : K ⟶ L} (H : Homotopy φ ψ) :
    φ = Homotopy.nullHomotopicMap H.hom + ψ := by
  ext i
  rw [H.comm i]
  rfl

end Main

theorem contractible_red_of_residue {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    (I : Ideal W) (hI : I ≠ ⊥) (Z : ChainComplex (ModuleCat.{0} W) ℕ) [∀ i, Module.Free W (Z.X i)]
    (hZ : Nonempty (Homotopy (𝟙 ((extendScalarsChainComplex (IsLocalRing.residue W)).obj Z)) 0)) :
    Nonempty (Homotopy (𝟙 ((extendScalarsChainComplex (Ideal.Quotient.mk I)).obj Z)) 0) := by
  classical
  obtain ⟨Hk⟩ := hZ
  have hlift : ∀ i j, ∃ ℓ : Z.X i ⟶ Z.X j, (ModuleCat.extendScalars (IsLocalRing.residue W)).map ℓ = Hk.hom i j :=
    fun i j => exists_lift_extendScalars _ IsLocalRing.residue_surjective (Hk.hom i j)
  choose ℓ hℓ using hlift
  set E : Z ⟶ Z := 𝟙 Z - Homotopy.nullHomotopicMap ℓ with hEdef
  have hEk : (extendScalarsChainComplex (IsLocalRing.residue W)).map E = 0 := by
    have h1 := eq_nullHomotopicMap_of_homotopy Hk
    rw [add_zero] at h1
    rw [hEdef, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, Homotopy.map_nullHomotopicMap]
    simp_rw [hℓ]
    rw [← h1, sub_self]
  have hE1 : ∀ i (x : Z.X i), (E.f i) x ∈ (IsLocalRing.maximalIdeal W) • (⊤ : Submodule W (Z.X i)) := by
    intro i x
    have h2 : (ModuleCat.extendScalars (IsLocalRing.residue W)).map (E.f i) = 0 := by
      have := congrArg (fun φ => HomologicalComplex.Hom.f φ i) hEk
      exact this
    have h3 := congrArg (fun φ => φ ((1 : IsLocalRing.ResidueField W) ⊗ₜ[W,IsLocalRing.residue W] x)) h2
    simp only [ModuleCat.ExtendScalars.map_tmul] at h3
    exact mem_of_one_tmul_eq_zero (IsLocalRing.maximalIdeal W) _ h3
  let E' : End Z := E
  let P : ℕ → (Z ⟶ Z) := fun n => E' ^ n
  have hpow : ∀ n i (x : Z.X i), ((P n).f i) x ∈ (IsLocalRing.maximalIdeal W ^ n) • (⊤ : Submodule W (Z.X i)) := by
    intro n
    induction n with
    | zero => intro i x; simp
    | succ n ih =>
      intro i x
      change ((E' ^ (n + 1) : End Z).f i) x ∈ _
      rw [pow_succ E' n, End.mul_def, HomologicalComplex.comp_f, ModuleCat.comp_apply,
        pow_succ' (IsLocalRing.maximalIdeal W) n, Submodule.mul_smul]
      have hy := hE1 i x
      refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun y1 y2 h1 h2 => ?_)
      · rw [map_smul]
        exact Submodule.smul_mem_smul ha (ih i z)
      · rw [map_add]
        exact Submodule.add_mem _ h1 h2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  have hle : IsLocalRing.maximalIdeal W ^ a ≤ I := by
    rw [ha, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let F := extendScalarsChainComplex (Ideal.Quotient.mk I)
  let ε : End (F.obj Z) := F.map E
  have hεa : ε ^ a = 0 := by
    have : ε ^ a = F.map (E' ^ a) := (map_pow (F.mapEnd Z) E' a).symm
    rw [this]
    refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    rw [HomologicalComplex.zero_f]
    change ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map ((P a).f i)) _ = _
    rw [ModuleCat.ExtendScalars.map_tmul]
    exact one_tmul_eq_zero_of_mem I _ (Submodule.smul_mono_left hle (hpow a i x))
  let hb : ∀ i j, (F.obj Z).X i ⟶ (F.obj Z).X j := fun i j => (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map (ℓ i j)
  have hεN : ε = 𝟙 _ - Homotopy.nullHomotopicMap hb := by
    change F.map E = _
    rw [hEdef, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, Homotopy.map_nullHomotopicMap]
  let σ : End (F.obj Z) := ∑ j ∈ Finset.range a, ε ^ j
  have key : (1 - ε) * σ = 1 := by rw [mul_neg_geom_sum, hεa, sub_zero]
  have hN : (1 : End (F.obj Z)) - ε = Homotopy.nullHomotopicMap hb := by
    rw [hεN, End.one_def, sub_sub_cancel]
  rw [hN, End.mul_def, Homotopy.comp_nullHomotopicMap] at key
  exact homotopy_zero_of_eq_nullHomotopicMap _ key.symm

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
