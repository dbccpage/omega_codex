import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleDual.LowestWeightVector
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Matrix ArtinGalois.Fam Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {a : Fin n → ℤ} (W : WeylData K n a)

theorem weylModuleDim_pos : 0 < dW W :=
  Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨W.v, W.vS⟩, fun h => W.ne (congrArg Subtype.val h)⟩

def weylModuleCoordMap : (Fin (dW W) → K) →ₗ[K] TensorPowerDetModel K n W.m := W.S.subtype ∘ₗ (βW W).equivFun.symm.toLinearMap

theorem weylModuleCoordMap_injective : Function.Injective (weylModuleCoordMap W) :=
  Subtype.val_injective.comp (βW W).equivFun.symm.injective

theorem weylModuleCoordMap_mem (u : Fin (dW W) → K) : weylModuleCoordMap W u ∈ W.S := ((βW W).equivFun.symm u).2

theorem tensorPowerDetRep_weylModuleCoordMap (h : GL (Fin n) K) (u : Fin (dW W) → K) :
    tensorPowerDetRep K n W.m W.k h (weylModuleCoordMap W u) = weylModuleCoordMap W (WeylModuleMatrix W h *ᵥ u) := by
  have hb : ∀ j, tensorPowerDetRep K n W.m W.k h (βW W j) = ∑ i, WeylModuleMatrix W h i j • ((βW W i : W.S) : TensorPowerDetModel K n W.m) := by
    intro j
    have hs := W.stab h _ (βW W j).2
    have e2 := congrArg Subtype.val ((βW W).sum_repr ⟨_, hs⟩)
    rw [Submodule.coe_sum] at e2
    simp only [Submodule.coe_smul] at e2
    rw [← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hl := link W h i j hs
    simp only [WeylData.ξ] at hl
    rw [hl]
  simp only [weylModuleCoordMap, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
    Submodule.subtype_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, hb, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem weylModule_invariant_submodule_eq_bot_or_top (U : Submodule K (Fin (dW W) → K)) (hU : ∀ h : GL (Fin n) K, ∀ u ∈ U, WeylModuleMatrix W h *ᵥ u ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let S' := U.map (weylModuleCoordMap W)
  have hle : S' ≤ W.S := by
    rintro _ ⟨u, _, rfl⟩
    exact weylModuleCoordMap_mem W u
  have hinv : ∀ g, ∀ x ∈ S', tensorPowerDetRep K n W.m W.k g x ∈ S' := by
    rintro g _ ⟨u, hu, rfl⟩
    rw [tensorPowerDetRep_weylModuleCoordMap]
    exact ⟨_, hU g u hu, rfl⟩
  rcases W.irr S' hle hinv with h | h
  · left
    rw [eq_bot_iff]
    intro u hu
    have : weylModuleCoordMap W u ∈ S' := ⟨u, hu, rfl⟩
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact weylModuleCoordMap_injective W (by rw [this, map_zero])
  · right
    rw [eq_top_iff]
    intro u _
    have : weylModuleCoordMap W u ∈ S' := by rw [h]; exact weylModuleCoordMap_mem W u
    obtain ⟨u', hu', he⟩ := this
    rw [← weylModuleCoordMap_injective W he]
    exact hu'

def Alg : Subalgebra K (Module.End K (Fin (dW W) → K)) :=
  Algebra.adjoin K (Set.range fun h : GL (Fin n) K => Matrix.toLin' (WeylModuleMatrix W h))

theorem burnside [IsAlgClosed K] : Alg W = ⊤ := by
  set A := Alg W
  have : Nonempty (Fin (dW W)) := ⟨⟨0, weylModuleDim_pos W⟩⟩
  have hsmul : ∀ (t : K) (v : Fin (dW W) → K), (algebraMap K A t) • v = t • v := fun t v => by
    change algebraMap K (Module.End K (Fin (dW W) → K)) t v = t • v
    rw [Module.algebraMap_end_apply]
  have hact : ∀ (x : A) (v : Fin (dW W) → K), x • v = (x : Module.End K _) v := fun x v => rfl
  have hirr : ∀ U : Submodule A (Fin (dW W) → K), U = ⊥ ∨ U = ⊤ := by
    intro U
    let UK : Submodule K (Fin (dW W) → K) :=
      { carrier := U, add_mem' := U.add_mem, zero_mem' := U.zero_mem,
        smul_mem' := fun t v hv => by rw [← hsmul]; exact U.smul_mem _ hv }
    have hUK : ∀ h : GL (Fin n) K, ∀ u ∈ UK, WeylModuleMatrix W h *ᵥ u ∈ UK := by
      intro h u hu
      have hm : Matrix.toLin' (WeylModuleMatrix W h) ∈ A := Algebra.subset_adjoin ⟨h, rfl⟩
      have := U.smul_mem ⟨_, hm⟩ hu
      rw [hact] at this
      have h2 : WeylModuleMatrix W h *ᵥ u ∈ U := by simpa [Matrix.toLin'_apply] using this
      exact h2
    rcases weylModule_invariant_submodule_eq_bot_or_top W UK hUK with h | h
    · left
      rw [eq_bot_iff]
      intro v hv
      have : v ∈ UK := hv
      rw [h, Submodule.mem_bot] at this
      rw [Submodule.mem_bot]
      exact this
    · right
      rw [eq_top_iff]
      intro v _
      have : v ∈ UK := by rw [h]; trivial
      exact this
  haveI : Nontrivial (Submodule A (Fin (dW W) → K)) := (Submodule.nontrivial_iff A).2 inferInstance
  haveI : IsSimpleModule A (Fin (dW W) → K) := { eq_bot_or_eq_top := hirr }
  have schur : ∀ f : Module.End A (Fin (dW W) → K), ∃ μ : K, ∀ v, f v = μ • v := by
    intro f
    let fK : Module.End K (Fin (dW W) → K) :=
      { toFun := f, map_add' := f.map_add, map_smul' := fun t v => by
          simp only [RingHom.id_apply]
          rw [← hsmul, f.map_smul, hsmul] }
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fK
    obtain ⟨v0, hv0⟩ := hμ.exists_hasEigenvector
    let U : Submodule A (Fin (dW W) → K) :=
      { carrier := {v | f v = μ • v}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at *
          rw [map_add, hx, hy, smul_add]
        zero_mem' := by simp
        smul_mem' := fun x v hv => by
          simp only [Set.mem_ofPred_eq] at *
          rw [f.map_smul, hv, hact, hact, map_smul] }
    have hv0U : v0 ∈ U := hv0.apply_eq_smul
    rcases hirr U with h | h
    · exact absurd ((Submodule.mem_bot A).1 (h ▸ hv0U)) hv0.2
    · exact ⟨μ, fun v => by
        have : v ∈ U := h ▸ Submodule.mem_top
        exact this⟩
  rw [eq_top_iff]
  intro ψ _
  let F : Module.End (Module.End A (Fin (dW W) → K)) (Fin (dW W) → K) :=
    { toFun := ψ, map_add' := ψ.map_add, map_smul' := fun f v => by
        obtain ⟨μ, hμ⟩ := schur f
        show ψ (f v) = f (ψ v)
        rw [hμ, hμ, map_smul] }
  obtain ⟨r, hr⟩ := jacobson_density (R := A) (M := Fin (dW W) → K) F (Finset.univ.image fun j => (Pi.single j 1 : Fin (dW W) → K))
  have : ψ = (r : Module.End K _) := by
    apply (Pi.basisFun K (Fin (dW W))).ext
    intro j
    have := hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp only [Pi.basisFun_apply]
    exact this
  rw [this]
  exact r.2

theorem absIrr [IsAlgClosed K] {C : Type} [Field C] (c : K →+* C) (Wc : Submodule C (Fin (dW W) → C))
    (hW : ∀ h : GL (Fin n) K, ∀ v ∈ Wc, ((WeylModuleMatrix W h).map c)ᵀ *ᵥ v ∈ Wc) : Wc = ⊥ ∨ Wc = ⊤ := by
  have key : ∀ φ ∈ Alg W, ∀ v ∈ Wc, ((LinearMap.toMatrix' φ).map c)ᵀ *ᵥ v ∈ Wc := by
    intro φ hφ
    induction hφ using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      intro v hv
      simpa [LinearMap.toMatrix'_toLin'] using hW h v hv
    | algebraMap t =>
      intro v hv
      have e : ((LinearMap.toMatrix' (algebraMap K (Module.End K (Fin (dW W) → K)) t)).map c)ᵀ *ᵥ v = c t • v := by
        funext i
        simp [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, Module.algebraMap_end_apply, Pi.single_apply,
          Matrix.diagonal_apply, ite_mul]
      rw [e]
      exact Wc.smul_mem _ hv
    | add x y _ _ hx hy =>
      intro v hv
      rw [map_add, Matrix.map_add _ (map_add c), Matrix.transpose_add, Matrix.add_mulVec]
      exact Wc.add_mem (hx v hv) (hy v hv)
    | mul x y _ _ hx hy =>
      intro v hv
      rw [LinearMap.toMatrix'_mul, Matrix.map_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      exact hy _ (hx v hv)
  have hall : ∀ i j, ∀ v ∈ Wc, (Matrix.single i j (1 : C)) *ᵥ v ∈ Wc := by
    intro i j v hv
    have h1 := key (Matrix.toLin' (Matrix.single j i (1 : K))) (by rw [burnside W]; trivial) v hv
    have h2 : ((LinearMap.toMatrix' (Matrix.toLin' (Matrix.single j i (1 : K)))).map c)ᵀ = Matrix.single i j 1 := by
      rw [LinearMap.toMatrix'_toLin']
      ext x y
      simp [Matrix.single_apply, and_comm]
    rwa [h2] at h1
  by_cases h0 : Wc = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  have hsingle : ∀ i, (Pi.single i (1 : C) : Fin (dW W) → C) ∈ Wc := by
    intro i
    have := Wc.smul_mem (v j)⁻¹ (hall i j v hv)
    convert this using 1
    rw [Matrix.single_mulVec, one_mul]
    funext l
    by_cases hl : l = i
    · subst hl; simp [hj]
    · simp [hl, Function.update_apply]
  rw [eq_top_iff]
  intro w _
  rw [← (Pi.basisFun C (Fin (dW W))).sum_repr w]
  exact Submodule.sum_mem _ fun i _ => Wc.smul_mem _ (by simpa using hsingle i)

end ArtinGaloisProofs.HighestWeightTensorLattice
