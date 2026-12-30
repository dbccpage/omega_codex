import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.ThetaVarieties

open scoped TensorProduct

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem exists_gauss_reduction_sum_algebraMap_mul (F₀ : Subfield F) (hK0 : ∀ c : K, algebraMap K F c ∈ F₀) (s : Sp Ω)
    (hsK : ∀ c : K, ∃ h : algebraMap K Ω c ∈ s.w, s.ρ ⟨_, h⟩ = algebraMap K Ω c)
    (hli : ∀ (ι : Type) (b : ι → F), (∀ i, b i ∈ F₀) → LinearIndependent K b →
      LinearIndependent Ω b) :
    ∃ (M : Subring F) (red : M →+* F),
      ∀ (n : ℕ) (b : Fin n → F) (c : Fin n → Ω) (hb : ∀ i, b i ∈ F₀) (hc : ∀ i, c i ∈ s.w),
        ∃ h : (∑ i, algebraMap Ω F (c i) * b i) ∈ M,
          red ⟨_, h⟩ = ∑ i, algebraMap Ω F (s.ρ ⟨c i, hc i⟩) * b i := by
  classical
  have hKO : ∀ c : K, algebraMap K Ω c ∈ s.w := fun c => (hsK c).1
  let iKO : Algebra K s.w := ((algebraMap K Ω).codRestrict s.w.toSubring hKO).toAlgebra
  let iK0 : Algebra K F₀ := ((algebraMap K F).codRestrict F₀ hK0).toAlgebra
  let fO : s.w →ₐ[K] F :=
    { toRingHom := (algebraMap Ω F).comp (algebraMap s.w Ω)
      commutes' := fun c => by
        change algebraMap Ω F (algebraMap K Ω c) = algebraMap K F c
        exact (IsScalarTower.algebraMap_apply K Ω F c).symm }
  let f0 : F₀ →ₐ[K] F :=
    { toRingHom := F₀.subtype
      commutes' := fun _ => rfl }
  have hf0 : ∀ x : F₀, f0 x = (x : F) := fun _ => rfl
  have hfO : ∀ x : s.w, fO x = algebraMap Ω F (x : Ω) := fun _ => rfl
  let φ : s.w ⊗[K] F₀ →ₐ[K] F := Algebra.TensorProduct.lift fO f0 (fun _ _ => Commute.all _ _)
  let ρ' : s.w →ₐ[K] F :=
    { toRingHom := (algebraMap Ω F).comp s.ρ
      commutes' := fun c => by
        obtain ⟨h, e⟩ := hsK c
        change algebraMap Ω F (s.ρ ⟨_, h⟩) = algebraMap K F c
        rw [e]; exact (IsScalarTower.algebraMap_apply K Ω F c).symm }
  let rT : s.w ⊗[K] F₀ →ₐ[K] F := Algebra.TensorProduct.lift ρ' f0 (fun _ _ => Commute.all _ _)
  have hsmul : ∀ (o : s.w) (t : s.w ⊗[K] F₀), φ (o • t) = fO o * φ t := by
    intro o t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a l =>
      rw [TensorProduct.smul_tmul']
      simp only [φ, Algebra.TensorProduct.lift_tmul, smul_eq_mul, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  let b := Module.Basis.ofVectorSpace K F₀
  let bT := Algebra.TensorProduct.basis s.w b
  have hbF : LinearIndependent K (fun i => (b i : F)) := by
    let g : F₀ →ₗ[K] F :=
      { toFun := fun x => (x : F)
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          show ((c • x : F₀) : F) = c • (x : F)
          rw [Algebra.smul_def, Algebra.smul_def]; rfl }
    exact b.linearIndependent.map' g (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hli' := hli _ (fun i => (b i : F)) (fun i => (b i).2) hbF
    rw [linearIndependent_iff] at hli'
    have key := hli' ((bT.repr t).mapRange (algebraMap s.w Ω) (map_zero _)) ?_
    · have : bT.repr t = 0 := by
        ext i
        have := congr_arg (fun l => l i) key
        simpa using this
      simpa using this
    · rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
        (h := fun i a => a • (b i : F)) (fun _ => zero_smul _ _)]
      have e := congr_arg φ (bT.linearCombination_repr t)
      rw [ht, Finsupp.linearCombination_apply, map_finsuppSum] at e
      rw [← e]
      refine Finsupp.sum_congr (fun i _ => ?_)
      rw [hsmul, Algebra.smul_def]
      simp [bT, φ, hf0, hfO, Algebra.TensorProduct.basis_apply]
  let e := AlgEquiv.ofInjective φ hinj
  refine ⟨φ.range.toSubring, (rT.toRingHom.comp e.symm.toRingEquiv.toRingHom), ?_⟩
  intro n bb c hb hc
  let t : s.w ⊗[K] F₀ := ∑ i, (⟨c i, hc i⟩ : s.w) ⊗ₜ (⟨bb i, hb i⟩ : F₀)
  have ht : φ t = ∑ i, algebraMap Ω F (c i) * bb i := by
    simp [t, φ, hfO, hf0]
  have hm : (∑ i, algebraMap Ω F (c i) * bb i) ∈ φ.range.toSubring := ⟨t, ht⟩
  refine ⟨hm, ?_⟩
  have : e.symm ⟨_, hm⟩ = t := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    exact ht.symm
  simp only [RingHom.comp_apply]
  change rT (e.symm ⟨_, hm⟩) = _
  rw [this]
  have hρ : ∀ x : s.w, ρ' x = algebraMap Ω F (s.ρ x) := fun _ => rfl
  simp [t, rT, hρ, hf0]

end PadicSections.G.ThetaVarieties
