import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.CommonKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace

open Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityFiniteDimension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

section pure
variable {X : Type} [TopologicalSpace X]

lemma exists_end_coe_eq_of_linear (𝒲 : Submodule ℂ (X →ᵇ ℂ)) (K : (X → ℂ) → (X → ℂ)) (hK : ∀ φ ∈ 𝒲, ∃ φ' ∈ 𝒲, (φ' : X → ℂ) = K φ)
    (hL : ∀ (c : ℂ) (φ ψ : X →ᵇ ℂ), K ((c • φ + ψ : X →ᵇ ℂ) : X → ℂ) = c • K φ + K ψ) :
    ∃ a : Module.End ℂ 𝒲, ∀ φ : 𝒲, ((a φ).1 : X → ℂ) = K φ.1 := by
  choose f hf1 hf2 using hK
  have h0 : K ((0 : X →ᵇ ℂ) : X → ℂ) = 0 := by
    have := hL 1 0 0
    simp only [one_smul, add_zero] at this
    exact (left_eq_add.1 this)
  refine ⟨{ toFun := fun φ => ⟨f φ.1 φ.2, hf1 _ _⟩, map_add' := fun φ ψ => ?_, map_smul' := fun c φ => ?_ }, fun φ => hf2 _ _⟩
  · refine Subtype.ext (DFunLike.coe_injective ?_)
    show (f (φ.1 + ψ.1) _ : X → ℂ) = ((f φ.1 φ.2 + f ψ.1 ψ.2 : X →ᵇ ℂ) : X → ℂ)
    have e : ((f φ.1 φ.2 + f ψ.1 ψ.2 : X →ᵇ ℂ) : X → ℂ) = K φ.1 + K ψ.1 := by
      rw [BoundedContinuousFunction.coe_add, hf2, hf2]
    rw [hf2, e]
    have := hL 1 φ.1 ψ.1
    rw [one_smul, one_smul] at this
    exact this
  · refine Subtype.ext (DFunLike.coe_injective ?_)
    show (f (c • φ.1) _ : X → ℂ) = ((c • f φ.1 φ.2 : X →ᵇ ℂ) : X → ℂ)
    have e : ((c • f φ.1 φ.2 : X →ᵇ ℂ) : X → ℂ) = c • K φ.1 := by
      rw [BoundedContinuousFunction.coe_smul, hf2]; rfl
    rw [hf2, e]
    have := hL c φ.1 0
    rw [h0, add_zero, add_zero] at this
    exact this

def LL (𝒲 : Submodule ℂ (X →ᵇ ℂ)) : 𝒲 →ₗ[ℂ] (X → ℂ) where
  toFun φ := (φ.1 : X → ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma LL_injective (𝒲 : Submodule ℂ (X →ᵇ ℂ)) : Function.Injective (LL 𝒲) :=
  fun _ _ h => Subtype.ext (DFunLike.coe_injective h)

lemma LL_pow_eq_iterate (𝒲 : Submodule ℂ (X →ᵇ ℂ)) (K : (X → ℂ) → (X → ℂ)) (a : Module.End ℂ 𝒲) (ha : ∀ φ : 𝒲, ((a φ).1 : X → ℂ) = K φ.1)
    (m : ℕ) (φ : 𝒲) : LL 𝒲 ((a ^ m) φ) = K^[m] (LL 𝒲 φ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
    exact ha _

lemma LL_aeval_eq_sum (𝒲 : Submodule ℂ (X →ᵇ ℂ)) (K : (X → ℂ) → (X → ℂ)) (a : Module.End ℂ 𝒲) (ha : ∀ φ : 𝒲, ((a φ).1 : X → ℂ) = K φ.1)
    (q : ℂ[X]) (φ : 𝒲) (g : X) : LL 𝒲 (aeval a q φ) g = ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * (K^[m] (LL 𝒲 φ)) g := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.smul_apply, map_smul, LL_pow_eq_iterate 𝒲 K a ha]
  rfl

lemma LL_list_prod_eq_foldr {ι : Type} (𝒲 : Submodule ℂ (X →ᵇ ℂ)) (K : ι → (X → ℂ) → (X → ℂ)) (a : ι → Module.End ℂ 𝒲)
    (ha : ∀ i (φ : 𝒲), ((a i φ).1 : X → ℂ) = K i φ.1) (l : List ι) (φ : 𝒲) :
    LL 𝒲 ((l.map a).prod φ) = l.foldr (fun i w => K i w) (LL 𝒲 φ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih]
    exact ha i _

lemma eig_list {ι E : Type} [AddCommGroup E] [Module ℂ E] (a : ι → Module.End ℂ E) (c : ι → ℂ) (v : E) (h : ∀ i, a i v = c i • v) (l : List ι) :
    (l.map a).prod v = (l.map c).prod • v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, h, smul_smul, List.map_cons, List.prod_cons, mul_comm]

lemma one_char {H : Type} (τ : H → H) (v w : H → ℂ) (a b c : ℂ) (hv : ∀ g, v (τ g) = a * v g) (hw : ∀ g, w (τ g) = b * w g)
    (hs : ∀ g, v (τ g) + w (τ g) = c * (v g + w g)) (h0 : v ≠ 0) : ∀ g, w (τ g) = a * w g := by
  by_cases hab : b = a
  · subst hab; exact hw
  have e1 : ∀ g, (a - c) * v g = (c - b) * w g := fun g => by
    have := hs g; rw [hv, hw] at this; linear_combination this
  have e2 : ∀ g, (a - c) * (a - b) * v g = 0 := fun g => by
    have h1 := e1 (τ g); rw [hv, hw] at h1
    have h2 := e1 g
    linear_combination h1 - b * h2
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 h0
  have hac : a = c := by
    have := e2 g0
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 h
      · exact absurd (sub_eq_zero.1 h).symm hab
    · exact absurd h hg0
  intro g
  have h1 := e1 g
  rw [hac, sub_self, zero_mul] at h1
  have hw0 : ∀ g, w g = 0 := fun g => by
    have h1 := e1 g
    rw [hac, sub_self, zero_mul] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd (hac ▸ (sub_eq_zero.1 h).symm) hab
    · exact h
  rw [hw0, hw0, mul_zero]

end pure

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def CentralCharacterSubspace (hA : AdelicAnalysis.St_avg) (M : (Ad k)ˣ) (u : ℝ) : Submodule ℂ (AdelicBoundedContinuous k n) where
  carrier := {φ | IsCuspidalWithRealCentralCharacter M u φ}
  zero_mem' := ⟨⟨fun _ _ _ => rfl, fun i _ _ g => by simp [avg]⟩, fun _ _ _ => rfl, fun x g => by simp⟩
  add_mem' := fun {φ ψ} hφ hψ => ⟨⟨fun γ g hγ => by
      simp only [BoundedContinuousFunction.add_apply, hφ.1.1 γ g hγ, hψ.1.1 γ g hγ], fun i h1 h2 g => by
      simp only [BoundedContinuousFunction.add_apply]
      have c1 : Continuous fun x : Blk n i → Ad k => φ (uni x * g) := φ.continuous.comp (GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.cont_uni.mul continuous_const)
      have c2 : Continuous fun x : Blk n i → Ad k => ψ (uni x * g) := ψ.continuous.comp (GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.cont_uni.mul continuous_const)
      have e : avg (fun x : Blk n i → Ad k => φ (uni x * g) + ψ (uni x * g)) = avg (fun x : Blk n i → Ad k => φ (uni x * g)) + avg (fun x : Blk n i → Ad k => ψ (uni x * g)) := by
        unfold avg; exact integral_add ((hA k _).int _ c1) ((hA k _).int _ c2)
      rw [e, hφ.1.2 i h1 h2 g, hψ.1.2 i h1 h2 g, add_zero]⟩,
    fun y g hy => by simp only [BoundedContinuousFunction.add_apply, hφ.2.1 y g hy, hψ.2.1 y g hy],
    fun x g => by simp only [BoundedContinuousFunction.add_apply, hφ.2.2 x g, hψ.2.2 x g]; ring⟩
  smul_mem' := fun c φ hφ => ⟨⟨fun γ g hγ => by
      simp only [BoundedContinuousFunction.smul_apply, hφ.1.1 γ g hγ], fun i h1 h2 g => by
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul]
      have e : avg (fun x : Blk n i → Ad k => c * φ (uni x * g)) = c * avg (fun x : Blk n i → Ad k => φ (uni x * g)) := by
        unfold avg; exact integral_const_mul c _
      rw [e, hφ.1.2 i h1 h2 g, mul_zero]⟩,
    fun y g hy => by simp only [BoundedContinuousFunction.smul_apply, hφ.2.1 y g hy],
    fun x g => by simp only [BoundedContinuousFunction.smul_apply, hφ.2.2 x g, smul_eq_mul]; ring⟩

end GeneralLinearForms.Proofs₂.AdmissibilityFiniteDimension
