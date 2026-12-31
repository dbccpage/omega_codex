import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.InvariantInnerProduct

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up transposeInverse₃)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne norm_residueCardCpow)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {n m m' k : ℕ}

namespace InducedParameterContinuity

theorem seminorm_sum {V ι : Type} [AddCommGroup V] [Module ℂ V] (N : Seminorm ℂ V) (s : Finset ι) (f : ι → V) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) :=
  Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f
theorem tendsto_seminorm {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {U : Filter ι} (N : ι → Seminorm ℂ V) {S : Set (Module.Dual ℂ V)} (sep : ∀ z ≠ 0, ∃ l ∈ S, l z ≠ 0)
    (h : ∀ z, ∃ (u : ι → V) (C : ℝ), (∀ l ∈ S, Tendsto (fun i => l (u i)) U (𝓝 (l z))) ∧ ∀ i, N i (u i) ≤ C) {u : ι → V} (hu : ∀ l ∈ S, Tendsto (fun i => l (u i)) U (𝓝 0)) :
    Tendsto (fun i => N i (u i)) U (𝓝 0) := by
  let b := Module.finBasis ℂ V
  have null {u : ι → V} (hu : ∀ l ∈ S, Tendsto (fun i => l (u i)) U (𝓝 0)) : Tendsto (fun i => ∑ k, ‖b.coord k (u i)‖) U (𝓝 0) := by
    have (l) (hl : l ∈ Submodule.span ℂ S) : Tendsto (fun i => l (u i)) U (𝓝 0) := by
      induction hl using Submodule.span_induction with
      | mem l a => exact hu l a
      | zero => exact tendsto_const_nhds
      | add _ _ _ _ a b => simpa using a.add b
      | smul z _ _ a => simpa using a.const_mul z
    simpa using tendsto_finsetSum _ fun k _ => (this (b.coord k) (Submodule.span_eq_top_of_ne_zero sep ▸ trivial)).norm
  have le i z : N i z ≤ (∑ k, ‖b.coord k z‖) * ∑ k, N i (b k) := by
    rw [Finset.sum_mul]
    conv_lhs => rw [← b.sum_repr z]
    refine (seminorm_sum ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => apply_nonneg _ (b k)) (Finset.mem_univ k)) (norm_nonneg _)
  choose w C a c using h
  have := tendsto_finsetSum Finset.univ fun j _ => null (u := fun i => b j - w (b j) i) fun l hl => by simpa using (a (b j) l hl).const_sub (l (b j))
  refine squeeze_zero' (.of_forall fun i => apply_nonneg _ _) ?_ (by simpa using (null hu).mul_const (2 * ∑ j, C (b j)))
  filter_upwards [this.eventually_le_const (u := 1 / 2) (by simp)] with i hi
  refine (le i _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (le_map_add_map_sub (N i) (b j) (w (b j) i)).trans (add_le_add (c _ i) (le i _))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at this
  nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => apply_nonneg (N i) (b k)]

variable (h : m + m' = n)
variable (v) in
theorem exists_height : ∃ η : GLv v n → ℝ, (∀ g, ∀ κ ∈ KO v n, η (g * κ) = η g) ∧ ∀ y a b g, Blocks h y a b → η (y * g) = Real.log ‖a.val.det‖ + η g := by
  choose y a b B κ c e using iwasawa_blocks (v := v) h
  have u {y' a' b' κ'} (B' : Blocks h y' a' b') (c' : κ' ∈ KO v n) : ‖(a (y' * κ')).val.det‖ = ‖a'.val.det‖ := by
    have := (mem_integralGL_iff_norm_det_eq_one.1 ((B'.inv.mul (B (y' * κ'))).blocks_mem_maximalCompact (by rw [eq_mul_inv_of_mul_eq (e (y' * κ')).symm, mul_assoc, inv_mul_cancel_left]; exact mul_mem c' (inv_mem (c _)))).1).2
    rw [← mul_inv_cancel_left a' (a _), Units.val_mul, det_mul, norm_mul, this, mul_one]
  refine ⟨fun g => Real.log ‖(a g).val.det‖, fun g o ho => ?_, fun y' a' b' g B' => ?_⟩ <;> beta_reduce
  · rw [← u (B g) (mul_mem (c g) ho), ← mul_assoc, ← e]
  · rw [← Real.log_mul (norm_det_pos _).ne' (norm_det_pos _).ne', ← norm_mul, ← det_mul, ← Units.val_mul, ← u (B'.mul (B g)) (c g), mul_assoc, ← e]

variable {h} {η : GLv v n → ℝ} (hη : (∀ g, ∀ κ ∈ KO v n, η (g * κ) = η g) ∧ ∀ y a b g, Blocks h y a b → η (y * g) = Real.log ‖a.val.det‖ + η g)
  {π π' : Irr v n} {τ σ : Irr v m} {τ' : Irr v m'} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {ℓ' : π'.V →ₗ[ℂ] σ.V ⊗[ℂ] τ'.V} (a : π.IsInduced h τ τ' ℓ) (b : π'.IsInduced h σ τ' ℓ') {s : ℂ}
include hη a b
theorem exists_vector (e : τ.V ≃ₗ[ℂ] σ.V) (he : ∀ g x, σ.ρ g (e x) = absPow s (GeneralLinearGroup.det g) • e (τ.ρ g x)) (x) :
    ∃ x', ∀ g, ℓ' (π'.ρ g x') = exp (s * η g) • e.rTensor _ (ℓ (π.ρ g x)) := by
  obtain ⟨c, d, f⟩ := a.mapsTo (Set.mem_univ x)
  have i a b z : levi σ τ' a b (e.rTensor _ z) = absPow s (GeneralLinearGroup.det a) • e.rTensor _ (levi τ τ' a b z) := by
    induction z with
    | tmul x y => simp [levi_tmul, he, ← TensorProduct.smul_tmul', smul_comm (sqrtDelta a b)]
    | add x y hx hy => simp [hx, hy]
  obtain ⟨x', -, k⟩ := b.surjOn (a := fun g => exp (s * η g) • e.rTensor _ (ℓ (π.ρ g x))) ⟨fun y a b g B => by
    beta_reduce; rw [map_smul, i, hη.2 y a b g B, show ℓ _ = _ from c y a b g B, smul_smul, absPow, ← exp_add, ofReal_add, mul_add, add_comm]; rfl,
    d, fun κ hκ g => by beta_reduce; rw [hη.1 g κ (Level.mem_maximalCompact₃ hκ), show ℓ _ = _ from f κ hκ g]⟩
  exact ⟨x', congrFun k⟩
theorem exists_rep (tw : τ.Twist σ (absPow s)) : ∃ (ρ : Representation ℂ (GLv v n) π.V) (D : π.V ≃ₗ[ℂ] π'.V), (∀ g x, D (ρ g x) = π'.ρ g (D x)) ∧
    ∀ g g' x, ℓ (π.ρ g' (ρ g x)) = exp (s * (η (g' * g) - η g')) • ℓ (π.ρ (g' * g) x) := by
  obtain ⟨e, he⟩ := tw
  choose D hD using exists_vector hη a b e he
  have i {x x'} (c : ∀ g, ℓ' (π'.ρ g x) = ℓ' (π'.ρ g x')) : x = x' := b.injOn trivial trivial (funext c)
  let D' : π.V ≃ₗ[ℂ] π'.V := .ofBijective ⟨⟨D, fun x y => i fun g => by simp [hD]⟩, fun c x => i fun g => by simp [hD, smul_comm c]⟩ ⟨fun x y c => a.injOn trivial trivial (funext fun g => by
    simpa [show D x = D y from c, hD] using (hD x g).symm), fun x' => by
      obtain ⟨x, c⟩ := exists_vector hη b a (s := -s) e.symm (fun g x => by
        obtain ⟨x, rfl⟩ := e.surjective x
        simp [he, absPow_neg, absPow_ne_zero]) x'
      exact ⟨x, i fun g => by simp [hD, c, smul_smul, ← exp_add, ← LinearEquiv.symm_rTensor]⟩⟩
  refine ⟨(D'.symm.conjRingEquiv : _ →* _).comp π'.ρ, D', fun g x => D'.apply_symm_apply _, fun g g' x => ?_⟩
  have := hD (D'.symm (π'.ρ g (D x))) g'
  rw [show D (D'.symm _) = _ from D'.apply_symm_apply _, ← rep_mul, hD, ← map_smul, ← map_smul (e.rTensor _), EmbeddingLike.apply_eq_iff_eq] at this
  rw [mul_sub, exp_sub, div_eq_inv_mul, mul_smul, this, inv_smul_smul₀ (exp_ne_zero _)]; rfl
end InducedParameterContinuity

end GeneralLinearForms.LocalBijection
