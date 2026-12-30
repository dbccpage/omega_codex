import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.WhittakerEigenvectorSupport
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.LeviRepresentation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical TensorProduct Kronecker

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace RodierInducedWhittaker
theorem exists_cosets {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] {A B : OpenAddSubgroup X} (hA : IsCompact (A : Set X)) (le : B ≤ A) :
    ∃ S : Finset X, (∀ c ∈ S, c ∈ A) ∧ ∀ z, (if z ∈ A then (1 : ℂ) else 0) = ∑ c ∈ S, if z + c ∈ B then 1 else 0 := by
  have := QuotientAddGroup.discreteTopology B.isOpen
  have f := (hA.image (QuotientAddGroup.continuous_mk (N := B.toAddSubgroup))).finite_of_discrete
  have a (x : X) : x ∈ A ↔ (x : X ⧸ B.toAddSubgroup) ∈ f.toFinset := by
    refine ⟨fun a => f.mem_toFinset.2 ⟨x, a, rfl⟩, fun a => ?_⟩
    obtain ⟨y, b, c⟩ := f.mem_toFinset.1 a
    simpa using add_mem b (le (QuotientAddGroup.eq.1 c))
  refine ⟨f.toFinset.image Quotient.out, Finset.forall_mem_image.2 fun c d => (a _).2 (by rwa [QuotientAddGroup.out_eq']), fun z => ?_⟩
  have b (c : X ⧸ B.toAddSubgroup) : z + c.out ∈ B ↔ ↑(-z) = c := by
    conv_rhs => rw [← c.out_eq', QuotientAddGroup.eq, neg_neg]
    rfl
  simp only [Finset.sum_image Quotient.out_injective.injOn, b, Finset.sum_ite_eq, ← a, neg_mem_iff]

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} (h : m + m' = n)
def ux (z : Fin m' × Fin m → kv v) : GLv v n := bt ((add_comm m' m).trans h) 1 (of fun i j => z (i, j)) 1
theorem ux_mem_upper (z : Fin m' × Fin m → kv v) : ux h z ∈ upper m' := blocks_one_one.1 (blocks_blockTriangular _ _ _ _)
theorem ux_add_eq_mul (z z' : Fin m' × Fin m → kv v) : ux h (z + z') = ux h z * ux h z' := by
  simp only [ux, blockTriangular_mul, mul_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]; rw [add_comm z]; rfl
theorem of_kronecker (b : Matrix (Fin m') (Fin m') (kv v)) (a : Matrix (Fin m) (Fin m) (kv v)) (z : Fin m' × Fin m → kv v) :
    (of fun i j => ((b ⊗ₖ aᵀ) *ᵥ z) (i, j)) = b * ((of fun i j => z (i, j)) * a) := by
  ext i j; simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]
theorem ux_mul_blockDiagonal (a : GLv v m) (b : GLv v m') (z) : ux h z * bd ((add_comm m' m).trans h) (b, a) = bd ((add_comm m' m).trans h) (b, a) * ux h ((b⁻¹.val ⊗ₖ a.valᵀ) *ᵥ z) := by
  simp only [ux, of_kronecker]
  refine (blockTriangular_mul ..).trans (Eq.trans ?_ (blockTriangular_mul ..).symm)
  simp
def flat (z : Blk n m' → kv v) (p : Fin m' × Fin m) : kv v := upperRightBlockEquiv ((add_comm m' m).trans h) z p.1 p.2
theorem ux_flat_eq_uni (z : Blk n m' → kv v) : ux h (flat h z) = uni z := (unipotentBlock_eq_blockTriangular _ z).symm
theorem flat_surjective : Function.Surjective (flat (v := v) h) := fun z => ⟨(upperRightBlockEquiv ((add_comm m' m).trans h)).symm (of fun i j => z (i, j)), funext fun p => by simp [flat]⟩
theorem norm_flat {z : Blk n m' → kv v} {r : ℝ} (hr : 0 ≤ r) : ‖flat h z‖ ≤ r ↔ ‖z‖ ≤ r := by
  rw [norm_le_iff_upperRightBlockEquiv ((add_comm m' m).trans h) hr, pi_norm_le_iff_of_nonneg hr, Prod.forall]; rfl

variable {I : Adm v n} {τ : Irr v m} {τ' : Irr v m'} (ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V)
def Sec (f : (Fin m' × Fin m → kv v) → τ.V ⊗[ℂ] τ'.V) (x : I.V) : Prop :=
  (∀ g, cornerRank m m' g < m' → ℓ (I.ρ g x) = 0) ∧ ∀ z, ℓ (I.ρ (swapUnit v h * ux h z) x) = f z
variable {h ℓ} {f f' : (Fin m' × Fin m → kv v) → τ.V ⊗[ℂ] τ'.V} {x x' : I.V} {y : τ.V ⊗[ℂ] τ'.V}
theorem sec_iff {φ : (Fin m' × Fin m → kv v) → ℂ} : IsSection I h ℓ (fun z => φ (flat h z)) y x ↔ Sec h ℓ (fun z => φ z • y) x := and_congr_right fun _ => by
  simp only [(flat_surjective h).forall, ux_flat_eq_uni]
  exact ⟨fun a z => a _ z (swapUnit_val h), fun a w z b => eq_shuf_of_val_eq_shuffle _ h.le b ▸ a z⟩
theorem Sec.add (a : Sec h ℓ f x) (b : Sec h ℓ f' x') : Sec h ℓ (f + f') (x + x') :=
  ⟨fun g c => by rw [map_add, map_add, a.1 g c, b.1 g c, add_zero], fun z => by rw [map_add, map_add, a.2, b.2]; rfl⟩
theorem Sec.smul (a : Sec h ℓ f x) (c : ℂ) : Sec h ℓ (c • f) (c • x) :=
  ⟨fun g b => by rw [map_smul, map_smul, a.1 g b, smul_zero], fun z => by rw [map_smul, map_smul, a.2]; rfl⟩
theorem Sec.shift (a : Sec h ℓ f x) (c) : Sec h ℓ (fun z => f (z + c)) (I.ρ (ux h c) x) :=
  ⟨fun g b => by rw [← rep_mul, a.1 _ (by rwa [cornerRank_right (parab_of_upper _ (ux_mem_upper h c))])], fun z => by rw [← rep_mul, mul_assoc, ← ux_add_eq_mul, a.2]⟩

variable {L : Place v} (H : ParabolicInductionRules L I h τ τ' ℓ) {A B : OpenAddSubgroup (Fin m' × Fin m → kv v)}
include H
theorem Sec.levi (s : Sec h ℓ f x) (a b) : Sec h ℓ (fun z => levi τ τ' a b (f ((b⁻¹.val ⊗ₖ a.valᵀ) *ᵥ z))) (I.ρ (bd ((add_comm m' m).trans h) (b, a)) x) :=
  ⟨fun g c => by rw [← rep_mul, s.1 _ (by rwa [cornerRank_right (blocks_bd _ b a).parab])], fun z => by
    beta_reduce
    rw [← s.2, ← H.value.1 _ _ _ _ (blocks_bd h a b), ← swapUnit_bd h ((add_comm m' m).trans h), ← rep_mul, ← rep_mul, mul_assoc, ux_mul_blockDiagonal]; simp only [mul_assoc, inv_mul_cancel_left]⟩
theorem Sec.unique (a : Sec h ℓ f x) (b : Sec h ℓ f' x') (e : ∀ z, f z = f' z) : x = x' := sub_eq_zero.1 <|
  (H.sections (fun _ => 0) 0 (.const 0) .zero).unique ((sec_iff (φ := fun _ => 0)).2 ⟨fun g c => by rw [map_sub, map_sub, a.1 g c, b.1 g c, sub_zero],
    fun z => by rw [map_sub, map_sub, a.2, b.2, e, sub_self, smul_zero]⟩) ⟨by simp, by simp⟩
variable [AdeleTopologyProperties K]
theorem exists_sec (hA : IsCompact (A : Set (Fin m' × Fin m → kv v))) (y) : ∃ x, Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) x := by
  obtain ⟨R, p, hR⟩ := hA.isBounded.exists_pos_norm_le
  refine ((H.sections _ y ?_ ?_).exists).imp fun _ => sec_iff.1
  · exact (LocallyConstant.charFn ℂ A.isClopen).isLocallyConstant.comp_continuous (f := flat h) (continuous_pi fun _ => continuous_apply _)
  · exact .intro (isCompact_closedBall 0 R) fun z a => ite_eq_right fun b => a (mem_closedBall_zero_iff.2 ((norm_flat h p.le).1 (hR _ b)))
theorem exists_linear (hA : IsCompact (A : Set (Fin m' × Fin m → kv v))) : ∃ s : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] I.V, ∀ y, Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) (s y) := by
  choose s hs using exists_sec H hA
  exact ⟨⟨⟨s, fun y y' => (hs _).unique H ((hs y).add (hs y')) fun _ => smul_add ..⟩, fun c y => (hs _).unique H ((hs y).smul c) fun _ => smul_comm ..⟩, hs⟩

variable {Λ : Module.Dual ℂ I.V} (hΛ : I.Whittaker L Λ) (ν : Measure (Fin m' × Fin m → kv v)) [ν.IsAddHaarMeasure]
  (a : Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) x) (hA : IsCompact (A : Set (Fin m' × Fin m → kv v)))
include hΛ a hA
theorem volume_le (b : Sec h ℓ (fun z => (if z ∈ B then (1 : ℂ) else 0) • y) x') (le : B ≤ A) (one : ∀ z ∈ A, L.ψ (sup 0 (ux h z)) = 1) : ν.real B * Λ x = ν.real A * Λ x' := by
  obtain ⟨S, s, t⟩ := exists_cosets hA le
  have i (C : OpenAddSubgroup (Fin m' × Fin m → kv v)) : ∫ z, (if z ∈ C then (1 : ℂ) else 0) ∂ν = ν.real C := by
    simpa [Set.indicator] using integral_indicator_const (μ := ν) (1 : ℂ) C.isOpen.measurableSet
  have j : Integrable (fun z => if z ∈ B then (1 : ℂ) else 0) ν :=
    (integrableOn_const (C := (1 : ℂ)) ((measure_mono le).trans_lt hA.measure_lt_top).ne).integrable_indicator B.isOpen.measurableSet
  have e : x = ∑ c ∈ S, I.ρ (ux h c) x' := a.unique H (f' := fun z => ∑ c ∈ S, (if z + c ∈ B then (1 : ℂ) else 0) • y) ⟨fun g c => by simp only [map_sum, (b.shift _).1 g c, Finset.sum_const_zero],
    fun z => by simp only [map_sum, (b.shift _).2]⟩ fun z => by rw [t, Finset.sum_smul]
  rw [e, map_sum, ← i A, funext t, integral_finsetSum _ fun c _ => j.comp_add_right c, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c d => by rw [hΛ _ _ (uni_of_upper (ux_mem_upper h c)), one c (s c d), one_mul, integral_add_right_eq_self (fun z => if z ∈ B then (1 : ℂ) else 0), i]
theorem volume (b : Sec h ℓ (fun z => (if z ∈ B then (1 : ℂ) else 0) • y) x') (hB : IsCompact (B : Set (Fin m' × Fin m → kv v))) (one : ∀ z ∈ B, L.ψ (sup 0 (ux h z)) = 1) :
    Λ x = if ∀ z ∈ A, L.ψ (sup 0 (ux h z)) = 1 then (ν.real A / ν.real B : ℝ) * Λ x' else 0 := by
  have pos {C : OpenAddSubgroup (Fin m' × Fin m → kv v)} (c : IsCompact (C : Set (Fin m' × Fin m → kv v))) : (ν.real C : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 ((measureReal_ne_zero_iff c.measure_lt_top.ne).2 (C.isOpen.measure_ne_zero ν ⟨0, C.zero_mem⟩))
  split_ifs with c
  · have k : IsCompact ((A ⊓ B :) : Set (Fin m' × Fin m → kv v)) := hA.inter hB
    obtain ⟨z, d⟩ := exists_sec H k y
    have e := volume_le H hΛ ν a hA d inf_le_left c
    have e' := volume_le H hΛ ν b hB d inf_le_right one
    refine mul_left_cancel₀ (pos k) ?_
    rw [mul_left_comm, e, e', ← mul_assoc, ofReal_div, div_mul_cancel₀ _ (pos hB)]
  · simp only [not_forall] at c
    obtain ⟨z, d, e⟩ := c
    have := hΛ _ x (uni_of_upper (ux_mem_upper h z))
    rw [(a.shift z).unique H a fun _ => by simp only [add_mem_cancel_right d], eq_comm] at this
    exact by_contra fun b => e ((mul_eq_right₀ b).1 this)
end RodierInducedWhittaker

end GeneralLinearForms.LocalBijection
