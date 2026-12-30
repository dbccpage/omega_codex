import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace RegularFormTensorAction
open TensorProduct Module

variable {k S F M : Type} [Field k] [CommRing S] [Algebra k S] [Field F] [Algebra k F]
  [AddCommGroup M] [Module k M] [Module F M] [IsScalarTower k F M]

def act : S ⊗[k] F →ₗ[k] (S ⊗[k] M →ₗ[k] S ⊗[k] M) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun (s : S) (f : F) =>
      TensorProduct.map (LinearMap.mulLeft k s) (Algebra.lsmul k k M f))
    (fun s s' f => by ext; simp [add_mul, add_tmul])
    (fun c s f => by ext; simp [smul_tmul'])
    (fun s f f' => by ext; simp [tmul_add])
    (fun c s f => by rw [map_smul, TensorProduct.map_smul_right]))

theorem act_tmul_tmul (s s' : S) (f : F) (m : M) :
    act (s ⊗ₜ[k] f) (s' ⊗ₜ[k] m) = (s * s') ⊗ₜ[k] (f • m) := by
  simp [act]


theorem act_mul (a b : S ⊗[k] F) :
    (act (a * b) : S ⊗[k] M →ₗ[k] S ⊗[k] M) = (act a).comp (act b) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, LinearMap.add_comp]
  | tmul s f =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, LinearMap.comp_add]
    | tmul s' f' =>
      refine TensorProduct.ext' fun s'' m => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply, act_tmul_tmul, act_tmul_tmul,
        act_tmul_tmul, mul_assoc, mul_smul]

theorem act_one : (act (1 : S ⊗[k] F) : S ⊗[k] M →ₗ[k] S ⊗[k] M) = LinearMap.id := by
  refine TensorProduct.ext' fun s m => ?_
  rw [Algebra.TensorProduct.one_def, act_tmul_tmul, one_mul, one_smul, LinearMap.id_apply]

theorem act_self (a b : S ⊗[k] F) : act (M := F) a b = a * b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, LinearMap.add_apply, hx, hy]
  | tmul s f =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy]
    | tmul s' f' => rw [act_tmul_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul]

def dl (D : Derivation k F M) : S ⊗[k] F →ₗ[k] S ⊗[k] M := LinearMap.lTensor S (D : F →ₗ[k] M)

theorem dl_apply_tmul_derivation (D : Derivation k F M) (s : S) (f : F) : dl D (s ⊗ₜ[k] f) = s ⊗ₜ[k] D f := rfl

theorem tensorDerivation_mul (D : Derivation k F M) (a b : S ⊗[k] F) :
    dl D (a * b) = act a (dl D b) + act b (dl D a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, LinearMap.add_apply]; abel
  | tmul s f =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, LinearMap.add_apply]; abel
    | tmul s' f' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, dl_apply_tmul_derivation, dl_apply_tmul_derivation, dl_apply_tmul_derivation, act_tmul_tmul,
        act_tmul_tmul, Derivation.leibniz, tmul_add, mul_comm s' s]

def ev (l : S →ₗ[k] k) : S ⊗[k] M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ LinearMap.rTensor M l

theorem ev_tmul (l : S →ₗ[k] k) (s : S) (m : M) : ev l (s ⊗ₜ[k] m) = l s • m := by
  simp [ev]

def Tsub (R : Submodule k M) : Submodule k (S ⊗[k] M) := ⨅ l : S →ₗ[k] k, R.comap (ev l)

theorem mem_Tsub {R : Submodule k M} {z : S ⊗[k] M} : z ∈ Tsub R ↔ ∀ l, ev l z ∈ R := by
  simp [Tsub, Submodule.mem_iInf]

theorem tmul_mem_Tsub {R : Submodule k M} (s : S) {r : M} (hr : r ∈ R) :
    s ⊗ₜ[k] r ∈ (Tsub R : Submodule k (S ⊗[k] M)) :=
  mem_Tsub.2 fun l => by rw [ev_tmul]; exact R.smul_mem _ hr

theorem decomp {ι : Type} [DecidableEq ι] (b : Basis ι k S) (z : S ⊗[k] M) : ∃ ss : Finset ι,
    ∀ ss' : Finset ι, ss ⊆ ss' → z = ∑ i ∈ ss', b i ⊗ₜ[k] ev (b.coord i) z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun ss' _ => by simp⟩
  | tmul s m =>
    refine ⟨(b.repr s).support, fun ss' h => ?_⟩
    have hs : s = ∑ x ∈ ss', (b.repr s) x • b x := by
      conv_lhs => rw [← b.linearCombination_repr s, Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ h _ (fun i _ => zero_smul k _)
    conv_lhs => rw [hs]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_tmul, Basis.coord_apply, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨s1, h1⟩ := hx
    obtain ⟨s2, h2⟩ := hy
    refine ⟨s1 ∪ s2, fun ss' h => ?_⟩
    simp only [map_add, tmul_add, Finset.sum_add_distrib]
    rw [← h1 ss' (Finset.subset_union_left.trans h), ← h2 ss' (Finset.subset_union_right.trans h)]

end RegularFormTensorAction
end G
end PadicSections
