import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InductionInStages
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
open Matrix PiTensorProduct Function
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Lt
section ext
variable {κ ι A : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] [CommRing A] (e : κ ↪ ι)
variable (A) in
def inc : Matrix ι κ A := of fun x a => if x = e a then 1 else 0
theorem inc_inc : (inc A e)ᵀ * inc A e = (1 : Matrix κ κ A) := by
  ext a b; simp [inc, mul_apply, one_apply, eq_comm]
def ext : Matrix κ κ A →* Matrix ι ι A where
  toFun h := inc A e * h * (inc A e)ᵀ + (1 - inc A e * (inc A e)ᵀ)
  map_one' := by simp
  map_mul' g h := by
    have k : ∀ M : Matrix κ ι A, (inc A e)ᵀ * (inc A e * M) = M := fun M => by
      rw [← Matrix.mul_assoc, inc_inc, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, k,
      Matrix.one_mul, Matrix.mul_one]
    abel
theorem blockExtension_apply_embedding (h : Matrix κ κ A) (a b) : ext e h (e a) (e b) = h a b := by
  simp [ext, inc, mul_apply, one_apply]
theorem ext_l (h : Matrix κ κ A) {x} (hx : x ∉ Set.range e) (y) : ext e h x y = (1 : Matrix ι ι A) x y := by
  have : ∀ a, x ≠ e a := fun a c => hx ⟨a, c.symm⟩
  simp [ext, inc, mul_apply, this]
theorem ext_r (h : Matrix κ κ A) (x) {y} (hy : y ∉ Set.range e) : ext e h x y = (1 : Matrix ι ι A) x y := by
  have : ∀ a, y ≠ e a := fun a c => hy ⟨a, c.symm⟩
  simp [ext, inc, mul_apply, this]
theorem ext_T (h : Matrix κ κ A) : (ext e h)ᵀ = ext e hᵀ := by
  simp [ext, transpose_add, transpose_sub, Matrix.mul_assoc]
end ext
section ten
variable {I J : Type} [Fintype I] [Fintype J] {s : I → Type} [∀ i, AddCommGroup (s i)] [∀ i, Module ℂ (s i)]
  {A B W : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup W] [Module ℂ W]
def cR (l : Module.Dual ℂ B) : A ⊗[ℂ] B →ₗ[ℂ] A := (TensorProduct.rid ℂ A).toLinearMap ∘ₗ l.lTensor A
theorem contractRight_tmul₂ (l : Module.Dual ℂ B) (a : A) (b) : cR l (a ⊗ₜ b) = l b • a := by simp [cR]
theorem exists_contractRight_ne_zero {t : A ⊗[ℂ] B} (h : t ≠ 0) : ∃ l : Module.Dual ℂ B, cR l t ≠ 0 := by
  by_contra! H
  let b := Module.Basis.ofVectorSpace ℂ B
  refine h ((TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_))
  rw [map_zero, Finsupp.zero_apply, ← H (b.coord i)]
  exact TensorProduct.equivFinsuppOfBasisRight_apply b t i
theorem contr (σ : J → I) (hσ : Injective σ) {t : (⨂[ℂ] i, s i) ⊗[ℂ] W} (ht : t ≠ 0) :
    ∃ κ : (⨂[ℂ] i, s i) ⊗[ℂ] W →ₗ[ℂ] (⨂[ℂ] j, s (σ j)) ⊗[ℂ] W, κ t ≠ 0 ∧
      ∀ (f : ∀ i, Module.End ℂ (s i)) (g : Module.End ℂ W), (∀ i ∉ Set.range σ, ∀ y, f i y = y) → ∀ t,
        κ (TensorProduct.map (map f) g t) = TensorProduct.map (map fun j => f (σ j)) g (κ t) := by
  let e : J ⊕ {i // i ∉ Set.range σ} ≃ I := Equiv.ofBijective (Sum.elim σ Subtype.val)
    ⟨hσ.sumElim Subtype.val_injective fun a b c => b.2 ⟨a, c⟩, fun i => by
      by_cases h : i ∈ Set.range σ
      · obtain ⟨a, rfl⟩ := h; exact ⟨.inl a, rfl⟩
      · exact ⟨.inr ⟨i, h⟩, rfl⟩⟩
  let Θ : (⨂[ℂ] i, s i) ≃ₗ[ℂ] (⨂[ℂ] j, s (σ j)) ⊗[ℂ] (⨂[ℂ] c : {i // i ∉ Set.range σ}, s c.1) :=
    (reindex ℂ s e.symm).trans (tmulEquivDep ℂ fun k => s (e k)).symm
  have hΘ : ∀ y, Θ (tprod ℂ y) = tprod ℂ (fun j => y (σ j)) ⊗ₜ
      tprod ℂ fun c : {i // i ∉ Set.range σ} => y c.1 := fun y => by
    show (tmulEquivDep ℂ fun k => s (e k)).symm (reindex ℂ s e.symm (tprod ℂ y)) = _
    rw [reindex_tprod]; exact tmulEquivDep_symm_apply ℂ (fun k => s (e k)) fun k => y (e k)
  let Ξ := (Θ.rTensor W).trans (TensorProduct.rightComm ℂ _ _ _)
  obtain ⟨l, hl⟩ := exists_contractRight_ne_zero (t := Ξ t) (by simpa using ht)
  refine ⟨cR l ∘ₗ Ξ.toLinearMap, hl, fun f g h t => ?_⟩
  have k : ∀ y w, (cR l ∘ₗ Ξ.toLinearMap) (tprod ℂ y ⊗ₜ w) =
      l (tprod ℂ fun c : {i // i ∉ Set.range σ} => y c.1) • (tprod ℂ (fun j => y (σ j)) ⊗ₜ w) := fun y w => by
    simp [Ξ, hΘ, contractRight_tmul₂]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y w =>
    induction y using PiTensorProduct.induction_on with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | smul_tprod c y =>
      simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.map_tmul, map_tprod, k]
      congr 4; funext c; exact h _ c.2 _
def pd (μ : ∀ i, Module.Dual ℂ (s i)) : Module.Dual ℂ (⨂[ℂ] i, s i) :=
  lift ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap μ)
theorem pd_tprod_eq_prod (μ : ∀ i, Module.Dual ℂ (s i)) (y) : pd μ (tprod ℂ y) = ∏ i, μ i (y i) := by simp [pd]
theorem eq_zero_of_forall_pd_eq_zero {t : ⨂[ℂ] i, s i} (h : ∀ μ, pd μ t = 0) : t = 0 := by
  let b := fun i => Module.Basis.ofVectorSpace ℂ (s i)
  refine (Basis.piTensorProduct b).forall_coord_eq_zero_iff.1 fun p => ?_
  rw [← h fun i => (b i).coord (p i)]
  congr 1
  ext y; simp [pd_tprod_eq_prod]
theorem contr1 [DecidableEq I] (i : I) (μ : ∀ i, Module.Dual ℂ (s i)) : ∃ c : (⨂[ℂ] i, s i) →ₗ[ℂ] s i,
    (∀ ν t, ν (c t) = pd (update μ i ν) t) ∧ ∀ (f : ∀ j, Module.End ℂ (s j)), (∀ j ≠ i, ∀ y, f j y = y) →
      ∀ t, c (map f t) = f i (c t) := by
  let c : (⨂[ℂ] i, s i) →ₗ[ℂ] s i := cR (pd fun j : ({i}ᶜ : Set I) => μ j) ∘ₗ
    (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ (equivPiTensorComplSingletonTensor ℂ s i).toLinearMap
  have k : ∀ y, c (tprod ℂ y) = (∏ j : ({i}ᶜ : Set I), μ j (y j)) • y i := fun y => by
    simp [c, contractRight_tmul₂, pd_tprod_eq_prod]
  refine ⟨c, fun ν t => ?_, fun f h t => ?_⟩
  · induction t using PiTensorProduct.induction_on with
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_tprod a y =>
      rw [map_smul, map_smul, map_smul, k, pd_tprod_eq_prod, map_smul, smul_eq_mul _ (ν _), mul_comm,
        Fintype.prod_eq_mul_prod_subtype_ne _ i, update_self]
      congr 2
      exact Finset.prod_congr rfl fun j _ => by rw [update_of_ne j.2]
  · induction t using PiTensorProduct.induction_on with
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_tprod a y =>
      simp only [map_smul, map_tprod, k]
      congr 2
      exact Finset.prod_congr rfl fun j _ => by rw [h _ j.2]
end ten
theorem interp {B : Type} (V : Submodule ℂ (B → ℂ)) [FiniteDimensional ℂ V] :
    ∃ (S : Finset B) (e : B → B → ℂ), (∀ b, e b ∈ V) ∧ ∀ f ∈ V, ∀ x, f x = ∑ b ∈ S, e b x * f b := by
  let K : Finset B → Submodule ℂ V := fun S => LinearMap.ker
    (LinearMap.funLeft ℂ ℂ (Subtype.val : S → B) ∘ₗ V.subtype)
  have mem : ∀ S f, f ∈ K S ↔ ∀ b ∈ S, f.1 b = 0 := fun S f => by
    simp [K, funext_iff, LinearMap.funLeft_apply]
  obtain ⟨_, ⟨S, rfl⟩, hS⟩ := IsArtinian.set_has_minimal (Set.range K) ⟨_, ∅, rfl⟩
  have : K S = ⊥ := eq_bot_iff.2 fun f hf => Subtype.ext (funext fun b => by
    have : K (insert b S) = K S := (eq_or_lt_of_le fun g hg => (mem _ _).2 fun c hc =>
      (mem _ _).1 hg c (Finset.mem_insert_of_mem hc)).resolve_right (hS _ ⟨_, rfl⟩)
    exact (mem _ _).1 (this.ge hf) b (Finset.mem_insert_self ..))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ this
  refine ⟨S, fun b => (r fun c => if b = c.1 then 1 else 0).1, fun b => (r _).2, fun f hf x => ?_⟩
  have := congrArg (fun g : V => g.1 x) (LinearMap.congr_fun hr ⟨f, hf⟩)
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
  rw [← Finset.sum_coe_sort]
  refine this.symm.trans ?_
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Subtype.ext_iff]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem span_prod {I : Type} [Fintype I] [DecidableEq I] {B : I → Type} (V : ∀ i, Submodule ℂ (B i → ℂ))
    [∀ i, FiniteDimensional ℂ (V i)] (F : (∀ i, B i) → ℂ) (h : ∀ x i, (fun b => F (update x i b)) ∈ V i) :
    F ∈ Submodule.span ℂ {G | ∃ f : ∀ i, B i → ℂ, (∀ i, f i ∈ V i) ∧ G = fun x => ∏ i, f i (x i)} := by
  have : ∀ S : Finset I, F ∈ Submodule.span ℂ {G | ∃ (f : ∀ i, B i → ℂ) (b : (∀ i, B i) → ∀ i, B i),
      (∀ i, f i ∈ V i) ∧ (∀ x, ∀ i ∉ S, b x i = x i) ∧ (∀ x x', ∀ i ∈ S, b x i = b x' i) ∧
      G = fun x => (∏ i ∈ S, f i (x i)) * F (b x)} := fun S => by
    induction S using Finset.induction_on with
    | empty => exact Submodule.subset_span ⟨0, id, by simp, by simp, by simp, by simp⟩
    | insert i S hi ih =>
      refine Submodule.span_le.2 ?_ ih
      rintro _ ⟨f, b, h1, h2, h3, rfl⟩
      obtain ⟨T, e, he, hT⟩ := interp (V i)
      have : (fun x => (∏ i ∈ S, f i (x i)) * F (b x)) = ∑ c ∈ T, fun x =>
          (∏ j ∈ insert i S, update f i (e c) j (x j)) * F (update (b x) i c) := by
        funext x
        have := hT _ (h (b x) i) (x i)
        simp only [← h2 x i hi, update_eq_self] at this
        rw [this, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.prod_insert hi, update_self, h2 x i hi,
          Finset.prod_congr (f := fun j => update f i (e c) j (x j)) (g := fun j => f j (x j)) rfl fun j hj => by
            rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]]
        ring
      rw [SetLike.mem_coe, this]
      refine Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨_, fun x => update (b x) i c, fun j => ?_,
        fun x j hj => ?_, fun x x' j hj => ?_, rfl⟩
      · by_cases e : j = i
        · subst e; simp [he]
        · simp [e, h1]
      · rw [Finset.mem_insert, not_or] at hj; simp only [update_of_ne hj.1, h2 x j hj.2]
      · by_cases e : j = i
        · subst e; simp
        · simp only [update_of_ne e, h3 x x' j ((Finset.mem_insert.1 hj).resolve_left e)]
  refine Submodule.span_le.2 ?_ (this Finset.univ)
  rintro _ ⟨f, b, h1, -, h3, rfl⟩
  by_cases n : Nonempty (∀ i, B i)
  · obtain ⟨x0⟩ := n
    have : (fun x => (∏ i, f i (x i)) * F (b x)) = F (b x0) • fun x => ∏ i, f i (x i) := funext fun x => by
      rw [show b x = b x0 from funext fun i => h3 _ _ i (Finset.mem_univ _)]; simp [mul_comm]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, h1, rfl⟩)
  · exact Submodule.subset_span ⟨f, h1, funext fun x => absurd ⟨x⟩ n⟩
end AutomorphicRepresentationsGL.Lt
