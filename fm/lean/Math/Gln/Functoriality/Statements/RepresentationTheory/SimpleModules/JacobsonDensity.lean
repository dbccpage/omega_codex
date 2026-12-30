import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.JacobsonDensityTensor
open AutomorphicRepresentation (prods)

theorem jacobson_density_of_scalar_endomorphisms {A L : Type} [Ring A] [Algebra ℂ A] [AddCommGroup L] [Module ℂ L] [Module A L] [IsScalarTower ℂ A L]
    [IsSimpleModule A L] (hS : ∀ T : L →ₗ[A] L, ∃ c : ℂ, ∀ x, T x = c • x) (f : L →ₗ[ℂ] L) (s : Finset L) :
    ∃ a : A, ∀ m ∈ s, f m = a • m := by
  let f' : Module.End (Module.End A L) L :=
    { toFun := f, map_add' := map_add f, map_smul' := fun T x => by
        obtain ⟨c, hc⟩ := hS T
        simp only [Module.End.smul_def, RingHom.id_apply, hc, map_smul] }
  exact jacobson_density f' s

section op
variable {X : Type} [AddCommGroup X] [Module ℂ X] {V : Submodule ℂ X} {𝒪 : Set (X →ₗ[ℂ] X)}

theorem stabAdj (hst : ∀ a ∈ 𝒪, ∀ x ∈ V, a x ∈ V) (a : Module.End ℂ X)
    (ha : a ∈ Algebra.adjoin ℂ (𝒪 : Set (Module.End ℂ X))) : ∀ x ∈ V, a x ∈ V := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hst a ha
  | algebraMap c => intro x hx; simpa [Module.algebraMap_end_apply] using V.smul_mem c hx
  | add a b _ _ ha hb => intro x hx; exact V.add_mem (ha x hx) (hb x hx)
  | mul a b _ _ ha hb => intro x hx; exact ha _ (hb x hx)

theorem exProj (V : Submodule ℂ X) : ∃ P : X →ₗ[ℂ] V, ∀ x : V, P x = x := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  exact ⟨P, fun x => LinearMap.congr_fun hP x⟩

theorem exists_adjoin_eq_on_finset (h : IsSimpleUnderOperators V 𝒪) (f : X →ₗ[ℂ] X) (hf : ∀ x ∈ V, f x ∈ V) (s : Finset X) (hs : ∀ m ∈ s, m ∈ V) :
    ∃ a ∈ Algebra.adjoin ℂ (𝒪 : Set (Module.End ℂ X)), ∀ m ∈ s, f m = a m := by
  obtain ⟨hne, hst, hsi, hsc⟩ := h
  let A := Algebra.adjoin ℂ (𝒪 : Set (Module.End ℂ X))
  let V' : Submodule A X :=
    { carrier := V, add_mem' := V.add_mem, zero_mem' := V.zero_mem,
      smul_mem' := fun a x hx => stabAdj hst a.1 a.2 x hx }
  have hV' : ∀ x, x ∈ V' ↔ x ∈ V := fun x => Iff.rfl
  have hsimple : IsSimpleModule A V' := by
    refine (isSimpleModule_iff A V').2 { exists_pair_ne := ?_, eq_bot_or_eq_top := ?_ }
    · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨⊥, ⊤, fun e => h0 ?_⟩
      have : (⟨x, hx⟩ : V') ∈ (⊥ : Submodule A V') := e ▸ Submodule.mem_top
      simpa using congrArg Subtype.val ((Submodule.mem_bot A).1 this)
    · intro N
      let U : Submodule ℂ X := (N.map V'.subtype).restrictScalars ℂ
      have hU : ∀ x, x ∈ U ↔ ∃ y : V', y ∈ N ∧ y.1 = x := fun x => by
        simp [U, Submodule.mem_map]
      have hle : U ≤ V := fun x hx => by
        obtain ⟨y, _, rfl⟩ := (hU x).1 hx
        exact y.2
      have hUs : ∀ a ∈ 𝒪, ∀ x ∈ U, a x ∈ U := fun a ha x hx => by
        obtain ⟨y, hy, rfl⟩ := (hU x).1 hx
        exact (hU _).2 ⟨(⟨a, Algebra.subset_adjoin ha⟩ : A) • y, N.smul_mem _ hy, rfl⟩
      rcases hsi U hle hUs with e | e
      · left
        refine (Submodule.eq_bot_iff _).2 fun y hy => Subtype.ext ?_
        have : y.1 ∈ U := (hU _).2 ⟨y, hy, rfl⟩
        rw [e] at this
        simpa using this
      · right
        refine (Submodule.eq_top_iff'.2 fun y => ?_)
        obtain ⟨z, hz, e2⟩ := (hU y.1).1 (e ▸ y.2)
        rwa [← Subtype.ext e2]
  have hsch : ∀ T : V' →ₗ[A] V', ∃ c : ℂ, ∀ x, T x = c • x := fun T => by
    obtain ⟨P, hP⟩ := exProj V
    let T' : X →ₗ[ℂ] X :=
      { toFun := fun x => (T ⟨(P x).1, (P x).2⟩).1
        map_add' := fun x y => by
          have : (⟨(P (x + y)).1, (P (x + y)).2⟩ : V') = ⟨(P x).1, (P x).2⟩ + ⟨(P y).1, (P y).2⟩ :=
            Subtype.ext (by simp)
          rw [this, map_add]; rfl
        map_smul' := fun c x => by
          have : (⟨(P (c • x)).1, (P (c • x)).2⟩ : V') = c • ⟨(P x).1, (P x).2⟩ :=
            Subtype.ext (by simp)
          rw [this, LinearMap.map_smul_of_tower]; rfl }
    have hT' : ∀ x (hx : x ∈ V), T' x = (T ⟨x, hx⟩).1 := fun x hx => by
      change (T ⟨(P x).1, (P x).2⟩).1 = _
      have : (P x).1 = x := by
        have := hP ⟨x, hx⟩
        exact congrArg Subtype.val this
      simp only [this]
    obtain ⟨c, hc⟩ := hsc T' fun x hx => ⟨by rw [hT' x hx]; exact (T ⟨x, hx⟩).2, fun a ha => by
      rw [hT' x hx, hT' _ (hst a ha x hx)]
      have := T.map_smul (⟨a, Algebra.subset_adjoin ha⟩ : A) (⟨x, hx⟩ : V')
      exact congrArg Subtype.val this⟩
    exact ⟨c, fun x => Subtype.ext (by
      have := hc x.1 x.2
      rw [hT' x.1 x.2] at this
      exact this)⟩
  let f' : V' →ₗ[ℂ] V' :=
    { toFun := fun x => ⟨f x.1, hf _ x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  obtain ⟨a, ha⟩ := jacobson_density_of_scalar_endomorphisms hsch f' (s.subtype (· ∈ V'))
  refine ⟨a.1, a.2, fun m hm => ?_⟩
  have := ha ⟨m, hs m hm⟩ (Finset.mem_subtype.2 hm)
  exact congrArg Subtype.val this

theorem exists_adjoin_map_basis (h : IsSimpleUnderOperators V 𝒪) {ι : Type} (e : Module.Basis ι ℂ V) (S : Finset ι) (j0 : ι) (w : X) (hw : w ∈ V) :
    ∃ a ∈ Algebra.adjoin ℂ (𝒪 : Set (Module.End ℂ X)), a (e j0) = w ∧ ∀ j ∈ S, j ≠ j0 → a (e j) = 0 := by
  obtain ⟨P, hP⟩ := exProj V
  let g : V →ₗ[ℂ] V := e.constr ℂ fun j => if j = j0 then ⟨w, hw⟩ else 0
  have hg : ∀ j, g (e j) = if j = j0 then ⟨w, hw⟩ else 0 := fun j => by simp [g, Module.Basis.constr_basis]
  let f : X →ₗ[ℂ] X := V.subtype ∘ₗ g ∘ₗ P
  have hf : ∀ j, f (e j) = ((if j = j0 then ⟨w, hw⟩ else 0 : V) : X) := fun j => by
    simp [f, hP, hg]
  obtain ⟨a, ha, h1⟩ := exists_adjoin_eq_on_finset h f (fun x _ => (g (P x)).2) (insert (e j0 : X) (S.image fun j => (e j : X))) (by
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact (e j0).2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hm
      exact (e j).2)
  refine ⟨a, ha, ?_, fun j hj hne => ?_⟩
  · rw [← h1 _ (Finset.mem_insert_self _ _), hf, if_pos rfl]
  · rw [← h1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)), hf, if_neg hne]; rfl
end op
end InducedModule.JacobsonDensityTensor
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.JacobsonDensityTensor
open AutomorphicRepresentation (prods)
section ten
variable {r : ℕ} {H : Fin r → Type}

def pr (φ : ∀ i, H i → ℂ) : (∀ i, H i) → ℂ := fun l => ∏ i, φ i (l i)

theorem inVar_apply (i : Fin r) (a : (H i → ℂ) →ₗ[ℂ] (H i → ℂ)) (F : (∀ i, H i) → ℂ) (l : ∀ i, H i) :
    inVar i a F l = a (fun y => F (Function.update l i y)) (l i) := rfl

theorem inVar_product (i : Fin r) (a : (H i → ℂ) →ₗ[ℂ] (H i → ℂ)) (φ : ∀ i, H i → ℂ) :
    inVar i a (pr φ) = pr (Function.update φ i (a (φ i))) := by
  funext l
  rw [inVar_apply]
  have : (fun y => pr φ (Function.update l i y)) = (∏ j ∈ Finset.univ.erase i, φ j (l j)) • φ i := funext fun y => by
    simp only [pr, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, map_smul]
  simp only [pr, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem inVar_mul (i : Fin r) (a b : Module.End ℂ (H i → ℂ)) : inVar i (a * b) = inVar i a * inVar i b := by
  refine LinearMap.ext fun F => funext fun l => ?_
  rw [Module.End.mul_apply, inVar_apply, inVar_apply, Module.End.mul_apply]
  have : (fun y => inVar i b F (Function.update l i y)) = b (fun y => F (Function.update l i y)) := funext fun y => by
    rw [inVar_apply]
    simp only [Function.update_idem, Function.update_self]
  rw [this]

theorem inVar_add (i : Fin r) (a b : Module.End ℂ (H i → ℂ)) : inVar i (a + b) = inVar i a + inVar i b := by
  refine LinearMap.ext fun F => funext fun l => ?_
  simp [inVar_apply]

theorem inVar_alg (i : Fin r) (c : ℂ) :
    inVar i (algebraMap ℂ (Module.End ℂ (H i → ℂ)) c) = algebraMap ℂ (Module.End ℂ ((∀ i, H i) → ℂ)) c := by
  refine LinearMap.ext fun F => funext fun l => ?_
  simp [inVar_apply, Module.algebraMap_end_apply]

variable (𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ)))

def gens : Set (((∀ i, H i) → ℂ) →ₗ[ℂ] ((∀ i, H i) → ℂ)) := {b | ∃ i, ∃ a ∈ 𝒪 i, b = inVar i a}
def GeneratedOperatorAlgebra₃ : Subalgebra ℂ (Module.End ℂ ((∀ i, H i) → ℂ)) := Algebra.adjoin ℂ (gens 𝒪 : Set (Module.End ℂ ((∀ i, H i) → ℂ)))

variable {𝒪}
theorem inVar_mem (i : Fin r) (a : Module.End ℂ (H i → ℂ)) (ha : a ∈ Algebra.adjoin ℂ (𝒪 i : Set (Module.End ℂ (H i → ℂ)))) :
    inVar i a ∈ GeneratedOperatorAlgebra₃ 𝒪 := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact Algebra.subset_adjoin ⟨i, a, ha, rfl⟩
  | algebraMap c => rw [inVar_alg]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ ha hb => rw [inVar_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => rw [inVar_mul]; exact Subalgebra.mul_mem _ ha hb

theorem pureOp (a : ∀ i, Module.End ℂ (H i → ℂ)) (ha : ∀ i, a i ∈ Algebra.adjoin ℂ (𝒪 i : Set (Module.End ℂ (H i → ℂ)))) :
    ∃ P ∈ GeneratedOperatorAlgebra₃ 𝒪, ∀ φ, P (pr φ) = pr fun i => a i (φ i) := by
  have k (S : Finset (Fin r)) : ∃ P ∈ GeneratedOperatorAlgebra₃ 𝒪, ∀ φ, P (pr φ) = pr fun i => if i ∈ S then a i (φ i) else φ i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, Subalgebra.one_mem _, fun φ => by simp⟩
    | insert i S hi ih =>
      obtain ⟨P, hP, e⟩ := ih
      refine ⟨inVar i (a i) * P, Subalgebra.mul_mem _ (inVar_mem i _ (ha i)) hP, fun φ => ?_⟩
      rw [Module.End.mul_apply, e, inVar_product]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
  obtain ⟨P, hP, e⟩ := k Finset.univ
  exact ⟨P, hP, fun φ => by simpa using e φ⟩

variable {V : ∀ i, Submodule ℂ (H i → ℂ)}

def bE (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (J : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) : (∀ i, H i) → ℂ := pr fun i => (e i (J i) : H i → ℂ)

def mulM (V : ∀ i, Submodule ℂ (H i → ℂ)) : MultilinearMap ℂ (fun i => V i) ((∀ i, H i) → ℂ) :=
  MultilinearMap.pi fun l => (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap
    fun i => LinearMap.proj (l i) ∘ₗ (V i).subtype

theorem mulM_apply (v : ∀ i, V i) : mulM V v = pr fun i => (v i : H i → ℂ) := by
  funext l; simp [mulM, pr]

theorem pr_mem_span_range_bE (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i)) (v : ∀ i, V i) :
    (pr fun i => (v i : H i → ℂ)) ∈ Submodule.span ℂ (Set.range (bE e)) := by
  let E := Submodule.span ℂ (Set.range (bE e))
  have : E.mkQ.compMultilinearMap (mulM V) = 0 := Module.Basis.ext_multilinear e fun J => by
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.zero_apply, mulM_apply]
    exact (Submodule.Quotient.mk_eq_zero E).2 (Submodule.subset_span ⟨J, rfl⟩)
  have h := congrArg (fun f => f v) this
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.zero_apply, mulM_apply] at h
  exact (Submodule.Quotient.mk_eq_zero E).1 h

theorem prods_eq (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i)) :
    prods (fun i => (V i : Set (H i → ℂ))) = Submodule.span ℂ (Set.range (bE e)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    exact pr_mem_span_range_bE e fun i => ⟨φ i, hφ i⟩
  · rintro _ ⟨J, rfl⟩
    exact Submodule.subset_span ⟨_, fun i => (e i (J i)).2, rfl⟩

theorem exists_operator_map_tensor_basis (h : ∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (F : Finset (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i))) (J0 : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i))
    (w : ∀ i, H i → ℂ) (hw : ∀ i, w i ∈ V i) :
    ∃ P ∈ GeneratedOperatorAlgebra₃ 𝒪, P (bE e J0) = pr w ∧ ∀ J ∈ F, J ≠ J0 → P (bE e J) = 0 := by
  choose a ha h1 h2 using fun i => exists_adjoin_map_basis (h i) (e i) (F.image fun J => J i) (J0 i) (w i) (hw i)
  obtain ⟨P, hP, hp⟩ := pureOp a ha
  refine ⟨P, hP, ?_, fun J hJ hne => ?_⟩
  · rw [bE, hp]; simp only [h1]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [bE, hp]
    funext l
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change a i ((e i (J i) : V i) : H i → ℂ) (l i) = 0
    rw [h2 i (J i) (Finset.mem_image_of_mem _ hJ) hi]; rfl

theorem pick (h : ∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i))
    (c : (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) →₀ ℂ) (J0 : ∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i))
    (w : ∀ i, H i → ℂ) (hw : ∀ i, w i ∈ V i) :
    ∃ P ∈ GeneratedOperatorAlgebra₃ 𝒪, P (bE e J0) = pr w ∧ P (c.sum fun J d => d • bE e J) = c J0 • pr w := by
  obtain ⟨P, hP, h1, h2⟩ := exists_operator_map_tensor_basis h e c.support J0 w hw
  refine ⟨P, hP, h1, ?_⟩
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single J0]
  · rw [map_smul, h1]
  · intro J hJ hne; rw [map_smul, h2 J hJ hne, smul_zero]
  · intro hJ; rw [Finsupp.notMem_support_iff.1 hJ]; simp

theorem bE_ne_zero (h : ∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) (e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i)) (J) :
    bE e J ≠ 0 := by
  have h1 : ∀ i, ∃ y, ((e i (J i) : V i) : H i → ℂ) y ≠ 0 := fun i => by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact (e i).ne_zero (J i) (Subtype.ext (funext hc))
  choose l hl using h1
  intro h0
  have h3 : (∏ i, ((e i (J i) : V i) : H i → ℂ) (l i)) = 0 := congrFun h0 l
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hl i) h3
end ten
end InducedModule.JacobsonDensityTensor
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.JacobsonDensityTensor
open AutomorphicRepresentation (prods)
section ten
variable {r : ℕ} {H : Fin r → Type} {V : ∀ i, Submodule ℂ (H i → ℂ)} {𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ))}

theorem stable_of_mem_operatorAlgebra {U : Submodule ℂ ((∀ i, H i) → ℂ)} (hU : ∀ b ∈ gens 𝒪, ∀ x ∈ U, b x ∈ U) (P : Module.End ℂ ((∀ i, H i) → ℂ))
    (hP : P ∈ GeneratedOperatorAlgebra₃ 𝒪) : ∀ x ∈ U, P x ∈ U :=
  stabAdj hU P hP

theorem generators_stable_products (h : ∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) : ∀ b ∈ gens 𝒪, ∀ x ∈ prods (fun i => (V i : Set (H i → ℂ))), b x ∈ prods (fun i => (V i : Set (H i → ℂ))) := by
  rintro _ ⟨i, a, ha, rfl⟩ x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    have : inVar i a (fun y => ∏ i, φ i (y i)) = pr (Function.update φ i (a (φ i))) := inVar_product i a φ
    rw [this]
    refine Submodule.subset_span ⟨_, fun j => ?_, rfl⟩
    by_cases hj : j = i
    · subst hj; simpa using (h j).2.1 a ha _ (hφ j)
    · simpa [hj] using hφ j
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

theorem simple_tensor_of_simple (h : ∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) : IsSimpleUnderOperators (prods fun i => (V i : Set (H i → ℂ))) (gens 𝒪) := by
  let e : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i) := fun i => Module.Basis.ofVectorSpace ℂ (V i)
  have hW := prods_eq (H := H) (V := V) e
  have hmem : ∀ J, bE e J ∈ prods (fun i => (V i : Set (H i → ℂ))) := fun J => by
    rw [hW]; exact Submodule.subset_span ⟨J, rfl⟩
  have hJ : Nonempty (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) := by
    have : ∀ i, Nonempty (Module.Basis.ofVectorSpaceIndex ℂ (V i)) := fun i => by
      have : Nontrivial (V i) := Submodule.nontrivial_iff_ne_bot.2 (h i).1
      exact (e i).index_nonempty
    exact ⟨fun i => (this i).some⟩
  obtain ⟨J1⟩ := hJ
  have hst := generators_stable_products (𝒪 := 𝒪) h
  have hrep : ∀ u ∈ prods (fun i => (V i : Set (H i → ℂ))), ∃ c : (∀ i, Module.Basis.ofVectorSpaceIndex ℂ (V i)) →₀ ℂ,
      (c.sum fun J d => d • bE e J) = u := fun u hu => by
    rw [hW] at hu
    exact (Finsupp.mem_span_range_iff_exists_finsupp).1 hu
  refine ⟨fun e0 => bE_ne_zero h e J1 ?_, hst, fun U hU hs => ?_, fun T hT => ?_⟩
  · have := hmem J1
    rw [e0] at this
    simpa using this
  · by_cases hb : U = ⊥
    · exact Or.inl hb
    right
    refine le_antisymm hU (Submodule.span_le.2 ?_)
    obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨c, rfl⟩ := hrep u (hU hu)
    have hc : c ≠ 0 := fun e0 => h0 (by simp [e0])
    obtain ⟨J0, hJ0⟩ := Finsupp.ne_iff.1 hc
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨P, hP, -, h2⟩ := pick (𝒪 := 𝒪) h e c J0 φ hφ
    have h3 := stable_of_mem_operatorAlgebra hs P hP _ hu
    rw [h2] at h3
    have h4 := U.smul_mem (c J0)⁻¹ h3
    rw [smul_smul, inv_mul_cancel₀ hJ0, one_smul] at h4
    exact h4
  · have hcomm : ∀ P ∈ GeneratedOperatorAlgebra₃ 𝒪, ∀ x ∈ prods (fun i => (V i : Set (H i → ℂ))), T (P x) = P (T x) := fun P hP => by
      induction hP using Algebra.adjoin_induction with
      | mem a ha => exact fun x hx => (hT x hx).2 a ha
      | algebraMap c => intro x hx; simp [Module.algebraMap_end_apply]
      | add a b _ _ ha hb => intro x hx; simp [ha x hx, hb x hx]
      | mul a b ha' hb' ha hb =>
        intro x hx
        simp only [Module.End.mul_apply]
        rw [ha _ (stable_of_mem_operatorAlgebra hst b hb' x hx), hb x hx]
    have heig : ∀ J, ∃ d : ℂ, T (bE e J) = d • bE e J := fun J => by
      obtain ⟨c, hc⟩ := hrep _ (hT _ (hmem J)).1
      obtain ⟨P, hP, h1, h2⟩ := pick (𝒪 := 𝒪) h e c J (fun i => (e i (J i) : H i → ℂ)) (fun i => (e i (J i)).2)
      refine ⟨c J, ?_⟩
      have h3 := hcomm P hP _ (hmem J)
      have h1' : P (bE e J) = bE e J := h1
      have h4 : P (T (bE e J)) = c J • bE e J := by rw [← hc]; exact h2
      rw [h1'] at h3
      exact h3.trans h4
    choose d hd using heig
    have hconst : ∀ J, d J = d J1 := fun J => by
      obtain ⟨P, hP, h1, -⟩ := exists_operator_map_tensor_basis (𝒪 := 𝒪) h e ∅ J1 (fun i => (e i (J i) : H i → ℂ)) (fun i => (e i (J i)).2)
      have h1' : P (bE e J1) = bE e J := h1
      have h3 := hcomm P hP _ (hmem J1)
      rw [h1', hd J, hd J1, map_smul, h1'] at h3
      exact smul_left_injective ℂ (bE_ne_zero h e J) h3
    refine ⟨d J1, fun x hx => ?_⟩
    rw [hW] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨J, rfl⟩ := hx; rw [hd J, hconst J]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy, smul_add]
    | smul c x _ hx => rw [map_smul, hx, smul_comm]
end ten
end InducedModule.JacobsonDensityTensor
namespace InducedModule
theorem tensor_simple_holds : TensorProductSimple := fun _ _ _ _ h => JacobsonDensityTensor.simple_tensor_of_simple h
end InducedModule
end
end
