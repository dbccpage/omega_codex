import Mathlib
noncomputable section
open scoped TensorProduct
namespace ArtinSoluble.L.BerkovichSpaces
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] (I : Type) {J : Type}

variable {𝕜 I} in
def IsCylinderAnalytic (s : Finset I) (F : (I → 𝕜) → 𝕜) : Prop := ∃ G : (s → 𝕜) → 𝕜, (∀ v, AnalyticAt 𝕜 G v) ∧ ∀ u, F u = G fun i => u i

variable {𝕜 I} in
theorem IsCylinderAnalytic.rename {s : Finset I} {t : Finset J} {F : (I → 𝕜) → 𝕜} (h : IsCylinderAnalytic s F) (f : I → J) (hf : ∀ i ∈ s, f i ∈ t) :
    IsCylinderAnalytic t fun u => F (u ∘ f) := by
  obtain ⟨G, hG, e⟩ := h
  exact ⟨fun v => G fun i => v ⟨f i, hf i i.2⟩, fun v => (hG _).comp
    ((ContinuousLinearMap.pi fun i : s => ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : t => 𝕜) ⟨f i, hf i i.2⟩).analyticAt v), fun u => e _⟩

open Classical in
def cylinderAlgebra : Subalgebra 𝕜 ((I → 𝕜) → 𝕜) where
  carrier := {F | ∃ s, IsCylinderAnalytic s F}
  algebraMap_mem' c := ⟨∅, fun _ => c, fun _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨s, h⟩ ⟨t, k⟩ => by
    obtain ⟨G, hG, e⟩ := h.rename id (t := s ∪ t) fun i hi => by simp [hi]
    obtain ⟨G', hG', e'⟩ := k.rename id (t := s ∪ t) fun i hi => by simp [hi]
    exact ⟨_, G + G', fun v => (hG v).add (hG' v), fun u => congrArg₂ (· + ·) (e u) (e' u)⟩
  mul_mem' := fun ⟨s, h⟩ ⟨t, k⟩ => by
    obtain ⟨G, hG, e⟩ := h.rename id (t := s ∪ t) fun i hi => by simp [hi]
    obtain ⟨G', hG', e'⟩ := k.rename id (t := s ∪ t) fun i hi => by simp [hi]
    exact ⟨_, G * G', fun v => (hG v).mul (hG' v), fun u => congrArg₂ (· * ·) (e u) (e' u)⟩

def CylinderFunction : Type := cylinderAlgebra 𝕜 I
instance : CommRing (CylinderFunction 𝕜 I) := inferInstanceAs (CommRing (cylinderAlgebra 𝕜 I))
instance : Algebra 𝕜 (CylinderFunction 𝕜 I) := inferInstanceAs (Algebra 𝕜 (cylinderAlgebra 𝕜 I))
instance : FunLike (CylinderFunction 𝕜 I) (I → 𝕜) 𝕜 := ⟨Subtype.val, Subtype.val_injective⟩

abbrev Ext : Type := ExteriorAlgebra 𝕜 (I →₀ 𝕜)

def Form : Type := CylinderFunction 𝕜 I ⊗[𝕜] Ext 𝕜 I
instance : Ring (Form 𝕜 I) := inferInstanceAs (Ring (CylinderFunction 𝕜 I ⊗[𝕜] Ext 𝕜 I))
instance : Algebra 𝕜 (Form 𝕜 I) := inferInstanceAs (Algebra 𝕜 (CylinderFunction 𝕜 I ⊗[𝕜] Ext 𝕜 I))

variable {𝕜 I}
namespace CylinderFunction
def mk (F : (I → 𝕜) → 𝕜) (h : ∃ s, IsCylinderAnalytic s F) : CylinderFunction 𝕜 I := ⟨F, h⟩
@[simp] theorem coe_mk (F : (I → 𝕜) → 𝕜) (h) : ⇑(mk F h) = F := rfl
theorem isCyl (F : CylinderFunction 𝕜 I) : ∃ s, IsCylinderAnalytic s F := F.2
@[ext] theorem ext {F G : CylinderFunction 𝕜 I} (h : ∀ u, F u = G u) : F = G := DFunLike.ext _ _ h
def ev (u : I → 𝕜) : CylinderFunction 𝕜 I →ₐ[𝕜] 𝕜 := (Pi.evalAlgHom 𝕜 _ u).comp (cylinderAlgebra 𝕜 I).val
section
variable (F G : CylinderFunction 𝕜 I) (u : I → 𝕜) (c : 𝕜)
@[simp] theorem ev_apply : ev u F = F u := rfl
@[simp] theorem zero_apply : (0 : CylinderFunction 𝕜 I) u = 0 := rfl
@[simp] theorem one_apply : (1 : CylinderFunction 𝕜 I) u = 1 := rfl
@[simp] theorem add_apply : (F + G) u = F u + G u := rfl
@[simp] theorem sub_apply : (F - G) u = F u - G u := rfl
@[simp] theorem neg_apply : (-F) u = -F u := rfl
@[simp] theorem mul_apply : (F * G) u = F u * G u := rfl
@[simp] theorem pow_apply (n : ℕ) : (F ^ n) u = F u ^ n := rfl
@[simp] theorem smul_apply : (c • F) u = c * F u := rfl
@[simp] theorem algebraMap_apply : algebraMap 𝕜 (CylinderFunction 𝕜 I) c u = c := rfl
end

def unary (g : 𝕜 → 𝕜) (hg : ∀ t, AnalyticAt 𝕜 g t) (i : I) : CylinderFunction 𝕜 I :=
  mk (fun u => g (u i)) ⟨{i}, fun v => g (v ⟨i, by simp⟩), fun v => (hg _).comp
    ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ({i} : Finset I) => 𝕜) ⟨i, by simp⟩).analyticAt v), fun _ => rfl⟩
def X (i : I) : CylinderFunction 𝕜 I := unary id (fun _ => analyticAt_id) i
@[simp] theorem X_apply (i : I) (u : I → 𝕜) : (X i : CylinderFunction 𝕜 I) u = u i := rfl

def inv [IsUltrametricDist 𝕜] (ε : ℝ) (i : I) : CylinderFunction 𝕜 I :=
  unary (fun t => if 0 < ε ∧ ε < ‖t‖ then t⁻¹ else 0) (fun t => by
    by_cases hε : 0 < ε
    · by_cases h : ε < ‖t‖
      · refine (analyticAt_inv (norm_pos_iff.1 (hε.trans h))).congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with s hs
        exact (if_pos ⟨hε, hs⟩).symm
      · refine (analyticAt_const (v := 0)).congr ?_
        filter_upwards [(IsUltrametricDist.isOpen_closedBall (0 : 𝕜) hε.ne').mem_nhds (mem_closedBall_zero_iff.2 (not_lt.1 h))] with s hs
        exact (if_neg fun k => (mem_closedBall_zero_iff.1 hs).not_gt k.2).symm
    · simpa [hε] using analyticAt_const) i
theorem inv_apply [IsUltrametricDist 𝕜] (ε : ℝ) (i : I) (u : I → 𝕜) :
    (inv ε i : CylinderFunction 𝕜 I) u = if 0 < ε ∧ ε < ‖u i‖ then (u i)⁻¹ else 0 := rfl

def rename (f : I → J) : CylinderFunction 𝕜 I →ₐ[𝕜] CylinderFunction 𝕜 J where
  toFun F := mk (fun u => F (u ∘ f)) (by
    classical
    obtain ⟨s, h⟩ := F.isCyl
    exact ⟨s.image f, h.rename f fun i hi => Finset.mem_image_of_mem f hi⟩)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem rename_apply (f : I → J) (F : CylinderFunction 𝕜 I) (u : J → 𝕜) : rename f F u = F (u ∘ f) := rfl

variable [CompleteSpace 𝕜]
open Classical in
theorem exists_hasDerivAt_update (i : I) (F : CylinderFunction 𝕜 I) :
    ∃ F' : CylinderFunction 𝕜 I, ∀ u, HasDerivAt (fun t => F (Function.update u i t)) (F' u) (u i) := by
  obtain ⟨s, G, hG, e⟩ := F.isCyl
  let v : s → 𝕜 := fun j => if j.1 = i then 1 else 0
  refine ⟨mk (fun u => fderiv 𝕜 G (fun j => u j) v) ⟨s, fun w => fderiv 𝕜 G w v,
    fun w => ((ContinuousLinearMap.apply 𝕜 𝕜 v).analyticAt _).comp (hG w).fderiv, fun _ => rfl⟩, fun u => ?_⟩
  have : HasDerivAt (fun t (j : s) => Function.update u i t j) v (u i) := hasDerivAt_pi.2 fun j => by
    by_cases h : j.1 = i
    · simpa [v, h] using hasDerivAt_id' (u i)
    · simpa [v, h] using hasDerivAt_const (u i) (u j)
  simp only [e]
  exact (hG fun j => u j).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ this (by simp)

def pd (i : I) : CylinderFunction 𝕜 I →ₗ[𝕜] CylinderFunction 𝕜 I where
  toFun F := (exists_hasDerivAt_update i F).choose
  map_add' F G := ext fun u => ((exists_hasDerivAt_update i (F + G)).choose_spec u).unique
    (((exists_hasDerivAt_update i F).choose_spec u).add ((exists_hasDerivAt_update i G).choose_spec u))
  map_smul' c F := ext fun u => ((exists_hasDerivAt_update i (c • F)).choose_spec u).unique (((exists_hasDerivAt_update i F).choose_spec u).const_mul c)
open Classical in
theorem hasDerivAt_partialDeriv (i : I) (F : CylinderFunction 𝕜 I) (u : I → 𝕜) : HasDerivAt (fun t => F (Function.update u i t)) (pd i F u) (u i) :=
  (exists_hasDerivAt_update i F).choose_spec u
theorem partialDeriv_eq_zero_of_not_mem {s : Finset I} {F : CylinderFunction 𝕜 I} (h : IsCylinderAnalytic s F) {i : I} (hi : i ∉ s) : pd i F = 0 := ext fun u => by
  obtain ⟨G, -, e⟩ := h
  refine (hasDerivAt_partialDeriv i F u).unique ?_
  have (j : s) : j.1 ≠ i := fun k => hi (k ▸ j.2)
  simpa [e, this] using hasDerivAt_const (u i) (G fun j => u j)
end CylinderFunction

namespace Form
def tensor : Form 𝕜 I ≃ₐ[𝕜] CylinderFunction 𝕜 I ⊗[𝕜] Ext 𝕜 I := AlgEquiv.refl
def fn : CylinderFunction 𝕜 I →ₐ[𝕜] Form 𝕜 I := tensor.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
def ofExt : Ext 𝕜 I →ₐ[𝕜] Form 𝕜 I := tensor.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
def dX (i : I) : Form 𝕜 I := ofExt (ExteriorAlgebra.ι 𝕜 (Finsupp.single i 1))
def coeff (l : Ext 𝕜 I →ₗ[𝕜] 𝕜) : Form 𝕜 I →ₗ[𝕜] CylinderFunction 𝕜 I :=
  (TensorProduct.rid 𝕜 _).toLinearMap ∘ₗ l.lTensor _ ∘ₗ tensor.toLinearMap
def body : Form 𝕜 I →ₐ[𝕜] CylinderFunction 𝕜 I :=
  (Algebra.TensorProduct.lift (.id 𝕜 _) ((Algebra.ofId 𝕜 _).comp ExteriorAlgebra.algebraMapInv) fun _ _ => .all _ _).comp tensor.toAlgHom
def deg (k : ℤ) : Submodule 𝕜 (Form 𝕜 I) := .span 𝕜 {ω | ∃ (F : CylinderFunction 𝕜 I) (l : List I), l.length = k ∧ ω = fn F * (l.map dX).prod}
def sign : Form 𝕜 I →ₐ[𝕜] Form 𝕜 I :=
  tensor.symm.toAlgHom.comp ((Algebra.TensorProduct.map (.id 𝕜 _) CliffordAlgebra.involute).comp tensor.toAlgHom)
def rename (f : I → J) : Form 𝕜 I →ₐ[𝕜] Form 𝕜 J :=
  tensor.symm.toAlgHom.comp ((Algebra.TensorProduct.map (CylinderFunction.rename f) (ExteriorAlgebra.map (Finsupp.lmapDomain 𝕜 𝕜 f))).comp tensor.toAlgHom)

variable [CompleteSpace 𝕜]
theorem finite_support_partialDeriv_mul_dX (F : CylinderFunction 𝕜 I) : (Function.support fun i => fn (CylinderFunction.pd i F) * dX i).Finite := by
  obtain ⟨s, h⟩ := F.isCyl
  refine s.finite_toSet.subset fun i hi => by_contra fun k => hi ?_
  simp [CylinderFunction.partialDeriv_eq_zero_of_not_mem h k]
def dFn : CylinderFunction 𝕜 I →ₗ[𝕜] Form 𝕜 I where
  toFun F := ∑ᶠ i, fn (CylinderFunction.pd i F) * dX i
  map_add' F G := by simp only [map_add, add_mul]; exact finsum_add_distrib (finite_support_partialDeriv_mul_dX F) (finite_support_partialDeriv_mul_dX G)
  map_smul' c F := by simp only [map_smul, smul_mul_assoc]; exact (smul_finsum' c (finite_support_partialDeriv_mul_dX F)).symm
def d : Form 𝕜 I →ₗ[𝕜] Form 𝕜 I :=
  TensorProduct.lift ((LinearMap.mul 𝕜 (Form 𝕜 I)).compl₁₂ dFn ofExt.toLinearMap) ∘ₗ tensor.toLinearMap
end Form
end ArtinSoluble.L.BerkovichSpaces
