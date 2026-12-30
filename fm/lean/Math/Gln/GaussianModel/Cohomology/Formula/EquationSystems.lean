import Gln.GaussianModel.Cohomology.Formula.RelativeDimension

noncomputable section
namespace GaussianCohomology.Formula
open Matrix Filter Topology
variable {B B' N N' : Type} [Ring B] [Ring B'] [Ring N] [Ring N']

namespace System
variable (s t : System B) (φ : B →+* N) (b : B)

theorem mem_space {u} : u ∈ t.space φ ↔ ∃ v : t.ι → N, (∀ k, ∑ i, v i * φ (t.eqs i k) = 0) ∧ ∑ i, v i * φ (t.out i) = u := by
  simp [space, funext_iff, vecMul, dotProduct, Fintype.linearCombination_apply]

theorem mem_mk {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → B} {e : Matrix ι κ B} {u} :
    u ∈ space ⟨a, e⟩ φ ↔ ∃ v : ι → N, (∀ k, ∑ i, v i * φ (e i k) = 0) ∧ ∑ i, v i * φ (a i) = u := mem_space ..

theorem exists_elim {α β γ : Type} {p : (α ⊕ β → γ) → Prop} : (∃ v, p v) ↔ ∃ a b, p (Sum.elim a b) :=
  ⟨fun ⟨v, h⟩ => ⟨v ∘ .inl, v ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

def map (f : B → B') : System B' := ⟨f ∘ t.out, t.eqs.map f⟩
def top : System B := ⟨fun _ : Unit => 1, (0 : Matrix _ Empty B)⟩
protected def img : System B := ⟨(t.out · * b), t.eqs⟩
def sup : System B := ⟨Sum.elim s.out t.out, fromBlocks s.eqs 0 0 t.eqs⟩

def pull : System B := ⟨Sum.elim s.out 0, fromCols (fromBlocks s.eqs 0 0 t.eqs) (replicateCol Unit (Sum.elim (s.out · * b) (-t.out)))⟩

@[simp] theorem space_map (f : B →+* B') (φ : B' →+* N) : (t.map f).space φ = t.space (φ.comp f) := rfl
@[simp] theorem space_top : (top : System B).space φ = ⊤ := top_unique fun u _ => (mem_mk ..).2 ⟨fun _ => u, by simp⟩

@[simp] theorem space_img : (t.img b).space φ = img (t.space φ) (φ b) := by
  ext; rw [System.img, mem_mk]; simp [mem_space, Finset.sum_mul, mul_assoc]

@[simp] theorem space_sup : (s.sup t).space φ = s.space φ ⊔ t.space φ := by
  ext; rw [sup, mem_mk]; simp [Submodule.mem_sup, mem_space, exists_elim, and_assoc]

@[simp] theorem space_pull : (s.pull t b).space φ = s.space φ ⊓ pre (t.space φ) (φ b) := by
  ext; rw [pull, mem_mk]; simp [mem_space, exists_elim, ← mul_assoc, ← Finset.sum_mul, add_neg_eq_zero]
  exact ⟨fun ⟨v, ⟨w, ⟨a, b⟩, c⟩, e⟩ => ⟨⟨v, a, e⟩, w, b, e ▸ c.symm⟩, fun ⟨⟨v, a, e⟩, w, b, c⟩ => ⟨v, ⟨w, ⟨a, b⟩, e ▸ c.symm⟩, e⟩⟩

instance [RegularRing N] : Module.Finite N (t.space φ) := by unfold space; infer_instance

def full : Matrix t.ι (t.κ ⊕ Unit) B := fromCols t.eqs (replicateCol Unit t.out)

theorem ker_full : (t.full.map φ).vecMulLinear.ker = (t.eqs.map φ).vecMulLinear.ker ⊓ (Fintype.linearCombination N fun i => φ (t.out i)).ker := by
  ext; simp [full, funext_iff, vecMul, dotProduct, Fintype.linearCombination_apply]

variable [Norm N] [Neumann N] [Norm N'] [Neumann N']

def dim : ℝ := rdim N (t.space φ)

theorem dim_eq : t.dim φ = mrank (t.full.map φ) - mrank (t.eqs.map φ) := by
  rw [dim, space, dim_map, ← ker_full]; unfold mrank
  linarith [realDim_ker_add_lrank (t.full.map φ).vecMulLinear, realDim_ker_add_lrank (t.eqs.map φ).vecMulLinear]

theorem relDim_space : exc (s.space φ) (t.space φ) = (s.sup t).dim φ - t.dim φ := by rw [dim, space_sup]; rfl

@[simp] theorem dim_comp (j : N →+* N') : t.dim (j.comp φ) = t.dim φ := by simp only [dim_eq, RingHom.coe_comp, ← Matrix.map_map, mrank_map]

theorem relDim_space_comp (j : N →+* N') : exc (s.space (j.comp φ)) (t.space (j.comp φ)) = exc (s.space φ) (t.space φ) := by simp only [relDim_space, dim_comp]

theorem relDim_img_space_le_rank_commutator (f : N) : exc (img (t.space φ) f) (t.space φ) ≤ mrank (t.full.map fun b => φ b * f - f * φ b) := by
  let D := (t.full.map fun b => φ b * f - f * φ b).vecMulLinear
  let K := (t.eqs.map φ).vecMulLinear.ker
  let q := (pre (t.space φ) f).mkQ ∘ₗ Fintype.linearCombination N fun i => φ (t.out i)
  have e : exc (img (t.space φ) f) (t.space φ) = rdim N (K.map q) := by rw [relDim_img_eq_relDim_pre, relDim_eq_sub_inf, Submodule.map_comp, dim_map, Submodule.ker_mkQ]; rfl
  have l : K ⊓ D.ker ≤ K ⊓ q.ker := fun v ⟨a, d⟩ => ⟨a, by
    replace a : ∀ k, ∑ i, v i * φ (t.eqs i k) = 0 := congrFun a
    replace d : ∀ k, ∑ i, v i * (φ (t.full i k) * f - f * φ (t.full i k)) = 0 := congrFun d
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← mul_assoc, ← Finset.sum_mul] at d
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_space ..).2 ⟨(v · * f), fun k => (d (.inl k)).symm.trans (mul_eq_zero_of_left (a k) _), (d (.inr ())).symm⟩)⟩
  have : rdim N (K.map D) ≤ mrank _ := dim_mono LinearMap.map_le_range
  linarith [dim_map q K, dim_map D K, dim_mono l]

end System

variable {B C : Subring N} {U V : Submodule N N} {f : N}

theorem System.definable (t : System B') {φ : B' →+* N} (h : ∀ b, φ b ∈ B) : Definable B (t.space φ) := ⟨t.map (φ.codRestrict B h), rfl⟩

namespace Definable

theorem mono (h : Definable B U) (l : B ≤ C) : Definable C U := let ⟨t, e⟩ := h; e ▸ t.definable fun b => l b.2

theorem lift (h : Definable B U) (φ : B' →+* N) (l : B ≤ φ.range) : ∃ t : System B', t.space φ = U := by
  obtain ⟨t, rfl⟩ := h
  choose s e using fun b : B => l b.2
  exact ⟨t.map s, by ext; rw [System.map, System.mem_mk]; simp [System.mem_space, e]⟩

@[simp] protected theorem top : Definable B ⊤ := ⟨.top, by simp⟩
protected theorem img (h : Definable B U) (m : f ∈ B) : Definable B (img U f) := let ⟨t, e⟩ := h; ⟨t.img ⟨f, m⟩, by simp [e]⟩
@[simp] protected theorem bot : Definable B ⊥ := by simpa using Definable.top.img B.zero_mem
protected theorem span (m : f ∈ B) : Definable B (N ∙ f) := img_top (f := f) ▸ Definable.top.img m
protected theorem sup : Definable B U → Definable B V → Definable B (U ⊔ V) | ⟨s, a⟩, ⟨t, b⟩ => ⟨s.sup t, by simp [a, b]⟩
protected theorem inf : Definable B U → Definable B V → Definable B (U ⊓ V) | ⟨s, a⟩, ⟨t, b⟩ => ⟨s.pull t 1, by ext; simp [a, b]⟩
protected theorem pre (h : Definable B U) (m : f ∈ B) : Definable B (pre U f) := let ⟨t, e⟩ := h; ⟨.pull .top t ⟨f, m⟩, by simp [e]⟩

protected theorem iSup {ι : Type*} [Finite ι] {U : ι → Submodule N N} (h : ∀ i, Definable B (U i)) : Definable B (⨆ i, U i) :=
  SupClosed.iSup_mem (s := {U | Definable B U}) (fun _ a _ b => Definable.sup a b) Definable.bot h

protected theorem iInf {ι : Type*} [Finite ι] {U : ι → Submodule N N} (h : ∀ i, Definable B (U i)) : Definable B (⨅ i, U i) :=
  InfClosed.iInf_mem (s := {U | Definable B U}) (fun _ a _ b => Definable.inf a b) Definable.top h

theorem eventually {ι : Type*} {l : Filter ι} {C : ι → Subring N} (h : Definable B U) (m : ∀ b ∈ B, ∀ᶠ i in l, b ∈ C i) : ∀ᶠ i in l, Definable (C i) U := by
  obtain ⟨t, rfl⟩ := h
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k => m _ (t.full i k).2] with _ h
  exact ⟨⟨fun i => ⟨_, h i (.inr ())⟩, .of fun i k => ⟨_, h i (.inl k)⟩⟩, rfl⟩

theorem keeps (h : Definable B U) (c : ∀ b ∈ B, Commute b f) : f ∈ keeping U := by
  obtain ⟨t, rfl⟩ := h
  intro u m
  obtain ⟨v, a, rfl⟩ := (System.mem_space ..).1 m
  have e (b : t.ι → B) : ∑ i, v i * f * B.subtype (b i) = (∑ i, v i * B.subtype (b i)) * f := by simp [Finset.sum_mul, (c _ (b _).2).right_comm]
  exact (System.mem_space ..).2 ⟨(v · * f), fun k => by rw [e, a, zero_mul], e _⟩

theorem finite [RegularRing N] (h : Definable B U) : Module.Finite N U := let ⟨_, e⟩ := h; e ▸ inferInstance

theorem exists_idem (h : Definable B U) [RegularRing B] : ∃ e ∈ B, e * e = e ∧ N ∙ e = U := by
  classical
  obtain ⟨t, rfl⟩ := h
  obtain ⟨Q, q⟩ := exists_quasi_matrix t.eqs
  let a := (1 - t.eqs * Q) * replicateCol Unit t.out
  obtain ⟨P, p⟩ := exists_quasi_matrix a
  have mem (u : N) : u ∈ t.space B.subtype ↔ ∃ v, (v ᵥ* a.map B.subtype) () = u := by
    have z : (1 - t.eqs * Q) * t.eqs = 0 := by simp [Matrix.sub_mul, q]
    constructor
    · rintro ⟨v, (m : v ᵥ* _ = 0), rfl⟩
      refine ⟨v, ?_⟩
      simp only [a, Matrix.sub_mul, Matrix.one_mul, Matrix.map_sub _ (map_sub B.subtype), Matrix.map_mul, vecMul_sub, ← vecMul_vecMul, m, zero_vecMul, sub_zero]; rfl
    rintro ⟨v, rfl⟩
    refine ⟨v ᵥ* (1 - t.eqs * Q).map B.subtype, show _ ᵥ* _ = 0 by rw [vecMul_vecMul, ← Matrix.map_mul, z]; simp, ?_⟩
    rw [Matrix.map_mul, ← vecMul_vecMul]; rfl
  refine ⟨(P * a) () (), Subtype.prop _, ?_, le_antisymm ((Submodule.span_singleton_le_iff_mem ..).2 ((mem _).2 ⟨(P () ·), by simp [mul_apply, vecMul, dotProduct]⟩)) fun u m => ?_⟩
  · have : P * a * (P * a) = P * a := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, p]
    exact congrArg Subtype.val (Eq.trans (by rw [mul_apply (M := P * a)]; simp) (congrFun₂ this () ()) : (P * a) () () * (P * a) () () = _)
  obtain ⟨v, rfl⟩ := (mem u).1 m
  refine Submodule.mem_span_singleton.2 ⟨(v ᵥ* a.map B.subtype) (), ?_⟩
  conv_rhs => rw [← p, Matrix.mul_assoc, Matrix.map_mul, ← vecMul_vecMul, vecMul, dotProduct, Fintype.sum_unique]
  rfl

variable [Norm N] [Neumann N]

theorem tendsto {ι : Type*} {l : Filter ι} {f : ι → N} (h : Definable B U) (c : ∀ b ∈ B, Tendsto (fun i => ‖b * f i - f i * b‖) l (𝓝 0)) :
    Tendsto (fun i => exc (img U (f i)) U) l (𝓝 0) := by
  obtain ⟨t, rfl⟩ := h
  refine squeeze_zero (by simp) (fun i => (t.relDim_img_space_le_rank_commutator ..).trans (mrank_le_sum _)) ?_
  simpa using tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun k _ => c _ (t.full i k).2

end Definable
end GaussianCohomology.Formula
