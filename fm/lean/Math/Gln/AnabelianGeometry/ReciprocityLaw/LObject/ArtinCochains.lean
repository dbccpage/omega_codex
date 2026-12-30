import Gln.AnabelianGeometry.ReciprocityLaw.LObjectArtinStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ArtinIntegration

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
open Matrix Function
open scoped RightActions

variable {G M N A B R ι : Type} [AddCommGroup M] [AddCommGroup N] {n : ℕ}

theorem differential_map (L : M → N) (hL : ∀ a b, L (a + b) = L a + L b) (f : (Fin n → G) → M) (z) :
    cochainDifferential (fun z => L (f z)) z = L (cochainDifferential f z) := by
  change _ = AddMonoidHom.mk' L hL _
  simp only [cochainDifferential, map_sum, map_zsmul]
  rfl

theorem differential_sub (f g : (Fin n → G) → M) (z) : cochainDifferential (fun z => f z - g z) z =
    cochainDifferential f z - cochainDifferential g z := by
  simp [cochainDifferential, smul_sub]

theorem differential_comp (α : G → G) (f : (Fin n → G) → M) (z) :
    cochainDifferential (fun z => f fun j => α (z j)) z = cochainDifferential f fun j => α (z j) := rfl

theorem differential_apply_zero (f : G → M) (z : Fin 2 → G) :
    cochainDifferential (fun z => f (z 0)) z = f (z 1) - f (z 0) := by
  simp [cochainDifferential, sub_eq_add_neg]

theorem differential_cons (f : (Fin (n + 1) → G) → M) (g : G) (z) :
    cochainDifferential f (Fin.cons g z) = f z - cochainDifferential (fun z => f (Fin.cons g z)) z := by
  rw [cochainDifferential, Fin.sum_univ_succ]
  simp [cochainDifferential, pow_succ, sub_eq_add_neg]
  rfl

theorem differential_differential (f : (Fin n → G) → M) (z) :
    cochainDifferential (cochainDifferential f) z = 0 := by
  induction n with
  | zero => simp [cochainDifferential, empty_eq]
  | succ n ih =>
    cases z using Fin.consCases
    simp only [differential_cons, differential_sub, ih, sub_zero, sub_self]

variable [Group G] [TopologicalSpace G] [TopologicalSpace M]

theorem exists_primitive {f : (Fin (n + 1) → G) → M} (hf : Continuous f)
    (h : ∀ z, cochainDifferential f z = 0) :
    ∃ b, Continuous b ∧ ∀ z, cochainDifferential b z = f z :=
  ⟨fun z => f (Fin.cons 1 z), by fun_prop, fun z => by
    rw [eq_comm, ← sub_eq_zero, ← differential_cons, h]⟩

variable [Ring A] [Ring B] [Ring R] [Module Aᵐᵒᵖ M]

structure IsCochain (γ : G → A) (f : (Fin n → G) → M) : Prop where
  continuous : Continuous f
  equivariant : ∀ z g, f (fun j => z j * g) = f z <• γ g

theorem IsCochain.differential [IsTopologicalAddGroup M] {γ : G → A} {f : (Fin n → G) → M}
    (h : IsCochain γ f) : IsCochain γ (cochainDifferential f) where
  continuous := continuous_finsetSum _ fun _ _ => (h.continuous.comp (by fun_prop)).zsmul _
  equivariant z g := by
    rw [← differential_comp (· * g), ← differential_map (fun m : M => m <• γ g) (smul_add _)]
    simp only [h.equivariant]

variable [Fintype ι] {π : A →+* B} {x D : ι → A}

theorem column_injective (h : IsExact π x D) : Injective fun t : A => D <• t := fun _ _ e =>
  sub_eq_zero.1 (h.injective _ fun i => (mul_sub ..).trans (sub_eq_zero.2 (congrFun e i)))

theorem dotProduct_eq_zero_iff (h : IsExact π x D) {u : ι → A} : x ⬝ᵥ u = 0 ↔ ∃ t : A, D <• t = u :=
  (h.exact₁ u).trans (exists_congr fun _ => funext_iff.symm)

theorem row_column (h : IsExact π x D) : x ⬝ᵥ D = 0 := (h.exact₁ D).2 ⟨1, by simp⟩

variable [TopologicalSpace A] [TopologicalSpace R]

structure Comparison (γ : G → A) (x D : ι → A) where
  φ₁ : (Fin 2 → G) → ι → A
  φ₂ : (Fin 3 → G) → A
  cochain₁ : IsCochain γ φ₁
  cochain₂ : IsCochain γ φ₂
  comm₁ : ∀ z, x ⬝ᵥ φ₁ z = γ (z 1) - γ (z 0)
  comm₂ : ∀ z, cochainDifferential φ₁ z = D <• φ₂ z

def Comparison.map {γ : G → A} (C : Comparison γ x D) (j : A →+* R) (hj : Continuous j) :
    Comparison (j ∘ γ) (j ∘ x) (j ∘ D) where
  φ₁ z := j ∘ C.φ₁ z
  φ₂ z := j (C.φ₂ z)
  cochain₁ := ⟨(Pi.continuous_postcomp hj).comp C.cochain₁.continuous, fun z g => by
    ext; simp [C.cochain₁.equivariant]⟩
  cochain₂ := ⟨hj.comp C.cochain₂.continuous, by simp [C.cochain₂.equivariant]⟩
  comm₁ z := by simp [← RingHom.map_dotProduct, C.comm₁]
  comm₂ z := by
    rw [differential_map (fun u : ι → A => j ∘ u) (by simp), C.comm₂]
    ext; simp

variable [IsTopologicalRing A] [CompactSpace A] [T2Space A] (h : IsExact π x D)
include h

theorem exists_continuous_preimage {Z : Type} [TopologicalSpace Z] {f : Z → ι → A} (hf : Continuous f)
    (hx : ∀ z, x ⬝ᵥ f z = 0) : ∃ t : Z → A, Continuous t ∧ ∀ z, D <• t z = f z := by
  choose t ht using fun z => (dotProduct_eq_zero_iff h).1 (hx z)
  exact ⟨t, (Continuous.isClosedEmbedding (by fun_prop) (column_injective h)).continuous_iff.2
    (hf.congr fun z => (ht z).symm), ht⟩

theorem IsCochain.exists_preimage {γ : G → A} {f : (Fin n → G) → ι → A} (hf : IsCochain γ f)
    (hx : ∀ z, x ⬝ᵥ f z = 0) : ∃ t : (Fin n → G) → A, IsCochain γ t ∧ ∀ z, D <• t z = f z := by
  obtain ⟨t, hc, ht⟩ := exists_continuous_preimage h hf.continuous hx
  exact ⟨t, ⟨hc, fun z g => column_injective h (by simp [mul_smul, ht, hf.equivariant])⟩, ht⟩

theorem nonempty_comparison [IsTopologicalGroup G] [TotallyDisconnectedSpace A] (γ : G →* A)
    (hγ : Continuous γ) (hπ : ∀ g, π (γ g) = 1) : Nonempty (Comparison γ x D) := by
  obtain ⟨σ, hc, hσ⟩ : ∃ σ : G → ι → A, Continuous σ ∧ ∀ g, x ⬝ᵥ σ g = γ g - 1 :=
    exists_continuous_lift (.mk' (x ⬝ᵥ ·) (dotProduct_add x))
      (continuous_const.dotProduct continuous_id) (by fun_prop) fun g => (h.exact₀ _).1 (by simp [hπ])
  let φ (z : Fin 2 → G) := σ (z 1 / z 0) <• γ (z 0)
  have hφ : IsCochain γ φ := ⟨by fun_prop, by simp [φ, mul_smul]⟩
  have comm (z) : x ⬝ᵥ φ z = γ (z 1) - γ (z 0) := by simp [φ, hσ, sub_mul, ← map_mul]
  obtain ⟨t, ht, e⟩ := hφ.differential.exists_preimage h fun z => by
    rw [← differential_map _ (dotProduct_add x)]
    simp only [comm, ← differential_apply_zero, differential_differential]
  exact ⟨φ, t, hφ, ht, comm, fun z => (e z).symm⟩

theorem Comparison.exists_homotopy {γ : G → A} (C : Comparison γ x D) (α : G →* G) (hα : Continuous α)
    {a : A} (ha : ∀ g, γ (α g) * a = a * γ g) (F : Lift x D a) :
    ∃ t : (Fin 2 → G) → A, IsCochain γ t ∧ (∀ z, D <• t z = C.φ₁ (α ∘ z) <• a - F.F₁ *ᵥ C.φ₁ z) ∧
      ∀ z, cochainDifferential t z = C.φ₂ (α ∘ z) * a - F.F₂ * C.φ₂ z := by
  have := C.cochain₁.continuous
  have hf : IsCochain γ fun z => C.φ₁ (fun j => α (z j)) <• a - F.F₁ *ᵥ C.φ₁ z :=
    ⟨by fun_prop, fun z g => by
      simp only [map_mul, C.cochain₁.equivariant, smul_sub, op_smul_op_smul, ha, mulVec_smul]⟩
  obtain ⟨t, ht, e⟩ := hf.exists_preimage h fun z => by
    simp [dotProduct_mulVec, F.comm₁, C.comm₁, sub_mul, mul_sub, ha]
  refine ⟨t, ht, e, fun z => column_injective h ?_⟩
  beta_reduce
  rw [← differential_map (fun t : A => D <• t) (by simp [add_smul])]
  simp only [e, differential_sub]
  rw [differential_map (fun u : ι → A => u <• a) (smul_add _), differential_map _ (mulVec_add F.F₁),
    differential_comp, C.comm₂, C.comm₂, mulVec_smul, F.comm₂]
  ext; simp [mul_sub, mul_assoc, comp_def]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
