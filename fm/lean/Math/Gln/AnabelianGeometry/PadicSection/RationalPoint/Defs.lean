import Gln.AnabelianGeometry.PadicSection.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open SectionsAndComplements.FunctionField₂
open scoped Pointwise

section Group
variable (p : ℕ) {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

def proPKernel (I : Set G) : Subgroup G :=
  sInf {N | N.Normal ∧ IsOpen (N : Set G) ∧ (∃ e, N.index = p ^ e) ∧ I ⊆ N}

variable {p}

theorem mem_proPKernel {I : Set G} {x : G} : x ∈ proPKernel p I ↔
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → (∃ e, N.index = p ^ e) → I ⊆ N → x ∈ N := by
  simp only [proPKernel, Subgroup.mem_sInf, Set.mem_setOf_eq, and_imp]

theorem subset_proPKernel (I : Set G) : I ⊆ proPKernel p I :=
  fun _ hx => mem_proPKernel.2 fun _ _ _ _ h => h hx

theorem map_mem_proPKernel [Fact p.Prime] {I : Set G} {I' : Set G'} (f : G →* G')
    (hf : Continuous f) (hI : ∀ x ∈ I, f x ∈ I') {x : G} (hx : x ∈ proPKernel p I) :
    f x ∈ proPKernel p I' := by
  refine mem_proPKernel.2 fun N hN ho ⟨e, he⟩ h =>
    mem_proPKernel.1 hx (N.comap f) inferInstance (ho.preimage hf) ?_ fun y hy => h (hI y hy)
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow Fact.out).1 (he ▸ N.relIndex_dvd_index_of_normal f.range)
  exact ⟨d, by rw [Subgroup.index_comap, hd]⟩

end Group

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

def proKernel (C : Set (ValuationSubring X.Ω)) : Subgroup X.Galois :=
  (proPKernel p {σ : X.geometric.fixingSubgroup | ∃ w ∉ C, IsPlace X.k w ∧ Inertial w σ.1}).map
    X.geometric.fixingSubgroup.subtype

abbrev decomposition (w : ValuationSubring X.Ω) : Subgroup X.Galois :=
  MulAction.stabilizer X.Galois w

structure IsProPoint (S : X.Cover) (w : ValuationSubring X.Ω) : Prop where
  isPlace : IsPlace X.k w
  exists_smul_eq : ∀ σ ∈ S.fixingSubgroup, ∃ τ : X.Galois, τ • w = w ∧ τ⁻¹ * σ ∈ proKernel X ∅

structure Constants where
  ι : PadicAlgCl p →+* X.Ω
  ι_algebraMap : ∀ a : ℚ_[p],
    ι (algebraMap ℚ_[p] (PadicAlgCl p) a) = algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k a)
  isAlgebraic_iff : ∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ b, ι b = a
  Γ : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  isOpen : IsOpen (Γ : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
  fixed_iff : ∀ a, (∀ σ ∈ Γ, σ a = a) ↔ ∃ b : X.k, algebraMap X.k X.Ω b = ι a
  res : X.Galois →* Γ
  ι_res : ∀ σ a, ι ((res σ).1 a) = σ (ι a)
  continuous : Continuous res
  surjective : Function.Surjective res
  ker : res.ker = X.geometric.fixingSubgroup

def ProPExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (S : X.Cover), p ≠ 2 → X.IsSection S →
    X.NeighbourhoodsPrimeTo p S → ∃ w, IsProPoint X S w

def ProPUniqueness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Curve p) (S : X.Cover) (w w' : ValuationSubring X.Ω), p ≠ 2 →
    X.IsSection S → IsProPoint X S w → IsProPoint X S w' → w' ∈ X.fibre ⊥ w

end MainClauses.AnabelianReciprocity.PadicSection.Point
