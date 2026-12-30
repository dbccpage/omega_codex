import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Defs

namespace PadicSections
namespace G

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def OpenKernelPermHom (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) : Type :=
  {φ : G →* Equiv.Perm (Fin n) // IsOpen ((φ.ker : Subgroup G) : Set G)}

theorem openKernelPermHom_ext {d n : ℕ} (x : Fin d → G)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G))
    (φ ψ : OpenKernelPermHom G n) (h : ∀ i, φ.1 (x i) = ψ.1 (x i)) : φ.1 = ψ.1 := by
  let E : Subgroup G := MonoidHom.eqLocus φ.1 ψ.1
  have hE : Subgroup.closure (Set.range x) ≤ E :=
    (Subgroup.closure_le E).mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  have hker : φ.1.ker ⊓ ψ.1.ker ≤ E := by
    intro g hg
    change φ.1 g = ψ.1 g
    rw [(MonoidHom.mem_ker).mp hg.1, (MonoidHom.mem_ker).mp hg.2]
  have hEo : IsOpen (E : Set G) := Subgroup.isOpen_mono hker (φ.2.inter ψ.2)
  have hEc : IsClosed (E : Set G) := Subgroup.isClosed_of_isOpen E hEo
  have : (E : Set G) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hx.closure_eq]
    exact closure_minimal (fun g hg => hE hg) hEc
  refine MonoidHom.ext fun g => ?_
  have hg : g ∈ (E : Set G) := by rw [this]; trivial
  exact hg

theorem finite_openKernelPermHom {d n : ℕ} (x : Fin d → G)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)) :
    Finite (OpenKernelPermHom G n) := by
  refine Finite.of_injective (fun φ : OpenKernelPermHom G n => fun i => φ.1 (x i)) (fun φ ψ h => ?_)
  exact Subtype.ext (openKernelPermHom_ext x hx φ ψ (fun i => congrFun h i))
end

theorem characteristicOpenSubgroupBasis_holds : FinitelyGeneratedProfiniteOpenBasis := by
  intro G _ _ _ _ _ d x hx V hVn hVo
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  let n := Nat.card (G ⧸ V)
  let e : G ⧸ V ≃ Fin n := Finite.equivFin (G ⧸ V)
  let φV : G →* Equiv.Perm (Fin n) :=
    (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom G (G ⧸ V))
  have hkerV : φV.ker = V := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      have h1 : MulAction.toPermHom G (G ⧸ V) g = 1 :=
        (Equiv.permCongrHom e).injective (by rw [map_one]; exact h)
      have h2 : g • ((1 : G) : G ⧸ V) = ((1 : G) : G ⧸ V) := by
        have := congrArg (fun p : Equiv.Perm (G ⧸ V) => p ((1 : G) : G ⧸ V)) h1
        simpa using this
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at h2
      simpa using V.inv_mem h2
    · intro hg
      have h1 : MulAction.toPermHom G (G ⧸ V) g = 1 := by
        ext q
        induction q using QuotientGroup.induction_on with
        | H a =>
          change g • (a : G ⧸ V) = (a : G ⧸ V)
          rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
          have : (g * a)⁻¹ * a = a⁻¹ * g⁻¹ * a⁻¹⁻¹ := by group
          rw [this]
          exact hVn.conj_mem _ (V.inv_mem hg) _
      show (Equiv.permCongrHom e) (MulAction.toPermHom G (G ⧸ V) g) = 1
      rw [h1, map_one]
  let φV' : OpenKernelPermHom G n := ⟨φV, by rw [hkerV]; exact hVo⟩
  have := finite_openKernelPermHom (n := n) x hx
  let U : Subgroup G := ⨅ φ : OpenKernelPermHom G n, φ.1.ker
  refine ⟨U, Subgroup.normal_iInf_normal (fun φ => φ.1.normal_ker), ?_, ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun φ => φ.2
  · intro g hg
    rw [← hkerV]
    exact (Subgroup.mem_iInf.mp hg) φV'
  · intro σ hσ g hg
    rw [Subgroup.mem_iInf] at hg ⊢
    intro φ
    let ψ : OpenKernelPermHom G n := ⟨φ.1.comp σ.toMonoidHom, by
      have : ((φ.1.comp σ.toMonoidHom).ker : Set G) = σ ⁻¹' (φ.1.ker : Set G) := by
        ext y; exact Iff.rfl
      rw [this]; exact φ.2.preimage hσ⟩
    exact hg ψ

end G
end PadicSections
