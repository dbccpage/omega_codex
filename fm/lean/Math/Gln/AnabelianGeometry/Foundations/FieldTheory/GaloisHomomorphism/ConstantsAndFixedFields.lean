import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionAutomorphisms

open HE

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem const_of_mem_kSet {p : ℕ} [CharP ka p] (hp : p.Prime) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    x ∈ constSet ka (AlgebraicClosure K) := by
  obtain ⟨n, hn, hxn⟩ := hx
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  have hit : ∀ j : ℕ, x ^ (p ^ (n * j)) = x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hxn]
  refine ⟨n, hn, ?_⟩
  rw [Nat.card_eq_fintype_card, hf, ← pow_mul, mul_comm]
  exact hit f

theorem mem_Kk_of_mem_kSet {p : ℕ} [CharP ka p] (hp : p.Prime) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    x ∈ ConstantFieldCompositum₃ ka K :=
  IntermediateField.subset_adjoin K _ (const_of_mem_kSet (ka := ka) hp hx)

theorem alg_mem (F : IntermediateField (ConstantFieldCompositum₃ ka K) (Cl K)) (x : K) : algebraMap K (Cl K) x ∈ F :=
  F.algebraMap_mem (⟨algebraMap K (Cl K) x, (ConstantFieldCompositum₃ ka K).algebraMap_mem x⟩ : ConstantFieldCompositum₃ ka K)

def restrictScalarsAbsGalois (F : IntermediateField (ConstantFieldCompositum₃ ka K) (Cl K)) : (Cl K ≃ₐ[F] Cl K) →* GK K where
  toFun u := AlgEquiv.ofRingEquiv (f := u.toRingEquiv) (fun x => u.commutes ⟨_, alg_mem F x⟩)
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

theorem restrictScalarsAbsGalois_apply (F : IntermediateField (ConstantFieldCompositum₃ ka K) (Cl K)) (u : Cl K ≃ₐ[F] Cl K) (x : Cl K) :
    restrictScalarsAbsGalois F u x = u x := rfl

theorem restrictScalarsAbsGalois_fixF (F : IntermediateField (ConstantFieldCompositum₃ ka K) (Cl K)) (u : Cl K ≃ₐ[F] Cl K) :
    ∀ y ∈ F, restrictScalarsAbsGalois F u y = y := fun y hy => u.commutes ⟨y, hy⟩

theorem fix_adjoin (σ : GK K) (s : Set (Cl K)) (hs : ∀ x ∈ s, σ x = x) :
    ∀ y ∈ IntermediateField.adjoin K s, σ y = y := by
  have hle : IntermediateField.adjoin K s ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro g hg
    have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (GK K) x := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hs x hx
    have := hst hg
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
  intro y hy
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) σ (Subgroup.mem_zpowers σ)

end ConstantExtensionAutomorphisms
end G
end PadicSections
