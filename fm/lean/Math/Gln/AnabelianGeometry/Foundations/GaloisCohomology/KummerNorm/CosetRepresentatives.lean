import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

section
variable {K : Type} [Field K] (p : ℕ)

def constantsFixingSubgroup : Subgroup (GK K) where
  carrier := {g | ∀ x ∈ kSet (K := K) p, g x = x}
  mul_mem' := by
    intro a b ha hb x hx
    show a (b x) = x
    rw [hb x hx, ha x hx]
  one_mem' := fun x _ => rfl
  inv_mem' := by
    intro a ha x hx
    show a.symm x = x
    rw [AlgEquiv.symm_apply_eq, ha x hx]

variable {p}

theorem mem_constantsFixingSubgroup_iff {g : GK K} : g ∈ constantsFixingSubgroup (K := K) p ↔ ∀ x ∈ kSet (K := K) p, g x = x :=
  Iff.rfl

theorem mem_barPart_iff {g : GK K} : g ∈ barPart (K := K) p ⊤ ↔ g ∈ constantsFixingSubgroup (K := K) p := by
  simp [barPart, mem_constantsFixingSubgroup_iff]

theorem closure_pow_pow_mul_eq_self₃ {x : Cl K} {a : ℕ} (hx : x ^ (p ^ a) = x) (k : ℕ) :
    x ^ (p ^ (a * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem mul_mem_kSet₂ {x y : Cl K} (hx : x ∈ kSet (K := K) p) (hy : y ∈ kSet (K := K) p) :
    x * y ∈ kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, closure_pow_pow_mul_eq_self₃ hxa b]
  rw [mul_comm a b, closure_pow_pow_mul_eq_self₃ hyb a]

theorem one_mem_kSet : (1 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, one_pow _⟩

theorem prod_mem_constants {ι : Type*} (s : Finset ι) (x : ι → Cl K)
    (hx : ∀ i ∈ s, x i ∈ kSet (K := K) p) : (∏ i ∈ s, x i) ∈ kSet (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_kSet (K := K) (p := p)
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact mul_mem_kSet₂ (hx a (Finset.mem_insert_self a s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem constIso_map_prod {C : Type} [Field C] {j : Cl C → Cl K} (hj : ConstIso p j)
    {ι : Type*} (s : Finset ι) (x : ι → Cl C) (hx : ∀ i ∈ s, x i ∈ kSet (K := C) p) :
    j (∏ i ∈ s, x i) = ∏ i ∈ s, j (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hj.2.1
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    rw [(hj.2.2 _ (hx a (Finset.mem_insert_self a s)) _
      (prod_mem_constants s x fun i hi => hx i (Finset.mem_insert_of_mem hi))).2]
    rw [ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

theorem constIso_map_pow {C : Type} [Field C] {j : Cl C → Cl K} (hj : ConstIso p j)
    {x : Cl C} (hx : x ∈ kSet (K := C) p) (m : ℕ) : j (x ^ m) = j x ^ m := by
  have := constIso_map_prod hj (Finset.univ : Finset (Fin m)) (fun _ => x) (fun _ _ => hx)
  simpa using this

def geometricFixingSubgroup₂ (K'' : IntermediateField K (Cl K)) : Subgroup (GK K) :=
  constantsFixingSubgroup (K := K) p ⊓ K''.fixingSubgroup

theorem geometricFixingSubgroup₂_fix (K'' : IntermediateField K (Cl K)) {h : GK K}
    (hh : h ∈ geometricFixingSubgroup₂ (p := p) K'') {x : Cl K}
    (hx : x ∈ K'' ⊔ IntermediateField.adjoin K (kSet (K := K) p)) : h x = x := by
  have hle : K'' ⊔ IntermediateField.adjoin K (kSet (K := K) p) ≤
      IntermediateField.fixedField (geometricFixingSubgroup₂ (p := p) K'') := by
    refine sup_le ?_ ?_
    · intro z hz
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact (IntermediateField.mem_fixingSubgroup_iff K'' σ).1 hσ.2 z hz
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact hσ.1 z hz
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) h hh

theorem finite_constantsFixingSubgroup_quotient (K'' : IntermediateField K (Cl K)) [FiniteDimensional K K''] :
    Finite (constantsFixingSubgroup (K := K) p ⧸ (geometricFixingSubgroup₂ (p := p) K'').subgroupOf (constantsFixingSubgroup (K := K) p)) := by
  classical
  set S := constantsFixingSubgroup (K := K) p
  set H := geometricFixingSubgroup₂ (p := p) K''
  let φ : S → (K'' →ₐ[K] Cl K) := fun s => ((s : GK K) : Cl K →ₐ[K] Cl K).comp K''.val
  have hφ : ∀ a b : S, φ a = φ b ↔ a⁻¹ * b ∈ H.subgroupOf S := by
    intro a b
    rw [Subgroup.mem_subgroupOf]
    constructor
    · intro h
      refine ⟨(S.mul_mem (S.inv_mem a.2) b.2), ?_⟩
      change ((a : GK K)⁻¹ * (b : GK K)) ∈ K''.fixingSubgroup
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have := congrArg (fun F : K'' →ₐ[K] Cl K => F ⟨z, hz⟩) h
      simp only [φ, AlgHom.comp_apply, IntermediateField.val_mk, AlgEquiv.coe_toAlgHom] at this
      show ((a : GK K)⁻¹ * (b : GK K)) z = z
      rw [AlgEquiv.mul_apply, ← this]
      exact (a : GK K).symm_apply_apply z
    · intro h
      ext ⟨z, hz⟩
      have := (IntermediateField.mem_fixingSubgroup_iff K'' _).1 h.2 z hz
      simp only [φ, AlgHom.comp_apply, IntermediateField.val_mk, AlgEquiv.coe_toAlgHom]
      have h2 : ((a : GK K)⁻¹ * (b : GK K)) z = z := this
      rw [AlgEquiv.mul_apply] at h2
      have h3 := congrArg (a : GK K) h2
      rw [show (a : GK K)⁻¹ = (a : GK K).symm from rfl, AlgEquiv.apply_symm_apply] at h3
      exact h3.symm
  let ψ : S ⧸ H.subgroupOf S → (K'' →ₐ[K] Cl K) :=
    Quotient.lift φ (fun a b hab => (hφ a b).2 (QuotientGroup.leftRel_apply.1 hab))
  refine Finite.of_injective ψ ?_
  intro q1 q2 h
  induction q1 using QuotientGroup.induction_on with | H a =>
  induction q2 using QuotientGroup.induction_on with | H b =>
  exact QuotientGroup.eq.2 ((hφ a b).1 h)

theorem exists_coset_representatives_perm {G : Type*} [Group G] (S H : Subgroup G)
    [Finite (S ⧸ H.subgroupOf S)] :
    ∃ (m : ℕ) (t : Fin m → G), 0 < m ∧ (∀ i, t i ∈ S) ∧ ∀ g ∈ S, ∃ σ : Equiv.Perm (Fin m),
      ∀ i, (t (σ i))⁻¹ * g * t i ∈ H := by
  classical
  set Q := S ⧸ H.subgroupOf S
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨m, fun i => ((Quotient.out (e.symm i) : S) : G), (e ((1 : S) : Q)).pos,
    fun i => (Quotient.out (e.symm i)).2, ?_⟩
  intro g hg
  set gs : S := ⟨g, hg⟩
  refine ⟨e.symm.trans ((MulAction.toPerm gs).trans e), fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, MulAction.toPerm_apply]
  set q := e.symm i
  have h1 : ((Quotient.out (gs • q) : S) : Q) = ((gs * Quotient.out q : S) : Q) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [QuotientGroup.eq] at h1
  have h2 := h1
  rw [Subgroup.mem_subgroupOf] at h2
  simpa [mul_assoc, gs] using h2

end

end KummerReductionSourceData
end G
end PadicSections
