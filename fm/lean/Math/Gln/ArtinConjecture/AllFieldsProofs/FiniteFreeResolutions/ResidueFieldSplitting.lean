import Mathlib
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack
open IsLocalRing

variable {A : Type} [CommRing A] [IsLocalRing A] {x : A}

theorem isLocalRing_quot_span (hx : x ∈ maximalIdeal A) : IsLocalRing (A ⧸ Ideal.span {x}) := by
  have : Nontrivial (A ⧸ Ideal.span {x}) := Submodule.Quotient.nontrivial_iff.mpr (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).1 hx)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem mk_mem_maximalIdeal_quot (hx : x ∈ maximalIdeal A) [IsLocalRing (A ⧸ Ideal.span {x})] (a : A) :
    Ideal.Quotient.mk (Ideal.span {x}) a ∈ maximalIdeal (A ⧸ Ideal.span {x}) ↔ a ∈ maximalIdeal A := by
  constructor
  · intro h
    by_contra ha
    have hu : IsUnit a := by
      by_contra hu; exact ha ((mem_maximalIdeal a).2 hu)
    exact (mem_maximalIdeal _).1 h (hu.map _)
  · intro ha h
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (A ⧸ Ideal.span {x})ˣ).1
    have h1 : Ideal.Quotient.mk (Ideal.span {x}) (a * b) = 1 := by
      rw [map_mul, hb]; exact h.mul_val_inv
    have h2 : a * b - 1 ∈ Ideal.span {x} := by
      rw [← Ideal.Quotient.eq, h1, map_one]
    have hxm : Ideal.span {x} ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).2 hx
    have h3 : a * b ∈ maximalIdeal A := Ideal.mul_mem_right _ _ ha
    have h4 : (1 : A) ∈ maximalIdeal A := by
      have := sub_mem h3 (hxm h2); simpa using this
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h4)

theorem quot_smul_eq (a : A)
    (n : ↥(maximalIdeal A) ⧸ (Ideal.span {x} • ⊤ : Submodule A (maximalIdeal A))) :
    (Ideal.Quotient.mk (Ideal.span {x}) a) • n = a • n := rfl

variable [IsNoetherianRing A]

theorem split (hx : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2) (reg : IsSMulRegular A x)
    [IsLocalRing (A ⧸ Ideal.span {x})] :
    ∃ (p q : Submodule (A ⧸ Ideal.span {x})
        (↥(maximalIdeal A) ⧸ (Ideal.span {x} • ⊤ : Submodule A (maximalIdeal A)))),
      IsCompl p q ∧ Nonempty (p ≃ₗ[A ⧸ Ideal.span {x}] ResidueField (A ⧸ Ideal.span {x})) := by
  set I : Ideal A := Ideal.span {x}
  set m := maximalIdeal A
  set A' := A ⧸ I
  let W : Submodule A m := I • ⊤
  let xm : m := ⟨x, hx⟩
  let v : CotangentSpace A := m.toCotangent xm
  have hv : v ≠ 0 := by
    intro h; exact hx2 ((Ideal.toCotangent_eq_zero m xm).1 h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ResidueField A) (CotangentSpace A), φ v ≠ 0 := by
    by_contra h; push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (ResidueField A) v).1 h)
  let φ' : Module.Dual (ResidueField A) (CotangentSpace A) := (φ v)⁻¹ • φ
  have hφ' : φ' v = 1 := by simp [φ', hφ]
  let ψ0 : m →ₗ[A] ResidueField A := (φ'.restrictScalars A) ∘ₗ m.toCotangent
  have hW : W ≤ LinearMap.ker ψ0 := by
    refine Submodule.smul_le.2 fun r hr n _ => ?_
    have hrm : r ∈ m := (Ideal.span_singleton_le_iff_mem _).2 hx hr
    rw [LinearMap.mem_ker]
    have h2 : ((r • n : m) : A) ∈ m ^ 2 := by
      rw [Submodule.coe_smul, smul_eq_mul, pow_two]; exact Ideal.mul_mem_mul hrm n.2
    have : m.toCotangent (r • n) = 0 := (Ideal.toCotangent_eq_zero m _).2 h2
    show φ' (m.toCotangent (r • n)) = 0
    rw [this, map_zero]
  let ψ : (m ⧸ W) →ₗ[A] ResidueField A := W.liftQ ψ0 hW
  let xb : m ⧸ W := Submodule.Quotient.mk xm
  have hψx : ψ xb = 1 := by simpa [ψ, xb, ψ0, v] using hφ'
  have hψa : ∀ a : A, ψ (a • xb) = residue A a := by
    intro a; rw [map_smul, hψx, Algebra.smul_def, mul_one]; rfl
  have hzero : ∀ a : A, a ∈ m → a • xb = 0 := by
    intro a ha
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have : a • xm = x • (⟨a, ha⟩ : m) := by ext; simp [xm, mul_comm]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top
  let p : Submodule A' (m ⧸ W) := Submodule.span A' {xb}
  let q : Submodule A' (m ⧸ W) :=
    { carrier := {n | ψ n = 0}
      add_mem' := fun {a b} ha hb => by simp_all
      zero_mem' := by simp
      smul_mem' := fun c n hn => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        show ψ ((Ideal.Quotient.mk I a) • n) = 0
        rw [quot_smul_eq, map_smul]; simp only [Set.mem_ofPred_eq] at hn; simp [hn] }
  have hmemq : ∀ n, n ∈ q ↔ ψ n = 0 := fun _ => Iff.rfl
  have hmemp : ∀ n, n ∈ p ↔ ∃ a : A, a • xb = n := by
    intro n
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨a, (quot_smul_eq a xb).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨Ideal.Quotient.mk I a, quot_smul_eq a xb⟩
  refine ⟨p, q, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]
      intro n hp hq
      obtain ⟨a, rfl⟩ := (hmemp n).1 hp
      have h0 : residue A a = 0 := by rw [← hψa]; exact (hmemq _).1 hq
      exact hzero a ((residue_eq_zero_iff a).1 h0)
    · rw [codisjoint_iff, eq_top_iff]
      intro n _
      obtain ⟨a, ha⟩ := residue_surjective (ψ n)
      rw [Submodule.mem_sup]
      refine ⟨a • xb, (hmemp _).2 ⟨a, rfl⟩, n - a • xb, ?_, by abel⟩
      rw [hmemq, map_sub, hψa, ha, sub_self]
  ·
    let g : A' →ₗ[A'] (m ⧸ W) := LinearMap.toSpanSingleton A' (m ⧸ W) xb
    have hrange : p = LinearMap.range g := LinearMap.span_singleton_eq_range A' (m ⧸ W) xb
    have hker : LinearMap.ker g = maximalIdeal A' := by
      ext c
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, quot_smul_eq,
        mk_mem_maximalIdeal_quot hx]
      constructor
      · intro h
        have : residue A a = 0 := by rw [← hψa, h, map_zero]
        exact (residue_eq_zero_iff a).1 this
      · exact hzero a
    exact ⟨(LinearEquiv.ofEq p _ hrange).trans ((g.quotKerEquivRange).symm.trans
      (Submodule.quotEquivOfEq _ _ hker))⟩

end ArtinAllFieldsProofs.HomStack
