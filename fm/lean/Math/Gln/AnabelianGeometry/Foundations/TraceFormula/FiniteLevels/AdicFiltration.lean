import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FreeProLCocycles.Precomplete

noncomputable section

namespace PadicSections
namespace G
namespace AdicTorsionModuleReduction

open PadicSections.B PadicSections.G.CurveTraceFormula TensorProduct

theorem memSpan {O X : Type} [CommRing O] [AddCommGroup X] [Module O X] (a : O) (x : X) :
    x ∈ (Ideal.span {a}) • (⊤ : Submodule O X) ↔ ∃ y, x = a • y := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, hb⟩
    exact ⟨b, hb.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Submodule.mem_top, rfl⟩

theorem smul_cast {l : ℕ} [Fact l.Prime] {O X : Type} [CommRing O] [Algebra ℤ_[l] O]
    [AddCommGroup X] [Module O X] [Module ℤ_[l] X] [IsScalarTower ℤ_[l] O X] (n : ℕ) (y : X) :
    ((l : ℤ_[l]) ^ n) • y = ((l : O) ^ n) • y := by
  rw [← algebraMap_smul O ((l : ℤ_[l]) ^ n) y, map_pow, map_natCast]

theorem memPow {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Module ℤ_[l] X] (n : ℕ)
    (x : X) : x ∈ (IsLocalRing.maximalIdeal ℤ_[l]) ^ n • (⊤ : Submodule ℤ_[l] X) ↔
      ∃ y, x = ((l : ℤ_[l]) ^ n) • y := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, memSpan]

theorem finite_of_pow {l : ℕ} [hl : Fact l.Prime] {X : Type} [AddCommGroup X] [Module ℤ_[l] X]
    [Module.Finite ℤ_[l] X] (n : ℕ) (h : ∀ x : X, ((l : ℤ_[l]) ^ n) • x = 0) : Finite X := by
  classical
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' ℤ_[l] X
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  let F : (Fin k → ZMod (l ^ n)) → X := fun a => f (fun i => (((a i).val : ℕ) : ℤ_[l]))
  refine Finite.of_surjective F ?_
  intro x
  obtain ⟨t, rfl⟩ := hf x
  refine ⟨fun i => PadicInt.toZModPow n (t i), ?_⟩
  have hd : ∀ i, ∃ s : ℤ_[l],
      t i - (((PadicInt.toZModPow n (t i)).val : ℕ) : ℤ_[l]) = (l : ℤ_[l]) ^ n * s := by
    intro i
    have hmem : t i - (((PadicInt.toZModPow n (t i)).val : ℕ) : ℤ_[l]) ∈
        RingHom.ker (PadicInt.toZModPow (p := l) n) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, by rw [← hs, mul_comm]⟩
  choose s hs using hd
  have ht : t = (fun i => (((PadicInt.toZModPow n (t i)).val : ℕ) : ℤ_[l])) +
      ((l : ℤ_[l]) ^ n) • s := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hs i]
    ring
  show f _ = f t
  conv_rhs => rw [ht]
  rw [map_add, map_smul, h, add_zero]

theorem eq_zero_of_pow {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Module ℤ_[l] X]
    [Module.Finite ℤ_[l] X] (x : X) (h : ∀ n, ∃ y, x = ((l : ℤ_[l]) ^ n) • y) : x = 0 := by
  have hI := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := X) (IsLocalRing.maximalIdeal ℤ_[l])
    (IsLocalRing.maximalIdeal_le_jacobson _)
  have hx : x ∈ ⨅ i, (IsLocalRing.maximalIdeal ℤ_[l]) ^ i • (⊤ : Submodule ℤ_[l] X) := by
    rw [Submodule.mem_iInf]
    intro i
    rw [memPow]
    exact h i
  rw [hI] at hx
  exact (Submodule.mem_bot _).mp hx

theorem eq_zero_O {l : ℕ} [Fact l.Prime] {O X : Type} [CommRing O] [Algebra ℤ_[l] O]
    [AddCommGroup X] [Module O X] [Module ℤ_[l] X] [IsScalarTower ℤ_[l] O X]
    [Module.Finite ℤ_[l] X] (x : X)
    (h : ∀ n, x ∈ (Ideal.span {(l : O) ^ n}) • (⊤ : Submodule O X)) : x = 0 :=
  eq_zero_of_pow (l := l) x (fun n => by
    obtain ⟨y, hy⟩ := (memSpan _ _).mp (h n)
    exact ⟨y, by rw [smul_cast (O := O)]; exact hy⟩)

theorem one_tmul_surj {O X : Type} [CommRing O] [AddCommGroup X] [Module O X] (I : Ideal O)
    (t : (O ⧸ I) ⊗[O] X) : ∃ x, t = (1 : O ⧸ I) ⊗ₜ[O] x := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
  | tmul a x =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨b • x, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq]
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [hx, hy, TensorProduct.tmul_add]⟩

theorem mem_of_one_tmul {O X : Type} [CommRing O] [AddCommGroup X] [Module O X] (I : Ideal O)
    (x : X) (h : (1 : O ⧸ I) ⊗ₜ[O] x = 0) : x ∈ I • (⊤ : Submodule O X) := by
  have h1 := congrArg (TensorProduct.quotTensorEquivQuotSMul X I) h
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).mp h1

theorem one_tmul_pow {O X : Type} [CommRing O] [AddCommGroup X] [Module O X] (a : O) (c : ℕ)
    (y : X) : (1 : O ⧸ Ideal.span {a ^ c}) ⊗ₜ[O] (a ^ c • y) = 0 := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
    TensorProduct.zero_tmul]

def quotientRepresentation {O : Type} [CommRing O] {G : Type} [Group G] {X : Type} [AddCommGroup X] [Module O X]
    (ρ' : Representation O G X) (P : Submodule O X) (hP : ∀ g, P ≤ P.comap (ρ' g)) :
    Representation O G (X ⧸ P) where
  toFun g := P.mapQ P (ρ' g) (hP g)
  map_one' := by ext y; simp
  map_mul' g h := by ext y; simp [Module.End.mul_apply]

theorem quotientRepresentation_mk {O : Type} [CommRing O] {G : Type} [Group G] {X : Type} [AddCommGroup X]
    [Module O X] (ρ' : Representation O G X) (P : Submodule O X) (hP : ∀ g, P ≤ P.comap (ρ' g))
    (g : G) (y : X) :
    quotientRepresentation ρ' P hP g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (ρ' g y) := rfl

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] {R : Type} [AddCommGroup R] [Module O R]

theorem dual_mod [Module.Free O R] (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (n : ℕ)
    (u : towerGaloisGroup₂ k L A l S)
    (hu : ∀ v, ρ u⁻¹ v - v ∈ (Ideal.span {(l : O) ^ n}) • (⊤ : Submodule O R))
    (f : Module.Dual O R) :
    dualRep ρ u f - f ∈ (Ideal.span {(l : O) ^ n}) • (⊤ : Submodule O (Module.Dual O R)) := by
  classical
  let b := Module.Free.chooseBasis O R
  have hw : ∀ j, ∃ w, ρ u⁻¹ (b j) - b j = (l : O) ^ n • w := fun j => (memSpan _ _).mp (hu (b j))
  choose w hw using hw
  rw [memSpan]
  refine ⟨b.constr O (fun j => f (w j)), ?_⟩
  apply b.ext
  intro j
  have e1 : (dualRep ρ u f - f) (b j) = f (ρ u⁻¹ (b j)) - f (b j) := rfl
  rw [e1, ← map_sub, hw j, map_smul, LinearMap.smul_apply, Module.Basis.constr_basis]

abbrev DualPowerMultiple (O R : Type) [CommRing O] [AddCommGroup R] [Module O R] (l n : ℕ) :
    Submodule O (Module.Dual O R) :=
  (Ideal.span {(l : O) ^ n}) • (⊤ : Submodule O (Module.Dual O R))

theorem Pn_le_comap_dualRep (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (n : ℕ) (g : towerGaloisGroup₂ k L A l S) :
    DualPowerMultiple O R l n ≤ (DualPowerMultiple O R l n).comap (dualRep ρ g) := by
  intro x hx
  obtain ⟨y, rfl⟩ := (memSpan _ _).mp hx
  rw [Submodule.mem_comap, map_smul, memSpan]
  exact ⟨_, rfl⟩

def dualModPowerRep (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (n : ℕ) :
    Representation O (towerGaloisGroup₂ k L A l S) (Module.Dual O R ⧸ DualPowerMultiple O R l n) :=
  quotientRepresentation (dualRep ρ) (DualPowerMultiple O R l n) (Pn_le_comap_dualRep ρ n)

theorem dualModPowerRep_mk (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (n : ℕ) (g : towerGaloisGroup₂ k L A l S)
    (y : Module.Dual O R) :
    dualModPowerRep ρ n g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (dualRep ρ g y) := rfl

end

end AdicTorsionModuleReduction
end G
end PadicSections
