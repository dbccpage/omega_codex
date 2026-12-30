import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.GenericPointMultiple

noncomputable section

open Classical

namespace PadicSections.G.DivisionPointConjugates

open PadicSections.G.ThetaVarieties PadicSections.G.PointFieldGenericSum

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

def fixF (τ : Ω ≃ₐ[K] Ω) : IntermediateField K Ω where
  carrier := {b | τ b = b}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  one_mem' := map_one τ
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  zero_mem' := map_zero τ
  algebraMap_mem' := fun r => τ.commutes r
  inv_mem' := fun b hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, hb]

theorem fix_adj {S : Set Ω} {E : IntermediateField K Ω} (hE : IntermediateField.adjoin K S = E)
    (τ : Ω ≃ₐ[K] Ω) (hτ : ∀ a ∈ S, τ a = a) : ∀ a ∈ E, τ a = a := by
  intro a ha
  rw [← hE] at ha
  have h1 : IntermediateField.adjoin K S ≤ fixF τ := IntermediateField.adjoin_le_iff.2 hτ
  exact h1 ha

theorem conj_root {F : IntermediateField K Ω} {a : Ω} (ha : IsIntegral F a) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ F, σ c = c) : σ a ∈ (minpoly F a).rootSet Ω := by
  let σF : Ω →ₐ[F] Ω := { σ.toRingHom with commutes' := fun c => hσ c.1 c.2 }
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero ha, ?_⟩
  have h1 := Polynomial.aeval_algHom_apply σF a (minpoly F a)
  rw [minpoly.aeval, map_zero] at h1
  exact h1

theorem finite_torsionQuotient (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : ¬ p ∣ m) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) : Finite (T.TorsionQuotient m) := by
  obtain ⟨Z, hZ⟩ := hT.o6c L hL
  have hAC : IsAlgClosed L := hL.1
  obtain ⟨t, ht⟩ := hT.o5a Z
  have hrep : ∀ x : T.TorsionQuotient m, ∃ A : T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk A : T.TorsionQuotient m) = x :=
    fun x => QuotientAddGroup.mk_surjective x
  choose A hA using hrep
  have hσ : ∀ x : T.TorsionQuotient m, ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = a) ∧
      σ • Z - (Z + (A x : T.M)) ∈ T.Λ := by
    intro x
    have hg : T.Gen h L (Z + (A x : T.M)) := gen_add hT (tors_le hT hm (A x).2 L hAC) hZ
    obtain ⟨s, -, -, h3⟩ := (hT.o6d L hL Z hZ).2 (Z + (A x : T.M))
    exact h3 hg
  choose σ _hσL hσZ using hσ
  have hfixF : ∀ x, ∀ c ∈ T.fl (m • Z), σ x c = c := by
    intro x
    apply hT.o5f (m • Z) (σ x)
    have e : σ x • (m • Z) - m • Z = m • (σ x • Z - (Z + (A x : T.M))) + m • (A x : T.M) := by
      rw [smul_comm, smul_sub, smul_add]; abel
    rw [e]
    exact T.Λ.add_mem (T.Λ.nsmul_mem (hσZ x) m) (A x).2
  have hint : ∀ a : t, IsIntegral (T.fl (m • Z)) (a : Ω) := fun a =>
    (hT.o12 m hm Z a (by rw [← ht]; exact IntermediateField.subset_adjoin K _ a.2)).isIntegral
  let Φ : T.TorsionQuotient m → ((a : t) → (minpoly (T.fl (m • Z)) (a : Ω)).rootSet Ω) :=
    fun x a => ⟨σ x a, conj_root (hint a) (σ x) (hfixF x)⟩
  apply Finite.of_injective Φ
  intro x y hxy
  have hagree : ∀ a ∈ (t : Set Ω), ((σ y)⁻¹ * σ x) a = a := by
    intro a ha
    have h1 := congrFun hxy ⟨a, ha⟩
    have e : σ x a = σ y a := congrArg Subtype.val h1
    rw [AlgEquiv.mul_apply, e, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have hfix := fix_adj ht ((σ y)⁻¹ * σ x) hagree
  have h1 := hT.o5e Z ((σ y)⁻¹ * σ x) hfix
  have h2 := (hT.o4 (σ y)).1 _ h1
  rw [smul_sub, ← mul_smul, mul_inv_cancel_left] at h2
  rw [← hA x, ← hA y, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-A x + A y : T.TorsionPreimageSubgroup m) : T.M) = (σ x • Z - (Z + (A x : T.M))) -
      (σ y • Z - (Z + (A y : T.M))) - (σ x • Z - σ y • Z) := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
  rw [e]
  exact T.Λ.sub_mem (T.Λ.sub_mem (hσZ x) (hσZ y)) h2

end PadicSections.G.DivisionPointConjugates
