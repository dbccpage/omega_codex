import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.UnramifiedRecursion
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PadicSections
namespace G
namespace ConstantExtensionLift

open HE HR

section Lift

variable {A Lb E : Type} [Field A] [Field Lb] [Field E] (j : Lb →+* E)

def lift (f : A →+* E) (h : ∀ x, f x ∈ j.fieldRange) : A →+* Lb :=
  (j.rangeRestrictFieldEquiv.symm : j.fieldRange →+* Lb).comp (f.codRestrict j.fieldRange h)

theorem lift_spec (f : A →+* E) (h : ∀ x, f x ∈ j.fieldRange) (x : A) : j (lift j f h x) = f x := by
  have h1 := congrArg Subtype.val (j.rangeRestrictFieldEquiv.apply_symm_apply (f.codRestrict j.fieldRange h x))
  exact h1

def restr (g : E ≃+* E) (h1 : ∀ x, g (j x) ∈ j.fieldRange) (h2 : ∀ x, g.symm (j x) ∈ j.fieldRange) :
    Lb ≃+* Lb where
  toFun := lift j (g.toRingHom.comp j) (fun x => h1 x)
  invFun := lift j (g.symm.toRingHom.comp j) (fun x => h2 x)
  left_inv x := by
    apply j.injective
    have e1 := lift_spec j (g.symm.toRingHom.comp j) (fun x => h2 x)
      (lift j (g.toRingHom.comp j) (fun x => h1 x) x)
    have e2 := lift_spec j (g.toRingHom.comp j) (fun x => h1 x) x
    exact e1.trans ((congrArg g.symm e2).trans (g.symm_apply_apply (j x)))
  right_inv x := by
    apply j.injective
    have e1 := lift_spec j (g.toRingHom.comp j) (fun x => h1 x)
      (lift j (g.symm.toRingHom.comp j) (fun x => h2 x) x)
    have e2 := lift_spec j (g.symm.toRingHom.comp j) (fun x => h2 x) x
    exact e1.trans ((congrArg g e2).trans (g.apply_symm_apply (j x)))
  map_mul' := map_mul _
  map_add' := map_add _

theorem restr_spec (g : E ≃+* E) (h1 : ∀ x, g (j x) ∈ j.fieldRange)
    (h2 : ∀ x, g.symm (j x) ∈ j.fieldRange) (x : Lb) : j (restr j g h1 h2 x) = g (j x) :=
  lift_spec j (g.toRingHom.comp j) (fun x => h1 x) x

theorem restr_symm_spec (g : E ≃+* E) (h1 : ∀ x, g (j x) ∈ j.fieldRange)
    (h2 : ∀ x, g.symm (j x) ∈ j.fieldRange) (x : Lb) : j ((restr j g h1 h2).symm x) = g.symm (j x) :=
  lift_spec j (g.symm.toRingHom.comp j) (fun x => h2 x) x

end Lift

section Const

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem kF_le : kF (K := K) p ≤ ConstantSubfieldAlgClosed.kSub (F := K) p :=
  Subfield.closure_le.2 (fun _ hx => hx)

theorem mem_kSet (c : kF (K := K) p) : (c : HE.Cl K) ∈ HE.kSet (K := K) p := kF_le p c.2

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem mem_constantField_of_mem_constants {c : HE.Cl K} (h : c ∈ HE.kSet (K := K) p) : c ∈ kF (K := K) p :=
  Subfield.subset_closure h

omit [CharP (HE.Cl K) p] in
theorem val_const (w : ValuationSubring (HE.Cl K)) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p)
    (h0 : c ≠ 0) : w.valuation c = 1 := by
  obtain ⟨n, hn, h⟩ := hc
  have h2 : 2 ≤ p ^ n := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  have h1 : c ^ (p ^ n - 1) = 1 := by
    have : c ^ (p ^ n - 1) * c = 1 * c := by rw [← pow_succ, Nat.sub_add_cancel (by omega), h, one_mul]
    exact mul_right_cancel₀ h0 this
  have : w.valuation c ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff.1 this).resolve_right (by omega)

theorem eq_of_close (w : ValuationSubring (HE.Cl K)) {c c' : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p)
    (hc' : c' ∈ HE.kSet (K := K) p) (h : w.valuation (c - c') < 1) : c = c' := by
  by_contra hne
  have hm : c - c' ∈ HE.kSet (K := K) p := by
    have := (ConstantSubfieldAlgClosed.kSub (F := K) p).sub_mem hc hc'
    exact this
  rw [val_const p w hm (sub_ne_zero.2 hne)] at h
  exact lt_irrefl _ h

end Const

section Data

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (X : AffineCurveCorrespondences.Cv K)
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] [Algebra Lb (HE.Cl K)]

omit [CharP (HE.Cl K) p] in
theorem stab (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (e : HE.Cl K ≃+* HE.Cl K) (he1 : ∀ y ∈ X.F, e y = y)
    (he2 : ∀ c ∈ HE.kSet (K := K) p, e c ∈ HE.kSet (K := K) p) (x : Lb) :
    e (algebraMap Lb (HE.Cl K) x) ∈ (algebraMap Lb (HE.Cl K)).fieldRange := by
  have hx : algebraMap Lb (HE.Cl K) x ∈ (algebraMap Lb (HE.Cl K)).fieldRange := ⟨x, rfl⟩
  rw [hR] at hx ⊢
  have hle : Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
      (Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)).comap e.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | hy)
    · rw [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he1 y hy]
      exact Subfield.subset_closure (Or.inl hy)
    · exact Subfield.subset_closure (Or.inr (he2 y hy))
  exact hle hx

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem mem_fieldRange_compositum (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) {y : HE.Cl K} (hy : y ∈ X.F) :
    y ∈ (algebraMap Lb (HE.Cl K)).fieldRange := by
  rw [hR]; exact Subfield.subset_closure (Or.inl hy)

def psi (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) : X.F →+* Lb :=
  lift (algebraMap Lb (HE.Cl K)) (algebraMap X.F (HE.Cl K)) (fun x => mem_fieldRange_compositum p X Lb hR x.2)

omit [CharP (HE.Cl K) p] in
theorem psi_spec (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (x : X.F) :
    algebraMap Lb (HE.Cl K) (psi p X Lb hR x) = x :=
  lift_spec _ _ _ x

def phi' {L : Type} [Field L] (φ : L →+* HE.Cl K) (hφ : ∀ x, φ x ∈ X.F)
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) : L →+* Lb :=
  lift (algebraMap Lb (HE.Cl K)) φ (fun x => mem_fieldRange_compositum p X Lb hR (hφ x))

omit [CharP (HE.Cl K) p] in
theorem phi'_spec {L : Type} [Field L] (φ : L →+* HE.Cl K) (hφ : ∀ x, φ x ∈ X.F)
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (x : L) :
    algebraMap Lb (HE.Cl K) (phi' p X Lb φ hφ hR x) = φ x :=
  lift_spec _ _ _ x

omit [CharP (HE.Cl K) p] in
theorem g_fix (g : X.G) (y : HE.Cl K) (hy : y ∈ X.F) : (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K) y = y :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 y hy

omit [CharP (HE.Cl K) p] in
theorem g_symm_fix (g : X.G) (y : HE.Cl K) (hy : y ∈ X.F) :
    (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K).symm y = y := by
  rw [AlgEquiv.symm_apply_eq]; exact (g_fix X g y hy).symm

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem g_kSet (g : X.G) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) :
    (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K) c ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hc; exact ⟨n, hn, by rw [← map_pow, h]⟩

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem g_symm_kSet (g : X.G) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) :
    (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K).symm c ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hc; exact ⟨n, hn, by rw [← map_pow, h]⟩

def sig (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) : Lb ≃+* Lb :=
  restr (algebraMap Lb (HE.Cl K)) (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K).toRingEquiv
    (stab p X Lb hR _ (g_fix X g) (fun c hc => g_kSet p X g hc))
    (stab p X Lb hR _ (g_symm_fix X g) (fun c hc => g_symm_kSet p X g hc))

omit [CharP (HE.Cl K) p] in
theorem sig_spec (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) (x : Lb) :
    algebraMap Lb (HE.Cl K) (sig p X Lb hR g x) = (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K) (algebraMap Lb (HE.Cl K) x) := by
  unfold sig; exact restr_spec _ _ _ _ x

omit [CharP (HE.Cl K) p] in
theorem sig_symm_spec (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) (x : Lb) :
    algebraMap Lb (HE.Cl K) ((sig p X Lb hR g).symm x) =
      (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K).symm (algebraMap Lb (HE.Cl K) x) := by
  unfold sig; exact restr_symm_spec _ _ _ _ x

end Data

section Br

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (X : AffineCurveCorrespondences.Cv K)
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] [Algebra Lb (HE.Cl K)]
  {k : Type} [Field k] (ι : kF (K := K) p ≃+* AlgebraicClosure k)

@[reducible] def algebraOverAlgebraicClosure : Algebra (AlgebraicClosure k) Lb :=
  ((algebraMap (kF (K := K) p) Lb).comp ι.symm.toRingHom).toAlgebra

theorem sig_const (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) (d : kF (K := K) p) :
    sig p X Lb hR g (algebraMap _ Lb d) =
      algebraMap (kF (K := K) p) Lb (⟨(g.1 : HE.Cl K ≃ₐ[K] HE.Cl K) d, mem_constantField_of_mem_constants p (g_kSet p X g (mem_kSet p d))⟩ : kF (K := K) p) := by
  apply (algebraMap Lb (HE.Cl K)).injective
  rw [sig_spec, hc, hc]

theorem sig_symm_const (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) (d : kF (K := K) p) :
    (sig p X Lb hR g).symm (algebraMap _ Lb d) =
      algebraMap (kF (K := K) p) Lb (⟨(g.1 : HE.Cl K ≃ₐ[K] HE.Cl K).symm d, mem_constantField_of_mem_constants p (g_symm_kSet p X g (mem_kSet p d))⟩ : kF (K := K) p) := by
  apply (algebraMap Lb (HE.Cl K)).injective
  rw [sig_symm_spec, hc, hc]

def sK (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) :
    @B.ConstantPreservingAut₃ (AlgebraicClosure k) Lb _ _ (algebraOverAlgebraicClosure p Lb ι) :=
  letI := algebraOverAlgebraicClosure p Lb ι
  { σ := sig p X Lb hR g
    keep := fun c => ⟨ι ⟨(g.1 : HE.Cl K ≃ₐ[K] HE.Cl K) (ι.symm c),
        mem_constantField_of_mem_constants p (g_kSet p X g (mem_kSet p (ι.symm c)))⟩, by
      show sig p X Lb hR g (algebraMap _ Lb (ι.symm c)) = algebraMap _ Lb (ι.symm (ι _))
      rw [ι.symm_apply_apply]; exact sig_const p X Lb hc hR g _⟩
    keep_symm := fun c => ⟨ι ⟨(g.1 : HE.Cl K ≃ₐ[K] HE.Cl K).symm (ι.symm c),
        mem_constantField_of_mem_constants p (g_symm_kSet p X g (mem_kSet p (ι.symm c)))⟩, by
      show (sig p X Lb hR g).symm (algebraMap _ Lb (ι.symm c)) = algebraMap _ Lb (ι.symm (ι _))
      rw [ι.symm_apply_apply]; exact sig_symm_const p X Lb hc hR g _⟩ }


end Br

section BrD

open Polynomial

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (X : AffineCurveCorrespondences.Cv K)
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] [Algebra Lb (HE.Cl K)]
  {k L : Type} [Field k] [Finite k] [CharP k p] [Field L] [Algebra k L]
  (ι : kF (K := K) p ≃+* AlgebraicClosure k)

theorem const_mem (φ : L →+* HE.Cl K) (c : k) : φ (algebraMap k L c) ∈ HE.kSet (K := K) p := by
  haveI := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k p
  refine ⟨n, n.2, ?_⟩
  rw [← map_pow, ← map_pow, ← hn, FiniteField.pow_card]

theorem fieldPullback_first_condition (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (φ : L →+* HE.Cl K) (hφ : ∀ x, φ x ∈ X.F)
    (hcomp : ∀ (c : k) (c' : kF (K := K) p), φ (algebraMap k L c) = c' → ι c' = algebraMap k _ c)
    (c : k) : phi' p X Lb φ hφ hR (algebraMap k L c) =
      algebraMap (kF (K := K) p) Lb (ι.symm (algebraMap k (AlgebraicClosure k) c)) := by
  apply (algebraMap Lb (HE.Cl K)).injective
  rw [phi'_spec, hc]
  set c' : kF (K := K) p := ⟨φ (algebraMap k L c), mem_constantField_of_mem_constants p (const_mem p φ c)⟩
  have h := hcomp c c' rfl
  rw [← h, ι.symm_apply_apply]

theorem fieldPullback_of_fieldRange_eq_closure (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (φ : L →+* HE.Cl K) (hφ : ∀ x, φ x ∈ X.F) (g : X.G) (x : L) :
    sig p X Lb hR g (phi' p X Lb φ hφ hR x) = phi' p X Lb φ hφ hR x := by
  apply (algebraMap Lb (HE.Cl K)).injective
  rw [sig_spec, phi'_spec, g_fix X g _ (hφ x)]

theorem fieldPullback_fourth_condition (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) (g : X.G) (a : ℕ)
    (hg : ∀ c ∈ HE.kSet (K := K) p, (g.1 : HE.Cl K ≃ₐ[K] HE.Cl K) c = c ^ p ^ a) (d : kF (K := K) p) :
    sig p X Lb hR g (algebraMap (kF (K := K) p) Lb d) = algebraMap (kF (K := K) p) Lb d ^ (p ^ a) := by
  rw [sig_const p X Lb hc hR g d, ← map_pow]
  congr 1
  exact Subtype.ext (by simp only [SubmonoidClass.coe_pow]; exact hg _ (mem_kSet p d))

theorem alg_const (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (d : kF (K := K) p) (M : Subfield Lb) :
    IsAlgebraic M (algebraMap (kF (K := K) p) Lb d) := by
  obtain ⟨n, hn, h⟩ := mem_kSet p d
  have h2 : 1 < p ^ n := (Fact.out : p.Prime).one_lt.trans_le (Nat.le_self_pow (by omega) p)
  refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero M h2, ?_⟩
  simp only [map_sub, map_pow, aeval_X]
  apply (algebraMap Lb (HE.Cl K)).injective
  rw [map_sub, map_pow, hc, h, sub_self, map_zero]

theorem fieldPullback_second_condition (hc : ∀ c : kF (K := K) p, algebraMap Lb (HE.Cl K) (algebraMap _ Lb c) = (c : HE.Cl K))
    (hR : (algebraMap Lb (HE.Cl K)).fieldRange =
      Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p))
    (φ : L →+* HE.Cl K) (hφ : ∀ x, φ x ∈ X.F) (a : ℕ) (ha : 1 ≤ a)
    (hKQ : X.F.toSubfield = AffineCurveCorrespondences.SubfieldWithFiniteConstants p (Set.range φ) a) :
    @Algebra.adjoin (AlgebraicClosure k) Lb _ _ (algebraOverAlgebraicClosure p Lb ι) (Set.range (phi' p X Lb φ hφ hR)) = ⊤ := by
  letI := algebraOverAlgebraicClosure p Lb ι
  set φ' := phi' p X Lb φ hφ hR with hφ'
  set A := Algebra.adjoin (AlgebraicClosure k) (Set.range φ') with hA
  set M : Subfield Lb := φ'.fieldRange with hM
  set C : Set Lb := Set.range (algebraMap (kF (K := K) p) Lb) with hC
  set Bs : Subalgebra M Lb := Algebra.adjoin M C with hBs
  have hGroupAlgebraTraceStatement : ∀ x ∈ Bs, IsAlgebraic M x := by
    intro x hx
    have hle : Bs ≤ integralClosure M Lb := Algebra.adjoin_le (by
      rintro _ ⟨d, rfl⟩; exact (alg_const p Lb hc d M).isIntegral)
    exact ((mem_integralClosure_iff M Lb).1 (hle hx)).isAlgebraic
  let BF : Subfield Lb :=
    { Bs.toSubring with
      inv_mem' := fun x hx => Subalgebra.inv_mem_of_algebraic (A := Bs) (x := ⟨x, hx⟩) (hGroupAlgebraTraceStatement x hx) }
  have hMB : ∀ x, φ' x ∈ BF := fun x =>
    (Bs.algebraMap_mem (⟨φ' x, ⟨x, rfl⟩⟩ : M) : _)
  have hCB : ∀ d : kF (K := K) p, algebraMap (kF (K := K) p) Lb d ∈ BF := fun d =>
    (Algebra.subset_adjoin ⟨d, rfl⟩ : algebraMap (kF (K := K) p) Lb d ∈ Bs)
  have hconstB : ∀ c ∈ HE.kSet (K := K) p, c ∈ BF.map (algebraMap Lb (HE.Cl K)) := fun c hc' =>
    ⟨algebraMap (kF (K := K) p) Lb ⟨c, mem_constantField_of_mem_constants p hc'⟩, hCB _, hc _⟩
  have hcl : Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
      BF.map (algebraMap Lb (HE.Cl K)) := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | hy)
    · have hy' : y ∈ AffineCurveCorrespondences.SubfieldWithFiniteConstants p (Set.range φ) a := by
        rw [← hKQ]; exact hy
      refine (Subfield.closure_le.2 ?_ : AffineCurveCorrespondences.SubfieldWithFiniteConstants p (Set.range φ) a ≤ _) hy'
      rintro z (⟨x, rfl⟩ | hz)
      · exact ⟨φ' x, hMB x, phi'_spec p X Lb φ hφ hR x⟩
      · exact hconstB z ⟨a, ha, hz⟩
    · exact hconstB y hy
  have hall : ∀ y : Lb, y ∈ BF := by
    intro y
    have hy : algebraMap Lb (HE.Cl K) y ∈ (algebraMap Lb (HE.Cl K)).fieldRange := ⟨y, rfl⟩
    rw [hR] at hy
    obtain ⟨z, hz, e⟩ := hcl hy
    rw [(algebraMap Lb (HE.Cl K)).injective e] at hz
    exact hz
  let A' : Subalgebra M Lb :=
    { A.toSubsemiring with
      algebraMap_mem' := fun r => by
        obtain ⟨x, hx⟩ := (RingHom.mem_fieldRange).1 r.2
        show (r : Lb) ∈ A
        rw [← hx]; exact Algebra.subset_adjoin ⟨x, rfl⟩ }
  have hBA : Bs ≤ A' := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨d, rfl⟩
    show algebraMap (kF (K := K) p) Lb d ∈ A
    have : algebraMap (AlgebraicClosure k) Lb (ι d) = algebraMap (kF (K := K) p) Lb d := by
      show algebraMap (kF (K := K) p) Lb (ι.symm (ι d)) = _
      rw [ι.symm_apply_apply]
    rw [← this]; exact A.algebraMap_mem _
  rw [eq_top_iff]
  intro y _
  exact (hBA (hall y) : y ∈ A')

end BrD

end ConstantExtensionLift
end G
end PadicSections
