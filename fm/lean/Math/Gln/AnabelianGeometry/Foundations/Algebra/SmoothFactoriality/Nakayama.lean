import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.HomogeneousElement
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.VariableIdeal

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.QuotientNakayama

open PadicSections.G.FunctionFieldLanglands.AugmentationIdealMembership

variable {k : Type} [Field k] {d : ℕ}

theorem eval₂_mk {S : Type} [CommRing S] (f : MvPolynomial (Fin (d + 1)) k →+* S)
    (p : MvPolynomial (Fin (d + 1)) k) : eval₂ (f.comp C) (fun j => f (X j)) p = f p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

def PolynomialQuotientRing (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) : Type := MvPolynomial (Fin (d + 1)) k ⧸ P'

instance (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) : CommRing (PolynomialQuotientRing P') :=
  inferInstanceAs (CommRing (MvPolynomial (Fin (d + 1)) k ⧸ P'))

def mkQ (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) : MvPolynomial (Fin (d + 1)) k →+* PolynomialQuotientRing P' :=
  Ideal.Quotient.mk P'

theorem mkQ_surj (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) : Function.Surjective (mkQ P') :=
  Ideal.Quotient.mk_surjective

theorem mkQ_eq_zero (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) (a : MvPolynomial (Fin (d + 1)) k) :
    mkQ P' a = 0 ↔ a ∈ P' := Ideal.Quotient.eq_zero_iff_mem

theorem nakayama_exists_linear_relation (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) (F : MvPolynomial (Fin (d + 1)) k)
    (hF : F ∈ P') (hmon : (finSuccEquiv k d F).Monic)
    (hX : (X 0 : MvPolynomial (Fin (d + 1)) k) ∈ P' ⊔ J k d) :
    ∃ s r0 : MvPolynomial (Fin d) k, eval 0 s = 1 ∧
      X 0 * rename Fin.succ s - rename Fin.succ r0 ∈ P' := by
  let C' := PolynomialQuotientRing P'
  let mk := mkQ P'
  let φ : MvPolynomial (Fin d) k →+* C' := mk.comp (rename Fin.succ).toRingHom
  letI : Algebra (MvPolynomial (Fin d) k) C' := φ.toAlgebra
  letI : Module (MvPolynomial (Fin d) k) C' := Algebra.toModule
  have hφ : ∀ b, algebraMap (MvPolynomial (Fin d) k) C' b = mk (rename Fin.succ b) := fun b => rfl
  let n : Ideal (MvPolynomial (Fin d) k) := RingHom.ker (eval (0 : Fin d → k))
  let xb : C' := mk (X 0)
  have hxint : IsIntegral (MvPolynomial (Fin d) k) xb := by
    refine ⟨finSuccEquiv k d F, hmon, ?_⟩
    rw [PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff.eval₂_finSuccEquiv]
    have e1 : (algebraMap (MvPolynomial (Fin d) k) C').comp C = mk.comp C := by
      ext c; simp [hφ]
    have e2 : (Fin.cases xb (fun i => algebraMap (MvPolynomial (Fin d) k) C' (X i)) :
        Fin (d + 1) → C') = fun j => mk (X j) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => simp [hφ]
    rw [e1, e2, eval₂_mk]
    exact (mkQ_eq_zero P' F).2 hF
  have hadj : Algebra.adjoin (MvPolynomial (Fin d) k) {xb} = ⊤ := by
    rw [eq_top_iff]
    intro c hc0
    clear hc0
    obtain ⟨a, rfl⟩ := mkQ_surj P' c
    induction a using MvPolynomial.induction_on with
    | C c =>
      have : mk (C c) = algebraMap (MvPolynomial (Fin d) k) C' (C c) := by simp [hφ]
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      cases i using Fin.cases with
      | zero => exact Algebra.subset_adjoin rfl
      | succ j =>
        have : mk (X j.succ) = algebraMap (MvPolynomial (Fin d) k) C' (X j) := by simp [hφ]
        rw [this]; exact Subalgebra.algebraMap_mem _ _
  have hfin : Module.Finite (MvPolynomial (Fin d) k) C' := by
    have h := hxint.fg_adjoin_singleton
    rw [hadj, Algebra.top_toSubmodule] at h
    exact ⟨h⟩
  let N : Submodule (MvPolynomial (Fin d) k) C' := n • ⊤
  have hNmul : ∀ c ∈ N, ∀ c' : C', c' * c ∈ N := by
    intro c hc c'
    refine Submodule.smul_induction_on hc (fun r hr m _ => ?_) (fun a b ha hb => ?_)
    · rw [show c' * (r • m) = r • (c' * m) by rw [mul_smul_comm]]
      exact Submodule.smul_mem_smul hr trivial
    · rw [mul_add]; exact N.add_mem ha hb
  have hXn : ∀ i : Fin d, (X i : MvPolynomial (Fin d) k) ∈ n := fun i => by
    simp [n, RingHom.mem_ker]
  have hJ : ∀ j ∈ J k d, mk j ∈ N := by
    intro j hj
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : mk (X i.succ) = (X i : MvPolynomial (Fin d) k) • (1 : C') := by
        rw [Algebra.smul_def, mul_one, hφ, rename_X]
      rw [this]; exact Submodule.smul_mem_smul (hXn i) trivial
    | zero => rw [map_zero]; exact N.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact N.add_mem ha hb
    | smul r a _ ha => rw [smul_eq_mul, map_mul]; exact hNmul _ ha _
  have hx : xb ∈ N := by
    obtain ⟨p, hp, j, hj, hpj⟩ := Submodule.mem_sup.1 hX
    have : xb = mk j := by
      show mk (X 0) = mk j
      rw [← hpj, map_add, (mkQ_eq_zero P' p).2 hp, zero_add]
    rw [this]; exact hJ j hj
  have hsup : (⊤ : Submodule (MvPolynomial (Fin d) k) C') ≤
      Submodule.span (MvPolynomial (Fin d) k) {1} ⊔ N := by
    intro c hc0
    clear hc0
    have hc : c ∈ Algebra.adjoin (MvPolynomial (Fin d) k) {xb} := by rw [hadj]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem x hx' =>
      rw [Set.mem_singleton_iff] at hx'
      rw [hx']; exact Submodule.mem_sup_right hx
    | algebraMap b =>
      refine Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨b, ?_⟩)
      rw [Algebra.smul_def, mul_one]
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      obtain ⟨ua, hua, va, hva, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨ub, hub, vb, hvb, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨ba, rfl⟩ := Submodule.mem_span_singleton.1 hua
      obtain ⟨bb, rfl⟩ := Submodule.mem_span_singleton.1 hub
      have e : (ba • (1 : C') + va) * (bb • (1 : C') + vb) =
          (ba * bb) • (1 : C') + (ba • vb + bb • va + va * vb) := by
        simp only [Algebra.smul_def, mul_one, map_mul]; ring
      rw [e]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨_, rfl⟩) ?_
      refine N.add_mem (N.add_mem (N.smul_mem _ hvb) (N.smul_mem _ hva)) ?_
      exact hNmul _ hvb _
  obtain ⟨r, hr1, hrle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := n) (N := Submodule.span (MvPolynomial (Fin d) k) {1}) (N' := ⊤) (P := ⊤)
    Module.Finite.fg_top le_rfl hsup
  have hrx : r • xb ∈ Submodule.span (MvPolynomial (Fin d) k) {(1 : C')} :=
    hrle (Submodule.smul_mem_pointwise_smul xb r ⊤ trivial)
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 hrx
  refine ⟨r, β, ?_, ?_⟩
  · have : eval 0 (r - 1) = 0 := hr1
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  · rw [← mkQ_eq_zero, map_sub, map_mul, sub_eq_zero]
    have h1 : β • (1 : C') = mk (rename Fin.succ β) := by rw [Algebra.smul_def, mul_one, hφ]
    have h2 : r • xb = mk (rename Fin.succ r) * mk (X 0) := by rw [Algebra.smul_def, hφ]
    rw [← h1, hβ, h2, mul_comm]

end PadicSections.G.FunctionFieldLanglands.QuotientNakayama
