import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.RadicalDerivation
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

theorem derOn_adjoinRootDerivation {F : Type} [Field F] (M : Subfield F) (b : F) (p : ℕ) [CharP F p]
    (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M) (S : Subfield F)
    (hS : ∀ y ∈ S, ∃ f : M[X], aeval b f = y) (hS' : ∀ f : M[X], aeval b f ∈ S) :
    DerOn S (AdjoinRootDerivation M b) := by
  intro a ha c hc
  obtain ⟨f, rfl⟩ := hS a ha
  obtain ⟨g, rfl⟩ := hS c hc
  refine ⟨?_, ?_, ?_⟩
  · rw [adjoinRootDerivation_aeval M b p hp hb hbM]; exact hS' _
  · rw [← map_add, adjoinRootDerivation_aeval M b p hp hb hbM, adjoinRootDerivation_aeval M b p hp hb hbM,
      adjoinRootDerivation_aeval M b p hp hb hbM, derivative_add, map_add]
  · rw [← map_mul, adjoinRootDerivation_aeval M b p hp hb hbM, adjoinRootDerivation_aeval M b p hp hb hbM,
      adjoinRootDerivation_aeval M b p hp hb hbM, derivative_mul, map_add, map_mul, map_mul]
    ring

theorem adjoinRootDerivation_eq_zero_of_mem {F : Type} [Field F] (M : Subfield F) (b : F) (p : ℕ) [CharP F p]
    (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M) {a : F} (ha : a ∈ M) :
    AdjoinRootDerivation M b a = 0 := by
  have e : a = aeval b (C (⟨a, ha⟩ : M)) := by rw [aeval_C]; rfl
  rw [e, adjoinRootDerivation_aeval M b p hp hb hbM, derivative_C, map_zero]

theorem aeval_mem_of_adjoinRootDerivation_eq_zero {F : Type} [Field F] (M : Subfield F) (b : F) (p : ℕ) [CharP F p]
    (hp : p.Prime) (hb : b ^ p ∈ M) (hbM : b ∉ M) (f : M[X])
    (h : AdjoinRootDerivation M b (aeval b f) = 0) : aeval b f ∈ M := by
  rw [adjoinRootDerivation_aeval M b p hp hb hbM] at h
  exact aeval_mem_of_aeval_derivative_eq_zero M b p hp hb hbM f h

end PadicSections.G.Mv
