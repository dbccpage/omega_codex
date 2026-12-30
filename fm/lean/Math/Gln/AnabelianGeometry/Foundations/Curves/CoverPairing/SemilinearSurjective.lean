import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.ProductOfRingMaps

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace SemilinearSurjectivity

theorem map_zero_of_smul_add_on_submodule {Ω F : Type} [Field Ω] [AddCommGroup F] [Module Ω F] (S : Submodule Ω F) (ks : F → Ω)
    (h : ∀ q ∈ S, ∀ q' ∈ S, ∀ a : Ω, ks (a • q + q') = a * ks q + ks q') : ks 0 = 0 := by
  have := h 0 S.zero_mem 0 S.zero_mem 1
  simp at this
  exact this

theorem map_add_of_smul_add_on_submodule {Ω F : Type} [Field Ω] [AddCommGroup F] [Module Ω F] (S : Submodule Ω F) (ks : F → Ω)
    (h : ∀ q ∈ S, ∀ q' ∈ S, ∀ a : Ω, ks (a • q + q') = a * ks q + ks q') {x y : F} (hx : x ∈ S)
    (hy : y ∈ S) : ks (x + y) = ks x + ks y := by
  have := h x hx y hy 1
  simpa using this

theorem map_smul_of_linear_on {Ω F : Type} [Field Ω] [AddCommGroup F] [Module Ω F] (S : Submodule Ω F) (ks : F → Ω)
    (h : ∀ q ∈ S, ∀ q' ∈ S, ∀ a : Ω, ks (a • q + q') = a * ks q + ks q') {x : F} (hx : x ∈ S)
    (a : Ω) : ks (a • x) = a * ks x := by
  have := h x hx 0 S.zero_mem a
  rw [add_zero, map_zero_of_smul_add_on_submodule S ks h, add_zero] at this
  exact this

theorem map_sum_of_linear_on {Ω F ι : Type} [Field Ω] [AddCommGroup F] [Module Ω F] (S : Submodule Ω F) (ks : F → Ω)
    (h : ∀ q ∈ S, ∀ q' ∈ S, ∀ a : Ω, ks (a • q + q') = a * ks q + ks q') (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ∈ S) : ks (∑ i ∈ s, f i) = ∑ i ∈ s, ks (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [map_zero_of_smul_add_on_submodule S ks h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add_of_smul_add_on_submodule S ks h (hf a (Finset.mem_insert_self _ _))
      (S.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem kodairaSpencer_linear (hKsE : KsE) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {L : Subfield k} {F₁ : Subfield C.F}
    (hSL : SL p L) (hFm : IsFormOver₂ C L F₁) {D : Ω → Ω} (hD : DerOn (iO L) D) {ks : C.F → Ω}
    (hks : IsKodairaSpencerMapAlongForm Δ L F₁ D ks) :
    ∀ q ∈ B.LSp (2 • Δ.K₀), ∀ q' ∈ B.LSp (2 • Δ.K₀), ∀ a : Ω, ks (a • q + q') = a * ks q + ks q' := by
  obtain ⟨ks₀, hks₀, hlin, -⟩ := (hKsE p k Ω hp hU C hC Δ L F₁ hSL hFm).1 D hD
  have hD' : (fun a => (0 : Ω) * D a + D a) = D := by funext a; simp
  have heq : ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = ks₀ q := by
    intro q hq
    have := (hKsE p k Ω hp hU C hC Δ L F₁ hSL hFm).2 0 (iO L).zero_mem D D ks₀ ks₀ ks hD hD hks₀ hks₀
      (by rw [hD']; exact hks) q hq
    simpa using this
  intro q hq q' hq' a
  rw [heq _ ((B.LSp (2 • Δ.K₀)).add_mem ((B.LSp (2 • Δ.K₀)).smul_mem a hq) hq'), heq q hq, heq q' hq']
  exact hlin q hq q' hq' a

theorem semi_onto {Ω M : Type} [Field Ω] [AddCommGroup M] [Module Ω M] (S : Submodule Ω M)
    [FiniteDimensional Ω S] (q : ℕ) (hq : 0 < q) (T : M →+ M) (hsm : ∀ (c : Ω) (x : M), T (c ^ q • x) = c • T x)
    (hS : ∀ x ∈ S, T x ∈ S) (hinj : ∀ x ∈ S, T x = 0 → x = 0) : ∀ v ∈ S, ∃ w ∈ S, T w = v := by
  let b := Module.finBasis Ω S
  let u : Fin (Module.finrank Ω S) → S := fun i => ⟨T (b i), hS _ (b i).2⟩
  have hsumT : ∀ g : Fin (Module.finrank Ω S) → Ω,
      T (∑ i, g i ^ q • ((b i : S) : M)) = ∑ i, g i • T (b i) := by
    intro g; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hsm _ _
  have hli : LinearIndependent Ω u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : (∑ i, g i • (u i : M)) = 0 := by
      have := congrArg (fun z : S => (z : M)) hg
      simpa [Submodule.coe_sum] using this
    have h2 : T (∑ i, g i ^ q • ((b i : S) : M)) = 0 := by rw [hsumT]; exact h1
    have h3 := hinj _ (S.sum_mem fun i _ => S.smul_mem _ (b i).2) h2
    have h4 : (∑ i, g i ^ q • b i) = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum] using h3
    have h5 := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h4
    intro i; exact pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hq) |>.mp (h5 i)
  have hspan : Submodule.span Ω (Set.range u) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  intro v hv
  have hmem : (⟨v, hv⟩ : S) ∈ Submodule.span Ω (Set.range u) := by rw [hspan]; trivial
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hmem
  refine ⟨∑ i, e i ^ q • ((b i : S) : M), S.sum_mem fun i _ => S.smul_mem _ (b i).2, ?_⟩
  rw [hsumT]
  have := congrArg (fun z : S => (z : M)) he
  simpa [Submodule.coe_sum, u] using this

end SemilinearSurjectivity

end PadicSections.G.Mv
