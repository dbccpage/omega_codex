import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.CofactorSolution

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem exists_basis_mem_functionSubfieldOver (L : IntermediateField K Ω) (D : C.Dv) [FiniteDimensional Ω (B.LSp D)]
    (hspan : B.LSp D = Submodule.span Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver L)) {n : ℕ}
    (hn : Module.finrank Ω (B.LSp D) = n) :
    ∃ f : Module.Basis (Fin n) Ω (B.LSp D), ∀ j, (f j : C.F) ∈ C.FunctionSubfieldOver L := by
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver L)
  have hb : Submodule.span Ω (Set.range ((↑) : b → C.F)) = B.LSp D := by
    rw [Subtype.range_coe, hbspan, ← hspan]
  let f0 : Module.Basis b Ω (B.LSp D) := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hb)
  have : Finite b := Module.Finite.finite_basis f0
  have := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by rw [← hn, Module.finrank_eq_card_basis f0]
  refine ⟨f0.reindex (Fintype.equivFinOfCardEq hcard), fun j => ?_⟩
  rw [Module.Basis.reindex_apply]
  simp only [f0, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  exact (hbs (Subtype.mem _)).2

theorem det_mem_intermediateField (L : IntermediateField K Ω) {n : ℕ} (M : Matrix (Fin n) (Fin n) Ω)
    (hM : ∀ i j, M i j ∈ L) : M.det ∈ L := by
  let M' : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hM' : M = (algebraMap L Ω).mapMatrix M' := by ext i j; rfl
  rw [hM', ← RingHom.map_det]
  exact (M'.det).2

theorem cofactor_mem_intermediateField (L : IntermediateField K Ω) {m : ℕ} (N : Matrix (Fin m) (Fin (m + 1)) Ω)
    (hN : ∀ i j, N i j ∈ L) (j : Fin (m + 1)) : PadicSections.G.CofactorLaplace.cof N j ∈ L := by
  unfold PadicSections.G.CofactorLaplace.cof
  exact L.mul_mem (pow_mem (L.neg_mem L.one_mem) _) (det_mem_intermediateField L _ fun a b => hN _ _)

theorem sum_smul_mem_functionSubfieldOver (L : IntermediateField K Ω) {n : ℕ} (a : Fin n → Ω) (f : Fin n → C.F)
    (ha : ∀ j, a j ∈ L) (hf : ∀ j, f j ∈ C.FunctionSubfieldOver L) : ∑ j, a j • f j ∈ C.FunctionSubfieldOver L := by
  refine Subfield.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨a j, ha j, rfl⟩)) (hf j)

theorem exists_level_support_subset (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (Z : C.Dv) :
    ∃ E : C.Dv, Φ.D₀ ≤ 2 • E ∧ Z ≤ 2 • E ∧ (C.g : ℤ) ≤ E.deg ∧
      ∀ W, E W ≠ 0 → Φ.D₀ W ≠ 0 ∨ Z W ≠ 0 ∨ W = C.inf := by
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  let A : C.Dv := Φ.D₀.mapRange abs abs_zero + Z.mapRange abs abs_zero
  let E : C.Dv := A + C.g • (Finsupp.single C.inf 1 : C.Dv)
  have hA : 0 ≤ A := by
    intro V
    simp only [A, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
    positivity
  have hE : ∀ V, E V = |Φ.D₀ V| + |Z V| + if V = C.inf then (C.g : ℤ) else 0 := by
    intro V
    by_cases h : V = C.inf
    · subst h; simp [E, A]
    · simp [E, A, Finsupp.single_apply, Ne.symm h, h]
  have hle : ∀ (X : C.Dv) (V : C.CurvePlace₂), X V ≤ 2 * E V → X V ≤ (2 • E) V := by
    intro X V h
    simpa [Finsupp.smul_apply] using h
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro V; apply hle; rw [hE]
    split_ifs <;> linarith [le_abs_self (Φ.D₀ V), abs_nonneg (Φ.D₀ V), abs_nonneg (Z V)]
  · intro V; apply hle; rw [hE]
    split_ifs <;> linarith [le_abs_self (Z V), abs_nonneg (Φ.D₀ V), abs_nonneg (Z V)]
  · have h1 := deg_nonneg_of_nonneg_of_place_deg_one hd hA
    have h2 : B.HDiv.deg (C.g • (Finsupp.single C.inf 1 : C.Dv)) = C.g := by
      change (B.degHom Ω C.F) _ = _
      rw [map_nsmul]
      change C.g • B.HDiv.deg (Finsupp.single C.inf 1 : C.Dv) = _
      rw [deg_single_one_of_place_deg_one₂ hd]
      simp
    change (C.g : ℤ) ≤ (A + _).deg
    rw [curveDivisor_deg_add, h2]
    linarith
  · intro W hW
    rw [hE] at hW
    by_contra hc'
    simp only [not_or] at hc'
    obtain ⟨h1, h2, h3⟩ := hc'
    apply hW
    rw [if_neg h3]
    rw [not_not] at h1 h2
    simp [h1, h2]

end Cv

end PadicSections.G.ThetaVarieties
