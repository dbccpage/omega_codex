import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.FunctionsOverRadical
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.DerivationKernel
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.RadicalCompositum
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem adjoinRootDerivation_mem_valuationRing (hKa0 : KodairaSpencerStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (E : IntermediateField K Ω) (b : Ω)
    (hbpE : b ^ p ∈ E) (hbE : b ∉ E) :
    DerOn (E ⊔ IntermediateField.adjoin K {b}).toSubfield (AdjoinRootDerivation E.toSubfield b) ∧
    IsDerivationLiftToFunctions C (E ⊔ IntermediateField.adjoin K {b}) (AdjoinRootDerivation E.toSubfield b)
      (AdjoinRootDerivation (C.FunctionSubfieldOver E) (algebraMap Ω C.F b)) ∧
    (∀ f ∈ C.FunctionSubfieldOver E, AdjoinRootDerivation (C.FunctionSubfieldOver E) (algebraMap Ω C.F b) f = 0) ∧
    ∀ (V : C.CurvePlace₂), ∀ f ∈ C.FunctionSubfieldOver (E ⊔ IntermediateField.adjoin K {b}), f ∈ V.1 →
      AdjoinRootDerivation (C.FunctionSubfieldOver E) (algebraMap Ω C.F b) f ∈ V.1 := by
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  haveI : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  obtain ⟨hE2a, hE2b⟩ := mem_sup_adjoin_iff_aeval E b p hp hbpE
  have hDer := derOn_adjoinRootDerivation E.toSubfield b p hp hbpE hbE
    (E ⊔ IntermediateField.adjoin K {b}).toSubfield hE2a hE2b
  obtain ⟨hb'E, hFn2⟩ := functionsOverAdjoinRoot_holds p K k Ω hp hU C hC E b hbpE hbE
  have hb'p : (algebraMap Ω C.F b) ^ p ∈ C.FunctionSubfieldOver E := by
    rw [← map_pow]
    exact Subfield.subset_closure (Or.inr ⟨_, hbpE, rfl⟩)
  have hFLle : C.FunctionSubfieldOver E ≤ C.FunctionSubfieldOver (E ⊔ IntermediateField.adjoin K {b}) :=
    FL_mono₂ C le_sup_left
  have hb'2 : algebraMap Ω C.F b ∈ C.FunctionSubfieldOver (E ⊔ IntermediateField.adjoin K {b}) :=
    Subfield.subset_closure (Or.inr ⟨b, (le_sup_right : IntermediateField.adjoin K {b} ≤ _)
      (IntermediateField.mem_adjoin_simple_self K b), rfl⟩)
  have hS' : ∀ g : (C.FunctionSubfieldOver E)[X], aeval (algebraMap Ω C.F b) g ∈
      C.FunctionSubfieldOver (E ⊔ IntermediateField.adjoin K {b}) := by
    intro g
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hFLle (g.coeff i).2) (pow_mem hb'2 _)
  have hDerδ := derOn_adjoinRootDerivation (C.FunctionSubfieldOver E) (algebraMap Ω C.F b) p hp hb'p hb'E
    (C.FunctionSubfieldOver (E ⊔ IntermediateField.adjoin K {b})) hFn2 hS'
  let φ : E.toSubfield →+* C.FunctionSubfieldOver E :=
    (algebraMap Ω C.F).restrict _ _ (fun x hx => Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩))
  have hmap : ∀ f : E.toSubfield[X],
      algebraMap Ω C.F (aeval b f) = aeval (algebraMap Ω C.F b) (f.map φ) := by
    intro f
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    rfl
  have hLf : IsDerivationLiftToFunctions C (E ⊔ IntermediateField.adjoin K {b}) (AdjoinRootDerivation E.toSubfield b)
      (AdjoinRootDerivation (C.FunctionSubfieldOver E) (algebraMap Ω C.F b)) := by
    refine ⟨hDerδ, fun a ha => ?_⟩
    obtain ⟨f, rfl⟩ := hE2a a ha
    rw [hmap, adjoinRootDerivation_aeval (C.FunctionSubfieldOver E) (algebraMap Ω C.F b) p hp hb'p hb'E,
      adjoinRootDerivation_aeval E.toSubfield b p hp hbpE hbE f, hmap, derivative_map]
  have hδ0 : ∀ f ∈ C.FunctionSubfieldOver E, AdjoinRootDerivation (C.FunctionSubfieldOver E) (algebraMap Ω C.F b) f = 0 :=
    fun f hf => adjoinRootDerivation_eq_zero_of_mem _ _ p hp hb'p hb'E hf
  refine ⟨hDer, hLf, hδ0, fun V f hf hfV => ?_⟩
  obtain ⟨t, ht0, htV, htu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
  have htF : t ∈ C.FunctionSubfieldOver E := Subfield.subset_closure (Or.inl ht0)
  refine (hKa0 p K k Ω hp hU C hC Δ _ _ hDer).2.2.2.1 _ t V (C.vl V t) hLf (hFLle htF) htu ?_ f hf hfV
  rw [hδ0 t htF]; exact V.1.zero_mem

theorem derivation_aeval_eq_aeval_derivative {F : Type} [Field F] (S M : Subfield F) (b : F) (D : F → F)
    (hD : DerOn S D) (hMS : M ≤ S) (hbS : b ∈ S) (hD0 : ∀ a ∈ M, D a = 0) (hD1 : D b = 1)
    (f : M[X]) : D (aeval b f) = aeval b (derivative f) := by
  have hmem : ∀ g : M[X], aeval b g ∈ S := by
    intro g
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hMS (g.coeff i).2) (pow_mem hbS _)
  induction f using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero]
    exact hD0 _ a.2
  | add f g hf hg =>
    rw [map_add, (hD _ (hmem f) _ (hmem g)).2.1, hf, hg, derivative_add, map_add]
  | monomial n a ih =>
    have e : (Polynomial.C a * X ^ (n + 1) : M[X]) = (Polynomial.C a * X ^ n) * X := by ring
    rw [e, map_mul, (hD _ (hmem _) _ (hmem X)).2.2, ih, aeval_X, hD1]
    simp only [derivative_mul, derivative_X, derivative_C, derivative_X_pow, map_add, map_mul,
      aeval_X, aeval_C, map_one, zero_mul, zero_add, mul_one, map_natCast, map_pow]
    ring

end PadicSections.G.Mv
