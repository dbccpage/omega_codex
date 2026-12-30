import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.EntireIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Weight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Span

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables (comp_tinv_rat_mul_of_invQ integrableOn_slab₂ integrableOn_slab_inverse_transpose)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq)
open Zeta (hb hW)

theorem Equality.wt_smul {k : Type} [Field k] [NumberField k] {r : ℕ} {S : Finset (Pl k)} {c : k} {a : G k r → ℂ} (h : IsWhittakerTypeWeight S c a) (C : ℂ) : IsWhittakerTypeWeight S c (C • a) := by
  obtain ⟨M, m1, m2⟩ := h.lev
  obtain ⟨K, k1, k2⟩ := h.cpt
  refine ⟨fun g g' e => congrArg (C * ·) (h.dep g g' e), fun y g h1 h2 => ?_, ⟨M, m1, fun y g hy => congrArg (C * ·) (m2 y g hy)⟩,
    K, k1, fun g hg => k2 g (right_ne_zero_of_mul hg)⟩
  show C * a _ = _ * (C * a g)
  rw [h.eqv y g h1 h2, mul_left_comm]

theorem s_equal {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_equal D := by
  intro hD
  have h : 0 < r := lt_of_lt_of_le two_pos D.two
  obtain ⟨X, ξ, hX⟩ := s_type E r D.two
  obtain ⟨a, a', ha⟩ := s_weight D
  obtain ⟨C, hC⟩ := s_entire D hD a a' h ha
  have wb := Equality.wt_smul ha.wt.2 C
  refine ⟨a, C • a', ⟨ha.wt.1, wb, fun W hWm => ?_⟩, ha.one, ha.typed.1⟩
  obtain ⟨hA, hA1, hB, hB1⟩ := (s_gauge D W hWm).2.2.2.2 a _ ha.wt.1 wb
  have hzt := converseParameterLists_zt_holds
  have hom := (hb.om k r).lnd
  have hlm : Measurable (lnd : G k r → ℝ) := hom.1.measurable
  have hlt : ∀ g : G k r, lnd (transposeInverse₃ g) = -lnd g := GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.logNormDet_invTranspose (hb.ln k)
  have hlq : ∀ γ (g : G k r), lnd (rat γ * g) = lnd g := fun γ g => by rw [hom.2.1, hom.2.2, zero_add]
  obtain ⟨hcA, hqA⟩ := s_converseTheoremPreliminaries_St_sum k r 1 _ hA hA1
  obtain ⟨hcB, hqB⟩ := s_converseTheoremPreliminaries_St_sum k r (-1) _ hB hB1
  have hcD : Continuous (DD W a (C • a')) := hcA.sub (hcB.comp (hb.unimodular₂ k r).2.1)
  have hqD : IsInvariantRationalUnipotentFromRow r (DD W a (C • a')) := fun γ g hγ => by
    unfold DD
    rw [hqA γ g hγ, comp_tinv_rat_mul_of_invQ _ hqB γ g]
  have hT : E.Typed (DD W a (C • a')) := (hX.typed _).2 fun x hx => by
    obtain ⟨sh, f, hsh, -, rfl⟩ := hWm
    obtain ⟨x1, -, x3⟩ := (hX.mem x).1 hx
    refine GeneralLinearForms.Proofs₂.DifferenceOfSumsSecondPart.key hW _ a _ x _ (fun g => ?_) ((hX.typed _).1 ha.typed.1 x hx) fun g => ?_
    · have e : ∀ w, gA E.A w (g * up r.le_succ x) = gA E.A w g := fun w => by rw [map_mul, Zeta.gA_up_eq_up_gI, x1, map_one, map_one, mul_one]
      unfold Data.W
      simp only [e]
      rw [(s_ArchimedeanConverse_St_shK k (r + 1) 1 D.S D.b sh D.unr hsh).1 _ g fun u hu => by
        rw [localComponent_upperBlock hb.mat]; exact GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u _ (x3 u fun e => hu (e ▸ D.mem))]
    · show C * (a' ∘ transposeInverse₃) _ = _ * (C * (a' ∘ transposeInverse₃) g)
      rw [(hX.typed _).1 ha.typed.2 x hx, mul_left_comm]
  obtain ⟨σA, hσA⟩ := hzt k r 1 _ hA hA1
  obtain ⟨σB, hσB⟩ := hzt k r (-1) _ hB hB1
  have hLA := integrableOn_slab₂ _ hcA.measurable hlm σA (hσA (σA : ℂ) (by simp)).1
  have hLB := integrableOn_slab₂ _ hcB.measurable hlm σB (hσB (σB : ℂ) (by simp)).1
  refine s_span E r h _ D.two hcD (converseParameterLists_cu_holds k r E.u E.δ E.ϖ _ E.level E.unif hcD hqD hT.1)
    (fun x y => (hLA x y).sub (integrableOn_slab_inverse_transpose hb.right hlm hlt hlq _ hcB.measurable hqB hLB x y)) hT fun v τ κ W' x y hv => ?_
  obtain ⟨Z, hZ, σ, hσ⟩ := hC W hWm v τ κ W' hv
  exact GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables.pair hb.right hzt converseParameterLists_mel_holds hom.1 hlt hlq _ _ hA hB hA1 hB1 hcB hqB v hv.1 Z σ hZ hσ x y

end GeneralLinearForms.OneLevel
