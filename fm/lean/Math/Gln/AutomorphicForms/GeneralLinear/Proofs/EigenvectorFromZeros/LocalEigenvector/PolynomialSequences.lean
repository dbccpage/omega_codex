import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TranslateSequences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientSequences
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {m : ℕ}

def WeightedHeckePartialSum (X : Dat k m) (Φ₀ : G k (m + 1) → ℂ) (J : ℕ) : G k (m + 1) → ℂ :=
  fun g => ∑ j ∈ Finset.range J, X.α ^ j * hp (ep X.v X.ϖ) m j Φ₀ g

theorem polynomialSequence_relation (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hW : HeckeSumOnWhittakerFunction) (X : Dat k m) {c P Φ₀} (w : X.HeckePolynomialWhittakerData c P Φ₀) {y : G k (m + 1)} (hy : gv X.v y = 1)
    {ν} (o : Ops (io X.v) (CompactFixedSubmodule (m := m) X.v) (ep X.v X.ϖ) m ν) (J : ℕ) :
    R1 X.v X.ϖ c Φ₀ y (pe (fun i : Fin m => ep X.v X.ϖ (i.val + 1)) P (WeightedHeckePartialSum X Φ₀ J))
      (pe (fun i : Fin m => ElementaryShiftOnSequences (i.val + 1)) P fun l => ∑ j ∈ Finset.range J, X.α ^ j * hp ElementaryShiftOnSequences m j (EigenvectorFromZeros.sq X.v X.ϖ c Φ₀ y) l) := by
  have h0 : Continuous Φ₀ := w.bas.mg.choose_spec.1
  have hl := lin_R1 hL X.v X.ϖ c h0 y
  have he := translate_sequence_identity hW h0 w.bas.inv w.bas.unif w.un hy o
  have b : R1 X.v X.ϖ c Φ₀ y Φ₀ (EigenvectorFromZeros.sq X.v X.ϖ c Φ₀ y) := ⟨1, by rw [map_one]; rfl, w.bas.kH, rfl⟩
  refine rel_mvPolynomial_operator hl (fun i F F' h => he i.val i.isLt F F' h) P _ _ ?_
  exact hl ℕ (Finset.range J) (fun j => X.α ^ j) _ _ fun j _ => hp_rel hl he _ _ b j

theorem ev (kit : AdelicBasicFactsHold) (hA : St_Acv) (hP : St_Apo) (X : Dat k m) {c P Φ₀} (w : X.HeckePolynomialWhittakerData c P Φ₀) {Φ' : G k (m + 1) → ℂ}
    (hΦ : ∀ g ∈ CentreMirabolicLocus X.S, Φ' g = X.A g) {ν} (o : Ops (io X.v) (CompactFixedSubmodule (m := m) X.v) (ep X.v X.ϖ) m ν) (g : G k (m + 1))
    (hg : g ∈ CentreMirabolicLocus X.S) : ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ g' ∈ NN g, Φ' g' = pe (fun i : Fin m => ep X.v X.ϖ (i.val + 1)) P (WeightedHeckePartialSum X Φ₀ J) g' := by
  obtain ⟨a, ha, ha'⟩ := peL o P
  have h0 : Φ₀ ∈ CompactFixedSubmodule (m := m) X.v := w.bas.kH
  have hA0 : (X.wi Φ₀).A ∈ CompactFixedSubmodule (m := m) X.v := fun κ hκ g => tsum_congr fun j => by
    show _ * hp (ep X.v X.ϖ) m j Φ₀ _ = _ * hp (ep X.v X.ϖ) m j Φ₀ _
    rw [hp_mem o j h0 κ hκ g]
  have hAJ : ∀ J, WeightedHeckePartialSum X Φ₀ J ∈ CompactFixedSubmodule (m := m) X.v := fun J κ hκ g => Finset.sum_congr rfl fun j _ => by
    rw [hp_mem o j h0 κ hκ g]
  have : ∀ x, ∃ Jx : ℕ, ∀ j ≥ Jx, ∀ g'' ∈ NN (g * io X.v x), hp (ep X.v X.ϖ) m j Φ₀ g'' = 0 := by
    intro x
    obtain ⟨J, hJ⟩ := hA k m (X.wi Φ₀) w.bas w.van (g * io X.v x) (locallyCentreMirabolic_mul_local_blockEmbed kit.cmp hg X.v x) 0
    refine ⟨J, fun j hj g'' hg'' => ?_⟩
    obtain ⟨h, x', h0, rfl⟩ := hg''
    exact hJ j hj h x' h0.ge
  choose Jx hJx using this
  refine ⟨a.coeff.support.sup Jx, fun J hJ g' hg' => ?_⟩
  rw [hΦ g' (mem_locallyCentreMirabolic_aux kit.mat hg hg'), hP k m X c P Φ₀ w g' (mem_locallyCentreMirabolic_aux kit.mat hg hg'), ha' _ hA0, ha' _ (hAJ J), T_apply, T_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  show _ * (X.wi Φ₀).A _ = _ * WeightedHeckePartialSum X Φ₀ J _
  congr 1
  refine tsum_eq_sum (s := Finset.range J) fun j hj => ?_
  show _ * hp (ep X.v X.ϖ) m j Φ₀ _ = 0
  rw [hJx x j (((Finset.le_sup hx).trans hJ).trans (by simpa using hj)) _ (nn_r hg' _), mul_zero]

theorem coev (kit : AdelicBasicFactsHold) (c : k) {F F' : G k (m + 1) → ℂ} {g : G k (m + 1)} (h : ∀ g' ∈ NN g, F g' = F' g') (p : ℕ) :
    ∀ g' ∈ NN g, co c p F g' = co c p F' g' :=
  loc c (NN g) (fun p hp x _ hg' => nn_col kit.mat (kit.ln k) hg' p hp x) F F' h _

theorem seqs (hs : CompleteHomogeneousOnDeltaSequence) (α w : ℂ) (P : MvPolynomial (Fin (m + 1)) ℂ) (J : ℕ) (l : Fin (m + 1) → ℤ) (hl : ∑ i, l i < J) :
    pe (fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) P (fun l => ∑ j ∈ Finset.range J, α ^ j * hp ElementaryShiftOnSequences (m + 1) j (fun l => d0 l * w) l) l =
      pe (fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) P (firstCoordPowerSequence α) l * w := by
  have e1 : ∀ j, hp ElementaryShiftOnSequences (m + 1) j (fun l : Fin (m + 1) → ℤ => d0 l * w) = fun l => w * hp ElementaryShiftOnSequences (m + 1) j d0 l := fun j =>
    hp_rel (lin_sc w) (fun i _ s s' h => Es_const_mul w _ s s' h) d0 _ (by funext l; rw [mul_comm]) j
  have e2 : (fun l => ∑ j ∈ Finset.range J, α ^ j * hp ElementaryShiftOnSequences (m + 1) j (fun l : Fin (m + 1) → ℤ => d0 l * w) l) =
      fun l => w * ∑ j ∈ Finset.range J, α ^ j * hp ElementaryShiftOnSequences (m + 1) j d0 l := by
    funext l
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [e1]; ring
  have e3 := rel_mvPolynomial_operator (lin_sc w) (e := fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) (e' := fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1))
    (fun i s s' h => Es_const_mul w _ s s' h) P _ _ e2
  have e4 := rel_mvPolynomial_operator (lin_tr (∑ i, l i)) (e := fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1)) (e' := fun i : Fin (m + 1) => ElementaryShiftOnSequences (i.val + 1))
    (fun i s s' h => Es_congr_of_sum_le _ _ s s' h) P (fun l => ∑ j ∈ Finset.range J, α ^ j * hp ElementaryShiftOnSequences (m + 1) j d0 l) (firstCoordPowerSequence α)
    (fun l' hl' => truncated_series_eq_sal hs α J l' (lt_of_le_of_lt hl' hl))
  rw [e3]
  show w * _ = _
  rw [e4 l le_rfl, mul_comm]

end GeneralLinearForms.Proofs₂.CoefficientSequences
