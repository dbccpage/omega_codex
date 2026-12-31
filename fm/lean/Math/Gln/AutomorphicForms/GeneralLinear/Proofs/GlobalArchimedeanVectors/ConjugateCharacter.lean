import Gln.AutomorphicForms.GeneralLinear.GlobalArchimedeanVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankContinuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.ConjugateCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanVectorUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69
open GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff (lastRow_infiniteComponent row_inf cut_whittaker)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem padZero_self (l : Fin n → ℤ) : padWithZeros n l = l := by
  funext i
  unfold padWithZeros
  simp

theorem exists_whittaker_ne_zero_maximalCompact (hc : AdelicGLComponentProperties k n) (hm : St_mat) (hpsi : St_psi) (hco2 : St_co2) (c : k) (w : AdelicBoundedContinuous k n) (hw : IsInvariantRationalUnipotentFromRow n w) (v : Pl k) (g : G k n) (hg : NK v g)
    (h : co c 0 w g ≠ 0) : ∃ g₁ : G k n, gv v g₁ ∈ KO v n ∧ co c 0 w g₁ ≠ 0 := by
  obtain ⟨y, hy, hk⟩ := hg
  have hu : Uni (finitePlaceEmbedding v y : G k n) := MirabolicFactorization.emb_uni _ y hy
  refine ⟨finitePlaceEmbedding v y * g, by rw [map_mul, (hc.jF v y).2.1]; exact hk, ?_⟩
  rw [(hco2 k n c w hw 0).2.1 _ g (((hm _ n).z0 _).2.2.1.1 hu)]
  refine mul_ne_zero (fun e => ?_) h
  have := (hpsi k).2.1 (algebraMap k _ c * sup 0 (finitePlaceEmbedding v y : G k n))
  rw [e, norm_zero] at this
  exact zero_ne_one this

theorem loc (hq : NumberFieldPlaces.St_q1) (hpl : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hm : St_mat) (hpsi : St_psi) (hco2 : St_co2) (hfac : St_fac) (hloc : PairLocalPieriSeries)
    (pos : 0 < n) (S : Finset (Pl k)) (sa sb : Sys k) (D M : (Ad k)ˣ) (hD : IsDif D) (hUn : WhittakerRays.IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (hM : IsModulus₂ S M)
    (w w' : AdelicBoundedContinuous k n) (r : (Fin n → EE k) → ℂ) (hw : IsInvariantRationalUnipotentFromRow n w) (hw' : IsInvariantRationalUnipotentFromRow n w') (hs : ∀ v ∉ S, Sat v w (sa v) ∧ Sat v w' (sb v) ∧ (sa v).prod ≠ 0 ∧ (sb v).prod ≠ 0)
    (g₀ : G k n) (hg₀ : ∀ v ∉ S, NK v g₀) (h0 : co 1 0 w g₀ ≠ 0) (h0' : co (-1) 0 w' g₀ ≠ 0) :
    Loc S 1 0 (fun g => cutoffCoefficient le_rfl w r (cut M) 0 g * co (-1) 0 w' g) (fun v Y => eulerFactorPolynomial (ten (sa v) (sb v)) Y) := by
  intro v hv
  have hv' : v ∉ (S : Set (Pl k)) := by simpa using hv
  obtain ⟨ϖ, hϖ⟩ := (hpl k n v).1
  obtain ⟨s, hs1⟩ := hfac k n 1 D v ϖ (sa v) hD hϖ (hs v hv).2.2.1
  obtain ⟨s', hs2⟩ := hfac k n (-1) D v ϖ (sb v) hD hϖ (hs v hv).2.2.2
  have B1 := RankinSelbergEisensteinIntegral.base_of_different_of_unramified (n := n) D hD _ hUn
  have hA := fun g hg => hs1 w (S : Set (Pl k)) 1 g hw (hs v hv).1 hv' B1 hg
  have hB := fun g hg => hs2 w' (S : Set (Pl k)) 1 g hw' (hs v hv).2.1 hv' (PairIntegralEqualRank.base_neg B1) hg
  obtain ⟨g₁, k1, n1⟩ := exists_whittaker_ne_zero_maximalCompact hc hm hpsi hco2 1 w hw v g₀ (hg₀ v hv) h0
  obtain ⟨g₂, k2, n2⟩ := exists_whittaker_ne_zero_maximalCompact hc hm hpsi hco2 (-1) w' hw' v g₀ (hg₀ v hv) h0'
  obtain ⟨pA, sA⟩ := (hA g₁ k1).1 (by rwa [LogDeterminantNearIdentity.dg1, one_mul])
  obtain ⟨pB, sB⟩ := (hB g₂ k2).1 (by rwa [LogDeterminantNearIdentity.dg1, one_mul])
  refine ⟨ϖ, fun l => if 0 ≤ lastEntry l ∨ n < n then s (padWithZeros n l) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros n l) *
    (s' l / (√(q v) : ℂ) ^ twoRhoPairing l) * (1 : ℂ) ^ ∑ j, l j else 0, hϖ, fun g l hg => ?_, fun Y L _ hL => ?_⟩
  · have hrow : pinf ∘ lastRow₄ (dg (1 : Fin n → (Ad k)ˣ) * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = pinf ∘ lastRow₄ g := by
      rw [← lastRow_infiniteComponent (hm _ _), ← lastRow_infiniteComponent (hm _ _)]
      exact row_inf hc hm pos 1 (by simp) _ _ ((hc.jF v _).1)
    have hcw := cut_whittaker hb hc hm pos hM hv' hg 1 rfl hϖ l
    simp only
    unfold cutoffCoefficient
    rw [hrow, (hm _ n).reductionTheoryField1.1, (hm _ n).reductionTheoryField1.1, (hA g hg).2 l, (hB g hg).2 l, padZero_self, LogDeterminantNearIdentity.dg1, one_mul g]
    rw [LogDeterminantNearIdentity.dg1] at hcw
    by_cases h1 : 0 ≤ lastEntry l <;> by_cases hc' : cut M (lastRow₄ g)
    · rw [if_pos (hcw.2 ⟨h1, hc'⟩), if_pos (Or.inl h1), if_pos hc', _root_.one_zpow]; ring
    · rw [if_neg (fun h' => hc' (hcw.1 h').2), if_neg hc']; ring
    · rw [if_neg (fun h' => h1 (hcw.1 h').1), if_neg (by omega)]; ring
    · rw [if_neg (fun h' => h1 (hcw.1 h').1), if_neg (by omega)]; ring
  · have := hloc n n (sa v) (sb v) s s' (q v) 1 Y L pos le_rfl (lt_of_lt_of_le two_pos ((hq k).1 v)) pA pB sA sB (by rw [sub_self, zero_div]; exact hL)
    rwa [one_mul] at this

def cc (η : (Ad k)ˣ →* ℂ) : (Ad k)ˣ →* ℂ := (starRingEnd ℂ).toMonoidHom.comp η

omit [AdeleTopologyProperties k] in
theorem cc_char {η : (Ad k)ˣ →* ℂ} (h : IsChar η) : IsChar (cc η) :=
  ⟨Complex.continuous_conj.comp h.cont, fun z => by show ‖conj (η z)‖ = 1; rw [RCLike.norm_conj, h.abs], fun x => by show conj (η _) = 1; rw [h.triv, map_one]⟩

theorem avg_conj {ι : Type} [Fintype ι] (F : (ι → Ad k) → ℂ) : avg (fun x => conj (F x)) = conj (avg F) := by
  unfold avg
  exact integral_conj

theorem in_star {η : (Ad k)ˣ →* ℂ} {S : Set (Pl k)} {a : Sys k} {w : AdelicBoundedContinuous k n} (h : In η S a w) : In (cc η) S (SatakeSystemBackground.cj a) (star w : AdelicBoundedContinuous k n) := by
  refine ⟨⟨fun γ g hγ => congrArg conj (h.1.1 γ g hγ), fun i h1 h2 g => ?_⟩, fun z g => ?_, fun v hv => ConjugateCuspForms.sat_conj v _ _ (h.2.2 v hv)⟩
  · have := congrArg conj (h.1.2 i h1 h2 g)
    rw [map_zero] at this
    rw [← this]
    exact avg_conj _
  · show conj (w _) = conj (η z) * conj (w g)
    rw [h.2.1, map_mul]

end GeneralLinearForms.Proofs₂.ArchimedeanVectorUnfolding
