import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.IndexedTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaInductionStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k]

theorem moderateGrowth_mono (hht : GodementJacquet.St_ht) {n : ℕ} {r r₂ : ℕ} (h : r ≤ r₂) {Φ : G k n → ℂ} (hΦ : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r₂ Φ := by
  obtain ⟨hc, C, hC⟩ := hΦ
  refine ⟨hc, |C|, fun g => (hC g).trans ?_⟩
  have h1 : 1 ≤ hh g := ((hht k n).one g).1
  calc C * hh g ^ r ≤ |C| * hh g ^ r := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * hh g ^ r₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) (abs_nonneg C)

theorem stepM (hlineX : EisensteinSums.RightLineEisensteinSumExists) (heisM : EisensteinSums.EisensteinSumMajorant) (haaT : GLOneCharacterIsAutomorphic) (hmdS : EisensteinSeriesIsModel) (hht : GodementJacquet.St_ht) [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (S : Finset (Pl k)) (θ : ℕ → (Ad k)ˣ →* ℂ) (e : ℕ → Pl k → ℂ)
    (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (hvS : v ∈ S) (hUn : IsUnramifiedCharacterOff c (S : Set (Pl k))) (hT : ThX v S θ e ξ) (i : ℕ) (a' : Sys k) (L : List ℂ) (hL : L.length = i) (Φ : G k i → ℂ) (F : GL (Fin i) (v.adicCompletion k) → ℂ)
    (hAA : AA c S a' Φ) (hM : IsInducedModelOf v (chX v ξ L) Φ F) :
    ∃ (M : (Ad k)ˣ) (b₀ : (Blk (i + 1) 1 → EE k) → ℝ) (R₁ : ℕ), ‖pv v M.val‖ < 1 ∧ ∀ R : ℕ, R₁ ≤ R → AA c S (aZ a' (fun u => {e i u}) R) (eis (sec S M b₀ Φ (th1 (θ i)) R)) ∧
      IsInducedModelOf v (chX v ξ (L ++ [(((q v) ^ (R : ℝ) : ℝ) : ℂ)])) (eis (sec S M b₀ Φ (th1 (θ i)) (R : ℂ))) (sectionMulLastRowEntry v i F R (pv v M.val) (ξ i)) := by
  obtain ⟨hch, hun, hcu⟩ := hT i
  have hAA' := haaT k c S (θ i) (e i) hch hun
  obtain ⟨M, b₀, R₀, hE3, -, hR⟩ := hlineX k i 1 c S a' _ Φ (th1 (θ i)) ⟨v, hvS⟩ hUn hAA hAA'
  obtain ⟨r, hmg⟩ := hAA.mg
  obtain ⟨r', hmg'⟩ := hAA'.mg
  obtain ⟨R₀', hU⟩ := heisM k i 1 S M b₀ Φ (th1 (θ i)) (max r r') hE3.toSecD (moderateGrowth_mono hht (le_max_left _ _) hmg) (moderateGrowth_mono hht (le_max_right _ _) hmg') hAA.inv hAA'.inv
  refine ⟨M, b₀, max R₀ R₀', hE3.toSecD.lt v hvS, fun R hRR => ⟨(hR R ((le_max_left _ _).trans hRR)).1, ?_⟩⟩
  obtain ⟨U, r'', hUs, hUb⟩ := hU R ((le_max_right _ _).trans hRR)
  exact hmdS k v i S M b₀ Φ R ξ (θ i) L F hvS hL hch hcu hE3.toSecD hAA.inv ⟨U, r'', hUs, fun γ h => hUb γ h (R : ℂ) (by simp)⟩ hM

theorem system_step_eq_snoc {A : ℕ} (e : ℕ → Pl k → ℂ) (s : ℕ) (a : Sys k) (z : Fin A → ℝ) (R : ℕ) : aZ (a + shiftedPowerSystem e s z) (fun u => {e (s + A) u}) R = a + shiftedPowerSystem e s (Fin.snoc z (-(R : ℝ)) : Fin (A + 1) → ℝ) := by
  funext u
  have hq : (q u : ℂ) ^ ((R : ℕ) : ℂ) = (((q u) ^ (-(-(R : ℝ))) : ℝ) : ℂ) := by
    rw [neg_neg, Real.rpow_natCast, Complex.cpow_natCast]; push_cast; rfl
  simp only [aZ, shiftedPowerSystem, Pi.add_apply, Multiset.map_singleton]
  rw [add_assoc]
  congr 1
  rw [Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map, ← Multiset.singleton_add, add_comm]
  congr 1
  · rw [Fin.snoc_last, Fin.val_last, hq]
  · refine Multiset.map_congr rfl fun j _ => ?_
    simp [Fin.snoc_castSucc]

theorem listSnoc (v : Pl k) {A : ℕ} (β : List ℂ) (z : Fin A → ℝ) (R : ℕ) :
    (β ++ List.ofFn fun j => (((q v) ^ (-z j) : ℝ) : ℂ)) ++ [(((q v) ^ (R : ℝ) : ℝ) : ℂ)] = β ++ List.ofFn fun j : Fin (A + 1) => (((q v) ^ (-(Fin.snoc z (-(R : ℝ)) : Fin (A + 1) → ℝ) j) : ℝ) : ℂ) := by
  rw [List.append_assoc, List.ofFn_succ_last]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

end GeneralLinearForms.Proofs₂.LocalZetaInductionStep
