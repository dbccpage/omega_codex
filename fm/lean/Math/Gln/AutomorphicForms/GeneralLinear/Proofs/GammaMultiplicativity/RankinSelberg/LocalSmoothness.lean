import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.RemainderOnDomain
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.DeterminantNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem fourierCoeff_twist_apply [AdeleTopologyProperties k] (hm : St_mat) (c : k) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (j : ℕ) :
    ∀ g, coF c (GammaMultiplicativity.tw Ξ χ) j g = coF c Ξ j g * χ (GeneralLinearGroup.det g) := by
  induction j with
  | zero => intro g; rfl
  | succ j ih =>
    intro g
    show step c (m - 1 - j) (coF c (GammaMultiplicativity.tw Ξ χ) j) g = step c (m - 1 - j) (coF c Ξ j) g * _
    unfold step avg
    rw [← integral_mul_const]
    congr 1
    funext x
    beta_reduce
    rw [ih, map_mul, ((hm (Ad k) m).z0 _).2.2.2.2.2.2 (((hm (Ad k) m).col (m - 1 - j) x x).1.1), one_mul]
    ring

theorem co_tw [AdeleTopologyProperties k] (hm : St_mat) (c : k) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (p : ℕ) (g : G k m) :
    co c p (GammaMultiplicativity.tw Ξ χ) g = co c p Ξ g * χ (GeneralLinearGroup.det g) := fourierCoeff_twist_apply hm c Ξ χ _ g

theorem psi_cancel (hp : St_psi) (c : k) (x : Ad k) : psi (algebraMap k _ c * x) * psi (algebraMap k _ (-c) * x) = 1 := by
  rw [← (hp k).1, map_neg, neg_mul, add_neg_cancel]
  have := (hp k).2.2.2.1 0
  rwa [map_zero] at this

theorem uni_up (hm : St_mat) {R : Type} [CommRing R] {y : GL (Fin m) R} (hy : Uni y) : Uni (up m.le_succ y) :=
  ((hm _ (m + 1)).z0 _).2.1.2 (((hm _ (m + 1)).up m m.le_succ y).2.2.1 0 (((hm _ m).z0 y).2.1.1 hy))

theorem up_near (hm : St_mat) {R : Type} [NormedCommRing R] (κ : GL (Fin m) R) (r : ℝ) (h : ∀ a b, ‖(κ.val - 1) a b‖ ≤ r) (r0 : 0 ≤ r) (a b) :
    ‖((up m.le_succ κ).val - 1) a b‖ ≤ r := by
  rw [Matrix.sub_apply, ((hm R (m + 1)).up m m.le_succ κ).2.2.2.2 a b]
  by_cases e : a.val < m ∧ b.val < m
  · rw [dif_pos e]
    have := h ⟨a, e.1⟩ ⟨b, e.2⟩
    rw [Matrix.sub_apply] at this
    have e1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a b = (1 : Matrix (Fin m) (Fin m) R) ⟨a, e.1⟩ ⟨b, e.2⟩ := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rwa [e1]
  · rw [dif_neg e, Matrix.one_apply, sub_self, norm_zero]; exact r0

theorem smN_lf_of_sml (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hp : St_psi) (u : Pl k) (c : k) (χ : (Ad k)ˣ →* ℂ) (s : ℂ)
    (W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (W' : GL (Fin m) (u.adicCompletion k) → ℂ) (h1 : IsLocalWhittakerType u c W) (h2 : IsLocalWhittakerType u (-c) W')
    (t : u.adicCompletion k) (t0 : t ≠ 0) (s1 : IsCongruenceRightInvariant u t W) (s2 : IsCongruenceRightInvariant u t W')
    (s3 : ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ‖t‖ → cu χ u x = 1) : SmN u (lf u W W' (cu χ u) s) := by
  constructor
  · intro y g hy
    unfold lf
    rw [map_mul, h1 _ _ (uni_up hm hy), h2 y g hy, map_mul, ((hm _ m).z0 y).2.2.2.2.2.2 hy, one_mul,
      ((hm _ (m + 1)).up m m.le_succ y).2.2.2.1 0]
    have := psi_cancel hp c (ev u (sup 0 y))
    linear_combination (W (up m.le_succ g) * W' g * cu χ u (GeneralLinearGroup.det g) * (‖(GeneralLinearGroup.det g).val‖ : ℂ) ^ (s - 1 / 2)) * this
  · obtain ⟨t', t0', ht, ht1⟩ : ∃ t' : u.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ ‖t'‖ ≤ 1 := by
      by_cases h : ‖t‖ ≤ 1
      · exact ⟨t, t0, le_rfl, h⟩
      · exact ⟨1, one_ne_zero, by rw [norm_one]; exact (not_le.1 h).le, by rw [norm_one]⟩
    refine ⟨t', t0', fun κ hκ hk g => ?_⟩
    unfold lf
    have hk' : ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t‖ := fun a b => (hk a b).trans ht
    have c1 : cu χ u (GeneralLinearGroup.det (g * κ)) = cu χ u (GeneralLinearGroup.det g) := by
      rw [localCharacter_det hb hc hm χ u (g * κ), map_mul, map_mul, map_mul, ← localCharacter_det hb hc hm, ← localCharacter_det hb hc hm, s3 (GeneralLinearGroup.det κ), mul_one]
      exact (GeneralLinearForms.Proofs₂.CutoffVectorConstruction.det_near (hb k) κ.val (norm_nonneg _) ht1 hk).trans ht
    have c2 : ‖(GeneralLinearGroup.det (g * κ)).val‖ = ‖(GeneralLinearGroup.det g).val‖ := by
      rw [map_mul, Units.val_mul, norm_mul, Matrix.GeneralLinearGroup.val_det_apply κ, norm_det_integralGL₂ (hb k) u κ hκ, mul_one]
    rw [map_mul, s1 _ (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u κ hκ) (up_near hm κ _ hk' (norm_nonneg _)), s2 κ hκ hk', c1, c2]

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
