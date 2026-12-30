import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.TransversalSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslateBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

variable {c : k} {ϖ : (u.adicCompletion k)ˣ} {x : Fin (J + 1) → u.adicCompletion k} {X : ℝ} {M' : (Ad k)ˣ}
  {T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))}

theorem act_zero {H : Type} [Group H] (F : H → ℂ) : act (0 : H →₀ ℂ) F = 0 := by
  funext g; simp [act]

theorem unramified_neg (hU : IsUnramifiedCharacterOff c {u}ᶜ) : IsUnramifiedCharacterOff (-c) {u}ᶜ :=
  ⟨neg_ne_zero.2 hU.1, fun D hD w hw => by rw [map_neg, map_neg, norm_neg]; exact hU.2 D hD w hw⟩

theorem per_j [IsTotallyReal k] [AdeleTopologyProperties k] (D : TransversalLocalData c ϖ x X M' T) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hA : ClassAdmissibility.ClassFiniteTranslateCombination) (hG : WhittakerGrowthOnFixedVectors)
    {E ρ : ℝ} {φ₀ : G k (J + 1) → ℂ} (h : IsCuspForm φ₀) (hE : 0 ≤ E) (hR : Rb k E)
    (hTe : (⟨J + 1, J.succ_pos, φ₀, h⟩ : Form k).IsTemperedAtAlmostAllPlaces) (hρ : q u ^ E < ρ)
    {φ : G k (J + 1) → ℂ} (hφ : InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ φ)
    (hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, φ (g * finitePlaceEmbedding u y) = φ g)
    {j : ℤ} (hj : 0 ≤ j) :
    ∃ (N : ℕ) (e : Fin N → G k (J + 1) → ℂ) (cf : (Fin J → ℤ) → Fin N → ℂ) (C : ℝ),
      (∀ r, InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ (e r) ∧ K1F u M' (e r)) ∧ (∀ μ r, 0 ≤ μ → ‖cf μ r‖ ≤ C * ρ ^ (∑ i, μ i)) ∧
      ∀ y, gv u y = 1 → ∀ μ, Antitone μ → 0 ≤ μ →
        NormalizedWhittakerSequence u (-c) ϖ (act (mu T c ϖ x j) φ) y μ = ∑ r, cf μ r * co (-c) 0 (e r) y := by
  obtain ⟨h', -⟩ := id hφ
  by_cases h0 : act (mu T c ϖ x j) φ = 0
  · refine ⟨0, fun r => r.elim0, fun _ r => r.elim0, 0, fun r => r.elim0, fun _ r => r.elim0, fun y _ μ _ _ => ?_⟩
    unfold NormalizedWhittakerSequence
    rw [h0, ← act_zero φ, hL k (J + 1) (-c) 0 0 φ h'.cont, act_zero]
    simp
  · have hc1 : InCuspidalClass ⟨J + 1, J.succ_pos, φ₀, h⟩ (act (mu T c ϖ x j) φ) := by
      refine hA k ⟨J + 1, J.succ_pos, φ₀, h⟩ φ {u} (mu T c ϖ x j) hφ (fun y hy => ?_) h0
      obtain ⟨κ, -, rfl⟩ := supp_sum T _ _ y hy
      exact ⟨((D.K.cmp k _).jF u _).1, fun w hw => ((D.K.cmp k _).jF u _).2.2 w (by simpa using hw)⟩
    obtain ⟨N, e, cf, C, a1, a2, a3⟩ := hG k u J (-c) ϖ M' E ρ φ₀ h _ (unramified_neg D.hU) D.hϖ D.hε hE hR hTe hρ hc1 (mirahoric_invariant_act_transversalSum D hF hj)
    exact ⟨N, e, cf, C, fun r => ⟨(a1 r).2.1, (a1 r).2.2⟩, a2, a3⟩

theorem cen_le {n : ℕ} {φ : G k n → ℂ} (h' : IsCuspForm φ) (z : (Ad k)ˣ) (ω : ℂ) (hω : ∀ g, φ (blockScalarDiagonal n z * g) = ω * φ g) : ‖ω‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := h'.bdd
  obtain ⟨g0, hg0⟩ : ∃ g0, φ g0 ≠ 0 := by
    by_contra hn; push Not at hn; exact h'.ne (funext hn)
  have hp : ∀ m : ℕ, φ ((blockScalarDiagonal n z) ^ m * g0) = ω ^ m * φ g0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hω, ih, pow_succ']; ring
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖φ g0‖) hlt
  have h1 := hC ((blockScalarDiagonal n z) ^ m * g0)
  rw [hp, norm_mul, norm_pow] at h1
  rw [div_lt_iff₀ (norm_pos_iff.2 hg0)] at hm
  exact absurd h1 (not_le.2 hm)

theorem diagonal_zpow_eq_blockEmbed_mul_scalar (hm : St_mat) {R : Type} [CommRing R] (ϖ : Rˣ) (lam : Fin (J + 1) → ℤ) :
    (dg fun i => ϖ ^ lam i) = up J.le_succ (dg fun i : Fin J => ϖ ^ (lam i.castSucc - lam (Fin.last J))) * blockScalarDiagonal (J + 1) (ϖ ^ lam (Fin.last J)) := by
  apply Units.ext
  ext a b
  show (diagonal fun i => ((ϖ ^ lam i : Rˣ) : R)) a b = ((up J.le_succ (dg fun i : Fin J => ϖ ^ (lam i.castSucc - lam (Fin.last J)))).val *
    diagonal fun a : Fin (J + 1) => if a.val < J + 1 then ((ϖ ^ lam (Fin.last J) : Rˣ) : R) else 1) a b
  rw [Matrix.mul_diagonal, ((hm R (J + 1)).up J J.le_succ _).2.2.2.2, if_pos b.isLt]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq]
    by_cases ha : a.val < J
    · rw [dif_pos ⟨ha, ha⟩]
      show _ = (diagonal fun i : Fin J => ((ϖ ^ (lam i.castSucc - lam (Fin.last J)) : Rˣ) : R)) ⟨a, ha⟩ ⟨a, ha⟩ * _
      rw [Matrix.diagonal_apply_eq, ← Units.val_mul, ← _root_.zpow_add, sub_add_cancel]
      rfl
    · have hal : a = Fin.last J := Fin.ext (by have := a.isLt; simp; omega)
      rw [dif_neg (fun e => ha e.1), if_pos rfl, one_mul, hal]
  · rw [Matrix.diagonal_apply_ne _ hab]
    split_ifs with e
    · show _ = (diagonal fun i : Fin J => ((ϖ ^ (lam i.castSucc - lam (Fin.last J)) : Rˣ) : R)) ⟨a, e.1⟩ ⟨b, e.2⟩ * _
      rw [Matrix.diagonal_apply_ne _ (fun h => hab (Fin.ext (by simpa using h))), zero_mul]
    · rw [zero_mul]

theorem gauss (J : ℕ) : ∑ i ∈ Finset.range J, (2 * (i : ℤ)) = J * J - J := by
  induction J with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem rho_split (lam : Fin (J + 1) → ℤ) :
    twoRhoPairing lam = twoRhoPairing (fun i : Fin J => lam i.castSucc - lam (Fin.last J)) + ∑ i : Fin J, (lam i.castSucc - lam (Fin.last J)) := by
  unfold twoRhoPairing
  rw [Fin.sum_univ_castSucc, ← Finset.sum_add_distrib]
  have e : ∀ i : Fin J, ((J : ℤ) - 1 - 2 * (i.val : ℤ)) * (lam i.castSucc - lam (Fin.last J)) + (lam i.castSucc - lam (Fin.last J))
      = (((J + 1 : ℕ) : ℤ) - 1 - 2 * ((i.castSucc).val : ℤ)) * lam i.castSucc - (J : ℤ) * lam (Fin.last J) + (2 * (i.val : ℤ)) * lam (Fin.last J) := by
    intro i; simp only [Fin.val_castSucc]; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => 2 * (i : ℤ)) J, gauss]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fin.val_last, nsmul_eq_mul]
  push_cast; ring

end GeneralLinearForms.Proofs₂.WhittakerTranslateBound
