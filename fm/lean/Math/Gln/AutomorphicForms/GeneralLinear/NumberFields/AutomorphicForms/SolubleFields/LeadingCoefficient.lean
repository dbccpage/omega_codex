import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.AnalyticConductorRatio
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.FunctionalEquationUniqueness

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open GeneralLinearForms.EpsilonFactors₂.eqn GeneralLinearForms.Link GeneralLinearForms.Proofs₂.SelbergMembership_one
open GeneralLinearForms.Growth hiding ig
namespace Size

open Polynomial in
theorem lead {u w : Multiset ℂ} {a b : ℂ} (b0 : b ≠ 0) (h : {s | a * (u.map (s - ·)).prod = b * (w.map (s - ·)).prod}.Infinite) : a = b ∧ u.card = w.card := by
  have mo (u : Multiset ℂ) : (u.map fun z => X - C z).prod.Monic := monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have e : C a * (u.map fun z => X - C z).prod = C b * (w.map fun z => X - C z).prod :=
    eq_of_infinite_eval_eq _ _ (by simpa [eval_multiset_prod, Multiset.map_map, Function.comp_def] using h)
  obtain rfl : a = b := by simpa [leadingCoeff_mul, (mo _).leadingCoeff] using congrArg leadingCoeff e
  have := congrArg natDegree (mul_left_cancel₀ (C_ne_zero.2 b0) e)
  exact ⟨rfl, by simpa only [natDegree_multiset_prod_X_sub_C_eq_card] using this⟩

theorem ratio {L Λ : ℂ → ℂ} {T μ} {N : ℝ} {ε : ℂ} (hN : 0 < N) (ε0 : ε ≠ 0) (m : ∀ x ∈ μ, 0 ≤ x.re) (f : ∀ s, Λ s = ε * conj (Λ (1 - conj s)))
    (e : ∀ s, L s * ((N : ℂ) ^ (s / 2) * pole T s) = Λ s * ig μ s) {s : ℂ} (hs : 1 < s.re) (L0 : L s ≠ 0) (i0 : ig μ (1 - conj s) ≠ 0) :
    L (1 - conj s) ≠ 0 ∧ L s * conj (L (1 - conj (s + 2))) = N ^ 2 * (μ.map fun x => (s + x) / (2 * Real.pi)).prod *
      conj (μ.map fun x => (1 - conj (s + 2) + x) / (2 * Real.pi)).prod * (L (s + 2) * conj (L (1 - conj s))) := by
  have E (s : ℂ) (hs : 1 < s.re) : L s * (N : ℂ) ^ (s / 2) * conj (ig μ (1 - conj s)) = ε * conj (L (1 - conj s)) * (N : ℂ) ^ ((1 - s) / 2) * ig μ s := by
    have a := congrArg conj (e (1 - conj s))
    rw [map_mul, map_mul, map_mul, pole_refl, conj_rpow hN.le, show conj ((1 - conj s) / 2) = (1 - s) / 2 by simp [map_ofNat]] at a
    refine mul_right_cancel₀ (pole_ne T hs) ?_
    linear_combination conj (ig μ (1 - conj s)) * e s - ε * ig μ s * a + conj (ig μ (1 - conj s)) * ig μ s * f s
  have n0 := ofReal_ne_zero.2 hN.ne'
  have e1 := E s hs
  have e2 := E (s + 2) (by simp; linarith)
  have g0 := invGammaProd_ne_zero_of_re_pos μ m (s + 2) (by simp; linarith)
  have h0 : conj (ig μ (1 - conj s)) ≠ 0 := by simpa using i0
  refine ⟨fun z => mul_ne_zero (mul_ne_zero L0 (G.pow_ne hN _)) h0 (by rw [e1, z]; simp), ?_⟩
  rw [B.ratio.ig_eq_prod_mul_ig_add_two μ s, show (1 - s) / 2 = (1 - (s + 2)) / 2 + 1 by ring, cpow_add _ _ n0, cpow_one] at e1
  rw [B.ratio.ig_eq_prod_mul_ig_add_two μ (1 - conj (s + 2)), show 1 - conj (s + 2) + 2 = 1 - conj s by simp [map_ofNat]; ring, map_mul, show (s + 2) / 2 = s / 2 + 1 by ring, cpow_add _ _ n0, cpow_one] at e2
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (G.pow_ne hN (s / 2)) h0) (mul_ne_zero (mul_ne_zero ε0 (G.pow_ne hN ((1 - (s + 2)) / 2))) g0)) ?_
  linear_combination (ε * conj (L (1 - conj (s + 2))) * (N : ℂ) ^ ((1 - (s + 2)) / 2) * ig μ (s + 2)) * e1 -
    (ε * conj (L (1 - conj s)) * ((N : ℂ) ^ ((1 - (s + 2)) / 2) * N) * ((μ.map fun x => (s + x) / (2 * Real.pi)).prod * ig μ (s + 2))) * e2

theorem many (μ : Multiset ℂ) : {s : ℂ | s.re = 3 ∧ ig μ (1 - conj s) ≠ 0}.Infinite := by
  refine ((Set.Finite.infinite_compl (μ.map fun x => -x.im).finite_toSet).image (f := fun y : ℝ => (3 + y * I : ℂ))
    fun a _ b _ h => by simpa using h).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨by simp, Multiset.prod_ne_zero fun h => hy ?_⟩
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
  obtain ⟨n, e⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 e)
  have := congrArg im e
  simp at this
  exact Multiset.mem_map.2 ⟨x, hx, by linarith⟩

theorem prods (μ : Multiset ℂ) (s : ℂ) : (μ.map fun x => (s + x) / (2 * Real.pi)).prod * conj (μ.map fun x => (1 - conj (s + 2) + x) / (2 * Real.pi)).prod =
    (-((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2) ^ μ.card * ((μ.map (-·) + μ.map fun x => conj x - 1).map (s - ·)).prod := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons x μ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add, map_mul, Multiset.card_cons, pow_succ _ μ.card] at ih ⊢
    rw [mul_mul_mul_comm, ih]
    simp only [map_div₀, map_add, map_sub, map_one, conj_conj, map_mul, conj_ofReal, map_ofNat]
    push_cast
    ring

theorem compare {L Λ : ℂ → ℂ} {T μ} {w : Multiset ℂ} {N : ℝ} {ε C Q : ℂ} (hN : 0 < N) (ε0 : ε ≠ 0) (m : ∀ x ∈ μ, 0 ≤ x.re) (f : ∀ s, Λ s = ε * conj (Λ (1 - conj s)))
    (E : ∀ s, L s * ((N : ℂ) ^ (s / 2) * pole T s) = Λ s * ig μ s) (L0 : ∀ s : ℂ, 2 < s.re → L s ≠ 0) (Q0 : Q ≠ 0)
    (e : ∀ s, C * L (s - 2) * conj (L (conj (1 - s))) = Q ^ 2 * (w.map fun z => (s - 1 + z) * (s - 2 + z)).prod * L s * conj (L (conj (3 - s)))) :
    ‖C‖ * ((2 * Real.pi)⁻¹ ^ 2) ^ w.card * N ^ 2 = ‖Q‖ ^ 2 := by
  obtain ⟨a, b⟩ := lead (a := C * N ^ 2 * (-((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 2) ^ μ.card) (u := μ.map (-·) + μ.map fun x => conj x - 1) (w := w.map (-1 - ·) + w.map (-·)) (pow_ne_zero 2 Q0)
    ((many μ).mono <| by
      rintro s ⟨hs, i0⟩
      obtain ⟨v0, r⟩ := ratio hN ε0 m f E (by rw [hs]; norm_num) (L0 s (by rw [hs]; norm_num)) i0
      have e := e (s + 2)
      rw [add_sub_cancel_right, map_sub, map_one, show conj (3 - (s + 2)) = 1 - conj s by simp [map_ofNat]; ring] at e
      have x : ((w.map (-1 - ·) + w.map (-·)).map (s - ·)).prod = (w.map fun z => (s + 2 - 1 + z) * (s + z)).prod := by
        simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, ← Multiset.prod_map_mul, Function.comp_def]
        congr 2; ext z; ring
      rw [Set.mem_ofPred_eq, x]
      refine mul_right_cancel₀ (mul_ne_zero (L0 (s + 2) (by simp [hs])) (show conj (L (1 - conj s)) ≠ 0 by simpa using v0)) ?_
      linear_combination e - C * r - C * N ^ 2 * L (s + 2) * conj (L (1 - conj s)) * prods μ s)
  have c : μ.card = w.card := by simp only [Multiset.card_add, Multiset.card_map] at b; omega
  have a := congrArg norm a
  simp only [norm_mul, norm_pow, norm_neg, norm_inv, norm_real, c, Real.norm_of_nonneg hN.le, Real.norm_of_nonneg Real.two_pi_pos.le] at a
  rw [← a]; ring

end Size
open Size

theorem s_size (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_size k := by
  intro M hM S ne un
  obtain ⟨cd, sh, -⟩ := Growth.main k
  obtain ⟨C, C0, H⟩ := sh M hM
  obtain ⟨B, B1, hB⟩ := A.size k M
  obtain ⟨K, K0, hK⟩ : ∃ K > (0 : ℝ), K ^ 2 = ‖C‖ * ((2 * Real.pi)⁻¹ ^ 2) ^ (Fintype.card (k →+* ℂ) * M) := by
    generalize Fintype.card (k →+* ℂ) * M = D
    exact ⟨_, Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  refine ⟨max K⁻¹ ((∏ v ∈ S, q v ^ M) * K), fun f α o l μ N ε n p c eq => ?_⟩
  have off := ev_notMem S
  have eg : Eigen f := off.mono fun v hv => ⟨_, p v hv⟩
  choose β hβ _ using Arcs.LocalZetaIntegralTheory.roots eg
  rw [((api k).congr _ _ (off.mono fun v hv => (FunctorialLifts₂.sat_eq (p v hv)).symm)).trans (GeneralLinearForms.B.hasRoots (api k) f β eg hβ).2] at eq
  obtain ⟨h, L, sL, e⟩ := H S ne un f α β o l n p hβ c
  have h' := fun v => And.intro (h v).1 (h v).2.1
  have pL := A.part_std h' sL
  have L0 (s : ℂ) (hs : 2 < s.re) : L s ≠ 0 := fun z => by have := (hB _ L h' pL s hs).2; simp [z] at this; linarith
  obtain ⟨q1, q2⟩ := A.level S o fun v => (h v).1
  obtain ⟨-, m, hN, hε, T, Λ, d, fe, eu⟩ := eq
  have E (s : ℂ) : L s * ((N : ℂ) ^ (s / 2) * pole T s) = Λ s * ig μ s :=
    eq_of_right (s₀ := 3) (σ := 2) (f := fun s => L s * ((N : ℂ) ^ (s / 2) * pole T s)) (g := fun s => Λ s * ig μ s) isOpen_univ convex_univ (sL.1.mul ((G.pow_diff hN).mul (pole_diff T))).differentiableOn (d.mul (invGammaProd_differentiable μ)).differentiableOn trivial (by norm_num)
      (fun s _ hs => (eq_div_iff (mul_ne_zero (G.pow_ne hN _) (pole_ne T (one_lt_two.trans hs)))).1 (((A.all (f := fun v => (eulerFactorPolynomial (β v) (qs v s))⁻¹)).1 (pL.2 s hs)).unique (eu s hs))) (Set.mem_univ s)
  have a := compare hN (norm_ne_zero_iff.1 (hε ▸ one_ne_zero)) m fe E L0 (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (ofReal_ne_zero.2 (A.q_pos v).ne')) e
  rw [A.card_sum_eq_card_embeddings_mul cd c, n, ← hK, ← mul_pow, pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero] at a
  rw [← a] at q1 q2
  refine ⟨((le_inv_mul_iff₀ K0).2 q1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_trans (by positivity) q1)), q2.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN.le

end GeneralLinearForms.OneLevel
