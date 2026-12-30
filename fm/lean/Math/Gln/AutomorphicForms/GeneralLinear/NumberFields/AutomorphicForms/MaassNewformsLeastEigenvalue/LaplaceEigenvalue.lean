import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.JointEigenspaces

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.Proofs₂.RotationFixedEigenforms
open GeneralLinearForms.SelbergMembership (ig)

theorem euler_iff {β : ℕ → Multiset ℂ} {b : Sys ℚ} (h : ∀ p : Nat.Primes, β p = b (pl p)) (μ : Multiset ℂ) (Q : ℕ) (x s : ℂ) :
    HasProd (fun p : Nat.Primes => ((β p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (x / ((Q : ℂ) ^ (s / 2) * (μ.map fun m => Complex.Gammaℝ (s + m)).prod)) ↔
    HasProd (fun v => (eulerFactorPolynomial (b v) ((q v : ℂ) ^ (-s)))⁻¹) (x * ig μ s / (((Q : ℝ) : ℂ) ^ (s / 2) * ((0 : Multiset ℝ).map fun τ : ℝ => (s - τ * Complex.I) * (s - 1 - τ * Complex.I)).prod)) := by
  rw [← Least.pl.hasProd_iff, ig, Multiset.prod_map_inv]
  simp only [Function.comp_def, residueCard_placeOfPrime, ← h, eulerFactorPolynomial, Complex.ofReal_natCast, Multiset.map_zero, Multiset.prod_zero, mul_one]
  rw [mul_comm ((Q : ℂ) ^ _), ← div_div, div_eq_mul_inv x]

theorem whole (t : AdelicTransferComparison.Transfers) [AdeleTopologyProperties ℚ] {m : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F) (hm : 0 < m) : ∃ μ ε Λ, EpsilonFactors₂.HasFunctionalEquation q X.b μ X.f ε ∧ ClassicalNewforms.Complete X.β μ X.f ε Λ ∧
    (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ ∀ τ l, HasInfinitesimalCharacter τ F.φ l → Link.Artin.Match l μ := by
  obtain ⟨S, hS⟩ := par F
  obtain ⟨L, T, -, hL, ⟨b, μ, N, ε, Λ, h1, h2, h3, h4, h5, h6, h7, h8⟩, -, hT, -⟩ := ((MainTheorems₃.withNewforms t).1.1.1.2.2.1.riemann ℚ).2.2.1 F.f S _ hS
  obtain rfl : T = 0 := hT.resolve_right fun ⟨_, _, x, _⟩ => hm.ne' (Nat.succ_injective x)
  rw [← X.b_lr t] at b h8
  have r := full_roots X.full.choose_spec
  have e : EpsilonFactors₂.HasFunctionalEquation q X.b μ N ε := ⟨⟨m + 1, fun v => ⟨(r v).2.1, fun z hz => ⟨fun x => (r v).1 (x ▸ hz), b v z hz⟩⟩⟩, h2, h3, h4, 0, Λ, h5, h6, fun s hs => h8 s (by linarith)⟩
  obtain rfl := X.cond t e
  refine ⟨μ, ε, Λ, e, ⟨h5, h6, fun s hs => (euler_iff X.beta_eq_at_placeOfPrime ..).2 (h8 s (by linarith))⟩, h7, fun τ l h => ?_⟩
  rwa [Finset.sum_eq_single τ (fun τ _ x => (x (tau_eq _ _)).elim) (by simp), ← (hL τ).2 l h] at h1

theorem zero_of_sq {l : Multiset ℂ} {n : ℕ} (c : l.card = n) (h : ∀ z ∈ l, z.re = 0) (s : (l.map (· ^ 2)).sum = 0) : l = Multiset.replicate n 0 := by
  refine Multiset.eq_replicate.2 ⟨c, fun z hz => Complex.ext (h z hz) (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
  have : (l.map fun z => z.im ^ 2).sum = 0 := by
    have := congrArg (fun x => -Complex.reAddGroupHom x) s
    simp only [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_neg, map_zero, neg_zero] at this
    rwa [Multiset.map_congr rfl fun z hz => ?_] at this
    simp [sq, h z hz]
  exact (Multiset.single_le_sum (by simp [sq_nonneg]) _ (Multiset.mem_map_of_mem _ hz)).trans_eq this |>.antisymm (sq_nonneg _)

theorem least (lp : Main.Laplace) {m N : ℕ} {φ : GL (Fin (m + 1)) ℝ → ℂ} (h : LapFn N (bottom m) φ) : MaassFn N (Multiset.replicate (m + 1) 0) φ := by
  have := s_Ra_adelesLocallyCompact ℚ
  have hb := s_converseTheoremPreliminaries_St_base
  obtain ⟨e⟩ := nonempty_realPlaceIso (Rat.castHom ℂ)
  generalize Rat.castHom ℂ = τ at e
  have hq0 := s_ClassicalMaassForms_St_q0 (m + 1) τ e
  obtain ⟨hn, hN, hC, hI⟩ := h
  obtain ⟨hinv, hcuR, hrot, hsc, hx⟩ := classical_cusp_function_properties _ N φ hC
  obtain ⟨Φ, hX⟩ := s_ClassicalMaassForms_St_ext _ τ Set.univ N φ hN hinv
  obtain ⟨⟨M, hMi, hMv⟩, _⟩ := s_TwistsAndSmoothing_St_lvN ℚ N hN
  obtain ⟨b1, b2, b3, b4, -⟩ := s_ClassicalMaassForms_St_rg2 _ τ e Set.univ N φ Φ hX
  have hcont := s_ClassicalMaassForms_St_rg3 _ τ Set.univ N φ Φ M hX hI.1 (b4 M hMv)
  have hM : IsModulus₂ Set.univ M := ⟨hMi, fun v => by rw [hMv v]; exact ((hb.bas ℚ).nrm v _).1.2 (natCast_mem _ N), fun v hv => absurd (Set.mem_univ v) hv⟩
  obtain ⟨P0, hP0, hP0t⟩ := s_LaplaceEigenvalues_St_lapL _ (G ℚ (m + 1)) (infinitePlaceEmbedding _ e) (bottom m)
  have tr : ∀ Ψ ∈ P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e), ∀ y : G ℚ (m + 1), (∀ x, Commute y (infinitePlaceEmbedding _ e x)) → (fun g => Ψ (g * y)) ∈ P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e) := fun Ψ hΨ y hy =>
    ⟨(hP0t Ψ hΨ.1 y).2 hy, rot_tr hΨ.2 y hy⟩
  obtain ⟨U, hU, hUn⟩ := s_LaplaceEigenvalues_St_nearL ℚ _ M ‖(bottom m : ℂ)‖ hn
  obtain ⟨B, hB⟩ := b1 hC.bdd
  have sp := classical_hecke_aux_two ℚ _ M (P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e)) (BoundedContinuousFunction.ofNormedAddCommGroup Φ hcont B hB) hn hM
    (fun Ψ hΨ => ⟨fun z => tr Ψ hΨ _ fun x => scalar_mul_comm₂ z _, fun v y _ => tr Ψ hΨ _ fun x => hq0.2.2.2.2.1 _ x ((hq0.2.2.2.1 _).2 ((hb.cmp ℚ _).jF v y).1)⟩) U hU
    (fun φ hv hp y hy => hUn φ (fun _ => bottom m) ⟨φ.continuous, ⟨‖φ‖, fun g => φ.norm_coe_le_norm g⟩, hv.1.1, hv.2.1⟩ hv.2.2
      ((s_ClassicalMaassForms_St_q2 _ τ e φ).2 hp.2) (fun τ' e' => by
        obtain rfl : τ' = τ := Subsingleton.elim _ _
        obtain rfl : e' = e := Proofs₂.LaplaceHeckeEigenform.e_uniq _ _
        exact ⟨(hP0 _).1 hp.1, le_rfl⟩) y hy)
    ⟨classical_maass_forms_aux_one _ τ Set.univ N φ Φ hN hX hcont hcuR, b3 hsc, b4 M hMv⟩ ⟨(hP0 _).2 (s_LaplaceEigenvalues_St_regL _ τ e Set.univ N φ Φ _ hX hI), b2 hrot⟩
  obtain ⟨P, hP, -⟩ := s_ClassicalMaassForms_St_infL _ _ (infinitePlaceEmbedding _ e : GL (Fin (m + 1)) ℝ →* _) _ (Multiset.card_replicate (m + 1) 0)
  have key : Φ ∈ P := Submodule.span_induction (p := fun (ψ : AdelicBoundedContinuous ℚ (m + 1)) _ => ⇑ψ ∈ P) (fun ψ hψ => by
    obtain ⟨v, p, c, s⟩ := hψ
    have la := (hP0 _).1 p.1
    obtain ⟨l, hl⟩ := s_LaplaceEigenvalues_St_infQ τ e ⟨_, hn, ψ, c⟩ M ((unit_ae hN hMv).mono s) hM v.2.2 la.1
    obtain ⟨_, _, y⟩ := s_LaplaceEigenvalues_St_back _ τ e ψ M l hn c v.2.1 v.2.2 p.2 hl
    have := s_LaplaceEigenvalues_St_cl _ _ _ _ l _ hl la c.ne
    rw [hP, ← zero_of_sq (n := m + 1) hl.1 ((lp ..).1 l y) (by rw [laplaceEigenvalue, bottom] at this; push_cast at this; linear_combination 2 * this)]
    exact hl) P.zero_mem (fun _ _ _ _ => P.add_mem) (fun a _ _ => P.smul_mem a) sp
  have := s_LaplaceEigenvalues_St_syI _ _ _ ((s_ClassicalMaassForms_St_inf1 ..).1 ((hP _).1 key) 1)
  rw [symmetrization_eq_of_eqOn_det_pos hC fun x hx => by rw [one_mul, hX.2.1 _ ((s_ClassicalMaassForms_St_y1 _ τ e Set.univ N).2.2.2.1 x hx), (hq0.1 x).1]] at this
  exact ⟨hn, hN, hC, this⟩

theorem s_lap (h7 : St_shift) (h11 : St_sum) : St_lap := fun t => by
  have lp := (MainTheorems₃.withNewforms t).1.1.1.2.2.1.selberg
  refine ⟨fun m hm l x h => ?_, fun m _ N φ => ⟨least lp, fun ⟨a, b, c, d⟩ => ⟨a, b, c, by simpa [laplaceEigenvalue, bottom] using s_LaplaceEigenvalues_St_omI _ φ _ d⟩⟩⟩
  have := s_Ra_adelesLocallyCompact ℚ
  obtain ⟨F, X, ⟨-, rfl, -, f, β, p⟩, -⟩ := (h11.2 m hm l x).1 h
  obtain ⟨_, -, φ, -, y⟩ := h.form
  obtain ⟨μ, ε, Λ, e, c, z, -⟩ := whole t X hm
  refine ⟨ε, Λ, ?_, z⟩
  rw [← f, ← β, Setup.l, Multiset.map_map, ← Multiset.map_congr rfl fun a ha => ?_, ← h7 t m F X hm ((lp ..).1 _ y.2.1) _ _ _ e]
  · exact c
  · simp [(X.parity.1 p) a ha]

end GeneralLinearForms.Least
