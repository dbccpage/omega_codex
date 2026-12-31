import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiMeanBound.BoundedMean
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.AsaiMeanBound.SumsOverPlaces
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SystemExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.TowerData.Construction
noncomputable section
open Filter Topology MeasureTheory Real ArtinGalois.AW ArtinGalois.AW.Places
open scoped ComplexConjugate
namespace ArtinSoluble.X.Fr.AsaiMeanBound
open ArtinGalois.PW

theorem cauchy {ι : Type} (_ : Fintype ι) {m f : ι → ℝ} {a t K L : ℝ} (a0 : 0 ≤ a) (t0 : 0 ≤ t) (K0 : 0 < K) (m0 : ∀ i, 0 ≤ m i) (s : ∑ i, m i * f i ≤ L)
    (h : ∀ i, ∃ z, a * t ≤ m i * z ∧ z ^ 2 ≤ K * f i) (G : Set ι) : a ^ 2 / (K * max L 1) * (G.ncard * t) ^ 2 ≤ ∑ᶠ i ∈ G, m i := by
  choose z lo hi using h
  lift G to Finset ι using G.toFinite
  rw [finsum_mem_coe_finset, Set.ncard_coe_finset, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_pow, mul_left_comm a]
  refine (pow_le_pow_left₀ (b := ∑ i ∈ G, m i * z i) (by positivity) (by simpa using G.sum_le_sum fun i _ => lo i) 2).trans
    ((G.sum_sq_le_sum_mul_sum_of_sq_le_mul (fun i _ => m0 i) (fun i _ => mul_nonneg (m0 i) (sq_nonneg (z i))) fun i _ => le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left ((G.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (m0 i) (sq_nonneg _)).trans ?_) (G.sum_nonneg fun i _ => m0 i)))
  grw [← le_max_left, ← s, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hi i) (m0 i)).trans_eq (mul_left_comm ..)

theorem _root_.ArtinSoluble.X.Fr.familyCountAuxOfFamilyMass_holds : ArtinGalois.BaseChangeLemmaOfInputs.FamilyCountAuxOfFamilyMass := by
  intro _ _ _ ana g1 a42 k51 k k' L K _ _ _ _ hS T hb
  obtain ⟨A₀, a4⟩ := ana.a4 k k' L K hS T hb
  refine ⟨A₀ + T.d + 1, fun A hA => ?_⟩
  obtain ⟨C₁, c1, C₀, c0, h⟩ := k51 k k' L K hS T hb A (by omega)
  obtain ⟨C₄, -, a4⟩ := a4 A (by omega)
  refine ⟨C₁, c1, max C₀ C₄, le_max_of_le_left c0, fun C hC => ?_⟩
  rw [max_le_iff] at hC
  obtain ⟨N₁, h⟩ := h C hC.1
  obtain ⟨N₂, a3⟩ := ana.a3 k k' L K hS T ⟨A, C₁, C⟩
  obtain ⟨N₃, e52⟩ := ArtinGaloisProofs.A6Mass.e52 ArtinGalois.MeanValueTheory.basicEstimates_holds ArtinGaloisProofs.A6Mass.mass ⟨A, C₁, C⟩ 1
  refine ⟨N₁ + N₂ + N₃, fun n hn => (h n (by omega)).imp fun g₀ h Tw gc₀ eN gap => ?_⟩
  obtain ⟨gc, e⟩ : ∃ gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants, gc.C₀ = T.d * Module.finrank ℚ k := ⟨{ gc₀ with C₀ := _ }, rfl⟩
  obtain ⟨D, a5, pos, mass⟩ := h Tw gc eN gap
  refine ⟨D, ⟨a5.1, a5.2, a5.3, a5.4, a5.5, a5.6, a5.7, a5.8, a5.9⟩, ?_⟩
  obtain few | many := em' (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1)
  · exact ⟨1, (not_forall.1 few).imp fun e h => ⟨one_pos, fun i l => (h ⟨i, l⟩).elim⟩⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := a3 Tw n gc D hb eN (by omega)
  have ax : (worldOfWeightMass T Tw n gc D).Ax ⟨A, C₁, C⟩ := ⟨ana.pl k, ⟨show 1 ≤ A by omega, c1, c0.trans hC.1, show T.d ≤ 2 * A + 1 by omega⟩, ArtinGaloisProofs.export.T_two Tw,
    ArtinGaloisProofs.export.a3_mk _ h1 h2 h3 h4 h5, ArtinGaloisProofs.export.a4_mono _ A C₁ C₄ C hC.2 (a4 C₁ Tw n gc D), a5, g1 k k' L K hS T Tw n gc D hb eN e, ArtinGaloisProofs.export.w_pt⟩
  have T1 (i) := one_lt_two.trans_le (ArtinGaloisProofs.export.T_two Tw i)
  have T0 (i) (x : ℝ) := rpow_pos_of_pos (one_pos.trans (T1 i)) x
  obtain ⟨c, M, M0, mass⟩ := mass many
  choose f b z rk cd dat lo _ z0 g0 dg eq using mass
  replace eq (i τ) : D.mass i τ * z i τ = c.re * b i τ :=
    (Complex.re_mul_ofReal (D.mass i τ) _).symm.trans ((congrArg Complex.re (eq i τ)).trans (Complex.re_mul_ofReal ..))
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, 0 < c.re → a = c.re := (em (0 < c.re)).elim (⟨_, ·, fun _ => rfl⟩) (⟨1, one_pos, ·.elim⟩)
  obtain ⟨E, a42⟩ := a42 (2 * n + 1) k k' L K hS T gc hb
  obtain ⟨K₁, k1, v⟩ := value_le ax (mertens T) (eta_le T) (E := E) (a42 Tw n) M0
  obtain ⟨K₂, m⟩ := exp_mean ax (mertens T) (e52 _ (worldOfWeightMass T Tw n gc D) (show N₃ ≤ 2 * n + 1 by omega) ax 1)
  have top : Tendsto Tw.T atTop atTop := by
    have e (e) : Tw.T e = (∏ w ∈ Tw.Sd, RamanujanSelberg.q w) ^ e := Finset.prod_pow ..
    obtain ⟨i, -⟩ := many 0
    refine (tendsto_pow_atTop_atTop_of_one_lt (not_le.1 fun h => (T1 i).not_ge ?_)).congr (e · |>.symm)
    rw [e]; exact pow_le_one₀ (Finset.prod_nonneg fun w _ => two_pos.le.trans (ArtinGaloisProofs.export.two_le_q w)) h
  obtain ⟨e₀, H⟩ := eventually_atTop.1 ((tendsto_log_atTop.comp (tendsto_log_atTop.comp top)).eventually (v.and m))
  refine ⟨(a * M⁻¹) ^ 2 / (K₁ * max K₂ 1), e₀, by positivity, fun i le G => ?_⟩
  have eT : Tw.T i.1 = exp (exp (log (log (Tw.T i.1)))) := by rw [exp_log (log_pos (T1 i)), exp_log (one_pos.trans (T1 i))]
  refine cauchy (m := D.mass i) ((worldOfWeightMass T Tw n gc D).fin i) (by positivity) (T0 i _).le k1 (a5.pos i) ((H _ le).2 i eT) (fun τ => ⟨z i τ, ?_,
    (H _ le).1 i _ (f i τ) _ (rk i τ) ((cd i τ).trans_eq (congrArg (M * · ^ (2 * n + 1)) eT)) (dat i τ)
      (ana.as k k' L K hS T gc hb Tw n (-1) (f i τ)).1 (z0 i τ) (g0 i τ) (dg i τ)⟩) G
  have l : M⁻¹ * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ)) ≤ b i τ := by
    rw [eN, Nat.cast_mul, Nat.cast_pred (by omega)]; exact lo i τ
  obtain ⟨p, p0, pos⟩ := pos 1 one_pos
  refine le_of_le_of_eq ?_ (eq i τ).symm
  rw [← ha (pos_of_mul_pos_left ((mul_pos ((mul_pos p0 (T0 i _)).trans_le (pos i τ)) (z0 i τ)).trans_eq (eq i τ))
    ((mul_pos (inv_pos.2 M0) (T0 i _)).le.trans l)), mul_assoc]
  exact mul_le_mul_of_nonneg_left l a0.le

end ArtinSoluble.X.Fr.AsaiMeanBound
