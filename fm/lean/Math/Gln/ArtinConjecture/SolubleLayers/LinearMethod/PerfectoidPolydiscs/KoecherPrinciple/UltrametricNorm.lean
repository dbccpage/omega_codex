import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.StandardCovers
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Radical.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SectionsAndCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.UltrametricSeminorms
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace KoecherPrinciple₂

open Tower₄ in
theorem rad_add {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {U : Unif p K}
    {G : Cover p K (Fin 1)} (h : G.IsStd U) (two : 1 < Module.finrank ℚ_[p] K) (z : G.X × G.X) : G.D.rad (z.1 + z.2) ≤ max (G.D.rad z.1) (G.D.rad z.2) := by
  have T {φ} (h : (G.D.prod G.D).IsMor G.D (CompletedUnramifiedIntegers p K) φ) := (tendsto_rad _).comp (mor_tendsto h z)
  have t1 := T G.add_mor; have t2 := (T Disc.isMor_fst).max (T Disc.isMor_snd)
  refine le_of_tendsto_of_tendsto_of_frequently t1 t2
    ((frequently_scales K z).mono fun z hz => not_lt.1 fun l => ?_)
  obtain ⟨m, m1, m2⟩ := exists_between l
  simp only [Function.comp_apply, max_lt_iff] at m1 m2
  have m0 : 0 < m := (norm_nonneg _).trans_lt m1.1
  obtain ⟨τ⟩ := LF.nonempty_emb p K
  have pR0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  let E (i : ℤ) : ℝ := (p : ℝ) ^ U.d τ * (p ^ U.f) ^ i
  have E0 (i) : 0 < E i := by positivity
  have π0 := norm_pos_iff.2 U.ne
  have nl {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Tendsto (fun i => ‖U.π‖ ^ (-i) * r ^ E i) cofinite (𝓝 0) := null π0 U.lt h0.le h1 (pow_pos pR0 _) (one_lt_Q U)
  have S (x) : HasSum (term U U.π τ (co G.D x 0)) (G.q τ x) := by
    simpa [(Tower₄.slope U one_ne_zero two).isStd_iff.1 h, LL] using hasSum_lam U U.ne U.lt τ (co_lt G.D x 0)
  have R (x) : ‖co G.D x 0‖ = G.D.rad x := by simp [rad_eq, Pi.norm_def]
  obtain ⟨o, ho⟩ := (continuous_of_discreteTopology (f := fun i => ‖U.π‖ ^ (-i) * m ^ E i)).exists_forall_ge' 0 (by
    rw [cocompact_eq_cofinite]; exact (nl m0 (m2.trans (G.D.rad_lt _))).eventually_le_const (by positivity))
  have r0 := m0.trans m2
  have g := generic (p := p) (A := fun i : ℤ => ‖U.π‖ ^ (-i)) (a := fun i => G.D.rad (z.1 + z.2) ^ E i) (o := o) (fun _ => by positivity)
    ((zpow_right_injective₀ π0 U.lt.ne).comp neg_injective) (fun _ => by positivity) (fun i => Real.rpow_le_one r0.le (G.D.rad_lt _).le (E0 i).le) one_pos
    (by simpa only [Real.rpow_one] using nl r0 (G.D.rad_lt _)) (by positivity)
  have c := (Real.continuousAt_const_rpow (b := 1) r0.ne').eventually_const_lt (u := m) (by simpa)
  obtain ⟨e, ⟨y, hy⟩, ⟨g, c⟩, (e1 : 1 < e)⟩ := ((hz 1 one_pos).and_eventually ((g.and (c.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin)).exists
  have N {φ} (h : (G.D.prod G.D).IsMor G.D (CompletedUnramifiedIntegers p K) φ) (i) : ‖term U U.π τ (co G.D (φ y) 0) i‖ = ‖U.π‖ ^ (-i) * (G.D.rad (φ z) ^ e) ^ E i := by
    rw [norm_term, hy _ (isMor_iff.1 h 0), R]
  have up {φ} (h : (G.D.prod G.D).IsMor G.D (CompletedUnramifiedIntegers p K) φ) (l : G.D.rad (φ z) < m) : ‖G.q τ (φ y)‖ ≤ ‖U.π‖ ^ (-o) * m ^ E o := by
    rw [← (S _).tsum_eq]; refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => le_trans ?_ (ho i)
    have := E0 i; have n : 0 ≤ G.D.rad (φ z) := norm_nonneg _
    rw [N h]; gcongr; exact (Real.rpow_le_self_of_le_one n (G.D.rad_lt _).le e1.le).trans l.le
  have sw (i) : (G.D.rad (z.1 + z.2) ^ E i) ^ e = (G.D.rad (z.1 + z.2) ^ e) ^ E i := by simp only [← Real.rpow_mul r0.le, mul_comm]
  simp only [sw] at g
  replace g := g _ _ (S (y.1 + y.2)) (N (φ := fun x => x.1 + x.2) G.add_mor)
  rw [G.q_add] at g
  exact (g.trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (up (φ := Prod.fst) Disc.isMor_fst m1.1) (up (φ := Prod.snd) Disc.isMor_snd m1.2)))).not_gt
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow m0.le c (E0 o)) (zpow_pos π0 _))

def sg (r : ℝ) : ℝ := (-Real.log r)⁻¹

variable {r : ℝ}

theorem invValuation_pos (h : r ∈ Set.Ioo 0 1) : 0 < sg r := inv_pos.2 (neg_pos.2 (Real.log_neg h.1 h.2))
@[simp] theorem invValuation_zero : sg 0 = 0 := by simp [sg]

theorem invValuation_strictMonoOn : StrictMonoOn sg (.Ico 0 1) := fun a ha b hb l => by
  obtain rfl | h := ha.1.eq_or_lt; · simpa using invValuation_pos ⟨l, hb.2⟩
  exact inv_strictAnti₀ (neg_pos.2 (Real.log_neg (h.trans l) hb.2)) (neg_lt_neg (Real.log_lt_log h l))

theorem exists_invValuation_eq (h : 0 < r) : ∃ ρ ∈ Set.Ioo 0 1, sg ρ = r := ⟨.exp (-r⁻¹), ⟨by positivity, by simpa⟩, by simp [sg]⟩

theorem continuousAt_invValuation (h : r ∈ Set.Ico 0 1) : ContinuousAt sg r := by
  obtain rfl | h0 := h.1.eq_or_lt
  · unfold sg; rw [continuousAt_iff_punctured_nhds]; simpa using Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot.neg
  · exact (Real.continuousAt_log h0.ne').neg.inv₀ (neg_ne_zero.2 (Real.log_neg h0 h.2).ne)

open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}

variable (Λ) in
theorem isUltrametricSeminorm_radius : IsUltrametricSeminorm p (K := K) fun x => sg (Λ.B1.D.rad x) := by
  have m (x) : Λ.B1.D.rad x ∈ Set.Ico 0 1 := ⟨norm_nonneg _, Disc.rad_lt _ _⟩
  have sh : Λ.B1.IsShift Λ.U := Λ.T.isShift Λ.T.pos
  refine ⟨fun x => invValuation_zero ▸ invValuation_strictMonoOn.monotoneOn (by simp) (m x) (m x).1, fun x y => ?_, fun u x => ?_⟩
  · simpa only [le_max_iff, invValuation_strictMonoOn.le_iff_le (m _) (m _)] using rad_add (G := Λ.B1) (Λ.T.isStd 0 Λ.T.pos) ((Nat.succ_lt_succ Λ.T.pos).trans_eq Λ.T.rank.symm) (x, y)
  obtain rfl | u0 := eq_or_ne u 0; · rw [zero_smul, Λ.B1.rad_zero, map_zero, zero_mul, invValuation_zero]
  have one (x) : sg (Λ.B1.D.rad (Λ.U.π • x)) = ab p Λ.U.π * sg (Λ.B1.D.rad x) := by
    rw [RadicalValuativeCriterion.rad_one, RadicalValuativeCriterion.rad_one, sh.zero, ab_apply, eq_inv_of_mul_eq_one_left Λ.U.norm_pow]; simp [sg, mul_comm]
  have pw (n : ℤ) (x) : sg (Λ.B1.D.rad (Λ.U.π ^ n • x)) = ab p (Λ.U.π ^ n) * sg (Λ.B1.D.rad x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [zpow_add_one₀ Λ.U.ne, mul_smul, ih, one, map_mul, mul_assoc]
    | pred n ih =>
      refine mul_left_cancel₀ (q_pos Λ.U).ne' ?_
      rw [← one, smul_smul, ← mul_assoc, ← map_mul, ← zpow_one_add₀ Λ.U.ne, add_sub_cancel, ih]
  obtain ⟨n, e⟩ := Λ.U.exists_zpow u0; rw [← norm_zpow] at e
  rw [ab_apply, e, ← ab_apply, ← pw, ← RadicalValuativeCriterion.rad_unit sh (u := Λ.U.π ^ n / u) (by rw [norm_div, ← e, div_self (norm_ne_zero_iff.2 u0)]), smul_smul, div_mul_cancel₀ _ u0]

end KoecherPrinciple₂
end ArtinSoluble.L.BerkovichSpaces
