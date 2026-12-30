import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.FormalExponential
set_option autoImplicit false
set_option maxHeartbeats 800000
open Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FormalExponentialFacts
open ArtinGalois.AW ArtinGalois.AW.Places

section eval
variable {B : Places}

def HasAbsConvergentEval (a : B.P → ℂ) (F : MvPowerSeries B.P ℂ) (v : ℂ) : Prop :=
  HasSum (fun μ => mono a μ * MvPowerSeries.coeff μ F) v ∧
    Summable fun μ => ‖mono a μ * MvPowerSeries.coeff μ F‖

theorem mono_add (a : B.P → ℂ) (μ ν : B.P →₀ ℕ) : mono a (μ + ν) = mono a μ * mono a ν :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_single (a : B.P → ℂ) (p : B.P) : mono a (Finsupp.single p 1) = a p := by
  simp [mono]

theorem cauchy {ι : Type} [DecidableEq ι] (f g : (ι →₀ ℕ) → ℂ) {u v : ℂ} (hf : HasSum f u) (hg : HasSum g v)
    (hf' : Summable fun x => ‖f x‖) (hg' : Summable fun x => ‖g x‖) :
    HasSum (fun μ => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, f x.1 * g x.2) (u * v) ∧
      HasSum (fun μ => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, ‖f x.1‖ * ‖g x.2‖) ((∑' x, ‖f x‖) * ∑' x, ‖g x‖) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ι →₀ ℕ)
  have hn : Summable fun x : (ι →₀ ℕ) × (ι →₀ ℕ) => ‖f x.1‖ * ‖g x.2‖ :=
    hf'.mul_of_nonneg hg' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hP : HasSum (fun x : (ι →₀ ℕ) × (ι →₀ ℕ) => f x.1 * g x.2) (u * v) :=
    hf.mul hg (Summable.of_norm (hn.congr fun x => (norm_mul _ _).symm))
  have hN : HasSum (fun x : (ι →₀ ℕ) × (ι →₀ ℕ) => ‖f x.1‖ * ‖g x.2‖) ((∑' x, ‖f x‖) * ∑' x, ‖g x‖) :=
    hf'.hasSum.mul hg'.hasSum hn
  refine ⟨(e.hasSum_iff.mpr hP).sigma fun μ => ?_, (e.hasSum_iff.mpr hN).sigma fun μ => ?_⟩
  · rw [← Finset.sum_coe_sort]
    exact hasSum_fintype _
  · rw [← Finset.sum_coe_sort]
    exact hasSum_fintype _

theorem HasAbsConvergentEval.mul {a : B.P → ℂ} {F G : MvPowerSeries B.P ℂ} {u v : ℂ} (hF : HasAbsConvergentEval a F u) (hG : HasAbsConvergentEval a G v) :
    HasAbsConvergentEval a (F * G) (u * v) ∧ ∑' μ, ‖mono a μ * MvPowerSeries.coeff μ (F * G)‖ ≤
      (∑' μ, ‖mono a μ * MvPowerSeries.coeff μ F‖) * ∑' μ, ‖mono a μ * MvPowerSeries.coeff μ G‖ := by
  obtain ⟨h1, h2⟩ := cauchy _ _ hF.1 hG.1 hF.2 hG.2
  have hs : ∀ μ, mono a μ * MvPowerSeries.coeff μ (F * G) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
      mono a x.1 * MvPowerSeries.coeff x.1 F * (mono a x.2 * MvPowerSeries.coeff x.2 G) := by
    intro μ
    rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, mono_add]
    ring
  have hle : ∀ μ, ‖mono a μ * MvPowerSeries.coeff μ (F * G)‖ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ,
      ‖mono a x.1 * MvPowerSeries.coeff x.1 F‖ * ‖mono a x.2 * MvPowerSeries.coeff x.2 G‖ := by
    intro μ
    rw [hs]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _)
  have h3 := h2.summable.of_nonneg_of_le (fun μ => norm_nonneg _) hle
  exact ⟨⟨(funext hs).symm ▸ h1, h3⟩, hasSum_le hle h3.hasSum h2⟩

theorem HasAbsConvergentEval.pow {a : B.P → ℂ} {L : MvPowerSeries B.P ℂ} {v : ℂ} (h : HasAbsConvergentEval a L v) : ∀ k : ℕ,
    HasAbsConvergentEval a (L ^ k) (v ^ k) ∧ ∑' μ, ‖mono a μ * MvPowerSeries.coeff μ (L ^ k)‖ ≤
      (∑' μ, ‖mono a μ * MvPowerSeries.coeff μ L‖) ^ k := by
  intro k
  induction k with
  | zero =>
    have e : (fun μ => mono a μ * MvPowerSeries.coeff μ (L ^ 0)) = fun μ => if μ = 0 then (1 : ℂ) else 0 := by
      funext μ
      rw [pow_zero, MvPowerSeries.coeff_one]
      split_ifs with h
      · simp [h, mono]
      · simp
    have e' : (fun μ => ‖mono a μ * MvPowerSeries.coeff μ (L ^ 0)‖) = fun μ => if μ = 0 then (1 : ℝ) else 0 := by
      funext μ
      rw [congrFun e μ]
      split_ifs <;> simp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e, pow_zero]; exact hasSum_ite_eq _ _
    · rw [e']; exact (hasSum_ite_eq _ _).summable
    · rw [e', pow_zero, (hasSum_ite_eq _ _).tsum_eq]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih.1.mul h
    rw [pow_succ, pow_succ, pow_succ]
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ => norm_nonneg _))⟩

theorem HasAbsConvergentEval.evaluation_exp_series {a : B.P → ℂ} {L : MvPowerSeries B.P ℂ} {v : ℂ} (hL : MvPowerSeries.coeff 0 L = 0) (h : HasAbsConvergentEval a L v) :
    HasAbsConvergentEval a (Places.powerSeriesExp L) (Complex.exp v) := by
  set S := ∑' μ, ‖mono a μ * MvPowerSeries.coeff μ L‖
  let f : ℕ × (B.P →₀ ℕ) → ℂ := fun x =>
    (x.1.factorial : ℂ)⁻¹ * (mono a x.2 * MvPowerSeries.coeff x.2 (L ^ x.1))
  have hf : Summable fun x => ‖f x‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k => ?_, ?_⟩
    · simpa [f, norm_mul] using (h.pow k).1.2.mul_left ((k.factorial : ℝ)⁻¹)
    · refine (Real.summable_pow_div_factorial S).of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) fun k => ?_
      have : ∀ μ, ‖f (k, μ)‖ = (k.factorial : ℝ)⁻¹ * ‖mono a μ * MvPowerSeries.coeff μ (L ^ k)‖ := by
        intro μ; simp [f]
      rw [tsum_congr this, tsum_mul_left, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (h.pow k).2 (by positivity)
  have hs : HasSum f (Complex.exp v) := by
    have h1 := hf.of_norm.hasSum.prod_fiberwise fun k => (h.pow k).1.1.mul_left ((k.factorial : ℂ)⁻¹)
    have h2 : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * v ^ k) (Complex.exp v) := by
      simpa [Complex.exp_eq_exp_ℂ, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp v
    rw [← h1.unique h2]
    exact hf.of_norm.hasSum
  have exists_place_above₆ : ∀ μ, HasSum (fun k => f (k, μ)) (mono a μ * MvPowerSeries.coeff μ (Places.powerSeriesExp L)) := by
    intro μ
    rw [coeff_formalExp_eq_sum_range, Finset.mul_sum]
    have : HasSum (fun k => f (k, μ)) (∑ k ∈ Finset.range (dg μ + 1), f (k, μ)) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        rw [Finset.mem_range] at hk
        simp only [f, coeff_pow_zero hL k μ (by omega), mul_zero]
    convert this using 2 with k
    simp only [f, smul_eq_mul]
    ring
  have hswap := (Equiv.prodComm (B.P →₀ ℕ) ℕ).hasSum_iff.mpr hs
  refine ⟨hswap.prod_fiberwise fun μ => exists_place_above₆ μ, ?_⟩
  have hn : HasSum (fun x : (B.P →₀ ℕ) × ℕ => ‖f (x.2, x.1)‖) (∑' x, ‖f x‖) :=
    (Equiv.prodComm (B.P →₀ ℕ) ℕ).hasSum_iff.mpr hf.hasSum
  refine (hn.prod_fiberwise fun μ => (hn.summable.prod_factor μ).hasSum).summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun μ => ?_
  rw [← (exists_place_above₆ μ).tsum_eq]
  exact norm_tsum_le_tsum_norm (hn.summable.prod_factor μ)

theorem HasAbsConvergentEval.sub {a : B.P → ℂ} {F G : MvPowerSeries B.P ℂ} {u v : ℂ} (hF : HasAbsConvergentEval a F u) (hG : HasAbsConvergentEval a G v) :
    HasAbsConvergentEval a (F - G) (u - v) := by
  have e : ∀ μ, mono a μ * MvPowerSeries.coeff μ (F - G) =
      mono a μ * MvPowerSeries.coeff μ F - mono a μ * MvPowerSeries.coeff μ G := fun μ => by
    rw [map_sub, mul_sub]
  refine ⟨(funext e).symm ▸ hF.1.sub hG.1, ?_⟩
  exact (hF.2.add hG.2).of_nonneg_of_le (fun _ => norm_nonneg _) fun μ => by rw [e]; exact norm_sub_le _ _

theorem HasAbsConvergentEval.smul {a : B.P → ℂ} {F : MvPowerSeries B.P ℂ} {u : ℂ} (hF : HasAbsConvergentEval a F u) (c : ℂ) : HasAbsConvergentEval a (c • F) (c * u) := by
  have e : ∀ μ, mono a μ * MvPowerSeries.coeff μ (c • F) = c * (mono a μ * MvPowerSeries.coeff μ F) := fun μ => by
    rw [coeff_cs, smul_eq_mul]; ring
  refine ⟨(funext e).symm ▸ hF.1.mul_left c, ?_⟩
  simp only [e, norm_mul c]
  exact hF.2.mul_left ‖c‖

theorem ev_finite {a : B.P → ℂ} {F : MvPowerSeries B.P ℂ} (φ : B.P → B.P →₀ ℕ) (hφ : ∀ p, p ∈ (φ p).support)
    (c w : B.P → ℂ) (hF : ∀ μ, MvPowerSeries.coeff μ F = ∑ p ∈ μ.support, if μ = φ p then c p else 0)
    (hw : ∀ p, w p = mono a (φ p) * c p) {s : Finset B.P} (hs : ∀ p ∉ s, w p = 0) :
    HasAbsConvergentEval a F (∑' p, w p) := by
  have e : ∀ μ, mono a μ * MvPowerSeries.coeff μ F = ∑ p ∈ s, if μ = φ p then w p else 0 := by
    intro μ
    rw [hF, Finset.mul_sum]
    have : ∀ p ∈ μ.support, mono a μ * (if μ = φ p then c p else 0) = if μ = φ p then w p else 0 := by
      intro p _
      split_ifs with h
      · rw [hw, h]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl this]
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := s)), ← Finset.sum_subset Finset.subset_union_right]
    · intro p _ hp
      simp [hs p hp]
    · intro p _ hp
      refine if_neg fun h => hp ?_
      rw [h]
      exact hφ p
  refine ⟨?_, ?_⟩
  · rw [funext e, tsum_eq_sum hs]
    exact hasSum_sum fun p _ => hasSum_ite_eq _ _
  · refine summable_of_ne_finset_zero (s := s.image φ) fun μ hμ => ?_
    rw [e, Finset.sum_eq_zero, norm_zero]
    exact fun p hp => if_neg fun h => hμ (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)

theorem ev_lin {a : B.P → ℂ} (l : B.P → ℂ) (ha : (Function.support a).Finite) :
    HasAbsConvergentEval a (lin l) (∑' p, a p * l p) :=
  ev_finite (fun p => Finsupp.single p 1) (fun p => by simp) l (fun p => a p * l p) (coeff_lin l)
    (fun p => by rw [mono_single]) (s := ha.toFinset) fun p hp => by simp_all

theorem ev_quad {a : B.P → ℂ} (ha : (Function.support a).Finite) : HasAbsConvergentEval a quad (pr a a) :=
  ev_finite (fun p => Finsupp.single p 1 + Finsupp.single (bar p) 1) (fun p => by simp) (fun _ => 1)
    (fun p => a p * a (bar p)) coeff_quad
    (fun p => by rw [mono_add, mono_single, mono_single, mul_one]) (s := ha.toFinset) fun p hp => by simp_all

end eval
end ArtinGaloisProofs.FormalExponentialFacts

namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGaloisProofs.FormalExponentialFacts

theorem exponentialEvaluation_holds : ExponentialSeriesClaim := by
  intro B R _ _
  exact ⟨fun L L' h h' => mexp_add_eq_mul h h', formalExp_zero,
    fun L μ n h hn => (coeff_mexp_eq_coeff_E_of_dg_le h μ n hn).trans (coeff_E n L μ), coeff_mexp_lin_eq_inv_fact_smul_prod, quadraticExpSeries_ev⟩

theorem exponentialIdentityReduction_holds : ExponentialIdentityReduction := by
  intro _ _ B _ l a ha
  have h := ((ev_lin l ha).sub ((ev_quad ha).smul (1 / 2 : ℂ))).evaluation_exp_series
    (by rw [map_sub, coeff_cs, lin_zero, quad_zero, smul_zero, sub_zero])
  have e : (∑' p, a p * l p - pr a a / 2) = ∑' p, a p * l p - (1 / 2 : ℂ) * pr a a := by ring
  rw [e]
  exact h

end ArtinGalois.MeanValueTheory
