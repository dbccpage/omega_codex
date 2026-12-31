import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.IndexPrimeChain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
open AbsoluteGrothendieck.UltrametricPolydiscs hiding ex
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  [CompleteSpace CC] [IsAlgClosed CC] {m h : ℕ}

def exponentAddMonoidHom {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) :
    (Fin h → ℤ_[p]) →+ (Fin (m + 1) → CC) :=
  AddMonoidHom.mk' (fun a i => β i a) fun a b => funext fun i =>
    beta_add_of_lin io (fun i => (hβ.2 i).2) i a b

theorem norm_prime_of_isometry {io : ℂ_[p] →+* CC} (hio : ∀ x, ‖io x‖ = ‖x‖) : ‖(p : CC)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast io p, hio, ← map_natCast (GaussFieldAbelConverse.zc p) p, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, PadicInt.norm_p]

theorem exists_pow_smul_mem_expConvergencePolydisc {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hβ : Lin io β)
    {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) : ∃ k : ℕ, ∀ a, p ^ k • exponentAddMonoidHom hβ a ∈ expConvergencePolydisc p CC hr := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hB : ∀ i a, ‖β i a‖ ≤ ∑ l, ‖β i (Pi.single l 1)‖ := fun i a => by
    rw [(hβ.2 i).2 a]
    refine norm_sum_le_of_le _ fun l _ => ?_
    rw [norm_mul, hβ.1, GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i, r i * ((p : ℝ)⁻¹ ^ k * ∑ l, ‖β i (Pi.single l 1)‖) < expConvergenceRadius p := by
    rw [Filter.eventually_all]
    intro i
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1).mul_const
      (∑ l, ‖β i (Pi.single l 1)‖)).const_mul (r i)
    rw [zero_mul, mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hom)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, fun a => (mem_expConvergencePolydisc hr).2 fun i => lt_of_le_of_lt ?_ (hk i)⟩
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, norm_prime_of_isometry hβ.1]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB i a) (by positivity)) (hr i)

theorem exists_expSumsEqTateAlgebra_range {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hβ : Lin io β)
    {r : Fin (m + 1) → ℝ} (hg : Gen β r) : ∃ Z, expSumsEqTateAlgebra r (exponentAddMonoidHom hβ).range Z := by
  classical
  have hr : ∀ i, 0 < r i := fun i => (hg i).1
  choose v hv using fun i => (hg i).2.1
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_expConvergencePolydisc hβ fun i => (hr i).le
  obtain ⟨L, Z, h1, h2, h3, hI⟩ := expSumsEqTateAlgebra_adjoin_finset (norm_prime_of_isometry hβ.1) hr hv (M := (exponentAddMonoidHom hβ).range) (by
      rintro _ ⟨a, rfl⟩ ha
      rw [mem_expConvergencePolydisc, not_forall] at ha
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, lt_of_le_of_ne (not_lt.1 hi) ((hg i).2.2 a).symm⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨k, hk a⟩) (fun l : Fin h => exponentAddMonoidHom hβ (Pi.single l 1)) (fun l => ⟨_, rfl⟩)
    Finset.univ
  have hL : L = (exponentAddMonoidHom hβ).range := by
    refine le_antisymm h3 ?_
    rintro _ ⟨a, rfl⟩
    have hc : ∀ l, ∃ c : ℤ_[p], a l = (a l).appr k + (p : ℤ_[p]) ^ k * c := fun l => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (a l))
      exact ⟨c, by rw [← hc]; ring⟩
    choose c hc using hc
    have e : a = ∑ l, (a l).appr k • (Pi.single l 1 : Fin h → ℤ_[p]) + p ^ k • c := by
      funext j
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j
        (fun l _ hl => by simp [Pi.single_eq_of_ne' hl]) (by simp)]
      simpa using hc j
    rw [e, map_add, map_sum, map_nsmul]
    refine add_mem (sum_mem fun l _ => ?_) (h1 (AddSubgroup.mem_inf.2 ⟨nsmul_mem (AddMonoidHom.mem_range.2 ⟨c, rfl⟩) _, hk c⟩))
    rw [map_nsmul]
    exact nsmul_mem (h2 l (Finset.mem_univ l)) _
  exact ⟨Z, hL ▸ hI⟩

theorem holomorphicBound_of_mem_boundedExpSums {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hβ : Lin io β)
    {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {c : ℝ} {φ : PS m CC} (hφ : φ ∈ boundedExpSums r (exponentAddMonoidHom hβ).range c) :
    HLe β r φ c := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨_, ⟨a, rfl⟩, f, hf, rfl⟩ := hφ
    exact HLe_ex (fun _ => a) hf
  | zero => exact HLe_zero
  | add x y _ _ hx hy => simpa using HLe_add hr hx hy
  | neg x _ hx => exact HLe_neg hx

theorem coeff_inV (f : PowerSeries CC) (n : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) n) (inV (m := 0) 0 f) = PowerSeries.coeff n f := by
  classical
  unfold inV
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)), finsum_eq_single _ n]
  · simp [X_pow_eq]
  · intro k hk
    rw [X_pow_eq, coeff_monomial, if_neg, smul_zero]
    exact fun e => hk (Finsupp.single_injective _ e).symm

theorem exists_inV (F : PS 0 CC) : ∃ f : PowerSeries CC, inV 0 f = F := by
  refine ⟨PowerSeries.mk fun n => coeff (Finsupp.single (0 : Fin 1) n) F, ?_⟩
  ext I
  have e : I = Finsupp.single (0 : Fin 1) (I 0) := Finsupp.unique_single (α := Fin 1) I
  rw [e, coeff_inV, PowerSeries.coeff_mk]

theorem scale_prime_pow_one (F : PS m CC) : scale ((p : CC) ^ 1) F = sc p 1 F := by
  have h : scale ((p : CC) ^ 1) F = rescale (fun _ => (p : CC) ^ 1) F := by
    rw [rescale_eq_subst, scale]
    congr 1
    funext i
    rw [Pi.smul_apply', smul_eq_C_mul]
  rw [h]
  ext I
  rw [coeff_rescale, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem oneVariableClosedDisc_holds (p : ℕ) [Fact p.Prime] : OneVariableClosedDisc p := by
  intro CC _ _ _ _ _ io h β r hβ hg
  have hr : ∀ i, 0 ≤ r i := fun i => (hg i).1.le
  obtain ⟨Z, hI⟩ := exists_expSumsEqTateAlgebra_range hβ hg
  obtain ⟨z, hz⟩ := exists_inV (Z 0)
  have hZ : HasSubst Z := hI.coord.hasSubst
  have hsb : ∀ g : PS 0 CC, sb (fun _ => z) g = subst Z g := fun g => by
    unfold sb
    congr 1
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hz
  obtain ⟨F, hF, hTri⟩ := hI.law
  obtain ⟨c, hc, hsur⟩ := hI.sur
  obtain ⟨f1, hf1, hf2, hf3⟩ := iterated_mul_p_vanishes_mod_maximal p CC 1 Z F (norm_prime_of_isometry hβ.1) hI.coord hF hTri 0
  refine ⟨fun _ => z, c, gn f1, ?_, ?_, hf2, fun f K hK hf => ?_, fun g K hg' => ?_, f1, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_inV, hz, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply]
    exact hI.coord.1 0
  · have h1 := hI.coord.2
    rw [Matrix.det_unique (n := Fin 1), isUnit_iff_ne_zero] at h1
    rw [← coeff_inV, hz]
    exact h1
  · obtain ⟨T, g, rfl, hT⟩ := hf
    have : ∀ a : Fin 1 → Fin h → ℤ_[p], a ∈ T → ∃ f' : PS 0 CC, (IsInUnitTateAlgebra f' ∧ gn f' ≤ K) ∧
        ex (fun i => β i (a i)) * g a = subst Z f' := fun a ha => by
      obtain ⟨f', h1, h2, h3⟩ := hI.inn (fun i => β i (a i)) ⟨a 0, funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl⟩ _ K (hT a ha)
      exact ⟨f', ⟨h1, h2⟩, h3⟩
    choose! f' h1 h2 using this
    refine ⟨∑ a ∈ T, f' a, (polydiscBound_one_iff_gaussNorm_le _ hK).2 ⟨isInUnitTateAlgebra_sum _ fun a ha => (h1 a ha).1, gaussNorm_sum_le _ hK h1⟩, ?_⟩
    rw [hsb, ← coe_substAlgHom hZ, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [coe_substAlgHom, h2 a ha]
  · have h1 := (polydiscBound_one_iff_gaussNorm_le g (Le_nonneg (fun _ => zero_le_one) hg')).1 hg'
    rw [hsb]
    exact holomorphicBound_of_mem_boundedExpSums hβ hr (boundedExpSums_mono₂ le_rfl (mul_le_mul_of_nonneg_left h1.2 hc) (hsur g h1.1))
  · exact (polydiscBound_one_iff_gaussNorm_le _ (gaussNorm_nonneg₂ _)).2 ⟨hf1, le_rfl⟩
  · rw [hsb, hf3, hz]
    exact scale_prime_pow_one _

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.ClosedDiscInduction
