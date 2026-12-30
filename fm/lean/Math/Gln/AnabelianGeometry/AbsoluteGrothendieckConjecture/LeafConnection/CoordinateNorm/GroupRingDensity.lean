import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.NormTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  {m h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

def nuAp (hr : ∀ i, 0 ≤ r i) (G : Subring (PS m CC)) : Subring (PS m CC) where
  carrier := {g | IsRestricted r g ∧ ∀ η : ℝ, 0 < η → ∃ x ∈ G, HasGaussNormLe r (g - x) η}
  zero_mem' := ⟨isRestricted_zero r, fun η hη => ⟨0, G.zero_mem, by rw [sub_self]; exact gaussLe_zero r hη.le⟩⟩
  one_mem' := ⟨isRestricted_one r, fun η hη => ⟨1, G.one_mem, by rw [sub_self]; exact gaussLe_zero r hη.le⟩⟩
  neg_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨isRestricted.neg r h1, fun η hη => ?_⟩
    obtain ⟨x, hx, e⟩ := h2 η hη
    exact ⟨-x, G.neg_mem hx, by rw [show -g - -x = -(g - x) by ring]; exact gaussLe_neg e⟩
  add_mem' := by
    rintro f g ⟨f1, f2⟩ ⟨h1, h2⟩
    refine ⟨isRestricted.add r f1 h1, fun η hη => ?_⟩
    obtain ⟨x, hx, e⟩ := f2 η hη
    obtain ⟨y, hy, e'⟩ := h2 η hη
    refine ⟨x + y, G.add_mem hx hy, ?_⟩
    rw [show f + g - (x + y) = (f - x) + (g - y) by ring]
    simpa using gaussLe_add hr e e'
  mul_mem' := by
    rintro f g ⟨f1, f2⟩ ⟨h1, h2⟩
    refine ⟨isRestricted.mul r f1 h1, fun η hη => ?_⟩
    obtain ⟨K, hK, bK⟩ := Le_of_restr f1
    obtain ⟨L, hL, bL⟩ := Le_of_restr h1
    obtain ⟨y, hy, e'⟩ := h2 (η / (K + 1)) (by positivity)
    have hM : 0 ≤ max L (η / (K + 1)) := hL.trans (le_max_left _ _)
    obtain ⟨x, hx, e⟩ := f2 (η / (max L (η / (K + 1)) + 1)) (by positivity)
    have by' : HasGaussNormLe r y (max L (η / (K + 1))) := by simpa using gaussLe_sub hr bL e'
    have aux : ∀ t : ℝ, 0 ≤ t → t * (η / (t + 1)) ≤ η := fun t ht => by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    refine ⟨x * y, G.mul_mem hx hy, ?_⟩
    rw [show f * g - x * y = f * (g - y) + y * (f - x) by ring]
    simpa using gaussLe_add hr (gaussLe_mono (gaussLe_mul hr bK e') (aux K hK))
      (gaussLe_mono (gaussLe_mul hr by' e) (aux _ hM))

theorem nu_Ap_all (hr : ∀ i, 0 ≤ r i) (G : Subring (PS m CC)) (hC : ∀ c : CC, C c ∈ nuAp hr G)
    (hX : ∀ i, X i ∈ nuAp hr G) {g : PS m CC} (hg : IsRestricted r g) : g ∈ nuAp hr G := by
  classical
  refine ⟨hg, fun η hη => ?_⟩
  have h1 := hg
  unfold IsRestricted at h1
  simp only [finsupp_prod_pow_eq_prod] at h1
  have hfin := eventually_cofinite.mp (h1.eventually (gt_mem_nhds hη))
  have hm : ∑ I ∈ hfin.toFinset, monomial I (coeff I g) ∈ nuAp hr G := by
    refine Subring.sum_mem _ fun I _ => ?_
    have : (monomial I (coeff I g) : PS m CC) = C (coeff I g) * monomial I 1 := by
      rw [← smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [this, monomial_one_eq]
    exact Subring.mul_mem _ (hC _) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  obtain ⟨x, hx, e⟩ := hm.2 η hη
  refine ⟨x, hx, ?_⟩
  have e' : HasGaussNormLe r (g - ∑ I ∈ hfin.toFinset, monomial I (coeff I g)) η := by
    refine ⟨by rw [sub_eq_add_neg]; exact isRestricted.add r hg (isRestricted.neg r hm.1), fun I => ?_⟩
    rw [map_sub, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq]
    split_ifs with hI
    · simpa using hη.le
    · rw [sub_zero]
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hI
      exact hI.le
  simpa using gaussLe_add hr e' e

theorem nu_Le_small (hr : ∀ i, 0 ≤ r i) {D : PS m CC} (h0 : constantCoeff D = 0) {K : ℝ} (hD : HasGaussNormLe r D K)
    {c : CC} (hc : ‖c‖ ≤ 1) : HasGaussNormLe r (tw (RingHom.id CC) (fun _ => c) D) (‖c‖ * K) := by
  have hK := Le_nonneg hr hD
  refine ⟨(nu_Le_tw (γ := RingHom.id CC) (fun _ => rfl) (r := fun i => r i * ‖c‖) (fun _ => rfl)
    (Le_mono_r (fun i => mul_nonneg (hr i) (norm_nonneg _))
      (fun i => mul_le_of_le_one_right (hr i) hc) hD)).1, fun I => ?_⟩
  rw [coeff_seriesTwist, RingHom.id_apply]
  by_cases hI : I = 0
  · rw [hI, coeff_zero_eq_constantCoeff_apply, h0]
    simpa using mul_nonneg (norm_nonneg c) hK
  · rw [norm_mul, mul_assoc, Finset.prod_pow_eq_pow_sum, norm_pow]
    refine mul_le_mul (pow_le_of_le_one (norm_nonneg c) hc fun e => hI ?_) (hD.2 I)
      (mul_nonneg (norm_nonneg _) (prod_pow_multiIndex_nonneg hr I)) (norm_nonneg c)
    ext i
    exact Finset.sum_eq_zero_iff.mp e i (Finset.mem_univ i)

variable [CharZero CC]

theorem nu_w_tw (c : CC) (y : Fin (m + 1) → CC) :
    tw (RingHom.id CC) (fun _ => c) (expSubOneDivLinear y) = expSubOneDivLinear fun i => c * y i := by
  ext I
  have := congrArg (coeff I) (twist_expSeries (RingHom.id CC) (fun _ => c) y)
  rw [coeff_seriesTwist] at this
  simp only [RingHom.id_apply] at this
  rw [coeff_seriesTwist, coeff_w, coeff_w, ← this, RingHom.id_apply, mul_div_assoc]

theorem nu_lin_Ap (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 ≤ r i)
    {A' : Set (Fin h → ℤ_[p])} {k : ℕ} (hA : pA p h k ⊆ A') (a : Fin h → ℤ_[p]) :
    (∑ i, C (β i a) * X i : PS m CC) ∈ nuAp hr (GroupRingImage₂ β Set.univ A') := by
  have hres : IsRestricted r (∑ i, C (β i a) * X i : PS m CC) :=
    Finset.sum_induction _ (IsRestricted r) (fun a b => isRestricted.add r) (isRestricted_zero r)
      fun i _ => (gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr i)).1
  refine ⟨hres, fun η hη => ?_⟩
  obtain ⟨K, hK, bK⟩ := Le_of_restr hres
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hp1 : ‖(p : CC)‖ < 1 := by
    rw [nu_norm_p hio]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : CC)) hp1
  have l1 : ∀ t e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ‖(p : CC)‖ ^ n * t < e := fun t e he =>
    (lim.mul_const t).eventually (gt_mem_nhds (by rwa [zero_mul]))
  obtain ⟨N, hN⟩ := (eventually_all.mpr fun i =>
    l1 (r i * ‖β i a‖) (expConvergenceRadius p / 2 * expConvergenceRadius p) (by positivity)).exists
  obtain ⟨n, hn, hnk⟩ := ((l1 K η hη).and (eventually_ge_atTop k)).exists
  have w1 := gaussLe_one_sub_expSubOneDivLinear (W71.Fn.fn_padic io hio) hr (y := fun i => (p : CC) ^ N * β i a) fun i => by
    rw [norm_mul, norm_pow, mul_left_comm]; exact (hN i).le
  have w2 := nu_Le_small hr (by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_w, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_expSeries₃]; simp) w1 (c := (p : CC) ^ n) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp1.le)
  rw [← seriesTwistRingHom_apply, map_sub, map_one, seriesTwistRingHom_apply, nu_w_tw] at w2
  simp only [← mul_assoc, ← pow_add] at w2
  have hp : ((p : CC) ^ (n + N)) ≠ 0 := pow_ne_zero _ (nu_p_ne hio)
  refine ⟨C ((p : CC) ^ (n + N))⁻¹ * (br β (((p : ℤ_[p]) ^ (n + N)) • a) - 1), ?_, ?_⟩
  · refine Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨_, Set.mem_univ _, rfl⟩)) (Subring.sub_mem _
      (Subring.subset_closure (Or.inr ⟨_, hA fun l => ?_, rfl⟩)) (Subring.one_mem _))
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (hnk.trans (Nat.le_add_right n N))) _
  · rw [br]
    simp only [linear_form_prime_pow_smul lin]
    rw [← lin_mul_w, ← mul_assoc, Finset.mul_sum]
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hp, one_mul]
    rw [← mul_one_sub]
    refine gaussLe_mono (gaussLe_mul hr bK w2) ?_
    rw [mul_one, norm_pow, mul_comm]
    exact hn.le

theorem nu_Ap_restr (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 ≤ r i)
    (hli : LinearIndependent CC β) {A' : Set (Fin h → ℤ_[p])} {k : ℕ} (hA : pA p h k ⊆ A') {g : PS m CC}
    (hg : IsRestricted r g) : g ∈ nuAp hr (GroupRingImage₂ β Set.univ A') := by
  classical
  have hC : ∀ c : CC, C c ∈ nuAp hr (GroupRingImage₂ β Set.univ A') := fun c => ⟨isRestricted_C r c, fun η hη =>
    ⟨C c, Subring.subset_closure (Or.inl ⟨_, Set.mem_univ _, rfl⟩), by rw [sub_self]; exact gaussLe_zero r hη.le⟩⟩
  have hv : ∀ v : Fin (m + 1) → CC, (∑ i, C (v i) * X i : PS m CC) ∈ nuAp hr (GroupRingImage₂ β Set.univ A') := fun v => by
    have : v ∈ Submodule.span CC (Set.range (flip β)) := by
      rw [span_flip_eq_top_iff_linearIndependent.mpr hli]; trivial
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact nu_lin_Ap hio lin hr hA a
    | zero => simpa using Subring.zero_mem _
    | add x y _ _ hx hy => simpa [add_mul, Finset.sum_add_distrib] using Subring.add_mem _ hx hy
    | smul c x _ hx => simpa [Finset.mul_sum, mul_assoc] using Subring.mul_mem _ (hC c) hx
  refine nu_Ap_all hr _ hC (fun j => ?_) hg
  have := hv (Pi.single j 1)
  rwa [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp), Pi.single_eq_same,
    map_one, one_mul] at this

theorem nu_dense (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hr : ∀ i, 0 ≤ r i)
    (hli : LinearIndependent CC β) {A' : Set (Fin h → ℤ_[p])} {k : ℕ} (hA : pA p h k ⊆ A') {f : PS m CC}
    (hf : f ∈ CharacterSumFunctions β A' r) {η : ℝ} (hη : 0 < η) : ∃ x ∈ GroupRingImage₂ β Set.univ A', DLe β A' r (f - x) η := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf
  choose! x hx ex using fun a (ha : a ∈ T) => (nu_Ap_restr hio lin hr hli hA (hg a ha).1).2 η hη
  refine ⟨∑ a ∈ T, br β a * x a, Subring.sum_mem _ fun a ha => Subring.mul_mem _
    (Subring.subset_closure (Or.inr ⟨a, hT a ha, rfl⟩)) (hx a ha), T, fun a => g a - x a, hT, ?_, ex⟩
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem isNormProperties_of_directSumDecomposition (p : ℕ) [Fact p.Prime] (_ : IndependenceStatement p) : IsNormProperties p := by
  intro CC _ _ _ _ _ io m h β r ν hL hG hν
  have lin := fun i => (hL.2 i).2
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  have hβ := beta_add_of_lin io lin
  refine ⟨fun ν' hν' => multiplicativeSpectralNorm_unique hr hβ hν hν', multiplicativeSpectralNorm_eq_gaussNorm hL.1 lin hG hν,
    multiplicativeSpectralNorm_bracket (fun i => (hG i).1) hβ hν, eq_zero_of_multiplicativeSpectralNorm_eq_zero (fun i => (hG i).1) hν, multiplicativeSpectralNorm_twist hr hβ hν, ?_, ?_⟩
  · rintro k r' rfl hG'
    exact multiplicativeSpectralNorm_comp_scale hL.1 lin k hG hG' hν
  · intro hli A' k hA f hf η hη
    obtain ⟨x, hx, T, g, -, e, hg⟩ := nu_dense hL.1 lin hr hli hA hf hη
    exact ⟨x, hx, hν.2.1 _ η hη.le ⟨T, g, fun _ _ => Set.mem_univ _, e, hg⟩⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
