import Gln.GaussianModel.FiniteCovers.Probes.Zeros.Count
import Gln.GaussianModel.FiniteCovers.Probes.CostsPrice

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)
open Probes.Zeros
open scoped BigOperators

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) (rate : HasRate P.D P.θ)
include rate

namespace Plane

theorem zeros_reduced : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R H b ε : ℝ⦄ ⦃τ : GaussianFoundations.Flag (Jets (P.K w β))⦄ (g : PrimePlace L → ℝ) (S : Finset Nat.Primes),
    M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b → P.TruncatedHeightBoundPrice w β b ε τ →
    (∀ p ∈ S, Integrable (fun v => g (p, v)) (placesOver P.D p)) → (∀ p ∉ S, ∀ v, g (p, v) = 0) → ↑S ⊆ P.good →
    (∀ p ∈ P.good, ∀ᵐ v ∂placesOver P.D p, ∀ h ∈ Icc 0 H, (∀ z, β z ≠ 0 → M.Marked (z * (P.θ (p, v))⁻¹) → M.ψ (z * (P.θ (p, v))⁻¹) = h) →
      ∃ Δ ≥ h * exp ξ * (log p / p), letI red := redJets v (Δ * P.D.ord p v) (P.K w β)
        g (p, v) ≤ h * ((τ.map red).meanOn (red (jet _ (cellwise (P.K w) β (M.seen (P.θ (p, v)))))) - τ.mean)) →
    ∑ p ∈ S, log p / p * ∫ v, g (p, v) ∂placesOver P.D p ≤ pair (M.on w β) τ + C * w * (b * η + ε) := by
  refine (exists_upper rate).imp fun C K M w β ξ η Q R H b ε τ g S pr c high b0 price i zero good le => ?_
  obtain ⟨T, h, h', gT, m, U⟩ := K pr c high b0 price
  have pick (a : ℝ) (F : ℝ → Prop) : ∃ Δ ≥ a, (∃ Δ ≥ a, F Δ) → F Δ := (em (∃ Δ ≥ a, F Δ)).elim (fun ⟨Δ, l, f⟩ => ⟨Δ, l, fun _ => f⟩) fun n => ⟨a, le_rfl, n.elim⟩
  choose Δ deep spec using pick
  have V : Upper P.D T (fun p v => g (p, v)) _ := (U _ fun _ _ => deep _ _).mono le_rfl fun p k => (le p (gT k)).mono fun v l =>
    spec _ _ (l (h p) (Ioc_subset_Icc_self (m.thick p k)) fun z n a => (m.marked (P.pos_θ (p, v)) n a).2)
  refine (Finset.sum_subset Finset.subset_union_right fun p _ n => by simp [zero p n]).trans_le ((V.extend (Finset.subset_union_left (s₂ := S)) fun p k n => ?_).sum_le fun p _ => ?_)
  · filter_upwards [le p (good ((Finset.mem_union.1 k).resolve_left n))] with v l
    obtain ⟨_, -, l⟩ := l 0 ⟨le_rfl, c.thick.1⟩ fun z e a => (n (m.marked (P.pos_θ (p, v)) e a).1).elim
    rwa [zero_mul] at l
  by_cases n : p ∈ S
  exacts [i p n, by simp [zero p n]]

theorem zeros_unreduced : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w β ξ η Q R H b ε τ⦄, M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b →
    P.TruncatedHeightBoundPrice w β b ε τ → ∃ T h h', ↑T ⊆ P.good ∧ Meets M w β η H T h h' ∧
      Upper P.D T (fun p v => h p * (τ.meanOn (marks M w β (P.θ (p, v))) - τ.mean)) (pair (M.on w β) τ + C * w * (b * η + ε)) := by
  refine (exists_upper rate).imp fun C K M w β ξ η Q R H b ε τ pr c high b0 price => ?_
  obtain ⟨T, h, h', gT, m, U⟩ := K pr c high b0 price
  refine ⟨T, h, h', gT, m, (U _ fun _ _ => le_rfl).of_le le_rfl fun p k v => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (m.thick p k).1.le⟩
  simpa only [map_ind, pair_ind] using (isSpec_redJets ..).pair_le τ (ind _)

theorem probe_zeros_bound_pair : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w β ξ η Q R H b ε⦄ ⦃τ : Z → L.SubspaceFlag⦄, M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b →
    CellIn P.IsSubspaceOfW τ → P.TruncatedHeightBoundPrice w β b ε (cellFlag (P.K w) β τ) → ∃ S : Finset Nat.Primes, ↑S ⊆ P.good ∧ (∀ p v z, β z ≠ 0 → M.Marked (z * (P.θ (p, v))⁻¹) → p ∈ S) ∧ ∀ T ⊇ S,
      Upper P.D T (fun p v => meanOver β fun z => M.ψ (z * (P.θ (p, v))⁻¹) * ((τ z).meanOn (M.N (z * (P.θ (p, v))⁻¹)) - (τ z).mean))
        (pair (M.on w β) (cellFlag (P.K w) β τ) + C * w * (b * η + ε)) := by
  refine (P.zeros_unreduced rate).imp fun C K M w β ξ η Q R H b ε τ pr c high b0 t price => ?_
  obtain ⟨T, h, h', gT, m, U⟩ := K pr c high b0 price
  have F := pr.probe.fibred (width_pos pr)
  refine ⟨T, gT, fun p v z n a => (m.marked (P.pos_θ (p, v)) n a).1, fun T' l => (U.of_le le_rfl fun p _ v => ?_).extend l fun p _ k => .of_forall fun v => ?_⟩
  · have N := stepwise_seen c (P.θ (p, v))
    rw [← mul_meanOver (fun z n a => (m.marked (P.pos_θ (p, v)) n a).2) (fun z X => (τ z).meanOn X - (τ z).mean) (by simp), F.meanOn_cellFlag t N (inW_seen M _),
      F.mean_cellFlag t, Probes.Zeros.meanOver_sub pr.probe.profile (t.stepwise.map₂ N meanOn) (t.stepwise.comp (·.mean))]
  rw [← mul_meanOver (h := 0) (fun z n a => (k (m.marked (P.pos_θ (p, v)) n a).1).elim) (fun z X => (τ z).meanOn X - (τ z).mean) (by simp), zero_mul]

theorem zeros_flag : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R H b ε δ B : ℝ⦄ ⦃τ : GaussianFoundations.Flag (Jets (P.K w β))⦄ (E : Finset Nat.Primes),
    M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b → P.TruncatedHeightBoundPrice w β b ε τ → 0 ≤ δ → 0 ≤ B →
    (∀ p ∈ P.good, ∀ θ, IsConj (P.cls p) θ → (∃ z, β (z * θ) ≠ 0 ∧ M.Marked z) →
      τ.mean - τ.meanOn (jet _ (cellwise (P.K w) β (M.seen θ))) ≤ if p ∈ E then B else δ) →
    -(C * w * (δ + b * η + ε) + B * H * ∑ p ∈ E, log p / p) ≤ pair (M.on w β) τ := by
  obtain ⟨C, K⟩ := P.zeros_unreduced rate
  refine ⟨C + 9, fun M w β ξ η Q R H b ε δ B τ E pr c high b0 price δ0 B0 le => ?_⟩
  obtain ⟨T, h, h', gT, m, U⟩ := K pr c (high_mono pr (by omega) high) b0 price
  have := ((U.add ((Upper.const _ _ h).mul δ0)).add ((Upper.exceptions _ _ E).mul (mul_nonneg B0 c.thick.1))).nonneg fun p k => by
    filter_upwards [P.isConj p (gT k)] with v conj
    have : τ.mean - τ.meanOn (marks M w β (P.θ (p, v))) ≤ if p ∈ E then B else δ := by
      by_cases n : ∃ z, β (z * P.θ (p, v)) ≠ 0 ∧ M.Marked z
      · exact le p (gT k) _ conj n
      have F := pr.probe.fibred (width_pos pr)
      rw [marks, F.cellwise_congr (stepwise_seen c _) (inW_seen M _) (.const ⊤) (fun _ => F.lat.top)
        (.of_forall fun z e => seen_eq_top.2 fun a => n ⟨_, by simpa using e, a⟩), F.cellwise_const]
      simpa using ite_nonneg B0 δ0
    obtain ⟨h0, hH⟩ := m.thick p k
    split_ifs at this ⊢ <;> nlinarith
  have η0 := pr.probe.η_pos
  have ε0 := dist_nonneg.trans price.choose_spec.1
  push_cast
  linarith [mul_le_mul_of_nonneg_left m.sum_thickness_le δ0, show 0 ≤ w * (b * η + ε) by positivity, show 0 ≤ C * w * δ by positivity]

theorem zeros_mean : ∃ C : ℕ, ∀ ⦃J : Type⦄ ⦃s : Finset J⦄ ⦃M : J → Marking P⦄ ⦃w : ℕ⦄ ⦃ψ β δ : Z → ℝ⦄ ⦃ξ η Q R H b ε A B : ℝ⦄ ⦃τ : J → Z → L.SubspaceFlag⦄ (E : Finset Nat.Primes),
    s.Nonempty → (∀ j ∈ s, (M j).ψ = ψ) → (∀ j ∈ s, (M j).Probed w β ξ η Q R) → (∀ j ∈ s, (M j).SeparatedStripHypotheses β ξ η Q H) → R * Q ^ C ≤ exp ξ → 0 < b →
    (∀ j ∈ s, CellIn P.IsSubspaceOfW (τ j)) → (∀ j ∈ s, P.TruncatedHeightBoundPrice w β b ε (cellFlag (P.K w) β (τ j))) → Stepwise δ → (∀ z, δ z ∈ Icc 0 A) → 0 ≤ B →
    (∀ p ∈ P.good, ∀ θ, IsConj (P.cls p) θ → ∀ᵐ z, β (z * θ) ≠ 0 → (∃ j ∈ s, (M j).Marked z) →
      𝔼 j ∈ s, ((τ j (z * θ)).mean - (τ j (z * θ)).meanOn ((M j).N z)) ≤ if p ∈ E then B else δ z) →
    -((∫ z, ψ z * δ z) + A * η + C * w * (b * η + ε) + B * H * ∑ p ∈ E, log p / p) ≤ 𝔼 j ∈ s, pair ((M j).on w β) (cellFlag (P.K w) β (τ j)) := by
  classical
  obtain ⟨C, K⟩ := P.probe_zeros_bound_pair rate
  obtain ⟨C', K'⟩ := upper_meanOver rate
  refine ⟨C + C', fun J s M w ψ β δ ξ η Q R H b ε A B τ E ne eψ pr c high b0 t price sδ bδ B0 le => ?_⟩
  choose! S good mem U using fun j m => K (pr j m) (c j m) (high_mono (pr j m) (by omega) high) b0 (t j m) (price j m)
  have ⟨j, m⟩ := ne
  have pb := (pr j m).probe
  have oψ : IsOpenProfile ψ := eψ j m ▸ (M j).profile
  have A0 := (bδ 1).1.trans (bδ 1).2
  have HQ := (c j m).thick
  let d z := if ∃ j ∈ s, (M j).Marked z then δ z else 0
  have sd : Stepwise d := .ite (by simpa [seen_eq_top] using (Stepwise.pi fun j : s => stepwise_seen (c j j.2) 1).comp fun f => ∃ j, f j ≠ ⊤) sδ (.const 0)
  have mk {y} (e : ψ y * d y ≠ 0) : ∃ j ∈ s, (M j).Marked y := (ite_ne_right_iff.1 (right_ne_zero_of_mul e)).1
  have V := K' (T := s.biUnion S) (two_le (pr j m)) ((le_mul_of_one_le_left (pow_nonneg (HQ.1.trans HQ.2) _) (pr j m).one_le).trans (high_mono (pr j m) (by omega) high))
    pb (pr j m).le_mass (c j m).variation (sd.integrable oψ.profile.integrable) A0 (fun y e => by
      have ⟨j, m, a⟩ := mk e
      refine (of_marked (c j m) a).imp_left fun l => ?_
      rw [show d y = δ y from ite_eq_left (mk e), abs_of_nonneg (mul_nonneg (oψ.nonneg y) (bδ y).1), ← eψ j m]
      exact mul_le_mul (l.trans HQ.2) (bδ y).2 (bδ y).1 (HQ.1.trans HQ.2))
    fun p v z n e => let ⟨j, m, a⟩ := mk e; Finset.mem_biUnion.2 ⟨j, m, mem j m p v z n a⟩
  have ex (f : J → ℝ) : (s.card : ℝ)⁻¹ * ∑ j ∈ s, f j = 𝔼 j ∈ s, f j := by rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  have := ((((Upper.sum fun j m => U j m _ (Finset.subset_biUnion_of_mem S m)).mul (c := (s.card : ℝ)⁻¹) (by positivity)).add V).add
      ((Upper.exceptions _ _ E).mul (mul_nonneg B0 HQ.1))).nonneg fun p k => by
    have g : p ∈ P.good := let ⟨j, m, k⟩ := Finset.mem_biUnion.1 k; good j m k
    filter_upwards [P.isConj p g] with v conj
    generalize P.θ (p, v) = θ at *
    obtain ⟨a, bd⟩ := oψ.bdd
    have i {f : Z → ℝ} (n : Stepwise f) : Integrable fun z => β z * (ψ (z * θ⁻¹) * f z) := by
      simpa only [mul_assoc] using n.integrable (pb.profile.profile.integrable.mul_bdd (oψ.profile.integrable.comp_mul_right θ⁻¹).1
        (.of_forall fun z => (abs_of_nonneg (oψ.nonneg _)).trans_le (bd (mem_range_self _))))
    have ij (j) (m : j ∈ s) := i ((t j m).stepwise.map₂ ((M j).stepwise.mul_right θ⁻¹) fun y X => y.meanOn X - y.mean)
    have is := (integrable_finsetSum s ij).const_mul (s.card : ℝ)⁻¹
    rw [Finset.sum_congr rfl fun j m => by rw [eψ j m, meanOver], ← Finset.sum_div, ← mul_div_assoc, meanOver, ← add_div, ← integral_finsetSum s ij, ← integral_const_mul,
      ← integral_add is (i (sd.mul_right θ⁻¹)), ← neg_le_iff_add_nonneg, le_div_iff₀ pb.pos, mass, ← integral_const_mul]
    refine integral_mono_ae (pb.profile.profile.integrable.const_mul _) (is.add (i (sd.mul_right θ⁻¹))) ?_
    filter_upwards [(measurePreserving_mul_right volume θ⁻¹).quasiMeasurePreserving.ae (le p g θ conj)] with z l
    by_cases n : β z = 0
    · simp [n]
    simp only [← Finset.mul_sum, mul_left_comm (s.card : ℝ)⁻¹, ex, ← mul_add, inv_mul_cancel_right, Finset.expect_sub_distrib] at l ⊢
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (pb.profile.nonneg z)
    by_cases a : ∃ j ∈ s, (M j).Marked (z * θ⁻¹)
    · have h0 : 0 ≤ ψ (z * θ⁻¹) := oψ.nonneg _
      have hH : ψ (z * θ⁻¹) ≤ H := let ⟨j, m, a⟩ := a; eψ j m ▸ (of_marked (c j m) a).1
      rw [show d _ = δ _ from ite_eq_left a]
      replace l := l n a
      split_ifs at l ⊢ <;> nlinarith [(bδ (z * θ⁻¹)).1]
    refine (neg_nonpos.2 (mul_nonneg (mul_nonneg B0 HQ.1) (ite_nonneg zero_le_one le_rfl))).trans ?_
    by_cases e : ψ (z * θ⁻¹) = 0
    · simp [e]
    rw [show d _ = 0 from ite_eq_right a, Finset.expect_congr rfl fun j m => by rw [not_not.1 fun k => a ⟨j, m, (eψ j m).symm ▸ e, k⟩]]
    simp
  rw [ex, Finset.expect_add_distrib, Finset.expect_const ne] at this
  have l : ∫ z, ψ z * d z ≤ ∫ z, ψ z * δ z := integral_mono (sd.integrable oψ.profile.integrable) (sδ.integrable oψ.profile.integrable) fun z =>
    mul_le_mul_of_nonneg_left (by simp only [d]; split; exacts [le_rfl, (bδ z).1]) (oψ.nonneg z)
  have η0 := pb.η_pos
  have ε0 := dist_nonneg.trans (price j m).choose_spec.1
  push_cast
  linarith [show 0 ≤ C' * w * (b * η + ε) by positivity]

theorem zeros_local : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β δ : Z → ℝ⦄ ⦃ξ η Q R H b ε A B : ℝ⦄ ⦃τ : Z → L.SubspaceFlag⦄ (E : Finset Nat.Primes),
    M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b → CellIn P.IsSubspaceOfW τ → P.TruncatedHeightBoundPrice w β b ε (cellFlag (P.K w) β τ) →
    Stepwise δ → (∀ z, δ z ∈ Icc 0 A) → 0 ≤ B →
    (∀ p ∈ P.good, ∀ θ, IsConj (P.cls p) θ → ∀ᵐ z, β (z * θ) ≠ 0 → M.Marked z →
      (τ (z * θ)).mean - (τ (z * θ)).meanOn (M.N z) ≤ if p ∈ E then B else δ z) →
    -((∫ z, M.ψ z * δ z) + A * η + C * w * (b * η + ε) + B * H * ∑ p ∈ E, log p / p) ≤ pair (M.on w β) (cellFlag (P.K w) β τ) :=
  (P.zeros_mean rate).imp fun C K M w β δ ξ η Q R H b ε A B τ E pr c high b0 t price sδ bδ B0 le => by
    simpa only [Finset.expect_singleton] using K E (Finset.singleton_nonempty ()) (fun _ _ => rfl) (fun _ _ => pr) (fun _ _ => c) high b0 (fun _ _ => t) (fun _ _ => price)
      sδ bδ B0 (by simpa only [Finset.expect_singleton, Finset.mem_singleton, true_and, exists_const] using le)

theorem zeros : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R H b ε δ B : ℝ⦄ ⦃τ : Z → L.SubspaceFlag⦄ (E : Finset Nat.Primes),
    M.Probed w β ξ η Q R → M.SeparatedStripHypotheses β ξ η Q H → R * Q ^ C ≤ exp ξ → 0 < b → CellIn P.IsSubspaceOfW τ → P.TruncatedHeightBoundPrice w β b ε (cellFlag (P.K w) β τ) → 0 ≤ δ → 0 ≤ B →
    (∀ p ∈ P.good, ∀ θ, IsConj (P.cls p) θ → ∀ᵐ z, β (z * θ) ≠ 0 → M.Marked z →
      (τ (z * θ)).mean - (τ (z * θ)).meanOn (M.N z) ≤ if p ∈ E then B else δ) →
    -(C * w * (δ + b * η + ε) + B * H * ∑ p ∈ E, log p / p) ≤ pair (M.on w β) (cellFlag (P.K w) β τ) := by
  obtain ⟨C, K⟩ := P.zeros_local rate
  refine ⟨C + 1, fun M w β ξ η Q R H b ε δ B τ E pr c high b0 t price δ0 B0 le =>
    le_trans ?_ (K E pr c (high_mono pr (by omega) high) b0 t price (.const δ) (fun _ => ⟨δ0, le_rfl⟩) B0 le)⟩
  have η0 := pr.probe.η_pos
  have ε0 := dist_nonneg.trans price.choose_spec.1
  rw [integral_mul_const, ← mass]; push_cast
  linarith [show 0 ≤ w * (b * η + ε) by positivity, show 0 ≤ C * w * δ by positivity,
    mul_le_mul_of_nonneg_right (show mass M.ψ + η ≤ w by linarith [pr.width.1, pr.probe.η_le]) δ0]

end Plane
end FiniteCoverTheory
