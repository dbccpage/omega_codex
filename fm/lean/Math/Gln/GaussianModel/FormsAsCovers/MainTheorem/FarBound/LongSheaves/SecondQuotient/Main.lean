import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.ProductRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.RegularLatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.SolutionLifting

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Submodule (map_le_iff_le_comap)
open Subquotient₃ (ScaledKernel Spot ContainsRowsAtPoints Last)
open Seeds (raise)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I ι : Type} [Divisors P] {d K o s : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {D U : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t a₀ c α δ : ℝ} {f : ScaledKernel κ t} {H : (Summit.convex P).Convex} {ε : ℝ≥0∞} {η : ℝ≥0}

omit [NeZero d] in
theorem cover_null {A : MatrixSequenceModule X} {Z Z'} (z : 𝔤 Z Z' = 0) : 𝔤 (cover f A D Z) (cover f A D Z') = 0 := (Gauge.iSup_eq_zero _).2 fun u => (Gauge.iSup_eq_zero _).2 fun m =>
  nonpos_iff_eq_zero.1 ((Gauge.anti_right _ (le_iSup₂_of_le u m le_rfl)).trans ((Gauge.map_le ..).trans z.le))

section
variable {A : I → MatrixSequenceModule X} {Z Z' : ∀ i, (A i).Sub} {W : ∀ i, (P → ℝ) → (A i).Sub} {E : I → P → ℝ} (k : IsBaseLattice (Subtype.val H) l f Z)
include k

theorem IsBaseLattice.eventually_cover_rows_regular (sound : IsSound a₀ f H) (high : a₀ + 1 ≤ α) (N : ℕ) (pos : 0 < η) :
    ∀ᶠ i in l, PartialClassEmbedding.IsNearlyRegularLattice (X.self.all.axes H) ((native f (A i)).action H).hom N (fun a => cover f (A i) (t • α • H.1 + t • a.1) (Z i)) η := by
  have le (n : ℕ) : a₀ ≤ α + n - 1 := by linarith [n.cast_nonneg (α := ℝ)]
  filter_upwards [k.finite, (Set.finite_Iic N).eventually_all.2 fun n _ => Tendsto.eventually_le_const (u := (η / (d + 2) : ℝ≥0∞)) (ENNReal.div_pos (mod_cast pos.ne') (by finiteness))
    (k.deep.left k.full ((sound.room (le_add_of_le_of_nonneg (le n) zero_le_one)).convex H.2) (le_of_eq (by module)) (sound.exact (le n)))] with i fin small
  refine nearlyRegular_of_gap_le (fin.lattice k.pos.le ((sound.room (by linarith)).convex H.2) H) fun n m => le_of_eq_of_le (congrArg₂ (fun a b => gap 𝔤 _ _ (cover f _ a _) (cover f _ b _)) ?_ ?_) (small n m)
  exacts [show _ + t • (n • H.1 - H.1) = _ by module, show _ + t • n • H.1 = _ by module]

omit [NeZero d] in
theorem IsBaseLattice.tendsToZero_cover (deep : IsDeepInProduct l f Z') (le : Z ≤ Z') (near : TendsToZero l fun i => 𝔤 (Z' i) (Z i)) (cv : IsConvex D) :
    TendsToZero l fun i => 𝔤 (cover f (A i) D (Z' i)) (cover f (A i) D (Z i)) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  have half := ENNReal.half_pos pos.ne'
  filter_upwards [Tendsto.eventually_le_const half (near.mul _ (κ.free.finite cv)), Below.iff.1 (deep.below κ.free cv) _ half, k.deep.finite κ.free cv] with i gap size fin
  refine ENNReal.le_of_add_le_add_right fin ((Gauge.add_of_le _ (cover_mono f le_rfl (le i)) bot_le).trans_le (size.trans ?_))
  refine (add_le_add_left ((mul_le_mul_right (Gauge.triangle 𝔤 _ (Z i) ⊥) _).trans ((mul_add ..).trans_le (add_le_add gap (le_cover (f := f) (k.full i) le_rfl)))) _).trans_eq ?_
  rw [add_right_comm, ENNReal.add_halves]; rfl

theorem IsBaseLattice.margin (more : IsBaseLattice H.1 l f Z') (base : ∀ i, E i ∈ B.cone) (keeps : ∀ i, ∀ s ∈ secs X (E i), Z i ≤ (Z' i).comap ((A i).y (raise s)))
    (near : TendsToZero l fun i => 𝔤 (Z' i) (Z i)) (room : HasRoom D H.1) (pos : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in l, 𝔤 (cover f (A i) (D + t • δ • (H.1 + E i)) (Z i)) (cover f (A i) D (Z i)) ≤ ε := by
  have half := ENNReal.half_pos pos.ne'; have cv := room.convex H.2
  obtain ⟨θ, small, p, -⟩ := ((more.deep.margin H.2 k.large room half).and (room.eventually H.2)).exists
  have large := large_smul (half_pos p) k.large; have low := isConvex_add₂ cv (isConvex_smul H.2 (θ / 2)); have top := isConvex_add₂ (isConvex_smul H.2 (θ / 2)) low
  filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (div_pos (half_pos p) k.pos)] with δ a b
  filter_upwards [small top (rank_mono (le_of_eq (by module))), k.finite, Tendsto.eventually_le_const half
    (k.tendsToZero_cover more.deep (fun i v m => by simpa using keeps i 1 (one_mem_secs_of_nonneg (k.nonneg (base i))) m) near cv)] with i z fin last
  refine (Gauge.triangle ..).trans ((add_le_add (z ((Gauge.mono_left _ (sup_le_sup (cover_mono f ?_ le_rfl) (cover_mono f (le_add_of_nonneg_right large.nonneg) le_rfl))).trans
    (trade_le f k.shares low (B.cone.smul_mem k.pos.le (base i)) large (k.full i) (more.full i) (keeps i) (fin top)))
      (le_cover (more.full i) (sub_le_self _ (smul_nonneg p.le k.large.nonneg)))) last).trans_eq (ENNReal.add_halves _))
  rw [smul_smul, smul_add, ← add_assoc, add_comm (t • E i)]
  exact add_le_add (add_le_add_right (smul_le_smul_of_nonneg_right ((lt_div_iff₀' k.pos).1 b.2).le k.large.nonneg) _)
    (smul_le_smul_of_nonneg_right (mul_le_of_le_one_right k.pos.le a.2.le) (k.nonneg (base i)))

end

theorem IsBaseLattice.tendsToZero_spot {A : I → MatrixSequenceModule X} {W : ∀ i, (P → ℝ) → (A i).Sub} {F : I → P → ℝ} (k : IsBaseLattice H.1 l f fun i => W i (c • H.1 + F i)) (hull : ∀ i, IsHull (A i) (W i)) (pos : 0 < c)
    (base : ∀ i, F i ∈ B.cone) (room : HasRoom D H.1) (m : U ∈ B.cone) : TendsToZero l fun i => 𝔤 (cover f (A i) (D + U) (W i (c • H.1 + F i))) (cover f (A i) (D + t • F i) (W i (c • H.1))) := by
  refine (TendsToZero.add (ENNReal.tendsto_nhds_zero.2 fun ε ε0 => ?_) (tendsToZero_trade H.2 k.large room hull k.shares k.pos (fun _ => hasRoom pos) (fun i => ⟨base i, k.nonneg (base i)⟩) k.deep).2).mono
    fun i => Gauge.triangle ..
  obtain ⟨θ, small, p, -⟩ := ((k.deep.eventually_gap H.2 k.large room k.shares k.full ε0).and (room.eventually H.2)).exists
  have up := smul_nonneg p.le k.large.nonneg
  exact (small U m (k.nonneg m)).mono fun i => (Gauge.mono _ (cover_mono f (add_le_add_left (le_add_of_nonneg_right up) _) le_rfl) (cover_mono f (sub_le_self _ up) le_rfl)).trans

variable (f H α s) in
abbrev lattice {A : MatrixSequenceModule X} (Z : A.Sub) (h : (convex P).Convex) (a : Deg h) := cover f A (t • (α • H.1 + s • h.1) + t • a.1) Z

set_option maxHeartbeats 800000 in
theorem AreDeep.eventually_covers {𝓓 : Diagonal.Deep B H.1 l} {W : ∀ i, (P → ℝ) → (𝓓.A i).Sub} (w : AreDeep l c f H W (𝓓.E · |>.1)) (k : IsSound a₀ f H) (nonneg : ∀ E ∈ B.cone, 0 ≤ E)
    (zero : ∀ (s r : ℕ) i, letI b := (c + s) • H.1 + r • (𝓓.E i).1; gap 𝔤 (𝓓.A i).y (along raise (axis X (𝓓.h i))) (W i b) (W i (b + 𝓓.h i)) = 0)
    (high : a₀ ≤ α) (late : d + 2 ≤ s) (pos : 0 < η) (N : ℕ) {Z : Bool → ∀ i, (P → ℝ) → (𝓓.A i).Sub} (x : ι → Spot 𝓓 K o δ)
    (same : ∀ (n : ℕ) i, (𝔤).closure (Z true i ((o : ℝ) • (𝓓.E i).1 + n • (𝓓.E i).1)) = (𝔤).closure (W i (c • H.1 + n • (𝓓.E i).1)))
    (ray : ∀ n ≤ N + s, ∃ j, (x j).s = n • H.1 ∧ (x j).c = (n • 𝓓.E · |>.1) ∧ t • (α + n) • H.1 ∈ (x j).degrees t) :
    ∀ᶠ i in l, ∀ ⦃p J⦄ ⦃S : Last _ J X (𝓓.h i) ⟨(𝓓.A i).R⟩⦄ ⦃n e⦄, p.RuleLiesOnSites (.range TestsBoundedBy.odd) → ContainsRowsAtPoints f p x i (Z · i) (S.sheet o n) e →
      Covers (A := native f (𝓓.A i)) S (Submodule.mkQ _) (lattice s α f H (W i (c • H.1)) (𝓓.h i)) o n s N (e + η) := by
  have bed : IsBaseLattice H.1 l f fun i => W i (c • H.1) := ⟨k.pos.1, H.2, k.large, k.shares, nonneg _, fun i => (w.hull i).full _, by simpa using w.deep 0 le_rfl⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < s by omega)
  filter_upwards [bed.finite, (Set.finite_Iic N).eventually_all.2 fun n _ => (Tendsto.eventually_le_const (ENNReal.coe_pos.2 pos)
    (w.trade k (le_add_of_le_of_nonneg high (n + (s + 1)).cast_nonneg) le_rfl (n + (s + 1)) 0).2).and (Tendsto.eventually_le_const (u := (η / (d + 2) : ℝ≥0∞))
      (ENNReal.div_pos (mod_cast pos.ne') (by finiteness)) (w.fades k 𝓓.eq high zero (n := n + s) (by omega)))] with i fin small p J S n e on spots
  have span := spanned_cover f (W i (c • H.1)) k.pos.1.le; have α0 := k.pos.2.trans_le high
  have up : 0 ≤ (𝓓.h i).1 := 𝓓.eq i ▸ add_nonneg k.large.nonneg (w.base i).2
  have cv (n : ℕ) := isConvex_add₂ (isConvex_smul H.2 α) (isConvex_nsmul (𝓓.h i).2 n)
  have row (a : Deg (𝓓.h i)) {U} (D) (e : a.1 = U) (l : α • H.1 + (s + 1) • (𝓓.h i).1 + U = D) :
      lattice (s + 1) α f H (W i (c • H.1)) (𝓓.h i) a = cover f _ (t • D) (W i (c • H.1)) := by rw [lattice, ← smul_add, e, l]
  have comm {D z} (m : z ∈ secs X D) : Submodule.mkQ _ ∘ₗ (native f (𝓓.A i)).y z = S.u z ∘ₗ Submodule.mkQ _ :=
    LinearMap.ext fun v => (congr($(spots.act) z _).trans (f.act_mk on m v)).symm
  have spot m (le : m ≤ N + (s + 1)) : letI U := f.row (𝓓.A i) p (t • (α + m) • H.1) (Z true i ((o : ℝ) • (𝓓.E i).1 + m • (𝓓.E i).1))
      letI V := ((S.sheet o n).row (m • (convex P).polar (𝓓.h i))).hi; U ≤ V ∧ 𝔤 V U ≤ e := by
    obtain ⟨j, a, b, mem⟩ := ray m le
    simpa only [b] using! spots.row true j (m • (convex P).polar (𝓓.h i)) (by rw [a, b]; exact (congrArg (m • ·) (𝓓.eq i)).trans (smul_add ..)) _ mem
  refine ⟨fin.lattice k.pos.1.le (isConvex_smul (cv _) t k.pos.1.le) _, comm, fun m le => ?_, fun j q δ le => ?_, fun j => ?_, fun j le => ?_, fun j le => ?_⟩
  · rw [row _ _ rfl rfl, row _ _ rfl rfl]; exact span.keeps m ((add_assoc ..).trans_le (add_le_add_right le _))
  · rw [row (U := (j + δ : ℝ) • (𝓓.h i).1) _ (α • H.1 + (s + 1) • (𝓓.h i).1 + (j : ℝ) • (𝓓.h i).1 + (δ : ℝ) • (𝓓.h i).1) rfl (by module), row _ _ rfl rfl]
    exact span.gap_le 𝔤 (isConvex_smul (𝓓.h i).2 δ) (smul_nonneg δ.2 up) (isConvex_congr (isConvex_add₂ (cv (s + j)) (isConvex_smul (𝓓.h i).2 (1 - (2 * d + 1) * q * δ) (sub_nonneg.2 (mod_cast le)))))
  · rw [row (U := j • (𝓓.h i).1) _ (α • H.1 + (j + (s + 1)) • (𝓓.h i).1) rfl (by module), ← add_nsmul, ← nonpos_iff_eq_zero]
    generalize j + (s + 1) = m
    refine le_of_forall_gt_imp_ge_of_dense fun ε ε0 => ?_
    obtain ⟨θ, gap, θ0, low⟩ := ((span.eventually_gap 𝔤 H.2 k.large.nonneg α0 (isConvex_congr (isConvex_nsmul (𝓓.h i).2 m)) (fin (isConvex_smul (cv m) t k.pos.1.le)) ε0).and ((hasRoom α0).eventually H.2)).exists
    refine (Gauge.closure_right ..).ge.trans ((Gauge.mono _ (span.mono (le_add_of_nonneg_right (smul_nonneg θ0.le k.large.nonneg))) ((span.mono (add_sub_right_comm ..).le).trans
      ((span.generates low (isConvex_nsmul (𝓓.h i).2 m) (nsmul_nonneg up m) (large_smul θ0 k.large)).trans (iSup₂_le fun z mem => ?_)))).trans gap)
    replace mem := scalars_mem (isConvex_nsmul (𝓓.h i).2 m) mem
    rw [Gauge.le_closure_iff, Gauge.map_left, ← nonpos_iff_eq_zero]
    refine (Gauge.mono _ (cover_mono f (by simp) (by simp)) fun v u => ?_).trans (cover_null (f := f) (D := t • (α + (0 : ℕ)) • H.1)
      ((Gauge.le_closure_iff _).1 ((Gauge.le_closure ..).trans (same 0 i).ge))).le
    have key := ((S.sheet o n).sends (a := 0 • (convex P).polar (𝓓.h i)) (b := m • (convex P).polar (𝓓.h i)) (s := z) (by rwa [zero_smul, sub_zero])).hi ((spot 0 bot_le).1 ⟨v, u, rfl⟩)
    exact Set.mem_of_eq_of_mem (s := ((S.sheet o n).row (m • (convex P).polar (𝓓.h i))).hi) (LinearMap.congr_fun (comm mem) v) key
  · rw [← add_nsmul, ENNReal.coe_add]
    refine (Gauge.triangle ..).trans (add_le_add (spot _ (by omega)).2 ((Gauge.map_le ..).trans ((Gauge.triangle ..).trans ((add_le_add
      (cover_null (f := f) ((Gauge.le_closure_iff _).1 ((Gauge.le_closure ..).trans (same _ i).le))).le (le_trans (Gauge.mono _ (cover_mono f le_rfl (by rw [zero_add]))
        (cover_mono f (le_of_eq ?_) (by simp))) (small j le).1)).trans (zero_add _).le))))
    change _ = _ + t • j • (𝓓.h i).1; rw [𝓓.eq]; module
  rw [row (U := j • (𝓓.h i).1 - (𝓓.h i).1) _ (α • H.1 + (j + s) • (𝓓.h i).1) rfl (by module), row (U := j • (𝓓.h i).1) _ (α • H.1 + (j + s + 1) • (𝓓.h i).1) rfl (by module)]
  exact (small j le).2.trans (by gcongr; exact le_add_self)

end FormsAsCovers.Summit.Far.Second
