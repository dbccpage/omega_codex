import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.PowerSeries
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.GaussNorms
noncomputable section
namespace ArtinSoluble.P
open Filter Topology LubinTateResidues
variable {p : ℕ} [hp : Fact p.Prime] {C σ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C]
  [Fintype σ] {X X' : Set (Chars p σ)} {F G : Chars p σ → C} {ξ χ : Chars p σ} {r : ℝ} {a b : MvPowerSeries σ C}

namespace PolydiscHolomorphic
variable (C) in
def pt (χ : Chars p σ) (i : σ) : C := algebraMap _ C (coord χ i)

theorem norm_pt (r0 : 0 < r) (h : ∀ i, ‖coord χ i‖ ≤ r) : ‖pt C χ‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg r0.le).2 fun i => (norm_algebraMap' _ _).trans_le (h i)

theorem exists_radius (ξ χ : Chars p σ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ i, ‖coord ξ i‖ ≤ r) ∧ ∀ i, ‖coord χ i‖ ≤ r := by
  have e := fun ξ : Chars p σ => eventually_all.2 fun i => eventually_ge_nhds (Disc.coord_lt ξ i)
  obtain ⟨r, r1, r0, h⟩ := ((eventually_gt_nhds one_pos).and ((e ξ).and (e χ))).exists_lt
  exact ⟨r, r0, r1, h⟩

variable [IsUltrametricDist C]

theorem conv_mul (r0 : 0 < r) (ha : ConvOn r a) (hb : ConvOn r b) : ConvOn r (a * b) := by
  classical
  choose k hk le using fun m : σ →₀ ℕ => IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal m) ⟨(m, 0), by simp⟩ fun k => a.coeff k.1 * b.coeff k.2
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hk
  refine squeeze_zero (fun _ => by positivity) (fun m => ?_) ((tendsto_mul_cofinite_nhds_zero ha hb).comp
    (Function.Injective.tendsto_cofinite (f := k) fun m n e => by rw [← hk m, e, hk]))
  rw [Function.comp, mul_mul_mul_comm, ← pow_add, ← map_add, hk, ← norm_mul, MvPowerSeries.coeff_mul]
  gcongr; exact le m

theorem sumAt_mul (ha : ConvOn r a) (hb : ConvOn r b) {z} (hz : ‖z‖ ≤ r) : sumAt (a * b) z = sumAt a z * sumAt b z := by
  classical
  have A := (hasSum_at ha hz).summable; have B := (hasSum_at hb hz).summable
  simp only [sumAt_eq]
  have t := tendsto_mul_cofinite_nhds_zero A.tendsto_cofinite_zero B.tendsto_cofinite_zero
  have s := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero t
  rw [A.tsum_mul_tsum_eq_tsum_sum_antidiagonal B s]
  refine tsum_congr fun m => ?_
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hk]; simp only [mo, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring

theorem line (ha : ConvOn r a) (r0 : 0 < r) {w d} (hw : ‖w‖ ≤ r) (hd : ‖d‖ ≤ r) {π x : C} (π0 : π ≠ 0) (π1 : ‖π‖ < 1)
    (hx : ‖x‖ ≤ 1) (ne : sumAt a (x • d + w) ≠ 0) : ∀ᶠ n : ℕ in atTop, sumAt a (π ^ n • d + w) ≠ 0 := by
  classical
  let _ := NontriviallyNormedField.ofNormNeOne ⟨π, π0, π1.ne⟩
  obtain ⟨b, hb, e, -⟩ := exists_subst ha r0 (g := 1) (fun i j => by rw [Matrix.one_apply]; split <;> simp) hw
  obtain ⟨c, hc⟩ : ∃ c : ℕ → C, ∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => x ^ n * c n) (sumAt a (x • d + w)) := by
    refine ⟨fun n => ∑' m : (fun m : σ →₀ ℕ => m.degree) ⁻¹' {n}, b.coeff m.1 * mo d m.1, fun x hx => ?_⟩
    have le : ‖x • d‖ ≤ r := (norm_smul x d).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hd)
    have := (hasSum_at hb le).tsum_fiberwise fun m => m.degree
    rw [← e _ le, Matrix.one_mulVec] at this
    refine this.congr_fun fun n => tsum_mul_left.symm.trans (tsum_congr fun m => ?_)
    rw [monomial_smul_eq_pow_degree_mul, show m.1.degree = n from m.2, mul_left_comm]
  have : HasFPowerSeriesAt (fun x : C => sumAt a (x • d + w)) (.ofScalars C c) 0 := hasFPowerSeriesAt_iff.2 <| by
    filter_upwards [Metric.closedBall_mem_nhds (0 : C) one_pos] with z hz
    simpa using hc z (by simpa using hz)
  refine (tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one π1,
    .of_forall fun n => pow_ne_zero n π0⟩).eventually (this.locally_ne_zero fun z => ne ((hc x hx).unique ?_))
  simp [(FormalMultilinearSeries.ofScalars_series_eq_zero C).1 z]

end PolydiscHolomorphic
open PolydiscHolomorphic

theorem HolOn.mono (h : HolOn X F) (s : X' ⊆ X) : HolOn X' F := fun r a b =>
  (h r a b).imp fun _ k => ⟨k.1, fun χ m => k.2 χ (s m)⟩

theorem HolOn.congr (h : HolOn X F) (e : Set.EqOn F G X) : HolOn X G := fun r a b =>
  (h r a b).imp fun _ k => ⟨k.1, fun χ m => e m ▸ k.2 χ m⟩

theorem Bdd.convOn (h : Bdd a) (r0 : 0 < r) (r1 : r < 1) : ConvOn r a := by
  obtain ⟨M, h⟩ := h
  have : Tendsto (fun m : σ →₀ ℕ => m.degree) cofinite atTop := tendsto_atTop.2 fun n =>
    (Finsupp.finite_of_degree_le n).subset fun m (h : ¬ n ≤ m.degree) => show m.degree ≤ n from le_of_not_ge h
  exact squeeze_zero (fun _ => by positivity) (fun m => mul_le_mul_of_nonneg_right (h m) (by positivity))
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).comp this).const_mul M)

theorem Bdd.holOn (h : Bdd a) : HolOn X (ev a) := fun _ r0 r1 => ⟨a, h.convOn r0 r1, fun _ _ _ => rfl⟩

variable (C X) in
def hol : Subalgebra C (Chars p σ → C) where
  carrier := {F | HolOn X F}
  mul_mem' f g r r0 r1 := by
    have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
    obtain ⟨a, ha, f⟩ := f r r0 r1; obtain ⟨b, hb, g⟩ := g r r0 r1
    exact ⟨_, PolydiscHolomorphic.conv_mul r0 ha hb, fun χ m n =>
      (congrArg₂ (· * ·) (f χ m n) (g χ m n)).trans (PolydiscHolomorphic.sumAt_mul ha hb (norm_pt r0 n)).symm⟩
  add_mem' f g r r0 r1 := by
    classical
    have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
    obtain ⟨a, ha, f⟩ := f r r0 r1; obtain ⟨b, hb, g⟩ := g r r0 r1
    exact ⟨_, conv_add r0.le 1 ha hb, fun χ m n => (congrArg₂ (· + ·) ((f χ m n).trans (one_mul _).symm) (g χ m n)).trans
      (sumAt_add 1 ha hb (norm_pt r0 n)).symm⟩
  algebraMap_mem' c := by
    classical
    exact (Bdd.holOn (a := .C c) ⟨‖c‖, fun m => by rw [MvPowerSeries.coeff_C]; split <;> simp⟩).congr fun _ _ => by simp

theorem holOn_apply (g) : HolOn X fun χ => algebraMap (PadicAlgCl p) C (χ g) :=
  have h : D.BoundaryPointRing.IsMeasure (Algebra.linearMap (PadicAlgCl p) C ∘ₗ LinearMap.proj g) := by
    exact fun _ _ _ h => (norm_algebraMap' _ _).trans_le (h g)
  (Bdd.holOn ⟨1, h.norm_coeff⟩).congr fun χ _ => h.ev_series χ

theorem HolOn.exists_ball (h : HolOn X F) (m : ξ ∈ X) (ne : F ξ ≠ 0) :
    ∃ ε > 0, ∀ χ ∈ X, dist (coord χ) (coord ξ) < ε → F χ ≠ 0 := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨r, r0, r1, n, -⟩ := exists_radius ξ ξ
  obtain ⟨a, ha, e⟩ := h r r0 r1
  obtain ⟨M, M0, lip⟩ := conv_lip ha r0
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 ne) M
  refine ⟨min ε r, lt_min ε0 r0, fun χ m' d z => hε.not_ge ?_⟩
  have d := fun i => le_min_iff.1 ((dist_eq_norm _ _).ge.trans ((dist_le_pi_dist (coord χ) (coord ξ) i).trans d.le))
  have n' : ∀ i, ‖coord χ i‖ ≤ r := fun i => by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (d i).2 (n i))
  have : ‖ev a χ - ev a ξ‖ ≤ _ := lip _ _ (norm_pt r0 n') (norm_pt r0 n)
  rw [← e χ m' n', ← e ξ m n, z, zero_sub, norm_neg] at this
  exact this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg ε0.le).2 fun i => by
    simpa only [Pi.sub_apply, pt, ← map_sub, norm_algebraMap'] using (d i).1) M0)

def disc (T : Set σ) (ξ : Chars p σ) : Set (Chars p σ) := {χ | ∀ i ∉ T, coord χ i = coord ξ i}

variable {T : Set σ}

theorem disc_apply (h : χ ∈ disc T ξ) {x : σ → ℤ_[p]} (hx : ∀ i ∈ T, x i = 0) : χ (.ofAdd x) = ξ (.ofAdd x) := by
  classical
  rw [← Finset.univ_sum_single x, ofAdd_sum, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases m : i ∈ T; · simp [hx i m]
  have c := fun χ : Chars p σ => (map_continuous χ).comp (continuous_ofAdd.comp (continuous_single (A := fun _ => ℤ_[p]) i))
  refine congrFun (PadicInt.denseRange_natCast.equalizer (c χ) (c ξ) (funext fun n => ?_)) (x i)
  simp only [Function.comp]
  rw [← nsmul_one, Pi.single_smul', ofAdd_nsmul, map_pow, map_pow, Units.ext (sub_left_injective (h i m))]

theorem exists_mul_ne (f : HolOn (disc T ξ) F) (g : HolOn (disc T ξ) G) (hF : ∃ χ ∈ disc T ξ, F χ ≠ 0)
    (hG : ∃ χ ∈ disc T ξ, G χ ≠ 0) : ∃ χ ∈ disc T ξ, F χ * G χ ≠ 0 := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨u, hu, hF⟩ := hF; obtain ⟨v, hv, hG⟩ := hG
  obtain ⟨r, r0, r1, nu, nv⟩ := exists_radius u v
  obtain ⟨a, ha, f⟩ := f r r0 r1; obtain ⟨b, hb, g⟩ := g r r0 r1
  have nd : ∀ i, ‖coord v i - coord u i‖ ≤ r := fun i => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [nu, nv])
  have L := fun {a} (ha : ConvOn r a) (x : C) => line ha r0 (norm_pt r0 nu) (d := pt C v - pt C u) (x := x)
    ((pi_norm_le_iff_of_nonneg r0.le).2 fun i => by simpa only [Pi.sub_apply, pt, ← map_sub, norm_algebraMap'] using nd i)
    ((map_ne_zero (algebraMap (PadicAlgCl p) C)).2 (NeZero.ne (p : PadicAlgCl p))) ((norm_algebraMap' _ _).trans_lt Disc.norm_p_lt)
  obtain ⟨n, A, B⟩ := ((L ha 0 (by simp) (by rw [zero_smul, zero_add]; rwa [f u hu nu] at hF)).and
    (L hb 1 (by simp) (by rw [one_smul, sub_add_cancel]; rwa [g v hv nv] at hG))).exists
  have le : ∀ i, ‖(p : PadicAlgCl p) ^ n * (coord v i - coord u i) + coord u i‖ ≤ r := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) Disc.norm_p_lt.le)).trans (nd i)) (nu i))
  obtain ⟨χ, e, -⟩ := Disc.unique_char _ fun i => (le i).trans_lt r1
  have m : χ ∈ disc T ξ := fun i hi => by simp [e, hu i hi, hv i hi]
  rw [show algebraMap (PadicAlgCl p) C p ^ n • (pt C v - pt C u) + pt C u = pt C χ by ext; simp [pt, e]] at A B
  exact ⟨χ, m, mul_ne_zero ((f χ m (e ▸ le)).trans_ne A) ((g χ m (e ▸ le)).trans_ne B)⟩

variable (C T ξ) in
def general : Filter (Chars p σ) where
  sets := {s | ∃ F ∈ hol C (disc T ξ), (∃ χ ∈ disc T ξ, F χ ≠ 0) ∧ ∀ χ ∈ disc T ξ, F χ ≠ 0 → χ ∈ s}
  univ_sets := ⟨1, one_mem _, ⟨ξ, fun _ _ => rfl, one_ne_zero⟩, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨F, a, b, c⟩ s => ⟨F, a, b, fun χ m n => s (c χ m n)⟩
  inter_sets := fun ⟨F, a, b, c⟩ ⟨G, a', b', c'⟩ => ⟨F * G, mul_mem a a', exists_mul_ne a a' b b',
    fun χ m n => ⟨c χ m (left_ne_zero_of_mul n), c' χ m (right_ne_zero_of_mul n)⟩⟩

instance : (general C ξ T).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, _, ⟨χ, m, n⟩, c⟩ => ⟨χ, c χ m n⟩

theorem general_mem : ∀ᶠ χ in general C ξ T, χ ∈ disc T ξ := ⟨1, one_mem _, ⟨ξ, fun _ _ => rfl, one_ne_zero⟩, fun _ m _ => m⟩

theorem HolOn.general (h : HolOn (disc T ξ) F) (m : χ ∈ disc T ξ) (n : F χ ≠ 0) : ∀ᶠ χ in general C ξ T, F χ ≠ 0 :=
  ⟨F, h, ⟨χ, m, n⟩, fun _ _ => id⟩

end ArtinSoluble.P
