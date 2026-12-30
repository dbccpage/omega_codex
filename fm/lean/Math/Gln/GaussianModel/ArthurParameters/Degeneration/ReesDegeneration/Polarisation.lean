import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Degrees

noncomputable section
namespace ArthurParameters.Cut.Carrier
open RamanujanBound Variety Function Filter Model
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T}
set_option linter.unusedSectionVars false

variable (𝒦) in
structure Depths where
  (A N : ℕ)
  (e w : Bool → ℕ)
  pos (i : Bool) : 0 < e i
  real (i : Bool) : 50 * e i ≤ A * 𝒦.s * (T i).unit
  far (i : Bool) : 50 * A * (𝒦.a i * (T i).spread + 𝒦.s) * (T i).unit ≤ w i
  big (i : Bool) : 𝒦.reach i < N

namespace Depths
variable (D : 𝒦.Depths) {R : 𝒦.Model} {c : 𝒦.Sites} {x : X.Point}

def h (i : Bool) : 𝒦.Deg := D.N • 𝒦.side D.A 0 (D.w + D.e) i
def m (i : Bool) : 𝒦.Deg := D.N • 𝒦.side D.A D.e D.w i + (𝒦.L false + 𝒦.L true, 0)

def P : ℕ := D.N * D.A
def E (i : Bool) : ℕ := D.N * D.e i
def W (i : Bool) : ℕ := D.N * D.w i

theorem h_eq (i : Bool) : D.h i = 𝒦.mix i D.P 0 0 (-(D.W (!i) + D.E !i)) :=
  Prod.ext (by simp [h, side, mix, P, mul_smul]) (by ext ⟨j, _⟩; cases i <;> cases j <;> simp [h, side, mix, W, E] <;> ring)

theorem m_eq (i : Bool) : D.m i = 𝒦.mix i (D.P + 1) 1 (D.E i) (-D.W !i) :=
  Prod.ext (by cases i <;> simp [m, side, mix, P] <;> module) (by ext ⟨j, _⟩; cases i <;> cases j <;> simp [m, side, mix, W, E])

theorem room (i : Bool) : 50 * D.E i ≤ D.P * 𝒦.s * (T i).unit := by simp only [E, P]; push_cast; linear_combination (D.N : ℝ) * D.real i

theorem bounds (i : Bool) : (𝒦.reach i : ℤ) < D.E i ∧ 50 * (D.P * 𝒦.reach i + D.E i : ℤ) ≤ D.W i := by
  refine ⟨Int.ofNat_lt.2 ((D.big i).trans_le (Nat.le_mul_of_pos_right _ (D.pos i))), (Int.cast_le (R := ℝ)).1 ?_⟩
  simp only [E, P, W, reach]; push_cast
  linear_combination (D.N : ℝ) * D.far i + (50 * D.N : ℝ) * D.real i + 2450 * (by positivity : (0 : ℝ) ≤ D.N * D.e i)

theorem P_pos : 0 < D.P := Nat.pos_of_ne_zero fun e => by
  have : 50 * D.E true ≤ 0 := (Nat.cast_le (α := ℝ)).1 (by simpa [e] using D.room true)
  have := (D.bounds true).1; omega

theorem own {P : Ideal R.M.A} [i : P.IsPrime] {b : Bool → ℕ} {a : R.M.A} (ha : a ∈ R.part (∑ i, b i • D.h i)) (n : a ∉ P) (t : R.t c ∈ P) :
    b (!c.1) = 0 ∧ (b c.1 ≠ 0 → ∃ x : X.Point, ∀ s ∈ X.deg (𝒦.L c.1), s ∉ x.ideal → R.ring s ∉ P) := by
  simp only [sum_parity c.1, h_eq, mix_not, nsmul_mix, mix_add, Bool.not_not] at ha
  have lt (i) : (D.P * 𝒦.reach i : ℤ) < D.W i + D.E i := by have := D.bounds i; have : (0 : ℤ) ≤ D.P * 𝒦.reach i := (by positivity); omega
  obtain ⟨p, x, q⟩ := exists_slack P ⟨by positivity, by positivity, by linear_combination (b (!c.1) : ℤ) * (lt c.1).le, by linear_combination (b c.1 : ℤ) * (lt !c.1).le⟩ ha n
  have z : b (!c.1) = 0 := Int.ofNat_eq_zero.1 ((mul_eq_zero.1 (by linear_combination (p c t).1 rfl)).resolve_right (sub_ne_zero.2 (lt c.1).ne))
  exact ⟨z, fun ne => ⟨x, fun s hs ns m => q _ (mem_deg_of_eq (X.pow_mem hs (b c.1 * D.P)) (by simp [mix, z, mul_smul])) (mt (x.isPrime.mem_of_pow_mem _) ns)
    (map_pow R.ring s _ ▸ P.pow_mem_of_mem m _ (Nat.mul_pos (Nat.pos_of_ne_zero ne) D.P_pos))⟩⟩

theorem base (h : x ∈ (𝒦.chart c.2).core) (N : ℕ) {j : ℕ} (pos : 0 < j) : j • (N • D.h c.1 + D.m c.1) ∉ nonvanishingDegrees (R.out x) := by
  simp only [h_eq, m_eq, nsmul_mix, mix_add]
  exact mix_notMem_nonvanishingDegrees_of_mem_core h (by positivity) (by simpa [pos] using (D.bounds c.1).1)

theorem both : R.rees.Inner (R.out x) (D.m false + D.m true) := by
  rw [m_eq, m_eq, ← mix_not (i := false), Bool.not_false, mix_add]
  refine inner_of fun u v B => ?_
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs + (B + v * 𝒦.reach true).toNat + (B + u * 𝒦.reach false).toNat)] with j l
  have key (i) : (D.E i + (D.P + 2) * 𝒦.reach i + 1 : ℤ) ≤ D.W i := by have := D.bounds i; have : (0 : ℤ) ≤ D.P * 𝒦.reach i := (by positivity); rw [add_mul]; omega
  have : (0 : ℤ) ≤ j * D.P := by positivity
  refine mix_mem_nonvanishingDegrees_of_slack ⟨by simp only [mul_add]; omega, by simp only [mul_add]; omega, ?_, ?_⟩
  · linear_combination (j : ℤ) * key true + (by omega : B + v * 𝒦.reach true ≤ j)
  · rw [Bool.not_true]; linear_combination (j : ℤ) * key false + (by omega : B + u * 𝒦.reach false ≤ j)

theorem one {i : Bool} {f : Sec X} (hf : f ∈ R.has (𝒦.mix i (𝒦.base i).b 0 ((T i).unit * (𝒦.base i).n) (-((𝒦.base i).b * 𝒦.reach !i)))) (n : f ∉ van x) :
    R.rees.Inner (R.out x) (D.m i) := by
  have le : 50 * D.E i * (𝒦.base i).b ≤ D.P * ((T i).unit * (𝒦.base i).n) :=
    (Nat.cast_le (α := ℝ)).1 (by push_cast; linear_combination ((𝒦.base i).b : ℝ) * D.room i + (D.P * (T i).unit : ℝ) * (𝒦.base i).le)
  have pos := (𝒦.base i).pos
  rw [← Nat.cast_mul] at hf
  generalize (T i).unit * (𝒦.base i).n = K, (𝒦.base i).b = b at *
  rw [m_eq]
  refine inner_of fun u v B => ?_
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs + (B + v * 𝒦.reach i + K).toNat + (B + u * 𝒦.reach !i).toNat)] with j l
  obtain ⟨r, lo, hi⟩ : ∃ r, r * b ≤ j * D.P ∧ j * D.P ≤ b * (r + 1) := ⟨_, Nat.div_mul_le_self .., (Nat.lt_mul_div_succ _ pos).le⟩
  replace hi : 50 * j * D.E i ≤ (r + 1) * K := Nat.le_of_mul_le_mul_right (by linear_combination j * le + K * hi) pos
  zify at lo hi
  have a : (D.E i + 𝒦.reach i + 1 : ℤ) ≤ 50 * D.E i := by have := (D.bounds i).1; omega
  have a' : ((D.P + 1) * 𝒦.reach (!i) + 1 : ℤ) ≤ D.W !i := by have := D.bounds !i; have : (0 : ℤ) ≤ D.P * 𝒦.reach !i := (by positivity); rw [add_mul]; omega
  have := add_mem (nsmul_mem (mem_nonvanishingDegrees_out_iff.2 ⟨f, hf, n⟩) r) (mix_mem_nonvanishingDegrees_of_slack (R := R) (x := x) (i := i) (p := j * (D.P + 1) + u - r * b) (q := j * 1 + v - r * 0)
    (m := j * D.E i + B - r * K) (n := j * -D.W (!i) + B - r * -(b * 𝒦.reach !i)) ⟨by rw [mul_add]; omega, by omega,
      by linear_combination (j : ℤ) * a + hi + (by omega : B + v * 𝒦.reach i + K ≤ j), by linear_combination (j : ℤ) * a' + (by omega : B + u * 𝒦.reach (!i) ≤ j)⟩)
  simpa only [nsmul_mix, mix_add, add_sub_cancel] using this

theorem liftable {u v : ℕ} (pos : 0 < u) (l : v ≤ u) : 𝒦.Liftable c (u • D.m c.1 + v • D.m !c.1) := by
  simp only [m_eq, mix_not, nsmul_mix, mix_add, Bool.not_not]
  have key (i) : (D.E i + (D.P + 2) * 𝒦.reach i : ℤ) ≤ D.W i := by have := D.bounds i; have : (0 : ℤ) ≤ D.P * 𝒦.reach i := (by positivity); rw [add_mul]; omega
  have := 𝒦.s_pos
  have := (T c.1).unit_pos
  refine Carrier.liftable (M := 2 * u * D.E c.1) (by positivity) ?_ ?_ ?_ <;> push_cast
  · linear_combination (u : ℤ) * (D.bounds c.1).1.le + (v : ℤ) * key c.1 + (by positivity : (0 : ℤ) ≤ v * (D.E c.1 + 𝒦.reach c.1))
  · linear_combination (u : ℝ) * D.room c.1 + (by positivity : (0 : ℝ) < (u + v) * 𝒦.s * (T c.1).unit + 48 * u * D.E c.1)
  · linear_combination (u : ℤ) * key (!c.1) + (D.E (!c.1) + 𝒦.reach (!c.1) : ℤ) * Int.ofNat_le.2 l

theorem exists_free (z : (T c.1).Pt) : ∃ u v : ℕ, 0 < u ∧ v ≤ u ∧ ∃ η ∈ (T c.1).sec (𝒦.cone c (u • D.m c.1 + v • D.m !c.1)), η ∉ z.ideal := by
  obtain ⟨b, n, pos, le, η, hη, nη⟩ := (T c.1).free z.base
  obtain ⟨lo, hi⟩ : -(b * 𝒦.reach c.1) ≤ n * 𝒦.a c.1 ∧ n * 𝒦.a c.1 ≤ b * 𝒦.reach c.1 := by
    simp only [reach]; push_cast
    exact ⟨by linear_combination (𝒦.a c.1 : ℤ) * (abs_le.1 le).1, by linear_combination (𝒦.a c.1 : ℤ) * (abs_le.1 le).2⟩
  have key : (D.E c.1 + (D.P + 2) * 𝒦.reach c.1 : ℤ) < D.W c.1 := by have := D.bounds c.1; have : (0 : ℤ) ≤ D.P * 𝒦.reach c.1 := (by positivity); rw [add_mul]; omega
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (a := D.E c.1 * b - n * 𝒦.a c.1) (by linear_combination hi + (b : ℤ) * (D.bounds c.1).1.le)
  have lt : v < D.W c.1 * b + n * 𝒦.a c.1 * (D.P + 1) := by linear_combination (b : ℤ) * key + (D.P + 2 : ℤ) * lo - hv
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg v).trans lt.le)
  refine ⟨u, v, by omega, by omega, _, mem_deg_of_eq (SetLike.pow_mem_graded (𝒦.a c.1 * (D.E c.1 * (D.P + 1) + D.W c.1)) (Cone.toSec_mem hη)) ?_,
    mt (z.isPrime.mem_of_pow_mem _) (mt z.toSec_mem.1 nη)⟩
  simp only [m_eq, mix_not, nsmul_mix, mix_add, Bool.not_not, cone_mix, ← hu, ← hv]
  exact Prod.ext (by dsimp; module) (by simp; ring)

set_option maxHeartbeats 600000 in
theorem eventually_polarised (unit : ∀ i, ∃ f ∈ sec X (D.P • 𝒦.L i), ∀ c : 𝒦.Site i, Jet.tr (T i).core 1 ((𝒦.chart c).pull f) = Jet.tr _ _ 1) :
    ∀ᶠ R in 𝒦.large, R.rees.Polarised D.h D.m := by
  choose u hu jet using unit
  have base (i a) (h : a ∈ (𝒦.base i).forms) : toSec X a ∈ 𝒦.part (𝒦.mix i (𝒦.base i).b 0 ((T i).unit * (𝒦.base i).n) (-((𝒦.base i).b * 𝒦.reach !i))) := by
    have deg {m n} : toSec X a ∈ sec X (𝒦.mix i (𝒦.base i).b 0 m n).1 := by simpa [mix] using (𝒦.base i).mem a h
    refine mem_part.2 ⟨deg, fun ⟨j, s⟩ => ?_⟩
    obtain rfl | rfl := Bool.eq_or_eq_not j i
    · simpa [mix] using (𝒦.base j).fil s h
    · exact Chart.fil_mono (Chart.fil_low _ (mix_not (𝒦 := 𝒦) ▸ @deg 0 0)) (le_trans (by simp [mix]) (le_low (c := ⟨!i, s⟩) (Int.natCast_nonneg _)))
  have slack (i) : 𝒦.WeightInequalities i D.P 0 0 (-(D.W (!i) + D.E !i)) := ⟨by omega, le_rfl, by simp, by have := D.bounds !i; omega⟩
  filter_upwards [eventually_full, eventually_all.2 Model.eventually_near, eventually_all.2 fun i => eventually_has (mem_least (hu i)),
    eventually_all.2 fun i => (eventually_all_finset _).2 fun a h => eventually_has (base i a h),
    eventually_all.2 fun c : 𝒦.Sites => eventually_all.2 fun s => eventually_imp_distrib_left.2 fun n =>
      eventually_has (mem_update (c := ⟨c.1, s⟩) (𝒦.bump c).mem ((𝒦.bump c).other s n)),
    eventually_all.2 fun c : 𝒦.Sites => eventually_stable (c := c) {d | ∃ u : ℕ, 0 < u ∧ u • D.m c.1 = d} fun _ ⟨u, p, e⟩ => by simpa [e] using D.liftable (c := c) p u.zero_le,
    eventually_all.2 fun c : 𝒦.Sites => eventually_stable (c := c) {d | ∃ u v : ℕ, 0 < u ∧ v ≤ u ∧ u • D.m c.1 + v • D.m (!c.1) = d} fun _ ⟨_, _, p, l, e⟩ => e ▸ D.liftable p l]
    with R _ near unit base other deep mixed
  have own {y : R.M.Point} {c : 𝒦.Sites} {b : Bool → ℕ} (t : R.t c ∈ y.ideal) : ∑ i, b i • D.h i ∈ nonvanishingDegrees y → b (!c.1) = 0 := fun ⟨_, h, n⟩ => (D.own h n t).1
  have one {x} (i) (z : x ∈ C.Z) (n : ∀ c : 𝒦.Site i, x ∉ (𝒦.chart c).core) : R.rees.Inner (R.out x) (D.m i) :=
    let ⟨a, h, m⟩ := Set.not_subset.1 fun l => not_exists.2 n ((𝒦.base i).near x ((𝒦.base i).span.trans_le (Ideal.span_le.2 l)) x z le_rfl)
    D.one (base i a h) (mt Sat.of_mem_one.1 m)
  refine ⟨own, X.exists_ample.imp fun g hg => ⟨hg, fun (P : Ideal R.M.A) _ _ ⟨b, ne, a, ha, na⟩ ⟨j, v, _, pos, h⟩ => ?_⟩, fun i o => ?_, fun c o h ⟨j, pos, m⟩ => ?_,
    fun i o => over_iff.1 o ▸ one i, fun o _ => over_iff.1 o ▸ D.both, fun {y i N} z ⟨l, hl, p⟩ ⟨j, pos, q⟩ => ?_, fun {y c} t => ?_, fun i => ?_⟩
  · refine (R.relevant' P).2 ⟨⟨_, (hg.nsmul pos.ne').add_generated (.sum fun i _ => (𝒦.generated i).nsmul _), h⟩, fun c t => ?_⟩
    have pos : b c.1 ≠ 0 := fun z => ne (funext fun i => by obtain rfl | rfl := Bool.eq_or_eq_not i c.1; exacts [z, (D.own ha na t).1])
    obtain ⟨x, H⟩ := (D.own ha na t).2 pos
    exact ⟨near c P x t H, fun s m => σ_mem_of P (other c) (by_contra fun n => pos (Bool.eq_not_of_ne (Ne.symm n) ▸ (D.own ha na m).1)) m (near c P x t H)⟩
  · exact ⟨1, one_pos, show 1 • D.h i ∈ nonvanishingDegrees (R := R) _ by rw [one_smul, h_eq, ← over_iff.1 o]; exact mix_mem_nonvanishingDegrees_of_slack (slack i)⟩
  · exact D.base (R := R) h 0 pos (by rw [zero_smul, zero_add, over_iff.1 o]; exact m)
  · obtain ⟨c, t⟩ | ⟨x, z, o⟩ := z
    · obtain rfl : i = c.1 := by_contra fun n => by
        simpa [Bool.eq_not_of_ne n, hl.ne'] using own (b := Pi.single i l) t (by rw [sum_parity i]; simp; exact p)
      obtain ⟨⟨z, rfl⟩, a, ha, n⟩ := And.intro (exists_divisorPoint_eq t) ((mem_nonvanishingDegrees_iff (R := R) (d := j • (N • D.h c.1 + D.m c.1))).1 q)
      obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, m⟩ := deep c z _ ⟨j, pos, rfl⟩ _ (mem_deg_of_eq (lead_mem ha c) (by simp only [h_eq, m_eq, nsmul_mix, mix_add, cone_mix]; simp)) (mt (mem_divisorPoint_ideal_iff_lead ha).2 n)
      exact ⟨v * u, Nat.mul_pos hv hu, show (v * u) • D.m c.1 ∈ nonvanishingDegrees (R := R) _ by rwa [mul_smul]⟩
    · obtain rfl := over_iff.1 o
      obtain ⟨j, m, pos⟩ := ((one i z (fun c h => D.base (c := ⟨i, c⟩) h N pos q) 0 0).and (eventually_gt_atTop 0)).exists
      exact ⟨j, pos, Set.mem_of_eq_of_mem (α := 𝒦.Deg) (show j • D.m i = _ by simp [Prod.mk_zero_zero]) m⟩
  · obtain ⟨z, rfl⟩ := exists_divisorPoint_eq t
    obtain ⟨u, v, p, l, η, h, n⟩ := D.exists_free z
    obtain ⟨_, ⟨u, v, p, -, rfl⟩, j, q, m⟩ := mixed c z _ ⟨u, v, p, l, rfl⟩ η h n
    exact ⟨fun i => j * if i = c.1 then u else v, fun e => by simpa [p.ne', q.ne'] using congrFun e c.1,
      Set.mem_of_eq_of_mem (α := 𝒦.Deg) ((sum_parity c.1 _).trans (by simp [mul_smul])) m⟩
  · obtain ⟨a, ha, v⟩ := R.mem_has.1 (has_mono (d := 𝒦.mix i D.P 0 0 (-(D.W (!i) + D.E !i))) (unit i) (by simp [mix]) (by simpa [mix] using (slack i).le))
    refine ⟨a, mem_deg_of_eq (deg := R.part) ha (D.h_eq i).symm, ?_⟩
    rintro c y (t | ⟨_, ⟨x, hx, rfl⟩, o⟩)
    · obtain ⟨z, rfl⟩ := exists_divisorPoint_eq t
      have := (Chart.lead_of_jet (ψ := 𝒦.chart c) (u := 1) (n := 0) (j := 1) (hu i) (mem_deg_of_eq (SetLike.one_mem_graded _) (by simp [𝒦.near]; rfl))
        (by simpa using jet i c) (by simpa [𝒦.near] using (T i).unit_pos)).2
      exact (mem_divisorPoint_ideal_iff_lead ha).not.2 (by simpa [lead_eq ha, mix, v, this] using z.ideal.one_notMem)
    · exact over_iff.1 o ▸ (mem_out ha).not.2 (by simp [v, Chart.mem_van _ hx (hu i), Cone.value_congr hx (jet i c)])

end Depths
end ArthurParameters.Cut.Carrier
