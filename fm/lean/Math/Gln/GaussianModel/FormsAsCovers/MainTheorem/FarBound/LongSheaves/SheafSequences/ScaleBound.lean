import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.Sequences

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Short
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {Z W z b : P → ℝ} {K o a : ℝ} {ω : ℝ → ℝ} {β : Scales.Band P}
  {k : List (Scales.LinePolynomialData d β)}

theorem exists_dom (S : Summit.Boundary.Scale X) {u} (m : u ∈ Deg S.B) : ∃ r > 0, ∀ i {x y : ℝ}, 0 ≤ x → x ≤ y * S.N i → (convex P).Dominates ((r * y) • (S.fits.family.h i).1) (x • u) := by
  have cB : IsConvex S.B.1 := S.B.2; have cU : IsConvex S.U.1 := S.U.2
  obtain ⟨r, (r0 : 0 < r), (p : IsConvex (r • S.B.1 + u)), (q : IsConvex (r • S.B.1 - u))⟩ :=
    ((eventually_gt_atTop 0).and ((IsAmple.polar (A := X.self.all.rich S.B)).eventually ⟨u, m⟩)).exists
  refine ⟨r, r0, fun i x y x0 l => ?_⟩
  have rest := ((cU.const_mul (nonneg_of_mul_nonneg_left (x0.trans l) (S.pos i))).add (cB.const_mul (sub_nonneg.2 l))).const_mul r0.le
  exact ⟨(rest.add (p.const_mul x0)).congr fun _ => by dsimp; ring, (rest.add (q.const_mul x0)).congr fun _ => by dsimp; ring⟩

variable (X K o) in
set_option maxHeartbeats 500000 in
theorem exists_onLong : ∃ J ≥ (1 : ℝ), ∀ (S : Summit.Boundary.Scale X) {β} {k : List (Scales.LinePolynomialData d β)} {H : (convex P).Convex} {Z W z b L : P → ℝ} {e a c t x : ℝ}, X.IsBig H.1 →
    IsConvex Z ∧ 0 ≤ Z → IsConvex z ∧ 0 ≤ z → IsConvex b → z ∈ Deg S.B → W⁺ ∈ Deg S.B → (∀ x ∈ k, ∀ j, ∀ u ∈ (x.θ j).vars, u ∈ Deg H) → IsConvex (S.U.1 + t • S.B.1 - J • H.1) →
    IsConvex (c • S.B.1 - Z) → 1 ≤ c → 0 ≤ a → 0 < x → (∀ E : Sequence X H.1 Z (x • W⁺) ∅ K, E.IsLong z b → ∃ i, |E.value k o i| ≤ a) →
      OnLong S.fits.family (fun i => S.N i ^ k.length • Scales.global k S.H) W z b L e ((8 * (J * c)) ^ k.length * (cost d |o| * cost d 1) * a) := by
  refine (exists_le X K o).imp fun J ⟨J1, main⟩ => ⟨J1, fun S β k H Z W z b L e a c t x₀ big pZ pz cb mz mW vars fixed base c1 a0 x0 bound => ?_⟩
  obtain ⟨⟨r, r0, long⟩, v, v0, narrow⟩ := And.intro (exists_dom S mz) (exists_dom S mW)
  have J0 := one_pos.trans_le J1; have c0 := one_pos.trans_le c1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((eventually_mul_le (8 * (J * c)) x0).and (eventually_mul_le v (Layers.slight_pos d)))] with x (pos : 0 < x) ⟨thin, slight⟩ ω lim
  obtain ⟨T, late⟩ := main (ω := fun θ => |ω θ|) big pZ pz cb vars bound (by simpa using lim.abs)
  clear main bound vars
  obtain ⟨T', far⟩ := exists_nat_ge (T / x)
  replace far : T ≤ (T' + 1) * x := (div_le_iff₀ pos).1 (by linarith only [far])
  have dear := cost_twist_constant_pos d (r * ((T' + 1) * x))
  obtain ⟨η, η0, tiny⟩ := (eventually_mul_le (1 + cost d (r * ((T' + 1) * x))) (show (0 : ℝ) < (T + 1 : ℝ)⁻¹ by positivity)).exists_gt
  refine ⟨T', η, η0, ?_⟩
  filter_upwards [S.lim.eventually_ge_atTop (2 * t), S.lim.eventually_ge_atTop (2 * (J * c) * 4 ^ T)] with i t0 large Y E m Z' A eZ eA fine small thick steady _
  have N0 := S.pos i
  replace large := (le_div_iff₀' (by positivity)).2 large
  obtain ⟨n, lower, upper⟩ := exists_nat_pow_near (y := 4) ((one_le_pow₀ (by simp)).trans large) (by simp)
  have deep : T ≤ n := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by simp)).1 (large.trans_lt upper))
  rw [le_div_iff₀' (by positivity)] at lower
  replace upper : S.N i ≤ 8 * (J * c) * 4 ^ n := by rw [div_lt_iff₀' (by positivity), pow_succ] at upper; linarith only [upper]
  have n0 : (0 : ℝ) < 4 ^ n := by positivity
  have less : J * (T * 4 ^ n) ≤ (T' + 1) * x * S.N i := by grw [← far, ← lower, ← c1]; linarith only [show 0 ≤ J * (T * 4 ^ n) by positivity]
  replace eZ : Z'.1 = ((T' + 1) * x * S.N i) • z := eZ.trans (by change (T' + 1) • S.N i • _ = _; module)
  replace eA : A.1 = ((T' + 1) * x * S.N i) • (z + b) := eA.trans (by change (T' + 1) • S.N i • _ = _; module)
  have cA : IsConvex A.1 := eA ▸ Divisors.smul_mem (by positivity) (Divisors.add_mem pz.1 cb)
  have am := S.fits.family.ample i
  replace fine := fine_larger (D' := insert ((4 ^ n : ℝ) • x₀ • W⁺) ∅) fine S.large (am.add cA) (forall_eq.2 ⟨smul_nonneg N0.le (smul_nonneg pos.le (posPart_nonneg _)), by
    have k := (narrow i (y := x) (mul_pos N0 pos).le (mul_comm ..).le).mono (show IsConvex (Layers.slight d • ((S.fits.family.h i).1 + A.1) - _) from
      ((IsConvex.const_mul am.nef (sub_nonneg.2 slight)).add (cA.const_mul (Layers.slight_pos d).le)).congr fun _ => by dsimp; ring)
    rw [mul_smul] at k
    exact ⟨⟨_, Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Fibres.deg_le S.mem mW))⟩, rfl, k.1, k.2⟩⟩) (forall_mem_insert.2 ⟨⟨S.N i • x • W⁺, rfl, by
      rw [smul_smul, smul_smul]; exact smul_le_smul_of_nonneg_right (by grw [upper, ← thin]; exact le_of_eq (by ring)) (posPart_nonneg _)⟩, fun _ => False.elim⟩)
  refine ge_of_tendsto (x := 𝓝[>] m) ((continuous_const_mul _).continuousWithinAt) (eventually_mem_nhdsWithin.mono fun M (lt : m < M) => ?_)
  have m0 := (size_nonneg ..).trans small
  have room : IsConvex ((S.fits.family.h i).1 - J • (H.1 + (4 ^ n : ℝ) • Z)) := ((fixed.add (base.const_mul (mul_pos J0 n0).le)).add
    (IsConvex.const_mul (c := S.N i - t - J * c * 4 ^ n) S.B.2 (by linarith only [t0, lower]))).congr fun _ => by dsimp; ring
  have thin (θ) (o : θ ∈ Ioc (T + 1 : ℝ)⁻¹ 1) : thinAt (S.fits.family.h i) θ E ≤ |ω θ| * M :=
    (thick θ ⟨by linarith only [o.1, tiny, mul_pos dear η0], o.2⟩).trans (mul_le_mul (le_abs_self _) lt.le m0 (abs_nonneg _))
  have short (t) (o : t ∈ Icc 0 ((T' + 1) * x * S.N i)) (g : Deg (S.fits.family.H i)) (e : g.1 = t • z) : along (S.fits.family.h i) g E ≤ M * (T + 1 : ℝ)⁻¹ := by
    have k := long i (y := (T' + 1) * x) (sub_nonneg.2 o.2) (sub_le_self _ o.1)
    rw [sub_smul, ← eZ, ← e] at k
    refine (along_le_long (E := E) (Z := g) (G := Z') (K := r * ((T' + 1) * x)) am ((smul_nonneg o.1 pz.2).trans e.ge) (e.trans_le ((smul_le_smul_of_nonneg_right o.2 pz.2).trans eZ.ge))
      ⟨k.1, k.2⟩).trans ((mul_le_mul_of_nonneg_left steady (add_pos one_pos dear).le).trans ?_)
    rw [← mul_assoc, mul_comm]; exact mul_le_mul lt.le tiny (mul_pos (add_pos one_pos dear) η0).le (m0.trans lt.le)
  replace late := late n deep (E := E) (S.fits.family.big i) am room less eA (smul_nonneg x0.le (posPart_nonneg _)) (m0.trans_lt lt) fine (small.trans lt.le) thin short
  change |S.N i ^ k.length * Scales.global k S.H E.obj.chi| ≤ _
  rw [abs_mul, abs_of_pos (a := _ ^ _) (by positivity)]
  grw [upper, mul_pow _ (4 ^ n), mul_assoc, late]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Long
