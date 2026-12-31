import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.SumOverCharts
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.CompactConvolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit Set Filter Topology NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global Boundary.Whittaker
open FormsAsCovers.Graph (graph band IsChains)
open Grand.Cusp (IsCusp Decays)
open RamanujanBound.Cusp (GA)
open RamanujanBound.Change (detPos)
open scoped ContDiff Matrix.Norms.Operator
variable {n m N j : ℕ} {P : Type} [HasField n] [NeZero n] [Divisors P] {t : AdelicVector n} {J : Set ℝ} {φ : GA (frank n) (Fld n) → ℂ}

structure AtCusp (S : Support P n) (t : AdelicVector n) (J : Set ℝ) : Prop where
  ne_zero : t ≠ 0
  units : HasUnits S.chain
  fixed (p) : (S.chain p).IsFixed
  whole (p) : Bars.Whole (S.chain p)
  sharp (p) : (S.chain p).z = 0 ∧ (S.chain p).mirror.z = 0
  cells : ∀ᶠ w in 𝓝[>] 0, Bars.OnHorocycle S w t
  lower : ∃ m : GL (Fin n) ℚ, (∀ i j, Bars.block i ≠ Bars.block j → m i j = 0) ∧
    ∀ g, -detPos g ∈ J → ∃ ε > 0, ∃ N ≠ 0, Bars.BarsLE S (𝔸.ratGL m * resGL n g) ε N

theorem AtCusp.staged {S : Support P n} (h : AtCusp S t J) (e : j + 1 = frank n) : Staged S t e J := fun K k sub => Eventually.frequently <| by
  obtain ⟨m, diag, lower⟩ := h.lower
  filter_upwards [h.cells, Bars.eventually_good h.units h.fixed diag k e, self_mem_nhdsWithin] with w cells good pos
  have leg := Leg.second h.units h.fixed pos
  refine ⟨⟨.of_apart h.units h.fixed pos fun _ => Bars.apart h.units h.fixed h.whole pos, spans_half leg.units leg.fixed pos (fun _ _ => rfl) leg.small,
    fun b => (cells _ b).imp fun _ x => ⟨x.1, 0, .zero, by simpa using x.2.2⟩⟩, fun g mem q => ?_⟩
  obtain ⟨ε, p, N, z, le⟩ := lower g (sub g mem)
  exact (good g mem t (q.trans (by ext1; simp [Pi.single_apply])) ε p N z).self_of_nhds id S rfl h.whole (isDiv_earlyHalf h.units h.fixed pos) cells le

theorem exists_cutoff (c : IsCusp φ) (d : Decays φ) (k : IsCompact J) :
    ∃ (f : GA (frank n) (Fld n) → ℂ) (r : ℝ), IsCusp f ∧ Decays f ∧ (∀ g, f g ≠ 0 → |detPos g| ≤ r) ∧ ∀ g, -detPos g ∈ J → f g = φ g := by
  obtain ⟨b, one, -, s, mem⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty (disjoint_empty _)
  obtain ⟨r, bd⟩ := IsCompact.isBounded s |>.exists_norm_le
  have le (g) : ‖b (-detPos g) * φ g‖ ≤ ‖φ g‖ := by simpa [abs_of_nonneg (mem _).1] using mul_le_of_le_one_left (norm_nonneg (φ g)) (mem (-detPos g)).2
  refine ⟨fun g => b (-detPos g) * φ g, r, ⟨by have := c.1; fun_prop, c.2.imp fun _ h g => (le g).trans (h g), fun _ _ => by rw [detPos_global_mul, c.left], fun i p l g => ?_⟩,
    fun a => (d a).imp fun _ h g => (mul_le_mul_of_nonneg_left (le g) (pow_pos (Cusp.height_pos g) a).le).trans (h g),
    fun g ne => by simpa using bd _ (subset_tsupport _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne))), fun g m => by simp [one m]⟩
  simp [RamanujanBound.Change.detPos_mul, MeasureTheory.integral_const_mul, c.cuspidal i p l g]

variable [IsPrincipalIdealRing (𝓞 (Fld n))] {Ω : Set P} {c : P → Chain n} {d : P → Chain m} {ρ : ℝ}

variable (n) in
def radius (p : 0 < ρ) : ℝ := (exists_tight n p).choose

theorem radius_pos (p : 0 < ρ) : 0 < radius n p := (exists_tight n p).choose_spec.1

theorem exists_small {τ} (K : Charts Ω c τ N) {r} (p : 0 < r) (l : K.ε ≤ r) : ∃ K : Charts Ω c τ N, max K.δ K.ε ≤ r :=
  ⟨{ K with δ := min K.δ r, pos := lt_min K.pos p, isChart h := { K.isChart h with core l := (K.isChart h).core (l.trans (min_le_left ..)) } }, max_le (min_le_right ..) l⟩

variable [NeZero N] [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))] [Divisors Ω] {S : Support Ω n} {ι : Type*} {F : Filter ι}
  [CountableInterFilter F] {ψ χ : ℝ → ℝ}

theorem far_vanishes (same : space Ω = allPlaces Ω) (K : Charts Ω c (fun p => graph (d p)) N) (pos : 0 < ρ) (small : max K.δ K.ε ≤ radius n pos) (V : IsChains d)
    (fin : ∀ p ∈ Ω, (d p).z = 0 ∨ (d p).mirror.z = 0) (trop : ∀ p ∈ Ω, Tube.Tropical (c p) (graph (d p))) (cusp : IsCusp φ) (tame : Tests.Cusp.IsTame N φ)
    (lχ : LocallyLipschitz χ) (sχ : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ ψ) (sψ : HasCompactSupport ψ) (one : ψ ≤ 1)
    (inside : ∀ s ∈ Metric.cthickening (2 * ρ) (tsupport χ), 0 < ψ s ∧ ∀ σ, ψ σ ≠ 0 → |σ - s| < Real.log 2)
    (A : Family S F) (chain : ∀ p, S.chain p = c p) (vertical : S.Vertical {strict N Ω c d ψ}) (on : AtCusp S t (tsupport χ)) :
    ∀ᶠ i in F, (A.T i).act ((A.T i).todd (strict N Ω c d ψ)) (K.net.test (A.T i) (Tests.Cusp.weight N φ (χ ·)) (strict N Ω c d ψ) (A.χ i))
      ((A.sheaf i).obj {strict N Ω c d ψ}) = 0 := by
  obtain ⟨U, tight, sub⟩ := (exists_tight n pos).choose_spec.2
  obtain ⟨j, e⟩ := Nat.exists_add_one_eq.2 (HasField.fieldRank_pos n)
  obtain ⟨f, r, cf, df, det, cut⟩ := exists_cutoff cusp tame.decays sχ
  suffices ∀ Y, Y = allPlaces Ω → ∀ (T : Atlas Y (frank n) (Flat.Label n) (frames n) (Lattices n N)) (R : T.Net),
      (∀ h, IsChart (fun p : Ω => Tube.view (c p) 1) (fun p => graph (d p)) N K.δ K.ε h.1 (T.patch h)) →
      (∀ h p, T.point h p = span N (move h.1 ((T.patch h).label p))) → T.core = K.core → (∃ H m, R.Bounded H m) → (∀ l, ∃ δ > 0, ∃ h, R.bump l = Global.bump δ h) →
      (∃ M : ℕ, ∀ x ∈ frames n, ∃ l : ℕ, l + 1 ≤ (2 * size x.1) ^ M ∧ R.bump l (span N x) = 1) →
      strict N Ω c d ψ ∈ Y.Div ∧ Y.ConvexOn {p | 0 < strict N Ω c d ψ p} (-strict N Ω c d ψ) → T.Admits (spot ⁻¹' tsupport χ) (strict N Ω c d ψ) 1 →
      R.Rapid (spot ⁻¹' tsupport χ) (Tests.Cusp.weight N φ (χ ·)) → (∀ {h p}, 0 < (T.patch h).e p → spot (T.point h p) ∈ Metric.cthickening (2 * ρ) (tsupport χ) →
        0 ≤ (T.patch h).main p ∧ band (d p) ψ = graph (d p) (spot (T.point h p)) * ψ (spot (T.point h p))) →
      res A (strict N Ω c d ψ) (fun i => R.test (A.T i) (Tests.Cusp.weight N φ (χ ·)) (strict N Ω c d ψ) (A.χ i)) = 0 from
    Germ.coe_eq.1 <| this _ same K.atlas K.net K.isChart (fun _ _ => rfl) rfl K.net_bounded K.net_bump K.exists_bumps.choose_spec.2 (strict_concave K.units V fin smooth sψ)
      (K.admits V fin trop smooth sψ one fun s m => (inside s (Metric.self_subset_cthickening _ m)).2)
      (tame.rapid K (Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp lχ) (sχ.comp_left rfl) fun _ ne => subset_tsupport _ (by simpa using ne))
      fun q m => (K.band_eq_graph_mul₂ V trop q (inside _ m).2).2
  rintro _ rfl T R chart point core ⟨H, k, bd⟩ bumps covers ⟨div, cv⟩ adm rapid eq
  have a : IsAtlas S U (fun p => graph (d p)) K.δ K.ε ρ T := ⟨by simpa only [chain] using chart, point, by rw [core]; exact id, on.units, on.fixed,
    fun p => by simp [on.sharp p], tight, fun l => sub _ (l.trans small)⟩
  refine a.vanishes R A ⟨mem_div.1 div, fun _ => le_max_right .., vertical, cv, smooth.of_le (by simp), IsCompact.cthickening sχ, fun s m => ⟨(inside s m).1, one s⟩,
    fun q m => (eq q m).imp_right fun e => by rw [strict, e, chain]⟩ (fun M _ => ?_) (fun l => ?_) covers bd lχ.continuous
    (fun _ m => Metric.closedBall_subset_cthickening m _) adm rapid cf df det (fun g => ?_) on.ne_zero (on.staged e) sχ
  · have u := hasUnits_fmirror on.units
    exact ((Flat.IsUnits.isConvex_zp₂ ⟨on.units.1, on.units.2⟩ M).add (Flat.IsUnits.isConvex_zp₂ ⟨u.1, u.2⟩ M)).congr fun p => by simp [legs, on.sharp p]
  · obtain ⟨δ, p, h, e⟩ := bumps l
    exact e ▸ continuous_bump p h
  rw [Tests.Cusp.weight, spot_lat, lat, tame.value, inv_inv, Complex.re_ofReal_mul]
  by_cases z : χ (-detPos g) = 0
  exacts [by simp [z], by rw [cut g (subset_tsupport _ z)]]

end FormsAsCovers.Boundary.FinitePlaceVanishing
