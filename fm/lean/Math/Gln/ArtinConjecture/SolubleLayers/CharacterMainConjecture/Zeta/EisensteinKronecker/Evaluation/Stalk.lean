import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.MeromorphicGerms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Connection
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Lattice
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm

noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Filter Topology Z.K Matrix
open MvPowerSeries (rescale coeff)
open CechFormalProperties (Orig)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n] {d : ℕ}
  (N : ℕ) (v : Module.Basis (Fin d) ℂ (n × X.Φ → ℂ))

def ell (y : n → k) (σ : Fin d) : ℂ_[p] := ∑ a : n × X.Φ, X.Ω a.2 * X.ι (Z.K.emb X.Φ y a * v σ a)

def IsStalkSeries (y : n → k) (f : PS p d) : Prop := ∃ V θ, Orig X N V ∧ IsTheta X N y V.1 θ ∧ tay v X.ι θ = tay v X.ι V.2 * f

def Eqn (U : ChartCandidate (n × X.Φ)) (f : PS p d) : Prop := IsChart X N U ∧ ∃ θ, Orig X N (U.1, θ) ∧ tay v X.ι U.2 = tay v X.ι θ * f

def Small : Prop := ∀ ⦃y f⦄, IsStalkSeries X N v y f → Bd (ell X v y) 1 f

variable (n d) in
theorem small : ∀ᶠ c in atTop, ∀ {N} {v : Module.Basis (Fin d) ℂ _} {y : n → k}, IsFrame X N v c y → Small X N v := by
  obtain ⟨c₀, H⟩ := conn X n
  filter_upwards [eventually_ge_atTop (c₀ + 1)] with c le N v _ fr y f h L l
  induction l generalizing f with
  | zero =>
    obtain ⟨V, θ, o, t, e⟩ := h
    replace e := congrArg (‖MvPowerSeries.constantCoeff ·‖) e
    simp [o.2] at e
    simpa [normalisedValue, e] using t.le 0 ⟨0, map_zero _⟩
  | succ σ L _ ih =>
    obtain ⟨V, θ, o, t, e⟩ := id h
    obtain ⟨x, near⟩ : ∃ x, dist ((p : ℂ_[p])⁻¹ * ell X v y σ) (X.ι x) < 1 :=
      X.j.surjective.exists.1 (UniformSpace.Completion.denseRange_coe.exists_dist_lt _ one_pos)
    rw [dist_eq_norm'] at near
    have := ih (f := (p : ℂ_[p])⁻¹ • pd σ f - X.ι x • f) ⟨_, _, CechFormalProperties.orig_mul o o, H N y ((p : ℂ)⁻¹ • v σ) x (fun a => ?_)
      (by simpa [ell, Finset.mul_sum, mul_left_comm] using near.le) V θ o.1 o.2 t, ?_⟩
    · refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le₄ this ((norm_mul_le_of_le near.le (ih h)).trans_eq (one_mul 1)))
      simp [TwistedPartialDeriv]; ring
    · refine le_trans ?_ (fr.small σ a)
      grw [← le]
      · apply le_of_eq; simp [CechFormalProperties.norm_p]; ring
      · exact_mod_cast hp.out.one_le
    have a := t.analytic 0
    have b := o.1.analytic 0
    let C (z : ℂ) : AnalyticAtZeroSubring (n × X.Φ → ℂ) := ⟨fun _ => z, analyticAt_const⟩
    refine (congrArg (tay v X.ι) ?_).trans (?_ : taylorRingHom₂ v X.ι (C (p : ℂ)⁻¹ * (⟨_, analyticAt_directionalDeriv a (v σ)⟩ * ⟨_, b⟩ - ⟨_, a⟩ * ⟨_, analyticAt_directionalDeriv b (v σ)⟩) -
      C x * (⟨_, a⟩ * ⟨_, b⟩)) = _)
    · ext z; show _ = (p : ℂ)⁻¹ * (fderiv ℂ θ z (v σ) * V.2 z - θ z * fderiv ℂ V.2 z (v σ)) - x * (θ z * V.2 z); simp; ring
    simp only [map_sub, _root_.map_mul]
    simp only [show ∀ F, taylorRingHom₂ v X.ι F = tay v X.ι F.1 from fun _ => rfl, C, tay_const, ← partialDeriv_taylor a, ← partialDeriv_taylor b, e, partialDeriv_mul₂, tay_mul b b,
      MvPowerSeries.smul_eq_C_mul, map_inv₀, map_natCast]
    ring

variable {X N v} {y : n → k} {U V : ChartCandidate (n × X.Φ)} {f : PS p d} {F : Fn (n × X.Φ)} {g : GL n k} {x : Fin d → ℂ}

theorem orig_unit (h : Orig X N V) : IsUnit (tay v X.ι V.2) :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (tay_zero.trans_ne (ne_of_one h.2)).isUnit

theorem Eqn.mem (h : Eqn X N v U f) (s : Small X N v) : f ∈ ExponentialSeriesSpace 0 := by
  obtain ⟨c, θ, o, e⟩ := h
  rw [show 0 = ell X v 0 by ext; simp [ell]]; exact ⟨1, s ⟨_, _, o, c.1, e⟩⟩

theorem Eqn.pull (h : Eqn X N v U f) (t : Tendsto (g.val *ᵥ ·) (tower X n N) (tower X n N)) (e : ∀ σ, (X.gl g).val *ᵥ v σ = x σ • v σ) :
    Eqn X N v (U.pull (X.gl g)) (rescale (fun σ => X.ι (x σ)) f) := by
  obtain ⟨c, θ, o, q⟩ := h
  refine ⟨CechFormalProperties.chart_pull t c, fun z => θ ((X.gl g).val *ᵥ z), CechFormalProperties.orig_pull (U := (U.1, θ)) t o, (tay_pull e (c.analytic 0)).trans ?_⟩
  rw [tay_pull e (o.1.analytic 0), q, _root_.map_mul]

theorem laurent_of_mem_stalk {I : Type} {U : I → ChartCandidate (n × X.Φ)} {f : I → PS p d} (h : ∀ i, Eqn X N v (U i) (f i)) (s : List I)
    (hF : F ∈ stalk X N y (s.map U)) : F ∈ MeromorphicGerms v X.ι ∧ ∃ m, Pol {f | IsStalkSeries X N v y f} f s (laurentExpansion₂ v X.ι F) m := by
  have ch (s : List I) : ∀ V ∈ s.map U, IsChart X N V := List.forall_mem_map.2 fun i _ => (h i).1
  obtain ⟨V, c, u, hF⟩ := (mem_stalk (ch s)).1 hF
  have all := List.forall_mem_cons.2 ⟨c, ch s⟩
  obtain ⟨m, θ, t, rfl⟩ := (mem_sec all).1 hF
  have (s : List I) : ∃ W, Orig X N W ∧ W.1 = ((V :: s.map U).map Prod.fst).sum ∧
      tay v X.ι V.2 * tay v X.ι (den (s.map U)) = tay v X.ι W.2 * (s.map f).prod := by
    induction s with
    | nil => exact ⟨V, ⟨c, u⟩, by simp [tay_nil]⟩
    | cons i s ih =>
      obtain ⟨W, o, a, b⟩ := ih
      obtain ⟨-, θ, o', e⟩ := h i
      refine ⟨_, CechFormalProperties.orig_mul o' o, by simp [a, add_left_comm], ?_⟩
      rw [List.map_cons, tay_den fun _ m => CechFormalProperties.ok_of_isChart (ch (i :: s) _ m), mul_left_comm, b, e, tay_mul (o'.1.analytic 0) (o.1.analytic 0)]
      exact mul_mul_mul_comm ..
  obtain ⟨W, o, a, b⟩ := this s
  have (m : ℕ) : ∃ Z, Orig X N Z ∧ Z.1 = m • W.1 + W.1 ∧ tay v X.ι Z.2 = tay v X.ι W.2 ^ (m + 1) :=
    m.rec ⟨W, o, by simp⟩ fun m ⟨Z, z, a, b⟩ => ⟨_, CechFormalProperties.orig_mul z o, by rw [a, succ_nsmul], by
      rw [tay_mul (z.1.analytic 0) (o.1.analytic 0), b, ← pow_succ]⟩
  obtain ⟨Z, z, a', b'⟩ := this m
  obtain ⟨w, q⟩ : _ ∣ tay v X.ι θ := ((orig_unit (v := v) o).pow m).dvd
  refine (taylor_pow_mul_laurent_div_pow (t.analytic 0) (CechFormalProperties.ok_den_of_forall fun _ m => CechFormalProperties.ok_of_isChart (all _ m)) m).imp_right fun e =>
    ⟨m, w, ⟨Z, θ * W.2, z, a' ▸ CechFormalProperties.theta_mul (a ▸ t) o.1.1, by rw [tay_mul (t.analytic 0) (o.1.analytic 0), b', q]; ring⟩, ?_⟩
  rw [tay_den fun _ m => CechFormalProperties.ok_of_isChart (all _ m), b, q, _root_.map_mul, _root_.map_mul, mul_pow, mul_assoc, map_pow] at e
  exact (((orig_unit o).map up).pow m).mul_left_cancel e

theorem stalk_nil (hF : F ∈ stalk X N y []) : ∃ G, AnalyticAt ℂ G 0 ∧ F = .ofFun G := by
  obtain ⟨V, c, u, hF⟩ := (mem_stalk (by simp)).1 hF
  obtain ⟨m, θ, t, rfl⟩ := (mem_sec (List.forall_mem_singleton.2 c)).1 hF
  exact ⟨_, (t.analytic 0).div ((c.analytic 0).pow m) (pow_ne_zero m ((map_ne_zero X.ι).1 (ne_of_one u))), by simp [EisensteinKronecker.den]⟩

theorem Small.prim (s : Small X N v) (u : ∀ σ, ‖ell X v y σ‖ = 1) {G} (h : AnalyticAt ℂ G 0) (m : .ofFun G ∈ stalk X N y []) :
    Bd (ell X v y) 1 (tay v X.ι G) ∧ Lim (fun m => tc m (tay v X.ι G)) (prim v X.ι (.ofFun G)) := by
  obtain ⟨-, _, f, st, e⟩ := laurent_of_mem_stalk (v := v) (U := Empty.elim) (f := Empty.elim) nofun [] m
  obtain rfl : tay v X.ι G = f := up_inj (by simpa [(laurent_germ_of_analyticAt h).2] using e)
  obtain ⟨P, l⟩ := (s st).exists_lim u 0
  simp only [add_zero] at l
  exact ⟨s st, by rwa [prim_eq h (P := P) (by rwa [lam_coe h])]⟩

theorem hasLog {z : ℂ} (h : ‖X.ι z‖ = 1) : HasLog (X.ι z) (P.padicLogarithm (X.ι z)) :=
  tendsto_nhds_limUnder ⟨_, (((AddMonoidHomClass.isometry_of_norm P.toPadicComplex₂ P.norm_toCp_eq).continuous.tendsto _).comp
    (P.tendsto_padicLogarithm ((P.norm_toCp_eq (X.j z)).symm.trans h))).congr fun j => by
      simp only [Function.comp, map_div₀, map_sub, map_pow, _root_.map_one, map_natCast]; rfl⟩

theorem eig_unit (a : IsAut X g) {σ} {x : ℂ} (e : (X.gl g).val *ᵥ v σ = x • v σ) : ‖X.ι x‖ = 1 ∧ (X.gl g⁻¹).val *ᵥ v σ = x⁻¹ • v σ := by
  have le {g} (a : IsAut X g) {x : ℂ} (e : (X.gl g).val *ᵥ v σ = x • v σ) : ‖X.ι x‖ ≤ 1 := by
    obtain ⟨j, ne⟩ := Function.ne_iff.1 (v.ne_zero σ)
    obtain ⟨i, m⟩ := @Finite.exists_max _ _ _ ⟨j⟩ _ fun i => ‖X.ι (v σ i)‖
    rw [← mul_le_iff_le_one_left (lt_of_lt_of_le (by simpa using ne) (m j)), ← norm_mul, ← _root_.map_mul,
      show x * v σ i = ∑ j, (X.gl g).val i j * v σ j from (congrFun e i).symm, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
    rw [CechFormalProperties.gl_apply, _root_.map_mul]
    refine (norm_mul_le_of_le ?_ (m j)).trans_eq (one_mul _)
    split_ifs
    exacts [by simpa [Z.K.emb] using (a i.1).1 (j.1, i.2), by simp]
  have q : x • (X.gl g⁻¹).val *ᵥ v σ = v σ := by rw [← mulVec_smul, ← e, mulVec_mulVec, map_inv, Units.inv_mul, one_mulVec]
  have x0 : x ≠ 0 := left_ne_zero_of_smul (q.trans_ne (v.ne_zero σ))
  rw [← eq_inv_smul_iff₀ x0] at q
  exact ⟨(le a e).antisymm ((inv_le_one₀ (by simpa)).1 (by simpa using le (CechFormalProperties.aut_inv a) q)), q⟩

variable (N v) in
theorem exists_param (j : Fin d) : ∃ U f c, Eqn X N v U f ∧ U ∈ missing X n N 1 ∧
    ∀ m : Fin d →₀ ℕ, m.degree < 2 → c * coeff m f = coeff m (.X j : PS p d) := by
  have lv := CechLocalCohomology.isLevel_lat (X := X) (n := n) (a := ((p : k) ^ N)⁻¹) (by simp [hp.out.ne_zero])
  set L := CechLocalCohomology.lat X n ((p : k) ^ N)⁻¹
  have mem : ∀ᶠ x in tower X n N, Z.K.emb X.Φ x ∈ L :=
    mem_iInf_of_mem ((p : k) ^ N)⁻¹ (mem_iInf_of_mem (by simp [CechFormalProperties.norm_p]) fun x h => CechLocalCohomology.mem_lat.2 h)
  obtain ⟨H, hH⟩ := X.exists_pol lv.lat lv.tors
  obtain ⟨c, e, hc⟩ := X.exists_unit_two lv.tors (hH.nsmul two_ne_zero) {0}
  obtain ⟨θ, t, z, dθ⟩ := hH.tangent 0 (LinearMap.toContinuousLinearMap (v.coord j))
  rw [show 4 • H = c.H by rw [e, smul_smul]; rfl] at t
  have chart {θ} (h : IsInt X.ι L c.H θ) (u : ∃ x ∈ X.M n, ‖X.ι (normalisedValue c.H θ x)‖ = 1) : IsChart X N (c.H, θ) :=
    ⟨⟨h.mem.1, mem.mono fun a m => by rw [CechFormalProperties.chr_zero, one_smul]; exact h.mem.2 _ m, lv.tors ▸ h.le⟩, c.pol.pos,
      ⟨_, mem, fun a ha b hb => c.pol.even _ ha _ hb⟩, u⟩
  have h0 := (hc 0 (by simp)).2
  have o : Orig X N (c.H, c.θ) := ⟨chart c.int ⟨_, ⟨0, rfl⟩, h0⟩, by simpa [normalisedValue] using h0⟩
  have two {x} : (∃ e : ℕ, 2 ^ e • x ∈ L) → x ∈ X.M n := fun ⟨e, m⟩ => lv.tors.le ⟨_, by simp, m⟩
  obtain ⟨x, mx, max⟩ := X.exists_max lv.tors c.pol t
  have ne : normalisedValue c.H θ x ≠ 0 := fun z => by
    obtain ⟨r, x, b, h, -, e⟩ := X.exists_basis lv.tors c.pol
    obtain rfl : θ = 0 := (e θ t).trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left (by simpa [z] using max _ (two (h i).1)) _)
    simpa using DFunLike.congr_fun dθ (v j)
  have ch := chart (θ := (normalisedValue c.H θ x)⁻¹ • θ) ⟨Submodule.smul_mem _ _ t, fun y m => by
    simpa [normalisedValue_smul] using inv_mul_le_one_of_le₀ (max y (lv.tors.le m)) (norm_nonneg _)⟩ ⟨x, two mx, by simp [normalisedValue_smul, ne]⟩
  obtain ⟨f, q⟩ : tay v X.ι c.θ ∣ tay v X.ι ((normalisedValue c.H θ x)⁻¹ • θ) := (orig_unit o).dvd
  have c0 : c.θ 0 ≠ 0 := (map_ne_zero X.ι).1 (ne_of_one o.2)
  have f0 : f.constantCoeff = 0 := by simpa [z, c0] using congrArg MvPowerSeries.constantCoeff q
  refine ⟨_, f, X.ι (normalisedValue c.H θ x) * X.ι (c.θ 0), ⟨ch, _, o, q⟩, ⟨ch, fun y h => mul_eq_zero_of_right _ ?_⟩, fun m => ?_⟩
  · simpa [z] using theta_add_period t (CechLocalCohomology.mem_lat (x := y) |>.2 fun i => by simpa using (h i).mul ((isIntegral_natCast p).pow N)) 0
  refine ind_succ (by simp [f0]) (fun m σ _ l => ?_) m
  obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff _).1 (by rw [map_add, Finsupp.degree_single] at l; omega)
  have := congrArg (fun f => (pd σ f).constantCoeff) q
  simp only [partialDeriv_taylor (ch.analytic 0), tay_zero, partialDeriv_mul₂, map_add, _root_.map_mul, f0, mul_zero, zero_add] at this
  rw [mul_assoc, show coeff (0 + .single σ 1) f = (pd σ f).constantCoeff by simpa using (coeff_partialDeriv (f := f) 0 σ).symm, ← this, dd,
    fderiv_const_smul (t.1 0).differentiableAt, dθ, zero_add, MvPowerSeries.coeff_index_single_X]
  split_ifs with e <;> simp [e, ne]

theorem Small.exists_charts (s : Small X N v) {S : ChartCandidate (n × X.Φ) → Prop} (h : ∀ᶠ U in chartsAvoidingLatticeFilter X n N, S U) : ∃ (U : Fin d → _) (f : Fin d → _),
    (∀ j, S (U j)) ∧ (∀ j, Eqn X N v (U j) (f j)) ∧
    ∀ (m : ℕ) σ, ∃ (r : ℕ) (a : Fin d → PS p d), (∀ j, a j ∈ ExponentialSeriesSpace 0) ∧ ∑ j, a j * f j ^ m = MvPowerSeries.X σ ^ r := by
  choose U f c e z lin using exists_param N v
  obtain ⟨D, D0, h⟩ := CechFormalProperties.chartsAvoidingLatticeFilter_basis.eventually_iff.1 h
  obtain ⟨j, rad, le⟩ := ((fact_zero.eventually (eventually_radical (fun j => (e j).mem s) c lin)).and (eventually_ge_atTop D)).exists
  let g : GL n k := Units.map (Matrix.scalar n).toMonoidHom (.mk0 (j.factorial : k) (by simp [j.factorial_ne_zero]))
  have hg (z) : (X.gl g).val *ᵥ z = (j.factorial : ℂ) • z := by
    rw [show (X.gl g).val = j.factorial from map_natCast ((blockDiagonalRingHom n X.Φ ℂ).comp (RingHom.pi fun σ : X.Φ => σ.1.mapMatrix)) _]
    exact natCast_mulVec _ _
  have e (i) := (e i).pull (g := g) (x := fun _ => j.factorial) (CechFormalProperties.tendsto_tower fun a b σ _ => mul_le_of_le_one_left (by positivity) (by
    change ‖X.ι (σ (if a = b then (j.factorial : k) else 0))‖ ≤ _
    split_ifs <;> simp [IsUltrametricDist.norm_natCast_le_one])) fun _ => hg _
  simp only [map_natCast] at e
  refine ⟨_, _, fun i => h ⟨(e i).1, fun x m => ?_⟩, e, rad (by simp [j.factorial_ne_zero])⟩
  obtain ⟨w, q⟩ := Nat.dvd_factorial D0.bot_lt le
  simp only [ChartCandidate.pull]
  rw [hg, Nat.cast_smul_eq_nsmul, ← map_nsmul]
  exact (z i).2 _ fun a => by simpa [q, mul_right_comm] using (m a).mul (isIntegral_natCast w)

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
