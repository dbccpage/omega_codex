import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem exp_smul_nilpotent_three (k F u v : ℂ_[p]) : exp (k • !![0, 0, u; F, 0, v; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ_[p]) = !![1, 0, k * u; k * F, 1, k * v + k ^ 2 * F * u / 2; 0, 0, 1] := by
  set N : Matrix (Fin 3) (Fin 3) ℂ_[p] := k • !![0, 0, u; F, 0, v; 0, 0, 0] with hN
  have h3 : N ^ 3 = 0 := by
    rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  rw [exp_eq_tsum ℂ_[p]]
  show ∑' n : ℕ, (n.factorial⁻¹ : ℂ_[p]) • N ^ n = _
  rw [tsum_eq_sum (s := Finset.range 3) fun n hn => by rw [pow_eq_zero_of_le (by simpa using hn) h3, smul_zero]]
  rw [hN]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ, pow_succ, Nat.factorial]
  ring
theorem unipotent_three_pow (l c c' : ℂ_[p]) (n : ℕ) : (!![1, 0, c; l, 1, c'; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ_[p]) ^ n = !![1, 0, n * c; n * l, 1, n * c' + n * (n - 1) / 2 * l * c; 0, 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
theorem entries_eq_of_unipotent_pow_eq_exp {l c c' k F u v : ℂ_[p]} {n : ℕ} (hn : n ≠ 0) (h : (!![1, 0, c; l, 1, c'; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ_[p]) ^ n = exp ((n * k) • !![0, 0, u; F, 0, v; 0, 0, 0])) :
    l = k * F ∧ c = k * u ∧ c' - l * c / 2 = k * v := by
  rw [exp_smul_nilpotent_three, unipotent_three_pow] at h
  have n0 : (n : ℂ_[p]) ≠ 0 := by exact_mod_cast hn
  have a := congrFun (congrFun h 1) 0
  have b := congrFun (congrFun h 0) 2
  have d := congrFun (congrFun h 1) 2
  simp at a b d
  have a' : l = k * F := mul_left_cancel₀ n0 (by rw [a]; ring)
  have b' : c = k * u := mul_left_cancel₀ n0 (by rw [b]; ring)
  refine ⟨a', b', mul_left_cancel₀ n0 ?_⟩
  rw [a', b'] at d ⊢
  linear_combination d
variable {X : ClosedCurveField p} {k : AnnulusChart X} {t : X.Ω} {B : Set (Qb p)} {a : Qb p}
theorem exists_pm_fixed_parameter (ht : Transcendental (Qb p) t) (h : IsNearestPoint t B k a) {W : X.ValuationRings} (m : W ∈ k.Y) (n : W ∉ k.Y0) :
    ∃ w w', IsParameterWithDlog t B W w w' ∧ W.valuation w' = W.valuation (t - X.c a) ∧ w ≠ 0 ∧ W.valuation w < 1 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s w = w := by
  have v := m.1
  have z : X.ev W (k.τ 0) = 0 := by_contra fun e => n ⟨v, m.2.1, m.2.2, e⟩
  have ne : ∀ x, t ≠ X.c x := fun x e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨x, e.symm⟩)
  have lt := (ev_eq_zero_iff_valuation_lt_one v m.2.1).1 z
  obtain ⟨ha, ⟨b, e | e⟩, -⟩ := h
  · have : W.valuation (t - X.c a) < 1 := by
      rw [e, add_sub_cancel_left, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((W.valuation_le_one_iff _).2 (c_mem_valuationSubring v b)) zero_le lt
    have q := (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 this
    refine ⟨_, _, .inl ⟨⟨v, q.1, q.2 ▸ ha⟩, rfl, rfl⟩, by rw [q.2], sub_ne_zero.2 (ne _), by rwa [q.2], fun s hs => ?_⟩
    rw [map_sub, (mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
  · have b0 : b ≠ 0 := by rintro rfl; exact ne a (by simpa using e)
    have gt : 1 < W.valuation (t - X.c a) := by
      rw [e, add_sub_cancel_left, map_div₀, valuation_c_eq_one v b0]
      exact (one_lt_div₀ (zero_lt_iff.2 (by simpa using bas_τ_ne k 0))).2 lt
    have o : t ∉ W := fun o => gt.not_ge ((W.valuation_le_one_iff _).2 (sub_mem o (c_mem_valuationSubring v a)))
    refine ⟨_, _, .inr ⟨v, o, rfl, rfl⟩, ?_, inv_ne_zero (by simpa using ne 0), Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by simpa using o)), fun s hs => ?_⟩
    · rw [Valuation.map_neg]
      conv_lhs => rw [← sub_add_cancel t (X.c a)]
      exact W.valuation.map_add_eq_of_lt_left (((W.valuation_le_one_iff _).2 (c_mem_valuationSubring v a)).trans_lt gt)
    · rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 hs).1]
theorem inertia_km_and_un_at_place (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) (hp : p ≠ 2) {J : Subgroup X.Au} (ht : Transcendental (Qb p) t) (hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W)
    {w : X.Ω} (w0 : w ≠ 0) (lt : W.valuation w < 1) (fx : ∀ s ∈ J, s w = w) :
    (∀ r : ℕ → X.Ω, r 0 = w → (∀ m, r (m + 1) ^ p = r m) → ∃ s ∈ J, ∃ x, x ≠ 0 ∧ s • W = W ∧ X.Km r s x) ∧
    ((∀ s ∈ X.PointwiseFixingSubgroup (insert w X.ConstantField₃), s • W = W → s ∈ J) → IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W w) := by
  obtain ⟨-, L, -, e, e', -⟩ := (km p X hp).2.2 t J ht hJ g
  have mem : ∀ x, (∀ s ∈ J, s x = x) → x ∈ L := fun x h => by rw [← SetLike.mem_coe, e']; exact h
  obtain ⟨⟨u, hu⟩, ⟨s, hs⟩, H⟩ := cg p X hp L t (mem t fun s h => (mem_Fx_insert_Cs_iff.1 (hJ h)).1) ht (e ▸ g) W v
  obtain ⟨u0, H1, H2⟩ := H u hu
  obtain ⟨n, hn⟩ := H1 w (mem w fx) w0
  have up : 0 < W.valuation u := zero_lt_iff.2 (by simpa using u0)
  have np : 0 < n := by rwa [hn, zpow_lt_one_iff_right_of_lt_one₀ up hu.2.1] at lt
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le np.le
  have m0 : m ≠ 0 := by omega
  obtain ⟨K, R⟩ := H2 w (mem w fx) m (by simpa using hn)
  refine ⟨fun r a b => ⟨s, e ▸ hs.1, m, by exact_mod_cast m0, hs.2.1, K s r hs a b⟩, fun h => ?_⟩
  have : m = 1 := by
    rw [← (R m0).1, Subgroup.relIndex_eq_one, e]
    exact fun s hs => ⟨h s hs.1 hs.2, hs.2⟩
  subst this
  rw [← e']
  exact ⟨mem w fx, lt, fun y a b => by rw [hn]; simpa using hu.2.2 y a b⟩
theorem un_of_valuation_eq {S : Set X.Ω} {W : X.ValuationRings} {w f : X.Ω} (h : IsUniformiserIn X S W w) (m : f ∈ S) (e : W.valuation f = W.valuation w) : IsUniformiserIn X S W f :=
  ⟨m, e ▸ h.2.1, e ▸ h.2.2⟩
theorem ext_of_eval_eq_on_Y0 (yi : NormOffFiniteFibres) (hp : p ≠ 2) (M : CompletedChartRing k) {x y : M.A} (h : ∀ W : k.Y, W.1 ∈ k.Y0 → M.e W x = M.e W y) : x = y :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (yi p X hp k M _ 0 ((Set.finite_singleton (0 : Qb p)).eventually_cofinite_notMem.mono fun z hz W e => by
    rw [map_sub, h W ⟨W.2.1, W.2.2.1, W.2.2.2, e ▸ hz⟩]; simp)))
theorem mul_left_cancel_j_of_mem_rb (ev : PlaceValuesAndConjugacy) (yi : NormOffFiniteFibres) (hp : p ≠ 2) (M : CompletedChartRing k) {f : X.Ω} (m : f ∈ k.Rb) (f0 : f ≠ 0) {x y : M.A} (h : M.j f * x = M.j f * y) : x = y :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (yi p X hp k M _ 0 ((((ev p X hp).2 _ k.tr).2.2 f f0).mono fun z hz W e => by
    have a := congrArg (M.e W) h
    have b := ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (hz W ⟨W.2.1, W.2.2.1, e⟩)).2
    rw [map_mul, map_mul, M.ej _ m] at a
    rw [map_sub, mul_left_cancel₀ (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 b) a]; simp)))
end
theorem lp_b2 : W0 → FieldOnChart → NormOffFiniteFibres → RestrictionSmallCharts → CornerRules → DivisionStatement → KummerCocyclesFixedFields → InertiaGeneration → B2 := by
  intro w0 hTH yi re hCR dv km cg p _ X hp k M t B J l c c' G a ε ⟨hρ, hJt, _, _, G0, lg, hcr⟩ hne hY _ hε hRg hz
  have ⟨ht, _, hJC, _, hmul, hcon, hun⟩ := hρ
  have hJ : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := by rw [Fx_insert_eq_inf]; exact le_inf hJt hJC
  have gm : AutomorphismCondition X (· ∈ J) := by obtain ⟨S, a, b⟩ := hcon 1 one_pos; exact ⟨S, a, fun s h => (b s h).1⟩
  have tn : ∀ x, t - X.c x ≠ 0 := fun x e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨x, (sub_eq_zero.1 e).symm⟩)
  have tf : ∀ x, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (t - X.c x) = t - X.c x := fun x s hs => by rw [map_sub, (mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
  obtain ⟨Θ, T1, T2, T3⟩ := hTH p X hp k M t B J 3 _ a hρ hJt hY hne.2.1
  obtain ⟨oj, -, cc⟩ := ((re p X hp).2.1 t B J 3 _ hρ hJt).2 k M hY ⟨a, hne.2.1⟩
  set f := (t - X.c a) * G with hf
  have f0 : f ≠ 0 := mul_ne_zero (tn a) G0
  have ff : ∀ s ∈ J, s f = f := fun s h => by rw [hf, map_mul, tf a s (hJ h), lg.1 s h]
  have ta : ∀ W ∈ k.Y0, t - X.c a ∈ W ∧ X.ev W (t - X.c a) = X.ev W t - a ∧ X.ev W t - a ≠ 0 := fun W m =>
    ⟨sub_mem (hY m).2.1 (c_mem_valuationSubring m.1 a), by rw [place_ev_sub m.1 (hY m).2.1 (c_mem_valuationSubring m.1 a), placeValue_const m.1], fun e => (hY m).2.2 (sub_eq_zero.1 e ▸ hne.1)⟩
  have ef : ∀ W ∈ k.Y0, X.ev W f = (X.ev W t - a) * X.ev W G := fun W m => by rw [hf, place_ev_mul m.1 (ta W m).1 (lg.2.1 W (hY m)), (ta W m).2.1]
  have P : ∀ W : k.Y, W.1 ∈ k.Y0 → Θ.map (M.e W) = !![0, 0, (X.ev W t - a : Qb p) * b3 t l c c' 0 W; (X.ev W f : ℂ_[p]), 0, (X.ev W t - a : Qb p) * b3 t l c c' 1 W; 0, 0, 0] := fun W m => by
    obtain ⟨b, e⟩ := ((hCR p X hp t B J W (hY m)).2 l c c').2.1 hρ
    rw [T1 W m, ef W m, coe_Qb_mul, b3, b3, e, hcr W (hY m)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have fR : f ∈ k.Rb := by
    refine ⟨fun V m s hs e => ff s (hun V (hY m) s (mem_Fx_insert_Cs_iff.2 ⟨?_, (mem_Fx_insert_Cs_iff.1 hs).2⟩) e).1, (‖Θ 1 0‖₊ : ℝ), ((w0.gm p X hp k).1 f _).2.1 ?_⟩
    · obtain ⟨b, e | e⟩ := hne.2.1 <;> rw [e] <;> simp [(mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2]
    · refine (Set.finite_singleton (0 : Qb p)).eventually_cofinite_notMem.mono fun z hz m V hV => ?_
      have y : V ∈ k.Y0 := ⟨hV.1, hV.2.1, hV.2.2 ▸ ⟨m, hz⟩⟩
      have := norm_e_le_norm M ⟨V, Y0_subset_Y y⟩ (Θ 1 0)
      have q := congrFun (congrFun (P ⟨V, Y0_subset_Y y⟩ y) 1) 0
      simp at q
      simpa [q] using this
  obtain ⟨β, γ, hΘ⟩ : ∃ β γ, Θ = !![0, 0, β; M.j f, 0, γ; 0, 0, 0] := by
    refine ⟨Θ 0 2, Θ 1 2, ?_⟩
    ext i j
    refine ext_of_eval_eq_on_Y0 yi hp M fun W m => ?_
    have q := congrFun (congrFun (P W m) i) j
    fin_cases i <;> fin_cases j <;> first | rfl | simpa [M.ej _ fR] using q
  subst hΘ
  have sf : ∀ s : k.G, s.1 ∈ J → s • M.j f = M.j f := fun s h => by rw [smul_j_eq_j_apply M s fR, ff _ h]
  have E : ∀ s : k.G, s.1 ∈ J → s • β = β ∧ M.k (l s) * β + s • γ = M.j f * M.k (c s) + γ := fun s h => by
    have q := congrFun (congrFun (T2 s h) 0) 2
    have r := congrFun (congrFun (T2 s h) 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at q r
    exact ⟨q, by rw [← r, q]⟩
  have F : ∀ W : k.Y, W.1 ∉ k.Y0 → (∀ s ∈ J, s • W.1 = W.1 → ∃ κ : ℂ_[p], l s = κ * X.ev W f ∧ c s = κ * M.e W β ∧ c' s - l s * c s / 2 = κ * M.e W γ) ∧
      (X.ev W f = 0 → M.e W β = 0 ∧ M.e W γ = 0 ∧ IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f) := fun W n => by
    obtain ⟨w, w', pm, vw, wn, wl, wf⟩ := exists_pm_fixed_parameter ht hne W.2 n
    obtain ⟨r, rfl, hr⟩ := (km p X hp).1 w
    have K : ∀ s ∈ J, ∀ x, s • W.1 = W.1 → X.Km r s x → ∀ κ : ℂ_[p], κ = zC p x * X.ev W (w' / (t - X.c a)) →
        l s = κ * X.ev W f ∧ c s = κ * M.e W β ∧ c' s - l s * c s / 2 = κ * M.e W γ := fun s h x e hx κ hκ => by
      obtain ⟨N, N0, q⟩ := T3 W r w' pm hr s h x e hx
      refine entries_eq_of_unipotent_pow_eq_exp N0 ?_
      rw [mul_assoc, ← hκ] at q
      refine q.trans ?_
      congr 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [M.ej _ fR]
    refine ⟨fun s h e => ?_, fun z => ?_⟩
    · obtain ⟨x, hx, -⟩ := ((km p X hp).2.1 r wn hr s (mem_Fx_insert_Cs_iff.2 ⟨wf s (hJ h), (mem_Fx_insert_Cs_iff.1 (hJ h)).2⟩)).1
      exact ⟨_, K s h x e hx _ rfl⟩
    · have vf : W.1.valuation f = W.1.valuation (w' * G) := by rw [hf, map_mul, map_mul, vw]
      obtain ⟨un, cz⟩ := (hRg W W.2 _ w' pm).resolve_left (not_not.2 ((ev_eq_zero_iff_valuation_lt_one W.2.1 (lg.2.2 W _ w' pm)).2 (vf ▸ (ev_eq_zero_iff_valuation_lt_one W.2.1 (mem_valuationSubring_of_mem_Rb fR W)).1 z)))
      obtain ⟨s, h, x, x0, e, hx⟩ := (inertia_km_and_un_at_place km cg hp ht hJ gm W.2.1 wn wl fun s h => wf s (hJ h)).1 r rfl hr
      obtain ⟨-, q1, q2⟩ := K s h x e hx _ rfl
      have κ0 : zC p x * (X.ev W (w' / (t - X.c a)) : ℂ_[p]) ≠ 0 := mul_ne_zero ((map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 (PadicInt.coe_ne_zero.2 x0)) (by
        rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 ((valuation_eq_one_iff_mem_and_ev_ne_zero W.2.1).1 (by rw [map_div₀, vw, div_self (by simpa using tn a)])).2)
      rw [(cz s h e).1] at q1 q2
      rw [(cz s h e).2] at q2
      exact ⟨(mul_eq_zero.1 q1.symm).resolve_left κ0, (mul_eq_zero.1 (q2.symm.trans (by simp))).resolve_left κ0, un_of_valuation_eq un ff vf⟩
  have Z : ∀ W : k.Y, X.ev W f = 0 → M.e W (ε * β) = 0 ∧ M.e W (ε * γ) = 0 ∧ IsUniformiserIn X {x | ∀ s ∈ J, s x = x} W f := fun W z => by
    by_cases m : W.1 ∈ k.Y0
    · obtain ⟨e, v⟩ := hz W m ((mul_eq_zero.1 ((ef W m).symm.trans z)).resolve_left (ta W m).2.2)
      refine ⟨by simp [e], by simp [e], un_of_valuation_eq ((inertia_km_and_un_at_place km cg hp ht hJ gm m.1 (tn _) (valuation_sub_placeValue_lt_one m.1 (hY m).2.1) fun s h => tf _ s (hJ h)).2 fun s h q => (hun W (hY m) s ?_ q).1) ff ?_⟩
      · obtain ⟨h1, h2⟩ := mem_Fx_insert_Cs_iff.1 h
        rw [map_sub, h2, sub_left_inj] at h1
        exact mem_Fx_insert_Cs_iff.2 ⟨h1, h2⟩
      · rw [hf, map_mul, v, (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).2 ⟨(ta W m).1, (ta W m).2.1 ▸ (ta W m).2.2⟩, one_mul]
    · obtain ⟨e1, e2, e3⟩ := (F W m).2 z
      exact ⟨by simp [e1], by simp [e2], e3⟩
  obtain ⟨D1, D2⟩ := dv p X hp k M J oj f fR f0 ff
  obtain ⟨g, hg⟩ := D2 (ε * β) (fun s h => by rw [smul_mul', hε s h, (E s h).1]) fun W z => ⟨(Z W z).1, (Z W z).2.2⟩
  have hk : ∀ s : k.G, s.1 ∈ J → M.j f * (ε * M.k (c s) - M.k (l s) * g) = s • (ε * γ) - ε * γ := fun s h => by
    rw [smul_mul', hε s h]
    linear_combination (M.k (l s)) * hg - ε * (E s h).2
  obtain ⟨α, hα⟩ := D1 (fun s => ε * M.k (c s) - M.k (l s) * g) (ε * γ) ⟨fun s s' h h' => by
      have : ε * M.k (c (s * s').1) - M.k (l (s * s').1) * g = s • (ε * M.k (c s') - M.k (l s') * g) + (ε * M.k (c s) - M.k (l s) * g) := by
        refine mul_left_cancel_j_of_mem_rb w0.ev yi hp M fR f0 ?_
        rw [hk _ (mul_mem h h'), mul_add, hk s h]
        conv_rhs => rw [← sf s h, ← smul_mul', hk s' h']
        rw [mul_smul, smul_sub]; ring
      simp only [this]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], fun δ hδ => by
      have hn : 0 < ‖ε‖ + ‖g‖ + 1 := by positivity
      obtain ⟨S, s1, s2, s3⟩ := cc (δ / (‖ε‖ + ‖g‖ + 1)) (by positivity)
      refine ⟨S, s1, s2, fun s h i j => ?_⟩
      have q := s3 s h 0 2
      have r := s3 s h 1 0
      simp at q r
      have : ‖ε * M.k (c s) - M.k (l s) * g‖ ≤ δ := by
        calc _ ≤ ‖ε‖ * ‖M.k (c s)‖ + ‖M.k (l s)‖ * ‖g‖ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ ‖ε‖ * (δ / (‖ε‖ + ‖g‖ + 1)) + δ / (‖ε‖ + ‖g‖ + 1) * (‖g‖ + 1) := by gcongr; linarith
          _ = δ := by field_simp; ring
      fin_cases i <;> fin_cases j <;> simp [hδ.le, this]⟩ hk
  obtain ⟨g', hg'⟩ : M.j f ∣ ε * γ := by
    have := D2 (ε * γ - M.j f * α) (fun s h => by
      rw [smul_sub, smul_mul' s (M.j f), sf s h]
      linear_combination (M.j f) * hα s h - hk s h) fun W z => ⟨by rw [map_sub, (Z W z).2.1, map_mul, M.ej _ fR, z]; simp, (Z W z).2.2⟩
    simpa using dvd_add this (dvd_mul_right (M.j f) α)
  have fin : ∀ (b g : M.A) (φ : X.ValuationRings → ℂ_[p]) (n : X.Au → ℂ_[p]), ε * b = M.j f * g → (∀ W : k.Y, W.1 ∈ k.Y0 → M.e W b = (X.ev W t - a : Qb p) * φ W) →
      (∀ W : k.Y, W.1 ∉ k.Y0 → ∀ s ∈ J, s • W.1 = W.1 → l s ≠ 0 → ∃ κ : ℂ_[p], l s = κ * X.ev W f ∧ l s * n s = κ * M.e W b) →
      ∀ W : k.Y, M.e W ε = 1 → (W.1 ∈ k.Y0 → M.e W g = φ W / X.ev W G) ∧ ∀ s ∈ J, s • W.1 = W.1 → l s ≠ 0 → M.e W g = n s := fun b g φ n h h1 h2 W e => by
    have q := congrArg (M.e W) h
    rw [map_mul, map_mul, e, one_mul, M.ej _ fR] at q
    refine ⟨fun m => ?_, fun s hs o l0 => ?_⟩
    · have : X.ev W G ≠ 0 := fun z => by simpa [e] using (hz W m z).1
      rw [h1 W m, ef W m, coe_Qb_mul, mul_assoc] at q
      rw [mul_left_cancel₀ (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 (ta W m).2.2) q, mul_div_cancel_left₀ _ (by rw [coe_Qb_eq_algebraMap]; exact (map_ne_zero _).2 this)]
    · obtain ⟨κ, k1, k2⟩ := h2 W (fun m => l0 (by simpa using congrFun (congrFun (hun W (hY m) s (hJ hs) o).2 1) 0)) s hs o l0
      refine mul_left_cancel₀ l0 ?_
      rw [k2, q, k1, mul_assoc]
  intro i hi
  fin_cases i
  · refine ⟨g, fin β g _ _ hg (fun W m => by simpa using congrFun (congrFun (P W m) 0) 2) fun W m s h o l0 => ?_⟩
    obtain ⟨κ, k1, k2, -⟩ := (F W m).1 s h o
    exact ⟨κ, k1, by rw [← k2]; simp [nv]; field_simp⟩
  · refine ⟨g', fin γ g' _ _ hg' (fun W m => by simpa using congrFun (congrFun (P W m) 1) 2) fun W m s h o l0 => ?_⟩
    obtain ⟨κ, k1, -, k2⟩ := (F W m).1 s h o
    exact ⟨κ, k1, by rw [← k2]; simp [nv]; field_simp⟩
  · exact absurd rfl hi
end ProPGrothendieck.PadicSimpsonCocycles
