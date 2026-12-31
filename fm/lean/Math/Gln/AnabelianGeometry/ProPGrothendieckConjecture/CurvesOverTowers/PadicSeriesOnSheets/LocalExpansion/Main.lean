import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.SplittingOverDisc
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CriticalValue.SeriesInversion

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric NormedSpace
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t b b' : X.Ω} {V U W : X.ValuationRings} {ρ σ a : Qb p} {A A₁ : CurveWithCusps X} {e : X.Au → ℤ_[p]} {φ : ℕ → ℂ_[p]} {R S : ℝ} {x z : ℂ_[p]}
def lfK (φ : ℕ → ℂ_[p]) (x : ℂ_[p]) (n : ℕ) : ℂ_[p] := if n = 0 then 0 else raK φ x n
theorem series_recentred_eq_sub (h : CurvesOverTowers.Bd φ R) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) : ser (lfK φ x) z = ser φ (x + z) - ser φ x := by
  have := (hasSum_taylorCoeff_mul_pow h hx hz).1.update 0 0
  rw [zero_sub, pow_zero, mul_one, show raK φ x 0 = ser φ x from tsum_congr fun k => by simp, neg_add_eq_sub] at this
  refine HasSum.tsum_eq (this.congr_fun fun n => ?_)
  by_cases o : n = 0 <;> simp [lfK, o]
theorem dv_lfK_zero_eq_dv_add (h : CurvesOverTowers.Bd φ R) (r0 : 0 < R) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) : dv (lfK φ x) z 0 = dv φ (x + z) 0 :=
  HasSum.tsum_eq ((hasSum_derivCoeff_mul_pow h r0 hx hz).congr_fun fun n => by rw [dv_eq_raK_mul_succ]; simp [lfK, mul_comm])
theorem simpleZero_recentred (h : CurvesOverTowers.Bd φ R) (h' : CurvesOverTowers.Bd (lfK φ x) S) (s0 : 0 < S) (l : S ≤ R) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ S) (z0 : z ≠ 0) (s : IsSimpleZeroOfDlogForm 0 φ (x + z)) : IsSimpleZeroOfDlogForm 0 (lfK φ x) z := by
  have r0 := s0.trans_le l
  have E : ∀ u, ‖u‖ ≤ S → ser (th (lfK φ x)) u * (x + u) = u * ser (th φ) (x + u) := fun u n => by
    rw [series_theta_eq_mul_derivCoeff h' n, series_theta_eq_mul_derivCoeff h (norm_add_le_of_norm_le_ultrametric₂ hx (n.trans l)), dv_lfK_zero_eq_dv_add h r0 hx (n.trans l)]; ring
  have s1 : ser (th φ) (x + z) = 0 := by simpa using s.2.1
  have s2 : ser (th (lfK φ x)) z = 0 := (mul_eq_zero.1 ((E z hz).trans (by rw [s1, mul_zero]))).resolve_right s.1
  obtain ⟨D, d1, d2, -⟩ := exists_hasDerivAt_ser_euler r0 h (norm_add_le_of_norm_le_ultrametric₂ hx (hz.trans l))
  obtain ⟨D', d3, d4, -⟩ := exists_hasDerivAt_ser_euler s0 h' hz
  have := (d3.mul ((hasDerivAt_id z).const_add x)).unique (((hasDerivAt_id z).mul (d1.comp_const_add x z)).congr_of_eventuallyEq
    (eventually_of_mem ((IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) s0.ne').mem_nhds (by simpa using hz)) fun u n => E u (by simpa using n)))
  simp only [s1, s2, id, mul_zero, zero_mul, add_zero, zero_add] at this
  exact ⟨z0, by simp [s2], d4 ▸ mul_ne_zero z0 fun o => s.2.2 (by rw [← d2, (mul_eq_zero.1 (by simpa [o] using this.symm : z * D = 0)).resolve_left z0, mul_zero])⟩
theorem localExpansion_zero_of_sheet (h : A.IsDiscSheet₂ t V ρ b) : A.Lo t V ρ b 0 0 0 := ⟨⟨rfl, fun _ => by simp⟩, h, l2_h0 (pure_le_nhds 0), fun m => ⟨1, 1, by simp [l1_ap], placeValue_one h.2.2.2.1.2.1.1.1, fun s _ => by simp [l1_ap],
  fun W w => ⟨one_mem _, by simp [placeValue_one w.1.1, ser, PadicComplex.coe_eq]⟩⟩⟩
theorem localExpansion_indicator_at_new_centre (p2 : p ≠ 2) (h : A.Lo t V ρ b e 0 φ) (k : A.IsCoveringWithSameCusps A₁) (sh : A₁.IsDiscSheet₂ (t - X.c a) U σ b') (i : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) U σ b' ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) (n : p * ‖σ‖ ≤ ‖ρ‖) :
    ‖(a : ℂ_[p])‖ ≤ ‖ρ‖ ∧ A₁.Lo (t - X.c a) U σ b' (Set.indicator A₁.J e) 0 (lfK φ a) := by
  have E := ex_holds₂ p ℂ_[p] p2 norm_one.le
  have u := i sh.2.2.2.1.2.1
  have ea : X.ev U t = a := sub_eq_zero.1 ((ev_sub_const u.1.1 u.1.2.1).symm.trans sh.2.2.1)
  have na : ‖(a : ℂ_[p])‖ ≤ ‖ρ‖ := ea ▸ norm_ev_le_of_mem_sheet h.2.1 u
  refine ⟨na, ⟨rfl, fun j => ?_⟩, sh, hom_indicator_of_le h.2.2.1 k, fun m => ?_⟩
  · have q : ‖(σ : ℂ_[p]) / p‖ = p * ‖σ‖ := by rw [norm_div, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄, PadicComplex.coe_eq, norm_algebraMap', div_inv_eq_mul, mul_comm]
    have := (hasSum_taylorCoeff_mul_pow h.1 na (q.trans_le n)).2 j
    rw [norm_mul, norm_pow, q] at this
    unfold lfK; split_ifs; exacts [by simp, this]
  obtain ⟨y, f, q, -, ei, u'⟩ := h.2.2.2 m
  have s W w := norm_ser_le_inv_of_bound h.1 (norm_ev_le_of_mem_sheet (W := W) h.2.1 w)
  have a' W w := l2_ne p2 (s W w) (u' W w).2
  have f0 : X.ev U f ≠ 0 := fun z => by simpa [z] using (a' U u).2.1
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (X.ev U f)⁻¹ (NeZero.pos (p ^ m))
  refine ⟨X.c d * y, X.c (X.ev U f)⁻¹ * f, by rw [mul_pow, ← map_pow, hd, q]; simp [l1_ap], by rw [place_ev_c_mul u.1.1 _ (u' U u).1, inv_mul_cancel₀ f0], fun g j => ?_, fun W w => ⟨mul_mem (c_mem_valuationSubring w.1.1 _) (u' W (i w)).1, ?_⟩⟩
  · rw [map_mul, mem_Fx_Cs_iff.1 ((l1_cs A₁).1 j), ei g (k.1.1 j), Set.indicator_of_mem j, mul_left_comm]
  have w' := i w
  have nt := norm_ev_le_of_mem_sheet h.2.1 w'
  beta_reduce
  rw [place_ev_c_mul w.1.1 _ (u' W w').1, ev_sub_const w.1.1 w'.1.2.1, coe_Qb_eq_algebraMap (_ - _), map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap, series_recentred_eq_sub h.1 na (ultrametric_norm_sub_le₂ nt na), add_sub_cancel, ← ea, ← le_div_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos p)) _), one_div, ← inv_pow]
  have x := (E.1 _ _ (ultrametric_norm_sub_le₂ (s W w') (s U u)) (s U u)).2.2 (.all _ _)
  have n1 := norm_exp_eq_one_of_norm_le_inv_p p2 (ultrametric_norm_sub_le₂ (s W w') (s U u))
  rw [sub_add_cancel] at x
  have f1 : ((X.ev U f : Qb p) : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.1 ((a' U u).2.1.trans_ne one_ne_zero)
  rw [← one_mul ‖_‖, ← (a' U u).2.1, ← norm_mul, mul_sub, coe_Qb_eq_algebraMap (_ * _), map_mul, map_inv₀, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap, mul_inv_cancel_left₀ f1]
  have := ultrametric_norm_sub_le₂ (a' W w').1 ((norm_mul_le_of_norm_le_one n1.le).trans (a' U u).1)
  refine (congrArg norm ?_).trans_le this
  linear_combination x
theorem simpleZero_of_smul {c : ℂ_[p]} (c0 : c ≠ 0) (h : IsSimpleZeroOfDlogForm 0 (c • φ) z) : IsSimpleZeroOfDlogForm 0 φ z := by
  have t (φ : ℕ → ℂ_[p]) : th (c • φ) = c • th φ := funext fun k => mul_left_comm _ _ _
  have s (φ : ℕ → ℂ_[p]) : ser (c • φ) z = c * ser φ z := (tsum_congr fun k => mul_assoc _ _ _).trans tsum_mul_left
  simpa [IsSimpleZeroOfDlogForm, t, s, c0] using h
theorem exists_simpleZeros_liesOverPoint_inequivalent (p2 : p ≠ 2) {d : SheetWithZero 2 X} (h : IsSimpleZeroOffCusps A e d) (k : A.IsCoveringWithSameCusps A₁) {j : ℕ} {e₁} (h1 : A₁.IsPadicClass p e₁) (q : Set.indicator A₁.J e = p ^ j • e₁) {ι : Type} [Fintype ι] {s : ι → X.Au} (R : IsCosetRepresentativeSystem₂ A.J A₁.J s) :
    ∃ d₁ : ι → SheetWithZero 2 X, ∀ i, IsSimpleZeroOffCusps A₁ e₁ (d₁ i) ∧ LiesOverPoint₃ A d (d₁ i) ∧ (d₁ i).P ⊆ d.P ∧ ∀ i', ∀ g ∈ A₁.J, ∀ W ∈ (d₁ i).P, g • W ∈ (d₁ i').P → i = i' := by
  obtain ⟨η, hη⟩ := (kummerExponentsExist_holds p p2 2).1
  obtain ⟨-, -, lo, -, nz, sz⟩ := h.1 η hη
  rw [h.2.1] at lo sz
  have c := h.2.2.2.1
  have sh := lo.2.1
  have ⟨ht, hJ, v0, sh', _⟩ := sh
  have le := l1_le hJ
  have le1 := k.1.1.trans le
  obtain ⟨a₀, r, U, r0, r1, r2, u, eu, H⟩ := exists_disc_covering_splits p2 sh c k nz (fun i => (s i)⁻¹) fun i => inv_mem (R.1 i)
  choose β hβ using H
  have p1 := one_lt_prime_real₃ (p := p)
  have σ0 : (p : Qb p) ^ 2 * r ≠ 0 := mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) r0
  have s0 := norm_pos_iff.2 σ0
  have s2 : p * ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := by
    rw [norm_mul, norm_pow, norm_prime_padicAlgClosure, sq, mul_assoc, mul_inv_cancel_left₀ (by positivity)]; exact mul_le_of_le_one_left (norm_nonneg _) inv_prime_lt_one_real.le
  have s1 : ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := le_trans (by nlinarith) s2
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (d.z - ((p ^ 2 * r : Qb p) : ℂ_[p])) s0
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have ns : ‖((p ^ 2 * r : Qb p) : ℂ_[p])‖ = ‖(p : Qb p) ^ 2 * r‖ := UniformSpace.Completion.norm_coe _
  have z0 : d.z - a ≠ 0 := fun o => by rw [o, zero_sub, norm_neg, ns] at ha; exact ha.false
  have z1 : ‖d.z - a‖ ≤ ‖(p : Qb p) ^ 2 * r‖ := sub_add_cancel (d.z - a) _ ▸ norm_add_le_of_norm_le_ultrametric₂ ha.le ns.le
  have aa : ‖a - a₀‖ ≤ ‖r‖ := by
    rw [← norm_algebraMap' ℂ_[p], map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap]; simpa using ultrametric_norm_sub_le₂ r2 (z1.trans s1)
  have u1 i := smul_mem_sheetPlaces sh' le (inv_mem (R.1 i)) u
  have u2 i : X.ev ((s i)⁻¹ • U) (d.τ 1) = a₀ := (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {a₀}) (le (inv_mem (R.1 i))) ⟨u.1.1, u.1.2.1, eu⟩).2.2
  have Q i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) ((s i)⁻¹ • U) r (β i)) : W ∈ d.P := (((Sh_recenter sh' (u1 i) r0 r1).2 W).1 (l2_sub p2 ht (Sh_recenter sh' (u1 i) r0 r1).1 (hβ i) k.1.1 w)).1
  choose V v1 v2 using fun i => ((hβ i).2.2.2.1 a (by rwa [u2, mem_closedBall_iff_norm])).2.1
  have S i := Sh_recenter (hβ i) (v1 i) r0 le_rfl
  have Q1 i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) (V i) r (β i)) := (((S i).2 W).1 (sheetPlaces_sub_const (v1 i).1.1 (v1 i).1.2.1 ▸ w)).1
  have al i : A₁.AllClassesExpandOnSheet (d.τ 1 - X.c a) (V i) (p ^ 2 * r) (β i) := allClassesExpand_of_sheet p2 ⟨transcendental_sub_const ht, fun g m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (le1 m))).1, by rw [ev_sub_const (v1 i).1.1 (v1 i).1.2.1, v2, sub_self], Sh_sub_c (S i).1 a,
    fun W w o => (not_mem_C_of_mem_Sp sh c (Q i W (Q1 i W w)) (k.2 ▸ o)).elim⟩
  have Q2 i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) (V i) (p ^ 2 * r) (β i)) := Q1 i W ((Sh_and_Sp_subset_of_norm_le (Sh_sub_c (S i).1 a) σ0 s1).2 w)
  have : ∀ i, ∃ φ, A₁.Lo (d.τ 1 - X.c a) (V i) (p ^ 2 * r) (β i) e₁ 0 φ ∧ IsSimpleZeroOfDlogForm 0 φ (d.z - a) := fun i => by
    obtain ⟨c', φ, o⟩ := (al i).2 e₁ h1
    obtain ⟨na, l⟩ := localExpansion_indicator_at_new_centre p2 lo k (al i).1 (fun W w => Q i W (Q2 i W w)) (s2.trans r1)
    have o' := l2_add p2 (localExpansion_zero_of_sheet (al i).1) o ((p ^ j : ℕ) : ℤ_[p])
    rw [zero_add, zero_add, zero_add, Nat.cast_smul_eq_nsmul, ← q] at o'
    obtain ⟨x1, x2⟩ := localForm_unique p2 l o'
    have n0 : p ^ j ≠ 0 := NeZero.ne _
    obtain rfl := (mul_eq_zero.1 x1.symm).resolve_left (Nat.cast_ne_zero.2 n0)
    exact ⟨φ, o, simpleZero_of_smul (by rw [map_natCast]; exact Nat.cast_ne_zero.2 n0) (x2 ▸ simpleZero_recentred lo.1 l.1 s0 (s1.trans r1) na z1 z0 (by rwa [add_sub_cancel]))⟩
  choose φ lo1 sz1 using this
  obtain ⟨τ, t1, t0, t2⟩ := exists_compatible_roots_all_orders (d.τ 1 - X.c a)
  refine ⟨fun i => ⟨τ, β i, V i, p ^ 2 * r, 0, 0, φ i, d.z - a⟩, fun i => ?_⟩
  simp only [IsSimpleZeroOffCusps, IsZeroSheetForClasses, LiesOverPoint₃, SheetWithZero.P, t1]
  refine ⟨⟨fun η _ => ⟨t2, t0, lo1 i, ⟨(al i).1, l2_h0 (pure_le_nhds 0), fun m => ⟨1, 1, by simp [l1_ap], placeValue_one (v1 i).1.1, fun s _ => by simp [l1_ap],
    fun W w => ⟨one_mem _, by simp [placeValue_one w.1.1]⟩⟩⟩, z1, sz1 i⟩, trivial, trivial, k.2 ▸ not_mem_C_of_mem_Sp sh c (Q i _ (v1 i)), al i⟩,
    ⟨1, one_mem _, a, rfl, by rw [one_smul]; exact fun W w => Q i W (Q2 i W w), sub_add_cancel _ _⟩, fun W w => Q i W (Q2 i W w), fun i' g m W w w' => ?_⟩
  have x := smul_mem_sheetPlaces (hβ i) le1 m (Q2 i W w)
  have x' := Q2 i' _ w'
  have y := Sh_recenter (hβ i) x r0 le_rfl
  have y' := Sh_recenter (hβ i') x' r0 le_rfl
  obtain ⟨g', m', e'⟩ := exists_smul_eq_of_ev_eq ht (hβ i') ((y'.2 _).1 (l2_sub p2 ht y'.1 y.1 le_rfl ((y.2 _).2 ⟨(hβ i).2.1, by
    rw [norm_div, norm_sub_rev, ← norm_div]; exact norm_ev_sub_div_le_one (hβ i) x.1⟩))).1 (hβ i').2.1 ((u2 i).trans (u2 i').symm)
  have := mem_J_of_smul_eq_of_mem_Sp sh c k (u1 i) ((s i)⁻¹ * s i' * g') (mul_mem (le (mul_mem (inv_mem (R.1 i)) (R.1 i'))) (le1 m')) (by rw [mul_smul, e', mul_smul, smul_inv_smul])
  exact (R.2 _ (R.1 i')).unique ((Subgroup.mul_mem_cancel_right _ m').1 this) (by simp)
theorem localExpansionLemma_holds : LF := by
  intro p hp X p2 A e k d A₁ h le
  have ix := relIndex_ne_zero_of_Op p2 le.1
  have : (A₁.J.subgroupOf A.J).FiniteIndex := ⟨ix⟩
  have := Fintype.ofFinite (A.J ⧸ A₁.J.subgroupOf A.J)
  have R := isCosetRepresentativeSystem_out A.J A₁.J
  refine ⟨fun k0 => ?_, fun j e₁ h1 q => ?_⟩
  · have z := (h ⟨0, Nat.pos_of_ne_zero k0⟩).1
    obtain ⟨η, hη⟩ := (kummerExponentsExist_holds p p2 2).1
    obtain ⟨s, n⟩ : ∃ s, Set.indicator A₁.J e s ≠ 0 := Function.ne_iff.1 fun o => by
      obtain ⟨d₁, u⟩ := exists_simpleZeros_liesOverPoint_inequivalent p2 z le (j := 0) (l2_h0 (pure_le_nhds 0)) (o.trans (smul_zero _).symm) R
      obtain ⟨-, -, lo, -, -, sz⟩ := (u (QuotientGroup.mk 1)).1.1 η hη
      exact sz.2.2 (by simp [(localForm_unique p2 lo (localExpansion_zero_of_sheet lo.2.1)).2, th, ser])
    obtain ⟨c, c0, f, f1, f2, f3⟩ := exists_surjective_class_eq_mul (hom_indicator_of_le (z.1 η hη).2.2.1.2.2.1 le) n
    refine ⟨c.valuation, _, class_add_smul (l2_h0 (pure_le_nhds 0)) f2 (PadicInt.unitCoeff c0), fun x => (f1 ((PadicInt.unitCoeff c0)⁻¹.1 * x)).imp fun s o => by simp [o], funext fun s => ?_⟩
    rw [f3, zero_add, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, mul_comm (_ ^ _), ← PadicInt.unitCoeff_spec c0]
  choose D hD using fun i => exists_simpleZeros_liesOverPoint_inequivalent p2 (h i).1 le h1 q R
  let E : Fin (k * A₁.J.relIndex A.J) ≃ Fin k × (A.J ⧸ A₁.J.subgroupOf A.J) := finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (Finite.equivFin _).symm)
  refine ⟨fun i => D (E i).1 (E i).2, fun i => ⟨(hD _ _).1, fun i' g m W w w' => E.injective ?_⟩, fun i => ⟨_, (hD _ _).2.1⟩⟩
  have o := (h (E i).1).2 _ g (le.1.1 m) W ((hD _ _).2.2.1 w) ((hD _ _).2.2.1 w')
  exact Prod.ext o ((hD _ _).2.2.2 _ g m W w (o ▸ w'))
theorem localExpansionLemma_of_valuesAtPointsOverPoint (_ : ValuesAtPointsOverPoint₂) : LF := localExpansionLemma_holds
end ProPGrothendieck.CurvesOverTowers
