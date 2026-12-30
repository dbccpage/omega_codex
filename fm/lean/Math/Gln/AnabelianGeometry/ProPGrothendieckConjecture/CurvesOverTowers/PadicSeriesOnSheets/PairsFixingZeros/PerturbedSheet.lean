import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.SimpleZeroInFamily

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {d : SheetWithZero 2 X} {m : ℕ} {E : Fin m → X.Au → ℤ_[p]} {Φ : Fin m → ℕ → ℂ_[p]}
def sheetWithSeriesAndZero (d : SheetWithZero 2 X) (φ : ℕ → ℂ_[p]) (z : ℂ_[p]) : SheetWithZero 2 X := { d with φ := φ, z := z }
def fixesDataAtZero (ζ : ℕ → Qb p) (ψ : ℕ → ℂ_[p]) (Φ : Fin m → ℕ → ℂ_[p]) (z : ℂ_[p]) (σ : padicAbsGaloisGroup p) : Prop :=
  σ ∈ padicInertiaSubgroup p ∧ (∀ n, σ (ζ n) = ζ n) ∧ (∀ k, σ • ψ k = ψ k) ∧ (∀ i k, σ • Φ i k = Φ i k) ∧ σ • z = z
theorem Zo_sheetWithSeriesAndZero {e' φ' y} (h : IsSimpleZeroOffCusps A e d) (L : IsFormSeriesOnSheet A e' d φ') (n : ‖y‖ ≤ ‖d.ρ‖) (s : IsSimpleZeroOfDlogForm 0 φ' y) : IsSimpleZeroOffCusps A e' (sheetWithSeriesAndZero d φ' y) := by
  obtain ⟨o, c0, cl0, v, al⟩ := h
  refine ⟨fun η z => ⟨(o η z).1, (o η z).2.1, ?_, (o η z).2.2.2.1, n, ?_⟩, c0, cl0, v, al⟩
  · show A.Lo _ _ _ _ e' d.c φ'
    rw [c0]; exact L
  · show IsSimpleZeroOfDlogForm d.c φ' y
    rw [c0]; exact s
variable (hp : p ≠ 2)
include hp
theorem Lz_add_sum_smul {ψ} (h : IsFormSeriesOnSheet A e d ψ) (g : ∀ i, IsFormSeriesOnSheet A (E i) d (Φ i)) (a : Fin m → ℤ_[p]) : IsFormSeriesOnSheet A (e + ∑ i, a i • E i) d (ψ + ∑ i, zC p (a i) • Φ i) := by
  have (s : Finset (Fin m)) : IsFormSeriesOnSheet A (e + ∑ i ∈ s, a i • E i) d (ψ + ∑ i ∈ s, zC p (a i) • Φ i) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert i s ni ih =>
      have := (l2_holds p X hp A _ _ _ _ _ _ _ ih).2.1 (a i) _ _ _ (g i)
      rw [mul_zero, add_zero] at this
      rwa [Finset.sum_insert ni, Finset.sum_insert ni, add_comm (a i • E i), add_comm (zC p (a i) • Φ i), ← add_assoc, ← add_assoc]
  exact this _
theorem Lz_and_norm_le_and_Sz_of_Zo (h : IsSimpleZeroOffCusps A e d) : IsFormSeriesOnSheet A e d d.φ ∧ ‖d.z‖ ≤ ‖d.ρ‖ ∧ IsSimpleZeroOfDlogForm 0 d.φ d.z := by
  obtain ⟨η, z⟩ := (kummerExponentsExist_holds p hp 2).1
  obtain ⟨-, -, o1, -, o2, o3⟩ := h.1 η z
  rw [h.2.1] at o1 o3
  exact ⟨o1, o2, o3⟩
theorem Vl_perturbed_sheet (h : IsSimpleZeroOffCusps A e d) (g : ∀ i, IsFormSeriesOnSheet A (E i) d (Φ i)) {δ : ℝ} (d0 : 0 < δ) : ∀ᶠ a : Fin m → ℤ_[p] in 𝓝 0, ∃ y, ‖y - d.z‖ ≤ δ ∧ IsSimpleZeroOfDlogForm 0 (d.φ + ∑ i, zC p (a i) • Φ i) y ∧
    IsSimpleZeroOffCusps A (e + ∑ i, a i • E i) (sheetWithSeriesAndZero d (d.φ + ∑ i, zC p (a i) • Φ i) y) ∧ ∀ s, fixesDataAtZero X.ζ d.φ Φ d.z (X.res s) → ∃ u, HasKummerExponent X.ζ (X.res s) (exp (ser (d.φ + ∑ i, zC p (a i) • Φ i) y)) u ∧
      ∀ w ∈ A.J, d.FixesPlaceAndRoots (w⁻¹ * s) → ∀ η, IsCompatibleRootsOfUnity₃ 2 η → HasValuesAtZero A η (e + ∑ i, a i • E i) 0 (sheetWithSeriesAndZero d (d.φ + ∑ i, zC p (a i) • Φ i) y) s ((e + ∑ i, a i • E i) w - u) 0 := by
  obtain ⟨L, n, sz⟩ := Lz_and_norm_le_and_Sz_of_Zo hp h
  have p1 := k1_p1 (p := p)
  have r0 : 0 < ‖d.ρ‖ := norm_pos_iff.2 L.2.1.2.2.2.1.1
  have l : ‖d.ρ‖ < p * ‖d.ρ‖ := lt_mul_of_one_lt_left r0 p1
  obtain ⟨δ₀, e0, uq, ex⟩ := hensel_eventually_exists_simple_zero_hnT (φ := d.φ) (ψ := Φ) (R := p * ‖d.ρ‖) L.1 (fun i => (g i).1) (n.trans_lt l) sz.1 (by have := sz.2.1; rwa [map_zero, zero_add] at this) sz.2.2
  have tz : Tendsto (fun a : Fin m → ℤ_[p] => fun i => zC p (a i)) (𝓝 0) (𝓝 0) := tendsto_pi_nhds.2 fun i => tendsto_zC_zero.comp ((continuous_apply i).tendsto' _ _ rfl)
  filter_upwards [tz.eventually uq, tz.eventually (ex (min δ δ₀) (lt_min d0 e0))] with a uq ⟨y, y1, y2, y3, y4⟩
  have La := Lz_add_sum_smul hp L g a
  have F σ (G : fixesDataAtZero X.ζ d.φ Φ d.z σ) k : σ • (d.φ + ∑ i, zC p (a i) • Φ i) k = (d.φ + ∑ i, zC p (a i) • Φ i) k := by
    have G3 : ∀ k, galoisExtendCompletion σ (d.φ k) = d.φ k := G.2.2.1
    have G4 : ∀ i k, galoisExtendCompletion σ (Φ i k) = Φ i k := G.2.2.2.1
    have Z : ∀ a, galoisExtendCompletion σ (zC p a) = zC p a := k1_sz σ
    show galoisExtendCompletion σ _ = _
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, G3, G4, Z]
  generalize d.φ + ∑ i, zC p (a i) • Φ i = φa at *
  have y0 : y ≠ 0 := norm_pos_iff.1 (y2 ▸ norm_pos_iff.2 sz.1)
  have ny : ‖y‖ ≤ ‖d.ρ‖ := y2.trans_le n
  have sza : IsSimpleZeroOfDlogForm 0 φa y := ⟨y0, by rw [map_zero, zero_add]; exact y3, y4⟩
  refine ⟨y, (y1.trans_le (min_le_left _ _)).le, sza, Zo_sheetWithSeriesAndZero h La ny sza, fun s G => ?_⟩
  have Fk := F _ G
  have Y : (X.res s) • y = y := uq _ _ (by
      rw [show (X.res s) • y - d.z = (X.res s) • (y - d.z) from (by rw [map_sub, show galoisExtendCompletion (X.res s) d.z = d.z from G.2.2.2.2] : galoisExtendCompletion (X.res s) y - d.z = galoisExtendCompletion (X.res s) (y - d.z)), norm_padicAbsGalois_smul]
      exact y1.trans_le (min_le_right _ _)) (y1.trans_le (min_le_right _ _))
    ((k1_sr (k1_th La.1 r0.le) ny fun k => by rw [th, padicComplex_galois_smul_mul₂, Fk, padicAbsGalois_smul_def, map_natCast]).symm.trans (by rw [show ser (th φa) y = 0 from y3]; exact map_zero (galoisExtendCompletion (X.res s)))) y3
  have nv := norm_ser_le_inv La.1 ny
  have fx : (X.res s) • exp (ser φa y) = exp (ser φa y) := (act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul (X.res s) nv).trans (congrArg exp ((k1_sr La.1 ny Fk).trans (by rw [Y])))
  have ne : exp (ser φa y) ≠ 0 := fun q => by
    have := exp_norm ex_holds₂ hp norm_one.le nv
    rw [q, zero_sub, norm_neg, norm_one] at this
    exact (nv.trans_lt (inv_lt_one_of_one_lt₀ p1)).ne this.symm
  obtain ⟨u, ku⟩ := k1_ex hp X.ep G.2.1 ne fx
  obtain ⟨α, kα⟩ := k1_ex hp X.ep G.2.1 y0 Y
  refine ⟨u, ku, fun w hw bs η zη => ?_⟩
  obtain ⟨β, kβ⟩ := k1_ex hp zη (fun n => padicInertiaSubgroup_fix_K0 ⟨(X.res s), G.1⟩ _ (IntermediateField.subset_adjoin _ _ ⟨2 ^ n, NeZero.pos _,
    fun dv => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((Fact.out : p.Prime).dvd_of_dvd_pow dv)), (zη n).1.pow_eq_one⟩)) y0 Y
  exact ⟨w, hw, α, u, β, bs, kα, ku, kβ, by show _ = _ - d.c * α - u; rw [h.2.1, zero_mul, sub_zero], by show _ = _ - d.cl * β; rw [h.2.2.1]; simp⟩
theorem perturbedSheet_of_Ok_of_Iw {η : ℕ → Qb p} (zη : IsCompatibleRootsOfUnity₃ 2 η) {D : SheetWithZero 2 X} (o : IsZeroSheetForClasses A η e 0 D) {g : X.Au} (iw : ∀ n, IsInertiaFixingClasses A e (l := 2) 0 (g ^ n)) {x y} (v : HasValuesAtZero A η e 0 D g x y) (n : ℕ) :
    HasValuesAtZero A η e 0 D (g ^ (n + 1)) ((n + 1) * x) ((n + 1) * y) := by
  induction n with
  | zero => simpa using v
  | succ n ih =>
    have := ((vertexValues_holds p X hp A 2 η e 0 D (Ne.symm hp) zη o).2 _ _ _ _ _ _ (iw (n + 1)) (by simpa using iw 1) ih v).1
    rw [pow_succ]
    convert this using 1 <;> push_cast <;> ring
theorem near_one_fixes_data_at_zero {X' : ClosedCurveField p} {A' : CurveWithCusps X'} {n : ℕ} {R : Subgroup (X.Au × X'.Au)} (hf : A.IsHalfIsomorphismGraph A' n R) (h : IsSimpleZeroOffCusps A e d) (g : ∀ i, IsFormSeriesOnSheet A (E i) d (Φ i)) {U : OpenSubgroup (padicAbsGaloisGroup p)} {k : ℕ} {π : U →* GL (Fin k) ℤ_[p]}
    (bv : HyperbolicCurves.HoldsNearIdentity₃ X fun g => ∃ h : X.res g ∈ U, π ⟨_, h⟩ = 1 ↔ InertiaElementCondition A g) : ∃ W : OpenSubgroup (padicAbsGaloisGroup p), ∀ s ∈ R, X.res s.1 ∈ W → X.res s.1 ∈ padicInertiaSubgroup p → (∃ h : X.res s.1 ∈ U, π ⟨_, h⟩ = 1) →
      InertiaElementCondition A s.1 ∧ (∀ k, X.res s.1 • d.φ k = d.φ k) ∧ (∀ i k, X.res s.1 • Φ i k = Φ i k) ∧ (X.res s.1 • d.z = d.z → ∃ w ∈ A.J, d.FixesPlaceAndRoots (w⁻¹ * s.1)) := by
  obtain ⟨η, zη⟩ := (kummerExponentsExist_holds p hp 2).1
  obtain ⟨L, -, -⟩ := Lz_and_norm_le_and_Sz_of_Zo hp h
  have pl : IsPlaceTrivialOnConstants ℚ_[p] d.V := h.2.2.2.2.1.2.2.2.1.2.1.1.1
  obtain ⟨S₁, f₁, b₁⟩ := bv
  obtain ⟨S₂, f₂, b₂⟩ := hf.nr
  obtain ⟨S₃, f₃, b₃⟩ := (vertexValues_holds p X hp A 2 η e 0 d (Ne.symm hp) zη (h.1 η zη)).1
  obtain ⟨W, hW⟩ := exists_openSubgroup_res_lift_stabilizer pl (S := S₁ ∪ S₂ ∪ S₃ ∪ {d.τ 1}) (((f₁.union f₂).union f₃).union (Set.finite_singleton _))
  refine ⟨W, fun s m w i ⟨hu, q⟩ => ?_⟩
  obtain ⟨t, ht, tV, tr⟩ := hW _ w
  rw [Fx_union_eq_inf, Fx_union_eq_inf, Fx_union_eq_inf] at ht
  obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := ht
  obtain ⟨t', mt⟩ := b₂ t t2 ⟨s, m, tr.symm⟩
  have nm := (hf.nm _ mt).1
  have J : s.1 * t⁻¹ ∈ A.J := ((hf.nm _ (mul_mem m (inv_mem mt))).2 (by simp [tr])).1
  obtain ⟨hu', iff⟩ := b₁ t t1
  have It : InertiaElementCondition A t := iff.1 ((congrArg π (Subtype.ext tr)).trans q)
  have χ1 : X.χ t = 1 := chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, It.1]
  have co {b ψ} (Lb : IsFormSeriesOnSheet A b d ψ) k : X.res s.1 • ψ k = ψ k := by
    have N := (l2_holds p X hp A _ _ _ _ _ _ _ Lb).2.2.2.1 t nm
    rw [mem_Fx_singleton_iff.1 t4, tV, χ1, It.2 _ Lb.2.2.1, Units.val_one, one_smul] at N
    rw [← tr]
    exact (congrFun ((l2_holds p X hp A _ _ _ _ _ _ _ Lb).1 _ _ _ _ N).2 k).symm
  refine ⟨⟨tr ▸ It.1, fun b hb => ?_⟩, co L, fun i => co (g i), fun fz => ?_⟩
  · have := (k1_C b).mul_mem (curveGroup_le_of_class hb J) (show t ∈ k1_C b from It.2 b hb)
    rwa [inv_mul_cancel_right] at this
  · obtain ⟨x, y, u, hu, -, -, -, bs, -⟩ := (b₃ t t3 ⟨nm, tr ▸ i, It.1, It.2 e L.2.2.1, conjAction_eq_self_iff.2 fun _ => rfl⟩).2 (tr ▸ fz)
    exact ⟨s.1 * t⁻¹ * u, mul_mem J hu, by rwa [show (s.1 * t⁻¹ * u)⁻¹ * s.1 = u⁻¹ * t by group]⟩
omit hp in
theorem exists_Lz_of_Zo (h : IsSimpleZeroOffCusps A e d) {b : X.Au → ℤ_[p]} (hb : A.IsPadicClass p b) : ∃ φ, IsFormSeriesOnSheet A b d φ := by
  obtain ⟨c, φ, L⟩ := h.2.2.2.2.2 b hb
  obtain rfl := (l1_z X.ep L.2).1.2 (k1_Z0 hb h.2.2.2.2.1.2.2.2.1.2.1.1.1 h.2.2.2.1)
  exact ⟨φ, L⟩
theorem formSeries_sum_smul_eq (h : IsSimpleZeroOffCusps A e d) (g : ∀ i, IsFormSeriesOnSheet A (E i) d (Φ i)) (a : Fin m → ℤ_[p]) {φ} (L : IsFormSeriesOnSheet A (∑ i, a i • E i) d φ) : φ = ∑ i, zC p (a i) • Φ i := by
  have L0 := (Lz_and_norm_le_and_Sz_of_Zo hp h).1
  have := (l2_holds p X hp A _ _ _ _ _ _ _ L0).2.1 1 _ _ _ L
  rw [mul_zero, add_zero, one_smul, map_one, one_smul] at this
  exact add_left_cancel ((l2_holds p X hp A _ _ _ _ _ _ _ this).1 _ _ _ _ (Lz_add_sum_smul hp L0 g a)).2
theorem relIndex_stabilizer_zero_ne_zero (h : IsSimpleZeroOffCusps A e d) {Γ : Subgroup (padicAbsGaloisGroup p)} (f : ∀ σ ∈ Γ, ∀ k, σ • d.φ k = d.φ k) : (MulAction.stabilizer (padicAbsGaloisGroup p) d.z).relIndex Γ ≠ 0 := by
  obtain ⟨L, n, sz⟩ := Lz_and_norm_le_and_Sz_of_Zo hp h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ser (th (th d.φ)) d.z) two_pos
  have := (henselSimpleZeros_holds p hp d.φ d.φ _ (norm_pos_iff.2 L.2.1.2.2.2.1.1) L.1 L.1).2.2 0 d.z w n sz hw Γ f
  exact fun q => this (Subgroup.relIndex_eq_zero_of_le_left (fun σ hσ => congrArg Prod.fst (MulAction.mem_stabilizer_iff.1 hσ)) q)
omit hp in
theorem isClosed_stabilizer_padicComplex (z : ℂ_[p]) : IsClosed (MulAction.stabilizer (padicAbsGaloisGroup p) z : Set (padicAbsGaloisGroup p)) := isClosed_eq (continuous_padicAbsGalois_orbit z) continuous_const
theorem surjective_add_sum_smul_of_norm_le (sj : e.Surjective) (he : A.IsPadicClass p e) {a : Fin m → ℤ_[p]} (hz : A.IsPadicClass p (e + ∑ i, a i • E i)) (sa : ∀ i, ‖a i‖ ≤ (p : ℝ)⁻¹) : (e + ∑ i, a i • E i).Surjective := by
  obtain ⟨s, o⟩ := sj 1
  refine class_surjective_of_isUnit_apply hp hz (by_contra fun x => one_ne_zero (o.symm.trans (he.2.1 s x))) (isUnit_iff.2 ?_)
  have : ‖(∑ i, a i • E i) s‖ < ‖(1 : ℤ_[p])‖ := by
    rw [norm_one, Finset.sum_apply]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_).trans_lt (inv_lt_one_of_one_lt₀ (k1_p1 (p := p)))
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one _)).trans (sa i)
  rw [Pi.add_apply, o, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_one]
end ProPGrothendieck.CurvesOverTowers
