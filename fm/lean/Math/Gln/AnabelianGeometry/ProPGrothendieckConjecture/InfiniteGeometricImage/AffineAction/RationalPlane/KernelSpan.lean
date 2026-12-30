import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.PlaneShiftStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.TorsionPointsDense

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology
theorem ker_le_span_of_integral_relations {A S I T : Type} [CommRing A] [CommRing S] [IsDomain S] {j : A →+* S} (i : Function.Injective j) (s : Finset I) : ∀ (ω : T → I → A⟦X⟧) (y : I → S⟦X⟧), (∀ e ∉ s, y e = 0) → (∀ ν, ∑ e ∈ s, map j (ω ν e) * y e = 0) →
    ∃ f : S⟦X⟧, constantCoeff f ≠ 0 ∧ f • y ∈ Submodule.span S⟦X⟧ ((map j ∘ ·) '' {x | (∀ e ∉ s, x e = 0) ∧ ∀ ν, ∑ e ∈ s, ω ν e * x e = 0}) := by
  classical
  induction s using Finset.strongInduction with
  | _ s IH =>
    intro ω y y0 h
    by_cases o : ∃ n ν, ∃ e ∈ s, coeff n (ω ν e) ≠ 0
    swap
    · refine ⟨1, by simp, ?_⟩
      rw [one_smul, show y = ∑ e ∈ s, y e • (map j ∘ Pi.single e 1) from funext fun e => by simpa [Pi.single_apply, apply_ite (map j)] using y0 e]
      exact sum_mem fun e m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨fun d o => Pi.single_eq_of_ne (ne_of_mem_of_not_mem m o).symm _, fun ν => Finset.sum_eq_zero fun d m =>
        mul_eq_zero_of_left (PowerSeries.ext fun n => by_contra fun u => o ⟨n, ν, d, m, u⟩) _⟩, rfl⟩)
    obtain ⟨ν, e, m, q⟩ := Nat.find_spec o
    choose! w hw using fun ν e (m : e ∈ s) => X_pow_dvd_iff.2 fun n l => not_not.1 fun u => Nat.find_min o l ⟨ν, e, m, u⟩
    replace h (ν) : map j (w ν e) * y e + ∑ d ∈ s.erase e, map j (w ν d) * y d = 0 := mul_left_cancel₀ (pow_ne_zero (Nat.find o) X_ne_zero) (by
      rw [Finset.add_sum_erase s (fun d => map j (w ν d) * y d) m, mul_zero, ← h ν, Finset.mul_sum]; exact Finset.sum_congr rfl fun d m => by simp [hw ν d m, mul_assoc])
    have u (d) (m : d ∈ s.erase e) : Function.update y e 0 d = y d := Function.update_of_ne (Finset.ne_of_mem_erase m) ..
    obtain ⟨f, f0, k⟩ := IH _ (Finset.erase_ssubset m) (fun μ d => w ν e * w μ d - w μ e * w ν d) (Function.update y e 0) (fun d o => by by_cases v : d = e <;> simp_all) fun μ => by
      simp +contextual only [u, map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination map j (w ν e) * h μ - map j (w μ e) * h ν
    let L : Module.End S⟦X⟧ (I → S⟦X⟧) := map j (w ν e) • LinearMap.id - (LinearMap.single S⟦X⟧ (fun _ => S⟦X⟧) e).comp (∑ d ∈ s.erase e, map j (w ν d) • .proj d)
    refine ⟨f * map j (w ν e), by simpa [f0, ← coeff_zero_eq_constantCoeff_apply (map j _), map_eq_zero_iff j i, hw ν e m, coeff_X_pow_mul'] using q, ?_⟩
    rw [mul_smul, show map j (w ν e) • y = L (Function.update y e 0) from funext fun d => by
      by_cases v : d = e <;> simp +contextual [L, v, u, eq_neg_of_add_eq_zero_left (h ν), -Finset.mem_erase], ← map_smul]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span L k)
    rintro _ ⟨_, ⟨x, ⟨x0, x1⟩, rfl⟩, rfl⟩
    refine ⟨w ν e • x - Pi.single e (∑ d ∈ s.erase e, w ν d * x d), ⟨fun d o => by simp [x0 d (mt Finset.mem_of_mem_erase o), show d ≠ e from fun u => o (u ▸ m)], fun μ => ?_⟩, funext fun d => by simp [L, Pi.single_apply, apply_ite (map j)]⟩
    replace x1 := x1 μ
    simp +contextual only [hw, mul_assoc, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.sub_apply, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', m, if_true, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (w ν e)] at x1 ⊢
    rw [← Finset.add_sum_erase s _ m, x0 e (by simp)]
    linear_combination X ^ Nat.find o * x1
variable {p : ℕ} [Fact p.Prime]
theorem hasSubst_exp_sub_one₄ : HasSubst (exp ℂ_[p] - 1) := .of_constantCoeff_zero' (by simp)
variable (p) in
def substExpSubOne : ℤ_[p]⟦X⟧ →+* ℂ_[p]⟦X⟧ := (substAlgHom (R := ℂ_[p]) hasSubst_exp_sub_one₄).toRingHom.comp (map (zC p))
theorem substExpSubOne_apply (g) : substExpSubOne p g = (g.map (zC p)).subst (exp ℂ_[p] - 1) := congrFun (coe_substAlgHom hasSubst_exp_sub_one₄) _
theorem continuous_substExpSubOne : Continuous (substExpSubOne p) := continuous_iff_continuousAt.2 fun _ => (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun n => Continuous.continuousAt (f := fun g => coeff n (substExpSubOne p g)) (.congr
  (continuous_finsetSum (.range (n + 1)) fun d _ => (SurfaceActionWeightCriterion.continuous_zC.comp (WithPiTopology.continuous_coeff _ d)).mul_const (coeff n ((exp ℂ_[p] - 1) ^ d))) fun g => by
    rw [substExpSubOne_apply, coeff_subst' hasSubst_exp_sub_one₄, finsum_eq_sum_of_support_subset (s := .range (n + 1)) _ fun d o => by_contra fun l => o (by
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 (show constantCoeff (exp ℂ_[p] - 1) = 0 by simp)) d) n (by simpa using l)])]; simp)
theorem rescale_exp_mem_range (a : ℤ_[p]) : rescale (zC p a) (exp ℂ_[p]) ∈ Set.range (substExpSubOne p) :=
  have : CompactSpace ℤ_[p]⟦X⟧ := Pi.compactSpace
  PadicInt.denseRange_natCast.induction_on a ((isCompact_range continuous_substExpSubOne).isClosed.preimage (continuous_iff_continuousAt.2 fun _ => (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun n => by
    simpa only [coeff_rescale] using ((SurfaceActionWeightCriterion.continuous_zC.fun_pow n).mul_const _).tendsto _)) fun n => ⟨(1 + X) ^ n, by simp [substExpSubOne_apply X, subst_X hasSubst_exp_sub_one₄, exp_pow_eq_rescale_exp]⟩
variable (p) in
def substExpSubalgebra : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ := Algebra.adjoin ℂ_[p] (Set.range fun g : ℤ_[p]⟦X⟧ => (g.map (zC p)).subst (exp ℂ_[p] - 1))
theorem substExpSubOne_mem_substExpSubalgebra (g) : substExpSubOne p g ∈ substExpSubalgebra p := Algebra.subset_adjoin ⟨g, (substExpSubOne_apply g).symm⟩
theorem derivative_of_mem_substExpSubalgebra {f} (m : f ∈ substExpSubalgebra p) : derivative (R := ℂ_[p]) f ∈ substExpSubalgebra p := by
  induction m using Algebra.adjoin_induction with
  | mem f m =>
    obtain ⟨g, rfl⟩ := m
    simpa [derivative_subst hasSubst_exp_sub_one₄, substExpSubOne_apply, subst_X hasSubst_exp_sub_one₄, show derivative (R := ℂ_[p]) (exp ℂ_[p]) = exp _ by ext n; simp [coeff_derivative, Nat.factorial_succ]; field_simp, show derivative (R := _) (map (zC p) g) = map (zC p) (derivative (R := _) g) by ext; simp [coeff_derivative]] using mul_mem (substExpSubOne_mem_substExpSubalgebra (derivative (R := _) g)) (add_mem (substExpSubOne_mem_substExpSubalgebra X) (one_mem _))
  | algebraMap c => simp
  | add f g _ _ a b => exact map_add (derivative (R := ℂ_[p])) f g ▸ add_mem a b
  | mul f g u v a b => exact (derivative (R := ℂ_[p])).leibniz f g ▸ add_mem (mul_mem u b) (mul_mem v a)
theorem mem_range_map_substExpSubalgebra_iff {f : PolynomialPowerSeries ℂ_[p]⟦X⟧} : f ∈ (mp (substExpSubalgebra p).val.toRingHom).range ↔ ∀ j n, (coeff j f).coeff n ∈ substExpSubalgebra p := ⟨by rintro ⟨g, rfl⟩ j n; simp [mp], fun h => by
  choose g e using fun j => (Polynomial.lifts_iff_coeff_lifts (f := (substExpSubalgebra p).val.toRingHom) _).2 fun n => ⟨⟨_, h j n⟩, rfl⟩
  exact ⟨mk g, PowerSeries.ext fun j => by simpa [mp] using e j⟩⟩
variable {Q I : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Fintype I] {U : Subgroup Q} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]} {z : I → U} {χ : U →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ)
include u
theorem mem_of_isClosed_of_character_values {R : Type} [AddCommGroup R] [TopologicalSpace R] {e : MvPowerSeries I ℤ_[p] →+ R} (c : Continuous e) (S : AddSubgroup R) (k : IsClosed (S : Set R)) (h : ∀ y, e (χ y) ∈ S) (f) : e f ∈ S :=
  (denseRange_linearCombination_character u).induction_on f (k.preimage c) fun v => by rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]; exact sum_mem fun y _ => map_zsmul e .. ▸ zsmul_mem (h y) _
theorem mem_range_map_substExpSubalgebra_of_continuous (hx : ∀ y, x y ∈ (zC p).range) (ha : ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) (ht : t ∈ FiniteOrderCharacters₂ p U) {ev : _ →+* PolynomialPowerSeries ℂ_[p]⟦X⟧} (c : Continuous ev) (e : ∀ y, ev (χ y) = PlaneCharacter x a t y) (f) : ev f ∈ (mp (substExpSubalgebra p).val.toRingHom).range := mem_range_map_substExpSubalgebra_iff.2 fun j n => by
  classical
  have := u.1
  let V := Algebra.adjoin ℂ_[p] (((zC p).compLeft U).rangeS.toSubmonoid : Set (U → ℂ_[p]))
  have v {J : Type} [Fintype J] (w : J → ℂ_[p]) {φ : U → ℂ_[p]} (h : ∀ y, ∃ g : J → _, ∑ i, w i * zC p (g i) = φ y) : φ ∈ V := by
    choose g h using h
    exact (show ∑ i, w i • (zC p <| g · i) = φ from funext fun y => (Finset.sum_apply y ..).trans (h y)) ▸ sum_mem fun i _ => V.smul_mem (Algebra.subset_adjoin ⟨(g · i), rfl⟩) (w i)
  have v1 (n) : (fun y : U => (a y).coeff n) ∈ V := v (fun i => (a (z i)).coeff n) (mem_closed_subgroup_of_generators_mem₄ u ((AddMonoidHom.mk' (fun g : I → ℤ_[p] => ∑ i, (a (z i)).coeff n * zC p (g i)) (by simp [mul_add, Finset.sum_add_distrib])).range.toSubgroup.comap
    (.mk' (fun y => .ofAdd ((a y).coeff n)) fun y w => (ha n).2.2 _ y.2 _ w.2)) ((isCompact_range (f := fun g : I → ℤ_[p] => ∑ i, (a (z i)).coeff n * zC p (g i)) (continuous_finsetSum _ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_apply i)).const_mul _)).isClosed.preimage ((ha n).1.comp continuous_subtype_val))
    fun i => ⟨Pi.single i 1, by simp [Pi.single_apply, apply_ite (zC p)]; rfl⟩)
  have v2 (j) : ∀ n, (fun y : U => (a y ^ j).coeff n) ∈ V := by
    induction j with
    | zero => exact fun n => V.algebraMap_mem ((1 : Polynomial ℂ_[p]).coeff n)
    | succ j I => exact fun n => by simpa only [pow_succ, Polynomial.coeff_mul, Finset.sum_fn, Pi.mul_apply] using sum_mem (t := Finset.HasAntidiagonal.antidiagonal n) fun i _ => mul_mem (I i.1) (v1 i.2)
  have := ht.range_finite.fintype
  obtain ⟨m, w, g, k⟩ := Submodule.mem_span_set'.1 ((Algebra.adjoin_eq_span ..).le (V.smul_mem (mul_mem (v (J := Set.range t) Subtype.val (φ := t) fun y => ⟨Pi.single ⟨_, y, rfl⟩ 1, by simp [Pi.single_apply, apply_ite (zC p)]⟩) (v2 j n)) (j.factorial : ℂ_[p])⁻¹))
  choose g hg using fun i => RingHom.mem_rangeS.1 ((Submonoid.closure_eq _).le (g i).2)
  have : CompactSpace ℤ_[p]⟦X⟧ := Pi.compactSpace
  obtain ⟨G, hG⟩ := mem_of_isClosed_of_character_values u (e := .mk' (fun f => (coeff j (ev f)).coeff n) (by simp)) (continuous_iff_continuousAt.2 fun _ => (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun i => ((continuous_cf₂ i n j).comp c).tendsto _)
    (AddMonoidHom.mk' (fun G : Fin m → _ => ∑ i, C (w i) * substExpSubOne p (G i)) (by simp [mul_add, Finset.sum_add_distrib])).range (isCompact_range (f := fun G : Fin m → _ => ∑ i, C (w i) * substExpSubOne p (G i)) (continuous_finsetSum _ fun i _ => (continuous_substExpSubOne.comp (continuous_apply i)).const_mul _)).isClosed (fun y => by
      obtain ⟨b, hb⟩ := hx y
      obtain ⟨G, hG⟩ := rescale_exp_mem_range b
      refine ⟨fun i => C (g i y) * G, PowerSeries.ext fun i => .trans ?_ (e y ▸ cf_Ex_eq t y i n j).symm⟩
      have := congrFun k y
      simp only [← hg, Finset.sum_apply] at this
      simp [hG, hb, show ∀ c, substExpSubOne p (C c) = C (zC p c) from fun c => (congrArg (substAlgHom (R := ℂ_[p]) hasSubst_exp_sub_one₄) (map_C (zC p) c)).trans (AlgHom.commutes ..), mul_assoc] at this ⊢
      simp only [← mul_assoc, ← Finset.sum_mul, this]; ring) f
  exact (show ∑ i, C (w i) * substExpSubOne p (G i) = (coeff j (ev f)).coeff n from hG) ▸ sum_mem fun i _ => mul_mem ((substExpSubalgebra p).algebraMap_mem _) (substExpSubOne_mem_substExpSubalgebra _)
end ProPGrothendieck.SO.A
end
noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Filter Topology AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
theorem X_pow_dvd_of_dvd_mul {S : Type} [CommRing S] [IsDomain S] {f g : S⟦X⟧} (h : constantCoeff f ≠ 0) {n} (d : X ^ n ∣ f * g) : X ^ n ∣ g := X_prime.pow_dvd_of_dvd_mul_left n (mt X_dvd_iff.1 h) d
section
variable {p : ℕ} [Fact p.Prime]
theorem X_pow_dvd_iff_coeff_eq_zero {f : PolynomialPowerSeries ℂ_[p]⟦X⟧} {m} : X ^ m ∣ f ↔ ∀ i n, ∀ j < m, cf i n j f = 0 := X_pow_dvd_iff.trans ⟨fun h i n j l => by simp [cf, h j l], fun h j l => Polynomial.ext fun n => PowerSeries.ext fun i => h i n j l⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]}
omit [TopologicalSpace Q] in
theorem X_pow_dvd_Ex_sub_taylor_sum (s : ℂ_[p]) (y : U) (j) : X ^ j ∣ PlaneCharacter x (fun y => a y + .C (s * x y)) t y - ∑ m ∈ .range j, (s ^ m / m.factorial) • (aw ^ m) (PlaneCharacter x a t y) := X_pow_dvd_iff.2 fun i l => by
  have e (m) : (aw ^ m) (PlaneCharacter x a t y) = x y ^ m • X ^ m * PlaneCharacter x a t y := by
    induction m with
    | zero => simp
    | succ m I =>
      rw [pow_succ', Module.End.mul_apply, I, smul_mul_assoc, smul_mul_assoc, map_smul, pow_succ, mul_smul]
      refine congrArg _ (polynomialPowerSeries_ext_cf fun i n j => ?_)
      rw [cf_eq_cl _ _ _ (_ • _), map_smul, ← cf_eq_cl]
      rcases j with _ | j
      · simp [(cf_aw 0 n 0).2, cf, aw_eq_X_mul_dw]
      rw [(cf_aw ..).1]
      simp only [cf, coeff_X_pow_mul', Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      split_ifs
      · rw [← cf, ← cf, cf_Ex_eq, cf_Ex_eq, Nat.factorial_succ, smul_eq_mul]; push_cast; field_simp; ring
      · simp
  simp only [e, map_sub, map_sum, smul_mul_assoc, show ∀ (c : ℂ_[p]) (f : PolynomialPowerSeries ℂ_[p]⟦X⟧), coeff i (c • f) = c • coeff i f from fun _ _ => rfl, coeff_X_pow_mul', smul_ite, smul_zero, ← Finset.sum_filter, sub_eq_zero]
  simp only [PlaneCharacter, coeff_mk, add_comm (a y), add_pow, Polynomial.map_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr (by ext; simp; omega) fun m o => ?_
  rw [← Polynomial.C_pow, ← Polynomial.smul_eq_C_mul (_ ^ m), ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul (i.choose m : ℂ_[p]), show ∀ (c : ℂ_[p]) (q : Polynomial ℂ_[p]), (c • q).map C = c • q.map (C : _ →+* ℂ_[p]⟦X⟧) from fun c q => by ext1; simp [smul_eq_C_mul],
    mul_smul_comm, smul_smul, smul_smul, smul_smul, Nat.cast_choose _ (Finset.mem_filter.1 o).2]
  have : (i.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  congr 1; field_simp; ring
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem X_pow_dvd_funLeft_sub_one_pow (p2 : p ≠ 2) (hQ : ProP p Q) {h z} {χ : U →* SurfacePowerSeriesRing p h} (v : IsUniversalSurfaceCharacter z χ) (hx : IsZeroExtendedHom U x) (x0 : x ≠ 0) (ht : t ∈ FiniteOrderCharacters₂ p U) {u : U →* U} (cu : Continuous u) {N}
    (un : ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → ∀ c ∈ ContinuousTwistedCocycles (t * s), (fun b => b ∘ u - b)^[N] c = 0) (tu : ∀ y, t (u y) = t y) {σ} (xu : ∀ y : U, x (u y) = x y) (j : ℕ) : ∃ M : ℕ, ∀ (a : Q → Polynomial ℂ_[p]) D, (∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) → (∀ y, (a y).natDegree ≤ D) →
      (∀ y : U, a (u y) = a y + .C (σ * x y)) → ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ y, X ^ (j + 1) ∣ ((LinearMap.funLeft _ _ u - 1 : Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) ^ M) c y := by
  have ub := ub_of_uv hQ v
  obtain ⟨i, x0⟩ := l2_x ub hx x0
  obtain ⟨c, c1, c2⟩ := l2_u p2 hQ v i
  have d0 (a) : constantCoeff (PlaneCharacter x a t (z i) - 1) ≠ 0 := l2_c t (z i) ▸ Polynomial.C_ne_zero.2 (x0 t)
  generalize hκ : (LinearMap.funLeft _ _ u - 1 : Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)) = κ
  have k {R S : Type} [AddCommGroup R] [AddCommGroup S] (e : R →+ S) (n) (b : U → R) : (fun b => b ∘ u - b)^[n] (e ∘ b) = e ∘ (fun b => b ∘ u - b)^[n] b :=
    (Function.Semiconj.iterate_right (f := (e ∘ ·)) (fun b => funext fun y => map_sub ..) n b).symm
  have k' (n b) : (κ ^ n) b = (fun b => b ∘ u - b)^[n] b := hκ ▸ Module.End.pow_apply ..
  have b0 (a D) (ha : ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) (hD : ∀ y, (a y).natDegree ≤ D) (b) (m : b ∈ PlaneCocycles (PlaneCharacter x a t)) (y) : X ^ (0 + 1) ∣ (κ ^ N) b y := by
    obtain ⟨ev, e1, e2, e3⟩ := ev_ex hx ha ht hD ub
    obtain ⟨V, w⟩ := exists_evaluation_universalCharacter ub
    have := congrArg (fun b => (κ ^ N) b y) ((c2 ev _ e2 e1).2 b m)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    refine X_pow_dvd_of_dvd_mul (d0 a) (this ▸ Finset.dvd_sum fun e _ => .mul_left (X_pow_dvd_iff_coeff_eq_zero.2 fun d n j l => ?_) _)
    obtain rfl : j = 0 := by omega
    rw [k', show _^[N] (ev ∘ c e) = _ from k ev.toAddMonoidHom N (c e)]
    rcases n with _ | n
    · refine eval_eq_zero_of_torsion_points_dense ub (hx.1.comp continuous_subtype_val) (fun a b => hx.2.2 _ a.2 _ b.2) ht.continuous (fun s o q => ?_) d (ev := (kc d 0 0).toAddMonoidHom.comp ev) ((continuous_cf₂ ..).comp e2) fun y => show cf _ _ _ (ev _) = _ by simp [e1, cf_Ex_eq, mul_comm]
      obtain ⟨w1, w2⟩ := w (t * s) (ht.continuous.mul o.continuous)
      exact ⟨V (t * s), w1, fun y => (w2 y).trans (mul_comm ..), congrFun ((k (V (t * s)).toAddMonoidHom N (c e)).symm.trans (un s o q _ ((MonoidHom.ext w2 : (V (t * s)).toMonoidHom.comp χ = t * s) ▸ le_map (c1 e) w1 :))) y⟩
    · exact e3 _ _ _ _ (by simp)
  induction j with
  | zero => exact ⟨N, fun a D ha hD _ => b0 a D ha hD⟩
  | succ j I =>
    obtain ⟨M, I⟩ := I
    refine ⟨M + N, fun a D ha hD au b m y => ?_⟩
    replace I := I a D ha hD au
    let G (j) : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := (Submodule.pi .univ fun _ => Ideal.span {X ^ j} ⊓ ⊤).comap (κ ^ M)
    have g {j b} : b ∈ G j ↔ ∀ y, X ^ j ∣ (κ ^ M) b y := by simp [G, Ideal.mem_span_singleton]
    have ga (b j) (o : b ∈ G j) : aw ∘ b ∈ G (j + 1) := g.2 fun y => X_pow_dvd_iff_coeff_eq_zero.2 fun i n e l => by
      rw [k', show _^[M] (aw ∘ b) = _ from k aw.toAddMonoidHom M b, ← k']
      rcases e with _ | e
      exacts [(cf_aw i n 0).2, (cf_aw ..).1.trans (mul_eq_zero_of_right _ (X_pow_dvd_iff_coeff_eq_zero.1 (g.1 o y) _ _ _ (by omega)))]
    have gx (b : U → _) (o : ∀ y, X ∣ b y) (q : ∀ b', b = (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) • b' → ∀ y, X ^ (j + 1) ∣ (κ ^ M) b' y) : b ∈ G (j + 1 + 1) := by
      choose b' e using o
      exact g.2 fun y => by rw [show b = (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) • b' from funext e, map_smul, pow_succ']; exact mul_dvd_mul_left _ (q b' (funext e) y)
    let H := G (j + 1 + 1) ⊓ Submodule.pi .univ fun _ => Ideal.span {X}
    let W : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := ⟨⟨⟨{b | ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, constantCoeff f ≠ 0 ∧ f • b ∈ PlaneCocycles (PlaneCharacter x a t) ⊔ H}, fun ⟨f, f0, o⟩ ⟨f', f1, o'⟩ => ⟨f * f', by simp [f0, f1], by
      rw [smul_add]; exact add_mem (by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ o) (by rw [mul_smul]; exact Submodule.smul_mem _ _ o')⟩⟩, 1, by simp⟩, fun r _ ⟨f, f0, o⟩ => ⟨f, f0, by rw [smul_comm]; exact Submodule.smul_mem _ _ o⟩⟩
    obtain ⟨ev, e1, e2, -⟩ := ev_ex hx ha ht hD ub
    have w (s b) (m : b ∈ PlaneCocycles (PlaneCharacter x (fun y => a y + .C (s * x y)) t)) : b ∈ W := by
      obtain ⟨ev', e1', e2', -⟩ := ev_ex (a := fun y => a y + .C (s * x y)) (N := D) hx (fun n => by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C]
        exact ⟨(ha n).1.add (.if_const _ (hx.1.const_mul s) continuous_const), fun y o => by simp [(ha n).2.1 y o, hx.2.1 y o], fun y o w q => by simp only [(ha n).2.2 y o w q, hx.2.2 y o w q]; split_ifs <;> ring⟩) ht (fun y => by simpa only [Polynomial.natDegree_add_C] using hD y) ub
      refine ⟨_, d0 _, (c2 ev' _ e2' e1').2 b m ▸ sum_mem fun e _ => Submodule.smul_mem _ _ ?_⟩
      have ca (m : ℕ) : Continuous (aw ^ m : Module.End ℂ_[p] (PolynomialPowerSeries ℂ_[p]⟦X⟧)) := Module.End.coe_pow (aw (k := ℂ_[p])) m ▸ Continuous.iterate (continuous_iff_continuous_cf.2 fun i n j => by
        rcases j with _ | j <;> simp only [Function.comp_def, (cf_aw i n _).1, (cf_aw i n 0).2] <;> fun_prop) m
      choose r hr using fun y => Ideal.mem_span_singleton.1 (mem_of_isClosed_of_character_values ub (e := ev'.toAddMonoidHom - ∑ m ∈ .range (j + 2), ((s ^ m / m.factorial) • aw ^ m).toAddMonoidHom.comp ev.toAddMonoidHom) 
        ((e2'.sub (continuous_finsetSum (.range (j + 2)) fun m _ => ((ca m).comp e2).const_smul (s ^ m / m.factorial))).congr fun f => by simp) (Ideal.span {X ^ (j + 2)}).toAddSubgroup
        (by
          convert isClosed_iInter fun i => isClosed_iInter fun n => isClosed_iInter fun e => isClosed_iInter fun _ : e < j + 2 => isClosed_eq (continuous_cf₂ (p := p) i n e) (continuous_const (y := 0)) using 1
          ext; simp [Ideal.mem_span_singleton, X_pow_dvd_iff_coeff_eq_zero])
        (fun y => Ideal.mem_span_singleton.2 (by simpa [e1, e1'] using X_pow_dvd_Ex_sub_taylor_sum s y (j + 2))) (c e y))
      rw [show ev' ∘ c e = ev ∘ c e + (∑ m ∈ .range (j + 1), (s ^ (m + 1) / (m + 1).factorial) • aw ∘ (aw ^ m) ∘ ev ∘ c e + (X ^ (j + 2) : PolynomialPowerSeries ℂ_[p]⟦X⟧) • r) from funext fun y => by
        simp [← hr y, Finset.sum_range_succ' _ (j + 1), pow_succ' aw]; ring]
      refine Submodule.add_mem_sup ((c2 ev _ e2 e1).1 e) (add_mem (sum_mem fun m _ => Submodule.smul_of_tower_mem _ _ ⟨ga _ _ ?_, fun y _ => Ideal.mem_span_singleton.2 (dvd_mul_right ..)⟩)
        ⟨g.2 fun y => by rw [map_smul]; exact dvd_mul_right .., fun y _ => Ideal.mem_span_singleton.2 ((dvd_pow_self _ j.succ.succ_ne_zero).mul_right _)⟩)
      induction m with
      | zero => exact g.2 (I _ ((c2 ev _ e2 e1).1 e))
      | succ m J => rw [pow_succ']; exact g.2 fun y => (pow_dvd_pow _ j.succ.le_succ).trans (g.1 (ga _ _ (J (by simp at *; omega))) y)
    obtain ⟨f, f0, o⟩ : (κ ^ N) b ∈ W := by
      suffices ∀ n s b, b ∈ PlaneCocycles (PlaneCharacter x (fun y => a y + .C (s * x y)) t) → (κ ^ n) b ∈ W from this N 0 b (by simpa using m)
      intro n
      induction n with
      | zero => exact w
      | succ n J =>
        intro s b m
        rw [pow_succ, Module.End.mul_apply, show κ b = b ∘ u - b from hκ ▸ rfl, map_sub]
        exact sub_mem (J (σ + s) _ (mem_planeCocycles_iff.2 ⟨(mem_planeCocycles_iff.1 m).1.comp cu, fun y z => by simp only [Function.comp, map_mul, (mem_planeCocycles_iff.1 m).2, PlaneCharacter, tu, xu, au, add_mul, map_add, add_assoc]⟩)) (J s b m)
    obtain ⟨b1, o1, b2, o2, e⟩ := Submodule.mem_sup.1 o
    have := g.1 (e ▸ add_mem (gx b1 (fun y => by rw [eq_sub_of_add_eq e]; exact dvd_sub (((dvd_pow_self X one_ne_zero).trans (b0 a D ha hD b m y)).mul_left f) (Ideal.mem_span_singleton.1 (o2.2 y trivial))) fun b' q => I _ (mem_planeCocycles_iff.2 ⟨continuous_iff_continuous_cf.2 fun i n j => by
      simpa [q, Function.comp_def, cf] using continuous_iff_continuous_cf.1 (mem_planeCocycles_iff.1 o1).1 i n (j + 1), fun y z => mul_left_cancel₀ X_ne_zero (by simpa [q, mul_add, mul_left_comm] using (mem_planeCocycles_iff.1 o1).2 y z)⟩)) o2.1) y
    rw [map_smul] at this
    exact pow_add κ M N ▸ X_pow_dvd_of_dvd_mul f0 this
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem comp_sub_eq_zero_of_finite_range (u : U → U) (N : ℕ) : ∀ b : U → ℂ_[p], (Set.range b).Finite → (fun b => b ∘ u - b)^[N] b = 0 → b ∘ u - b = 0 := by
  induction N with
  | zero => rintro _ - rfl; simp
  | succ N I =>
    refine fun b f h => funext fun y => by_contra fun o => ?_
    have e := sub_eq_zero.1 (I _ ((f.image2 (· - ·) f).subset (Set.range_subset_iff.2 fun y => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)) h)
    have (n : ℕ) : ∀ y, b (u^[n] y) = b y + n * (b ∘ u - b) y := by
      induction n with
      | zero => simp
      | succ n J => exact fun y => by rw [Function.iterate_succ_apply, J, show (b ∘ u - b) (u y) = _ from congrFun e y]; simp; ring
    exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => b y + n * (b ∘ u - b) y) (fun _ _ q => Nat.cast_injective (mul_right_cancel₀ o (add_left_cancel q))) (fun n => Set.mem_range.2 ⟨_, this n y⟩) f
end
end ProPGrothendieck.SO.A
