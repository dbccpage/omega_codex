import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open Polynomial ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem lo_min {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {A : Subring F} (le : ∀ a ∈ A, v a ≤ 1)
    (tot : ∀ a b : A, ∃ c : A, v (a * c - b) < 1 ∨ v (b * c - a) < 1) {η : F} (e1 : v η ≤ 1) (i : IsIntegral A η) :
    ∃ m : A[X], m.Monic ∧ v (aeval η m) < 1 ∧ ∀ r : A[X], r.degree < m.degree → v (aeval η r) < 1 → (∀ i, v (r.coeff i) < 1) ∧ v (aeval η (derivative r)) < 1 := by
  obtain ⟨κ, _, ρ, hρ⟩ := CurveTowers.T.K.sl_res na
  let j : A →+* abvIntegerSubring na := Subring.inclusion le
  let σ := (ρ.comp j).rangeRestrict
  have su : Function.Surjective σ := (ρ.comp j).rangeRestrict_surjective
  have k0 : ∀ a : A, σ a = 0 ↔ v a < 1 := fun a => Subtype.ext_iff.trans (hρ (j a))
  have key : ∀ g : A[X], aeval (ρ ⟨η, e1⟩) (g.map σ) = 0 ↔ v (aeval η g) < 1 := fun g => by
    have e : aeval (ρ ⟨η, e1⟩) (g.map σ) = ρ (eval₂ j ⟨η, e1⟩ g) := by rw [aeval_def, hom_eval₂, eval₂_map]; rfl
    have e' : (abvIntegerSubring na).subtype (eval₂ j ⟨η, e1⟩ g) = aeval η g := by rw [aeval_def, hom_eval₂]; rfl
    rw [e, hρ, ← e']; rfl
  have : ValuationRing (ρ.comp j).range := @ValuationRing.mk _ _ _ <| .mk fun a b => by
    obtain ⟨a, rfl⟩ := su a
    obtain ⟨b, rfl⟩ := su b
    obtain ⟨c, h⟩ := tot a b
    refine ⟨σ c, h.imp (fun h => ?_) fun h => ?_⟩ <;> rw [← map_mul, ← sub_eq_zero, ← map_sub, k0] <;> exact h
  obtain ⟨f, f1, f0⟩ := i
  have i : IsIntegral (ρ.comp j).range (ρ ⟨η, e1⟩) := ⟨f.map σ, f1.map _, (key f).2 (by rw [aeval_def, f0]; simp)⟩
  obtain ⟨m, m1, m2, m3⟩ := lifts_and_degree_eq_and_monic ((mem_lifts _).2 (map_surjective σ su _)) (minpoly.monic i)
  refine ⟨m, m3, (key m).1 (m1 ▸ minpoly.aeval _ _), fun r d h => ?_⟩
  have : r.map σ = 0 := eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd i ((key r).2 h)) (degree_map_le.trans_lt (m2 ▸ d))
  exact ⟨fun i => (k0 _).1 (by rw [← coeff_map, this, coeff_zero]), (key _).1 (by rw [← derivative_map, this]; simp)⟩
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {s : F} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {W : ResidueDisc₂ F} (dk : IsDiscParameter₂ v D L W s)
include dk
theorem lo_sat {a} (m : a ∈ W.A) (c : Qb p) (o : v (c • a) ≤ 1) : c • a ∈ W.A := (dk.2.2.1 _).2 ⟨L.smul_mem (dk.mL m), o, fun V h => by
  rw [Algebra.smul_def]; exact mul_mem (SurfaceActionLimitTower.A.place_algebraMap_mem h.1 c) (((dk.2.2.1 _).1 m).2.2 V h)⟩
theorem lo_val {a} (m : a ∈ W.A) : ∃ c : Qb p, ‖c‖ = v a := by
  obtain ⟨_, φ, -, h1, -⟩ := dk.2.2.2.2.2
  obtain ⟨n, hn⟩ := (h1 ⟨a, m⟩).2.1.1
  exact ⟨_, hn⟩
theorem lo_t0 (c : Qb p) : s - algebraMap _ F c ≠ 0 := fun e => by
  obtain ⟨ms, φ, φs, h1, -⟩ := dk.2.2.2.2.2
  simpa using congrArg (PowerSeries.coeff 1) (φs.symm.trans ((h1 ⟨s, ms⟩).1 c (sub_eq_zero.1 e)))
include vc
theorem discRing_eq_const_add_parameter_mul {c : Qb p} (l : ‖c‖ < 1) {t} (ht : t = s - algebraMap _ F c) : t ∈ W.A ∧ W.valuation t < 1 ∧ (∀ a ∈ W.A, ∃ b : Qb p, ‖b‖ ≤ 1 ∧ ∃ y ∈ W.A, a = algebraMap _ F b + t * y) ∧
    ∀ b : Qb p, ∀ y ∈ W.A, algebraMap _ F b = t * y → b = 0 := by
  subst ht
  have mt := sub_mem dk.sA (h1_c vc dk c l.le)
  obtain ⟨_, φ, -, -, h2, h3⟩ := dk.2.2.2.2.2
  obtain ⟨V, sz, c1⟩ := h2 c l
  refine ⟨mt, W.W.valuation.map_sub_lt dk.2.1.2.1 (a0_lt dk.1 (vc c ▸ l)), fun a m => ?_, fun b y m e => SurfaceActionLimitTower.A.place_residue_unique sz.1 (x := algebraMap _ F b) (by simp) ?_⟩
  · obtain ⟨b, -, -, k⟩ := (h3 V c sz c1).2 ⟨a, m⟩
    have e := mul_div_cancel₀ (a - algebraMap _ F b) (lo_t0 dk c)
    refine ⟨b, ?_, _, k, by rw [e]; ring⟩
    have := dk.le (sub_mem m (mul_mem mt k))
    rwa [e, sub_sub_cancel, vc] at this
  · rw [map_zero, sub_zero, e, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le c1 ((V.valuation_le_one_iff _).2 (((dk.2.2.1 _).1 m).2.2 V sz))
theorem lo_ind (P : F → Prop) (h0 : ∀ e, e ≠ 0 → e⁻¹ ∈ W.A → P e) (h : ∀ c : Qb p, ‖c‖ < 1 → ∀ e, P e → P ((s - algebraMap _ F c) * e)) (f) (m : f ∈ W.A) (o : v f = 1) : P f := by
  obtain ⟨ms, φ, φs, h1, -, h3⟩ := dk.2.2.2.2.2
  obtain ⟨n, hn⟩ := (h1 ⟨f, m⟩).2.1.1
  replace hn := (hn.trans o).ge
  clear o
  induction n using Nat.strong_induction_on generalizing f with | _ n ih =>
  have o : v f = 1 := le_antisymm (dk.le m) (hn.trans ((h1 ⟨f, m⟩).2.1.2 ⟨n, rfl⟩))
  have f0 : f ≠ 0 := v.ne_zero_iff.1 (o ▸ one_ne_zero)
  by_cases u : f⁻¹ ∈ W.A
  · exact h0 f f0 u
  obtain ⟨V, sz, l⟩ : ∃ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ V.valuation f < 1 := by
    by_contra! H
    exact u ((dk.2.2.1 _).2 ⟨inv_mem (dk.mL m), by rw [map_inv₀, o, inv_one], fun V h => by
      rw [← V.valuation_le_one_iff, map_inv₀]; exact inv_le_one_of_one_le₀ (H V h)⟩)
  obtain ⟨c, c1, c2⟩ := sz.2 s ms
  replace c2 := c2 dk.2.1.2.1
  obtain ⟨b, -, b1, b2⟩ := (h3 V c sz c1).2 ⟨f, m⟩
  obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) b1
  rw [map_zero, sub_zero] at b2
  obtain ⟨g, rfl⟩ : ∃ g : W.A, f = (s - algebraMap _ F c) * g := ⟨⟨_, b2⟩, (mul_div_cancel₀ _ (lo_t0 dk c)).symm⟩
  refine h c c2 _ ?_
  have mc := h1_c vc dk c c2.le
  replace hn : 1 ≤ ‖PowerSeries.coeff n (φ ((⟨s, ms⟩ - ⟨_, mc⟩) * g))‖ := hn
  rw [map_mul, map_sub, φs, (h1 ⟨_, mc⟩).1 c rfl, sub_mul, map_sub, PowerSeries.coeff_C_mul] at hn
  have u : ‖c * PowerSeries.coeff n (φ g)‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) c2 (((h1 _).2.1.2 ⟨n, rfl⟩).trans (dk.le g.2))
  replace hn := (le_max_iff.1 ((hn.trans_eq (congrArg _ (sub_eq_add_neg _ _))).trans (IsUltrametricDist.norm_add_le_max _ _))).resolve_right (by rw [norm_neg]; exact u.not_ge)
  cases n with
  | zero => norm_num at hn
  | succ n => exact ih n (by omega) g g.2 (by rwa [PowerSeries.coeff_succ_X_mul] at hn)
theorem C_dvd_of_abs_coeff_le_norm {c : Qb p} (c0 : c ≠ 0) (c1 : ‖c‖ ≤ 1) {r : W.A[X]} (h : ∀ i, v (r.coeff i) ≤ ‖c‖) : C ⟨_, h1_c vc dk c c1⟩ ∣ r :=
  (C_dvd_iff_dvd_coeff _ _).2 fun i => ⟨⟨_, lo_sat dk (r.coeff i).2 c⁻¹ (by rw [abv_smul_eq_norm_mul vc, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 c0)]; exact h i)⟩,
    Subtype.ext (by simp [← Algebra.smul_def, c0])⟩
omit vc in
theorem lo_tot (a b : W.A) : ∃ c : W.A, v (a * c - b) < 1 ∨ v (b * c - a) < 1 := by
  have k : ∀ a b : W.A, b.1 / a ∈ W.W → a.1 ≠ 0 → ∃ c : W.A, v (a * c - b) < 1 := fun a b h o => by
    obtain ⟨c, m, l⟩ := (dk.2.2.2.2.1 _ (div_mem (dk.mL b.2) (dk.mL a.2))).2 h
    refine ⟨⟨c, m⟩, ?_⟩
    rw [v.map_sub, show b.1 - a * c = (b / a - c) * a by field_simp, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) l (dk.le a.2)
  by_cases ha : a.1 = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb : b.1 = 0
  · exact ⟨0, by simp [hb]⟩
  exact (W.W.mem_or_inv_mem (b / a)).elim (fun h => (k a b h ha).imp fun _ => .inl) fun h => (k b a (inv_div b.1 a.1 ▸ h) hb).imp fun _ => .inr
end
theorem lo_holds : DiscRingIsLocalRing := by
  intro p _ F _ _ v D L _ na vc W W' s f η mη dk dk' eW le f1 f0 f2
  refine ⟨eW, le, fun a ma => ?_⟩
  have iη : IsIntegral W.A η := ⟨f, f1, f0⟩
  let B := Algebra.adjoin W.A {η}
  have pB : ∀ g : W.A[X], aeval η g ∈ B := fun g => aeval_mem_adjoin_singleton _ _
  have aB : ∀ {x}, x ∈ W.A → x ∈ B := fun m => B.algebraMap_mem ⟨_, m⟩
  have iB : ∀ {x}, x ∈ B → IsIntegral W.A x := fun m => adjoin_le_integralClosure iη m
  have bA : ∀ {x}, x ∈ B → x ∈ W'.A := fun m => Algebra.adjoin_induction (fun _ h => h ▸ mη) (fun r => le r.2) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) m
  have w1 : ∀ {x}, x ∈ W'.A → W.W.valuation x ≤ 1 := fun m => (W.W.valuation_le_one_iff _).2 (eW ▸ dk'.2.2.2.1 _ m)
  have un : ∀ m h r : W.A[X], f = r + m * h → W.W.valuation (aeval η m) < 1 → W.W.valuation (aeval η (derivative r)) < 1 → W.W.valuation (aeval η h) = 1 := fun m h r e k1 k2 =>
    (w1 (bA (pB h))).eq_of_not_lt fun k3 => f2.not_lt (by
      rw [e, derivative_add, derivative_mul, aeval_add, aeval_add, aeval_mul, aeval_mul]
      refine W.W.valuation.map_add_lt k2 (W.W.valuation.map_add_lt ?_ ?_) <;> rw [map_mul]
      exacts [mul_lt_one_of_nonneg_of_lt_one_right (w1 (bA (pB _))) zero_le k3, mul_lt_one_of_nonneg_of_lt_one_left zero_le k1 (w1 (bA (pB _)))])
  let R : F → Prop := fun x => ∃ c ∈ B, W.W.valuation c = 1 ∧ x * c ∈ B
  have rr : ∀ {x c}, c ∈ B → W.W.valuation c = 1 → R (x * c) → R x := fun m o ⟨d, k1, k2, k3⟩ => ⟨_, mul_mem m k1, by rw [map_mul, o, k2, one_mul], by rwa [← mul_assoc]⟩
  suffices R a from this.imp fun c h => ⟨bA h.1, iB h.1, h.2.1, iB h.2.2⟩
  have fr : ∀ x ∈ IntermediateField.adjoin (Qb p) (insert η (L : Set F)), ∃ e ∈ W.A, e ≠ 0 ∧ x * e ∈ B := fun x m => by
    have l : ∀ x ∈ L, ∃ e ∈ W.A, e ≠ 0 ∧ x * e ∈ B := fun x m => (dk.2.2.2.2.1 x m).1.imp fun _ h => ⟨h.1, h.2.1, aB h.2.2⟩
    induction m using IntermediateField.adjoin_induction with
    | mem x h => exact h.elim (fun h => ⟨1, one_mem _, one_ne_zero, by simpa [h] using pB X⟩) (l x)
    | algebraMap x => exact l _ (L.algebraMap_mem x)
    | add x y _ _ h k =>
      obtain ⟨e, a1, a2, a3⟩ := h
      obtain ⟨d, b1, b2, b3⟩ := k
      exact ⟨_, mul_mem a1 b1, mul_ne_zero a2 b2, by convert add_mem (mul_mem a3 (aB b1)) (mul_mem b3 (aB a1)) using 1; ring⟩
    | mul x y _ _ h k =>
      obtain ⟨e, a1, a2, a3⟩ := h
      obtain ⟨d, b1, b2, b3⟩ := k
      exact ⟨_, mul_mem a1 b1, mul_ne_zero a2 b2, by convert mul_mem a3 b3 using 1; ring⟩
    | inv x _ h =>
      obtain ⟨e, a1, a2, a3⟩ := h
      obtain rfl | x0 := eq_or_ne x 0
      · exact ⟨e, a1, a2, by simp⟩
      obtain ⟨t, mt, r, r0, k⟩ := (iB a3).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero x0 a2))
      refine ⟨r, r.2, by simpa using r0, ?_⟩
      rw [show r.1 = x * e * t from k.symm, mul_assoc, inv_mul_cancel_left₀ x0]
      exact mul_mem (aB a1) (Algebra.adjoin_le (by simpa using a3) mt)
  have pt : ∀ c : Qb p, ‖c‖ < 1 → ∀ a ∈ W'.A, R (a * (s - algebraMap _ F c)) → R a := fun c l a m ⟨d, d1, d2, d3⟩ => by
    obtain ⟨-, -, q1, -⟩ := discRing_eq_const_add_parameter_mul vc dk l rfl
    obtain ⟨mt, t1, q2, q3⟩ := discRing_eq_const_add_parameter_mul vc dk' l rfl
    have t0 := lo_t0 dk c
    generalize s - algebraMap _ F c = t at *
    obtain ⟨β, β1, z, mz, ez⟩ := q2 η mη
    let b : W.A := ⟨_, h1_c vc dk β β1⟩
    have eb : aeval η (X - C b) = t * z := by rw [map_sub, aeval_X, aeval_C, sub_eq_iff_eq_add']; exact ez
    have dc : ∀ g : W.A[X], g = C (g.eval b) + (X - C b) * (g /ₘ (X - C b)) := fun g => by rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]
    have q : ∀ g : W.A[X], ∀ x ∈ W'.A, aeval η g = t * x → ∃ y ∈ W.A, x = y + z * aeval η (g /ₘ (X - C b)) := fun g x m e => by
      obtain ⟨γ, -, y, my, k⟩ := q1 _ (g.eval b).2
      rw [dc g, map_add, map_mul, eb, aeval_C, show algebraMap W.A F _ = _ from k] at e
      obtain rfl := q3 γ _ (sub_mem m (add_mem (le my) (mul_mem mz (bA (pB (g /ₘ (X - C b))))))) (by linear_combination e)
      exact ⟨y, my, mul_left_cancel₀ t0 (by rw [← e, map_zero]; ring)⟩
    obtain ⟨g, eg⟩ := Algebra.adjoin_mem_exists_aeval _ _ d3
    obtain ⟨y, my, ey⟩ := q g _ (mul_mem m (bA d1)) (by rw [eg]; ring)
    obtain ⟨u, mu, eu⟩ := q f 0 (zero_mem _) (by rw [f0, mul_zero])
    refine rr d1 d2 ⟨_, pB _, un _ _ _ (dc f) (by rw [eb, map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (eW ▸ t1) (w1 mz)) (by simp), ?_⟩
    convert sub_mem (mul_mem (aB my) (pB (f /ₘ (X - C b)))) (mul_mem (aB mu) (pB (g /ₘ (X - C b)))) using 1
    linear_combination aeval η (f /ₘ (X - C b)) * ey - aeval η (g /ₘ (X - C b)) * eu
  obtain ⟨m, m1, m2, m3⟩ := lo_min na (fun _ => dk.le) (lo_tot dk) (dk'.le mη) iη
  have sc : ∀ r : W.A[X], r.degree < m.degree → ∀ i, v (r.coeff i) ≤ v (aeval η r) := fun r d i => not_lt.1 fun l => by
    have l0 := (v.nonneg _).trans_lt l
    obtain ⟨j, -, hj⟩ := r.support.exists_max_image (fun i => v (r.coeff i)) ⟨i, mem_support_iff.2 fun e => by simp [e] at l0⟩
    obtain ⟨c, e⟩ := lo_val dk (r.coeff j).2
    replace hj : ∀ i, v (r.coeff i) ≤ ‖c‖ := fun i => (em _).elim (fun h => e ▸ hj i h) fun h => by simp [notMem_support_iff.1 h]
    have c0 := l0.trans_le (hj i)
    replace l := l.trans_le (hj i)
    have c1 : ‖c‖ ≤ 1 := e ▸ dk.le (r.coeff j).2
    obtain ⟨r, rfl⟩ := C_dvd_of_abs_coeff_le_norm vc dk (norm_pos_iff.1 c0) c1 hj
    rw [degree_C_mul (by simpa [Subtype.ext_iff] using c0)] at d
    rw [aeval_mul, aeval_C, map_mul, show v (algebraMap W.A F _) = _ from vc c, mul_lt_iff_lt_one_right c0] at l
    rw [coeff_C_mul, Subring.coe_mul, map_mul, vc] at e
    exact ((m3 r d l).1 j).ne (mul_left_cancel₀ c0.ne' (by rw [← e, mul_one]))
  have ev : ∀ g : W.A[X], aeval η (g %ₘ m) = aeval η g - aeval η m * aeval η (g /ₘ m) := fun g => by rw [eq_sub_iff_add_eq, ← map_mul, ← map_add, modByMonic_add_div]
  have vm : ∀ g : W.A[X], v (aeval η m * aeval η g) ≤ v (aeval η m) := fun g => by rw [map_mul]; exact mul_le_of_le_one_right (v.nonneg _) (dk'.le (bA (pB g)))
  have T : ∀ c : Qb p, c ≠ 0 → ‖c‖ ≤ 1 → v (aeval η m) ≤ ‖c‖ → ∀ g : W.A[X], v (aeval η g) ≤ ‖c‖ → c⁻¹ • aeval η (g %ₘ m) ∈ B := fun c c0 c1 c2 g l => by
    obtain ⟨r, e⟩ := C_dvd_of_abs_coeff_le_norm vc dk c0 c1 fun i => (sc _ (degree_modByMonic_lt g m1) i).trans (ev g ▸ abv_sub_le_of_le_of_le na l ((vm _).trans c2))
    rw [e, map_mul, aeval_C, show algebraMap W.A F _ = algebraMap _ F c from rfl, ← Algebra.smul_def, inv_smul_smul₀ c0]
    exact pB r
  have h1 := un m _ _ (modByMonic_add_div f m).symm (a0_lt dk.1 m2) (a0_lt dk.1 (m3 _ (degree_modByMonic_lt f m1) (by rw [ev, f0, zero_sub, v.map_neg]; exact (vm _).trans_lt m2)).2)
  have S : ∀ c : Qb p, c ≠ 0 → ‖c‖ ≤ 1 → v (aeval η m) ≤ ‖c‖ → ∀ b ∈ B, v b ≤ ‖c‖ → c⁻¹ • b * aeval η (f /ₘ m) ∈ B := fun c c0 c1 c2 b mb l => by
    obtain ⟨g, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ mb
    convert sub_mem (mul_mem (T c c0 c1 c2 g l) (pB (f /ₘ m))) (mul_mem (T c c0 c1 c2 f (by simp [f0])) (pB (g /ₘ m))) using 1
    simp only [ev, f0, Algebra.smul_def]; ring
  obtain ⟨δ, eδ⟩ := lo_val dk' (bA (pB m))
  rw [← eδ] at S m2
  have cn : ∀ (n : ℕ) (c : Qb p), c ≠ 0 → ‖c‖ ≤ 1 → ‖δ‖ ^ n < ‖c‖ → ∀ b ∈ B, v b ≤ ‖c‖ → R (c⁻¹ • b) := fun n => by
    induction n with
    | zero => exact fun c _ l k => absurd l (by simpa using k)
    | succ n ih =>
      intro c c0 c1 c2 b mb l
      rcases le_total ‖δ‖ ‖c‖ with k | k
      · exact ⟨_, pB _, h1, S c c0 c1 k b mb l⟩
      have d0 := (norm_pos_iff.2 c0).trans_le k
      have d1 := norm_pos_iff.1 d0
      have := ih (c / δ) (div_ne_zero c0 d1) (by rw [norm_div, div_le_one d0]; exact k) (by rwa [norm_div, lt_div_iff₀ d0, ← pow_succ]) _ (S δ d1 m2.le le_rfl b mb (l.trans k))
        (by rw [map_mul, a0_v1 dk.1 h1, mul_one, abv_smul_eq_norm_mul vc, norm_inv, norm_div, inv_mul_eq_div]; gcongr)
      rw [← smul_mul_assoc, smul_smul, show (c / δ)⁻¹ * δ⁻¹ = c⁻¹ by field_simp] at this
      exact rr (pB _) h1 this
  obtain ⟨e, me, e0, k⟩ := fr a (dk'.mL ma)
  obtain ⟨c, ec⟩ := lo_val dk me
  have c0 : 0 < ‖c‖ := ec ▸ v.pos e0
  have c1 : v (c⁻¹ • e) = 1 := by rw [abv_smul_eq_norm_mul vc, norm_inv, ← ec, inv_mul_cancel₀ c0.ne']
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one c0 m2
  refine lo_ind vc dk (fun e => ∀ a ∈ W'.A, R (a * e) → R a) (fun e o u a _ ⟨d, d1, d2, d3⟩ => ⟨d, d1, d2, by convert mul_mem d3 (aB u) using 1; field_simp⟩)
    (fun c l e h a m k => pt c l a m (h _ (mul_mem m (discRing_eq_const_add_parameter_mul vc dk' l rfl).1) (by rwa [mul_assoc]))) _ (lo_sat dk me _ c1.le) c1 a ma ?_
  rw [mul_smul_comm]
  exact cn n c (norm_pos_iff.1 c0) (ec ▸ dk.le me) hn _ k (by rw [map_mul, ec]; exact mul_le_of_le_one_left (v.nonneg _) (dk'.le ma))
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
