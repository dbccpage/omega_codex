import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionLimitTower.A
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {O U : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t u a y : T.KK} {q : ℕ}
  {V V' W : ValuationSubring T.KK} {c c' : Qb p} {d : Y.Q}
theorem valuation_lt_one_iff_of_act_eq (h : ∀ z, T.af d z ∈ V ↔ z ∈ V') (e : T.af d a = a) : V.valuation a < 1 ↔ V'.valuation a < 1 := by
  rw [← valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) h, RingHom.coe_coe, e]
theorem valuation_eq_one_iff_mem_inv_mem₅ (o : a ≠ 0) : V.valuation a = 1 ↔ a ∈ V ∧ a⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa)), le_antisymm_iff]
theorem div_mem_valuationSubring_of_valuation_le₂ (h : V.valuation a ≤ V.valuation y) : a / y ∈ V := (V.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ h zero_le))
variable (H : mxH T v O P t)
include H
theorem algebraMap_mem_regularAtPlacesSubring (c : Qb p) : algebraMap _ _ c ∈ regularAtPlacesSubring P := fun _ h => place_algebraMap_mem (H.pl h) c
theorem act_mem_regularAtPlacesSubring (d : Y.Q) (m : a ∈ regularAtPlacesSubring P) : T.af d a ∈ regularAtPlacesSubring P := fun _ h => let ⟨_, b, e⟩ := H.mv h d; (e a).2 (m _ b)
theorem inv_one_add_mem_regularAtPlacesSubring (m : a ∈ regularAtPlacesSubring P) (l : v a < 1) : (1 + a)⁻¹ ∈ regularAtPlacesSubring P := fun V h => by_contra fun n => by
  have := H.bd (c := -1) h m (by simpa [mxE, add_comm] using (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr n))
  rw [norm_neg, norm_one] at this
  exact l.not_ge this
omit H in
theorem div_mem_regularAtPlacesSubring (m : a ∈ regularAtPlacesSubring P) (n : y ∈ regularAtPlacesSubring P) (h : ∀ V, P V → V.valuation y < 1 → V.valuation a ≤ V.valuation y) : a / y ∈ regularAtPlacesSubring P := fun V k =>
  div_mem_valuationSubring_of_valuation_le₂ (((V.valuation_le_one_iff _).2 (n V k)).eq_or_lt.elim (fun e => e ▸ (V.valuation_le_one_iff _).2 (m V k)) (h V k))
theorem valueAtPlace_pow (h : P V) (e : mxE V u c) (n : ℕ) : mxE V (u ^ n) (c ^ n) := by
  induction n with
  | zero => simp [mxE]
  | succ n i => simpa only [pow_succ] using place_valuation_mul_sub_lt_one (H.pl h) i e
variable (u1 : u ∈ regularAtPlacesSubring P) (u2 : u⁻¹ ∈ regularAtPlacesSubring P) (q0 : q ≠ 0) (uq : ∀ d, T.af d (u ^ q) = u ^ q) (d0 : D u ≠ 0) (d1 : ∀ a ∈ regularAtPlacesSubring P, D a / D u ∈ regularAtPlacesSubring P)
include uq
theorem valueAtPlace_pow_of_same_fibre (h : P V) (h' : P V') (e : mxE V t c') (e' : mxE V' t c') (k : mxE V u c) : mxE V' (u ^ q) (c ^ q) :=
  let ⟨d, i⟩ := H.cj h h' e e'
  (valuation_lt_one_iff_of_act_eq i (by rw [map_sub, uq, T.lin.1])).1 (valueAtPlace_pow H h k q)
include u1 u2 q0 d0 d1
theorem valuation_le_valuation_sub_algebraMap (h : P V) (e : mxE V u c) (w : T.KK) (l : V.valuation w < 1) : V.valuation w ≤ V.valuation (u - algebraMap _ _ c) := by
  obtain ⟨c', c1, e'⟩ := H.t2 h
  have t0 := v.ne_zero_iff.1 (H.t1 c' c1 ▸ one_ne_zero)
  have mt : t - algebraMap _ _ c' ∈ regularAtPlacesSubring P := fun V k => sub_mem (let ⟨_, _, i⟩ := H.t2 k; mem_place_of_valuation_sub_lt_one₃ (H.pl k) i) (algebraMap_mem_regularAtPlacesSubring H c' V k)
  have mb := div_mem_regularAtPlacesSubring (sub_mem (pow_mem u1 q) (algebraMap_mem_regularAtPlacesSubring H (c ^ q))) mt fun V' k i => H.ur k i _ (valueAtPlace_pow_of_same_fibre H uq h k e' i e)
  have g := mul_div_cancel₀ (u ^ q - algebraMap _ _ (c ^ q)) t0
  have r := H.ur h e' w l
  rw [mxE] at e'
  generalize t - algebraMap _ _ c' = x at *
  generalize (u ^ q - algebraMap _ _ (c ^ q)) / x = b at *
  have le := fun {a} (m : a ∈ regularAtPlacesSubring P) => (V.valuation_le_one_iff _).2 (m V h)
  have b1 : V.valuation b = 1 := (le mb).eq_of_not_lt fun o => by
    have u0 : u ≠ 0 := by rintro rfl; simp at d0
    have k : (1 : T.KK) = x * (D b / D u * (algebraMap (Qb p) _ (q : Qb p)⁻¹ * u⁻¹ ^ (q - 1))) + b * (D x / D u * (algebraMap (Qb p) _ (q : Qb p)⁻¹ * u⁻¹ ^ (q - 1))) := by
      have := congrArg D g
      have q1 : (q : T.KK) ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) _)]; exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 q0)
      rw [D.leibniz, map_sub, D.map_algebraMap, D.leibniz_pow] at this
      simp only [smul_eq_mul, nsmul_eq_mul, map_inv₀, map_natCast, inv_pow] at this ⊢
      field_simp
      linear_combination -this
    have s := fun a m => le (mul_mem (d1 a m) (mul_mem (algebraMap_mem_regularAtPlacesSubring H (q : Qb p)⁻¹) (pow_mem u2 (q - 1))))
    have := V.valuation.map_add_lt (((map_mul ..).trans_le (mul_le_of_le_one_right' (s b mb))).trans_lt e') (((map_mul ..).trans_le (mul_le_of_le_one_right' (s x mt))).trans_lt o)
    rw [← k] at this
    simp at this
  rw [← mul_one (V.valuation x), ← b1, ← map_mul, g, map_pow, ← geom_sum₂_mul, map_mul] at r
  exact r.trans (mul_le_of_le_one_left' (le (sum_mem fun _ _ => mul_mem (pow_mem u1 _) (pow_mem (algebraMap_mem_regularAtPlacesSubring H c) _))))
variable (uU : u ∈ fx (Qb p) T.af U) (h2 : ∀ V V' (c : Qb p), P V → P V' → mxE V u c → mxE V' u c → ∃ d ∈ U, ∀ z, T.af d z ∈ V ↔ z ∈ V')
include uU h2
theorem exists_valuation_mul_div_eq_one (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af U) {M : Submonoid T.KK} (hM : ∀ V (c : Qb p), P V → mxE V u c → u - algebraMap _ _ c ∈ M) : ∃ g ∈ M, ∃ h ∈ M, ∀ V, P V → V.valuation (g * y / h) = 1 := by
  have f : {c : Qb p | ∃ V, P V ∧ mxE V u c ∧ V.valuation y ≠ 1}.Finite := by
    refine ((H.fn y0).biUnion (t := fun c' => {c : Qb p | ∃ V, P V ∧ mxE V t c' ∧ mxE V u c}) fun c' ⟨V, h, e, _⟩ => ?_).subset fun c ⟨V, h, e, n⟩ => let ⟨c', _, i⟩ := H.t2 h; Set.mem_biUnion ⟨V, h, i, n⟩ ⟨V, h, i, e⟩
    obtain ⟨b, k⟩ := H.res h (pow_mem u1 q V h)
    exact (Polynomial.nthRoots q b).finite_toSet.subset fun c ⟨V', h', e', i⟩ => (Polynomial.mem_nthRoots q0.bot_lt).2 (place_residue_unique (H.pl h) (valueAtPlace_pow_of_same_fibre H uq h' h e' e i) k)
  obtain ⟨S, hS⟩ := f.exists_finset_coe
  replace hS : ∀ V c, P V → mxE V u c → c ∉ S → V.valuation y = 1 := fun V c h e n => by_contra fun o => n (hS.ge ⟨V, h, e, o⟩)
  clear f
  classical
  induction S using Finset.induction_on generalizing y with
  | empty => exact ⟨1, one_mem _, 1, one_mem _, fun V h => let ⟨c, e⟩ := H.res h (u1 V h); by simpa using hS V c h e (by simp)⟩
  | insert c S n ih =>
    by_cases x : ∃ V, P V ∧ mxE V u c
    swap
    · exact ih y0 m fun V b h e o => hS V b h e fun k => (Finset.mem_insert.1 k).elim (fun i => x ⟨V, h, i ▸ e⟩) o
    obtain ⟨V, h, e⟩ := x
    obtain ⟨c', c1, e'⟩ := H.t2 h
    obtain ⟨k, hk⟩ := H.dv h e' y0
    have t0 := (map_ne_zero V.valuation).2 (v.ne_zero_iff.1 (H.t1 c' c1 ▸ one_ne_zero))
    rw [(valuation_le_valuation_sub_algebraMap H u1 u2 q0 uq d0 d1 h e _ e').antisymm (H.ur h e' _ e)] at hk t0
    have w0 := (map_ne_zero _).1 t0
    have z0 := div_ne_zero y0 (zpow_ne_zero k w0)
    have m' : (y / (u - algebraMap _ _ c) ^ k) ^ p ∈ fx (Qb p) T.af U := div_pow y _ p ▸ div_mem m (pow_mem (zpow_mem (sub_mem uU (IntermediateField.algebraMap_mem _ c)) k) p)
    obtain ⟨g, g1, f, f1, r⟩ := ih z0 m' fun V' b h' i o => by
      obtain rfl | ne := eq_or_ne b c
      · obtain ⟨d, d2, j⟩ := h2 V V' b h h' e i
        have := (tower_mem_fixedField_iff T _ _).1 m' d d2
        rw [← pow_eq_one_iff_left hp.out.ne_zero, ← map_pow, valuation_eq_one_iff_mem_inv_mem₅ (pow_ne_zero _ z0), ← j, ← j, map_inv₀, this, ← valuation_eq_one_iff_mem_inv_mem₅ (pow_ne_zero _ z0), map_pow, map_div₀, map_zpow₀, hk, div_self (zpow_ne_zero _ t0), one_pow]
      · rw [map_div₀, map_zpow₀, hS V' b h' i (by simp [ne, o]), ((V'.valuation_le_one_iff _).2 (sub_mem u1 (algebraMap_mem_regularAtPlacesSubring H c) V' h')).eq_of_not_lt fun l => ne (place_residue_unique (H.pl h') i l)]
        simp
    refine ⟨_, mul_mem g1 (pow_mem (hM V c h e) (-k).toNat), _, mul_mem f1 (pow_mem (hM V c h e) k.toNat), fun V' h' => ?_⟩
    rw [← Int.toNat_sub_toNat_neg k, zpow_sub₀ w0, zpow_natCast, zpow_natCast] at r
    rw [← r V' h']
    congr 1
    rw [div_div_eq_mul_div]; ring
theorem exists_polar_part_fixed (pt : IsSpecialFibrePoint₂ p v W) (h1 : ∀ V (c : Qb p), P V → mxE V u c → v (u - algebraMap _ _ c) = 1 ∧ W.valuation (u - algebraMap _ _ c) < 1) (m : y ∈ fx (Qb p) T.af U) :
    ∃ a ∈ regularAtPlacesSubring P, a ∈ fx (Qb p) T.af U ∧ ∀ c : Qb p, c • (y - a) ∈ W → v (c • (y - a)) < 1 := by
  obtain rfl | y0 := eq_or_ne y 0
  · exact ⟨0, zero_mem _, m, by simp⟩
  obtain ⟨g, g1, h, k, r⟩ := exists_valuation_mul_div_eq_one H u1 u2 q0 uq d0 d1 uU h2 y0 (pow_mem m p) (M := .closure {w | ∃ V, ∃ c : Qb p, P V ∧ mxE V u c ∧ u - algebraMap _ _ c = w}) fun V c a b => Submonoid.subset_closure ⟨V, c, a, b, rfl⟩
  replace r : y * g ∈ regularAtPlacesSubring P := fun V i => by
    have := mul_mem ((Submonoid.closure_le (S := (regularAtPlacesSubring P).toSubmonoid)).2 (by rintro _ ⟨_, c, -, -, rfl⟩; exact (regularAtPlacesSubring P).sub_mem u1 (algebraMap_mem_regularAtPlacesSubring H c)) k V i) ((V.valuation_le_one_iff _).1 (r V i).le)
    rwa [mul_div_cancel₀ _ (by rintro rfl; simpa using r V i), mul_comm] at this
  clear y0
  induction g1 using Submonoid.closure_induction_left generalizing y with
  | one => exact ⟨y, by simpa using r, m, by simp⟩
  | mul_left w i g _ ih =>
    obtain ⟨V, c, i, e, rfl⟩ := i
    have wL := sub_mem uU (IntermediateField.algebraMap_mem _ c)
    obtain ⟨a, a1, a2, a3⟩ := ih (mul_mem m wL) (mul_assoc y _ g ▸ r)
    obtain ⟨b, f⟩ := H.res i (a1 V i)
    obtain ⟨v1, v2⟩ := h1 V c i e
    have := v.ne_zero_iff.1 (v1 ▸ one_ne_zero)
    have bL := sub_mem a2 (IntermediateField.algebraMap_mem _ b)
    refine ⟨_, div_mem_regularAtPlacesSubring (sub_mem a1 (algebraMap_mem_regularAtPlacesSubring H b)) (sub_mem u1 (algebraMap_mem_regularAtPlacesSubring H c)) fun V' j l => valuation_le_valuation_sub_algebraMap H u1 u2 q0 uq d0 d1 j l _ ?_, div_mem bL wL, ?_⟩
    · obtain ⟨d, d2, o⟩ := h2 V V' c i j e l
      exact (valuation_lt_one_iff_of_act_eq o ((tower_mem_fixedField_iff T _ _).1 bL d d2)).1 f
    · rw [show y - (a - algebraMap _ _ b) / (u - algebraMap _ _ c) = (algebraMap _ _ b + (y * (u - algebraMap _ _ c) - a)) / (u - algebraMap _ _ c) by field]
      exact abv_smul_principalPart_lt_one pt H.na H.vc v1 v2 a3 b
end ProPGrothendieck.CurveTowers.C
