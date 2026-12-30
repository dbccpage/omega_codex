import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part16

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (val_mul_lt_of_le_one_of_lt mul_deriv_div_mem_and_val_le val_mul_deriv_div_sub_lt_one val_prime_eq_norm exists_val_smul_eq_one val_sub_pow_le_val_prime_of_nearly_regular_root exists_root_mod_p_level_succ val_normalForm_quotient_sub_lt_one val_pow_sub_self_sub_lt_one_of_one_add_smul_pow exists_seq_pow_eq_neg_prime_mul val_inv_smul_div_sub_div_lt_one)
open ProPGrothendieck.SurfaceActionLimitTower.A
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {O U : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t u a y : T.KK} {q : ℕ}
  {V V' W : ValuationSubring T.KK} {c c' : Qb p} {d : Y.Q}
theorem ordinary_valuation_lt_one_iff_of_act_eq (h : ∀ z, T.af d z ∈ V ↔ z ∈ V') (e : T.af d a = a) : V.valuation a < 1 ↔ V'.valuation a < 1 := by
  rw [← valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) h, RingHom.coe_coe, e]
theorem valuation_eq_one_iff_mem_and_inv_mem₂₁ (o : a ≠ 0) : V.valuation a = 1 ↔ a ∈ V ∧ a⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa)), le_antisymm_iff]
theorem div_mem_of_valuation_le₅ (h : V.valuation a ≤ V.valuation y) : a / y ∈ V := (V.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ h zero_le))
variable (H : mxH T v O P t)
include H
theorem ordinary_algebraMap_mem_regularAtPlacesSubring (c : Qb p) : algebraMap _ _ c ∈ regularAtPlacesSubring P := fun _ h => place_algebraMap_mem (H.pl h) c
theorem ordinary_act_mem_regularAtPlacesSubring (d : Y.Q) (m : a ∈ regularAtPlacesSubring P) : T.af d a ∈ regularAtPlacesSubring P := fun _ h => let ⟨_, b, e⟩ := H.mv h d; (e a).2 (m _ b)
theorem ordinary_inv_one_add_mem_regularAtPlacesSubring (m : a ∈ regularAtPlacesSubring P) (l : v a < 1) : (1 + a)⁻¹ ∈ regularAtPlacesSubring P := fun V h => by_contra fun n => by
  have := H.bd (c := -1) h m (by simpa [mxE, add_comm] using (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr n))
  rw [norm_neg, norm_one] at this
  exact l.not_ge this
omit H in
theorem ordinary_div_mem_regularAtPlacesSubring (m : a ∈ regularAtPlacesSubring P) (n : y ∈ regularAtPlacesSubring P) (h : ∀ V, P V → V.valuation y < 1 → V.valuation a ≤ V.valuation y) : a / y ∈ regularAtPlacesSubring P := fun V k =>
  div_mem_of_valuation_le₅ (((V.valuation_le_one_iff _).2 (n V k)).eq_or_lt.elim (fun e => e ▸ (V.valuation_le_one_iff _).2 (m V k)) (h V k))
theorem ordinary_valueAtPlace_pow (h : P V) (e : mxE V u c) (n : ℕ) : mxE V (u ^ n) (c ^ n) := by
  induction n with
  | zero => simp [mxE]
  | succ n i => simpa only [pow_succ] using place_valuation_mul_sub_lt_one (H.pl h) i e
variable (u1 : u ∈ regularAtPlacesSubring P) (u2 : u⁻¹ ∈ regularAtPlacesSubring P) (q0 : q ≠ 0) (uq : ∀ d, T.af d (u ^ q) = u ^ q) (d0 : D u ≠ 0) (d1 : ∀ a ∈ regularAtPlacesSubring P, D a / D u ∈ regularAtPlacesSubring P)
include uq
theorem ordinary_valueAtPlace_pow_of_same_fibre (h : P V) (h' : P V') (e : mxE V t c') (e' : mxE V' t c') (k : mxE V u c) : mxE V' (u ^ q) (c ^ q) :=
  let ⟨d, i⟩ := H.cj h h' e e'
  (ordinary_valuation_lt_one_iff_of_act_eq i (by rw [map_sub, uq, T.lin.1])).1 (ordinary_valueAtPlace_pow H h k q)
include u1 u2 q0 d0 d1
theorem ordinary_valuation_le_valuation_sub_algebraMap (h : P V) (e : mxE V u c) (w : T.KK) (l : V.valuation w < 1) : V.valuation w ≤ V.valuation (u - algebraMap _ _ c) := by
  obtain ⟨c', c1, e'⟩ := H.t2 h
  have t0 := v.ne_zero_iff.1 (H.t1 c' c1 ▸ one_ne_zero)
  have mt : t - algebraMap _ _ c' ∈ regularAtPlacesSubring P := fun V k => sub_mem (let ⟨_, _, i⟩ := H.t2 k; mem_place_of_valuation_sub_lt_one₃ (H.pl k) i) (ordinary_algebraMap_mem_regularAtPlacesSubring H c' V k)
  have mb := ordinary_div_mem_regularAtPlacesSubring (sub_mem (pow_mem u1 q) (ordinary_algebraMap_mem_regularAtPlacesSubring H (c ^ q))) mt fun V' k i => H.ur k i _ (ordinary_valueAtPlace_pow_of_same_fibre H uq h k e' i e)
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
    have s := fun a m => le (mul_mem (d1 a m) (mul_mem (ordinary_algebraMap_mem_regularAtPlacesSubring H (q : Qb p)⁻¹) (pow_mem u2 (q - 1))))
    have := V.valuation.map_add_lt (((map_mul ..).trans_le (mul_le_of_le_one_right' (s b mb))).trans_lt e') (((map_mul ..).trans_le (mul_le_of_le_one_right' (s x mt))).trans_lt o)
    rw [← k] at this
    simp at this
  rw [← mul_one (V.valuation x), ← b1, ← map_mul, g, map_pow, ← geom_sum₂_mul, map_mul] at r
  exact r.trans (mul_le_of_le_one_left' (le (sum_mem fun _ _ => mul_mem (pow_mem u1 _) (pow_mem (ordinary_algebraMap_mem_regularAtPlacesSubring H c) _))))
variable (uU : u ∈ fx (Qb p) T.af U) (h2 : ∀ V V' (c : Qb p), P V → P V' → mxE V u c → mxE V' u c → ∃ d ∈ U, ∀ z, T.af d z ∈ V ↔ z ∈ V')
include uU h2
theorem ordinary_exists_valuation_mul_div_eq_one (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af U) {M : Submonoid T.KK} (hM : ∀ V (c : Qb p), P V → mxE V u c → u - algebraMap _ _ c ∈ M) : ∃ g ∈ M, ∃ h ∈ M, ∀ V, P V → V.valuation (g * y / h) = 1 := by
  have f : {c : Qb p | ∃ V, P V ∧ mxE V u c ∧ V.valuation y ≠ 1}.Finite := by
    refine ((H.fn y0).biUnion (t := fun c' => {c : Qb p | ∃ V, P V ∧ mxE V t c' ∧ mxE V u c}) fun c' ⟨V, h, e, _⟩ => ?_).subset fun c ⟨V, h, e, n⟩ => let ⟨c', _, i⟩ := H.t2 h; Set.mem_biUnion ⟨V, h, i, n⟩ ⟨V, h, i, e⟩
    obtain ⟨b, k⟩ := H.res h (pow_mem u1 q V h)
    exact (Polynomial.nthRoots q b).finite_toSet.subset fun c ⟨V', h', e', i⟩ => (Polynomial.mem_nthRoots q0.bot_lt).2 (place_residue_unique (H.pl h) (ordinary_valueAtPlace_pow_of_same_fibre H uq h' h e' e i) k)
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
    rw [(ordinary_valuation_le_valuation_sub_algebraMap H u1 u2 q0 uq d0 d1 h e _ e').antisymm (H.ur h e' _ e)] at hk t0
    have w0 := (map_ne_zero _).1 t0
    have z0 := div_ne_zero y0 (zpow_ne_zero k w0)
    have m' : (y / (u - algebraMap _ _ c) ^ k) ^ p ∈ fx (Qb p) T.af U := div_pow y _ p ▸ div_mem m (pow_mem (zpow_mem (sub_mem uU (IntermediateField.algebraMap_mem _ c)) k) p)
    obtain ⟨g, g1, f, f1, r⟩ := ih z0 m' fun V' b h' i o => by
      obtain rfl | ne := eq_or_ne b c
      · obtain ⟨d, d2, j⟩ := h2 V V' b h h' e i
        have := (tower_mem_fixedField_iff T _ _).1 m' d d2
        rw [← pow_eq_one_iff_left hp.out.ne_zero, ← map_pow, valuation_eq_one_iff_mem_and_inv_mem₂₁ (pow_ne_zero _ z0), ← j, ← j, map_inv₀, this, ← valuation_eq_one_iff_mem_and_inv_mem₂₁ (pow_ne_zero _ z0), map_pow, map_div₀, map_zpow₀, hk, div_self (zpow_ne_zero _ t0), one_pow]
      · rw [map_div₀, map_zpow₀, hS V' b h' i (by simp [ne, o]), ((V'.valuation_le_one_iff _).2 (sub_mem u1 (ordinary_algebraMap_mem_regularAtPlacesSubring H c) V' h')).eq_of_not_lt fun l => ne (place_residue_unique (H.pl h') i l)]
        simp
    refine ⟨_, mul_mem g1 (pow_mem (hM V c h e) (-k).toNat), _, mul_mem f1 (pow_mem (hM V c h e) k.toNat), fun V' h' => ?_⟩
    rw [← Int.toNat_sub_toNat_neg k, zpow_sub₀ w0, zpow_natCast, zpow_natCast] at r
    rw [← r V' h']
    congr 1
    rw [div_div_eq_mul_div]; ring
theorem exists_polar_part_mem_fixed (pt : IsSpecialFibrePoint₂ p v W) (h1 : ∀ V (c : Qb p), P V → mxE V u c → v (u - algebraMap _ _ c) = 1 ∧ W.valuation (u - algebraMap _ _ c) < 1) (m : y ∈ fx (Qb p) T.af U) :
    ∃ a ∈ regularAtPlacesSubring P, a ∈ fx (Qb p) T.af U ∧ ∀ c : Qb p, c • (y - a) ∈ W → v (c • (y - a)) < 1 := by
  obtain rfl | y0 := eq_or_ne y 0
  · exact ⟨0, zero_mem _, m, by simp⟩
  obtain ⟨g, g1, h, k, r⟩ := ordinary_exists_valuation_mul_div_eq_one H u1 u2 q0 uq d0 d1 uU h2 y0 (pow_mem m p) (M := .closure {w | ∃ V, ∃ c : Qb p, P V ∧ mxE V u c ∧ u - algebraMap _ _ c = w}) fun V c a b => Submonoid.subset_closure ⟨V, c, a, b, rfl⟩
  replace r : y * g ∈ regularAtPlacesSubring P := fun V i => by
    have := mul_mem ((Submonoid.closure_le (S := (regularAtPlacesSubring P).toSubmonoid)).2 (by rintro _ ⟨_, c, -, -, rfl⟩; exact (regularAtPlacesSubring P).sub_mem u1 (ordinary_algebraMap_mem_regularAtPlacesSubring H c)) k V i) ((V.valuation_le_one_iff _).1 (r V i).le)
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
    refine ⟨_, ordinary_div_mem_regularAtPlacesSubring (sub_mem a1 (ordinary_algebraMap_mem_regularAtPlacesSubring H b)) (sub_mem u1 (ordinary_algebraMap_mem_regularAtPlacesSubring H c)) fun V' j l => ordinary_valuation_le_valuation_sub_algebraMap H u1 u2 q0 uq d0 d1 j l _ ?_, div_mem bL wL, ?_⟩
    · obtain ⟨d, d2, o⟩ := h2 V V' c i j e l
      exact (ordinary_valuation_lt_one_iff_of_act_eq o ((tower_mem_fixedField_iff T _ _).1 bL d d2)).1 f
    · rw [show y - (a - algebraMap _ _ b) / (u - algebraMap _ _ c) = (algebraMap _ _ b + (y * (u - algebraMap _ _ c) - a)) / (u - algebraMap _ _ c) by field]
      exact abv_smul_principalPart_lt_one pt H.na H.vc v1 v2 a3 b
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {τ : Y.Q →* Multiplicative ℤ_[p]} {l : ℕ} {d : Y.Q} {ζ : ℕ → Qb p} {x u y : T.KK} {W : ValuationSubring T.KK}
theorem mem_iff_toZModPow_eq_zero : d ∈ OrdinaryCyclicTowerLevel τ l ↔ PadicInt.toZModPow l (τ d).toAdd = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; rfl
theorem ordinary_isOpen_levelSubgroup_of_continuous_comp (h : Continuous (τ.comp (⊤ : Subgroup _).subtype)) (l : ℕ) : IsOpen (OrdinaryCyclicTowerLevel τ l : Set Y.Q) := by
  convert ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ l).comp_continuous (continuous_toAdd.comp (h.comp (continuous_id.subtype_mk fun _ => trivial)))).isOpen_fiber 0 using 1
  exact Set.ext fun _ => mem_iff_toZModPow_eq_zero
theorem ordinary_fixedField_level_le_succ : fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l) ≤ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (l + 1)) := fun a m => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ a).1 m d (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ l.le_succ) o)
theorem ordinary_pow_mem_fixedField_of_act_eq_smul {U : Subgroup Y.Q} {c : Qb p} {n : ℕ} {ε : Y.Q → ℕ} (z : c ^ n = 1) (h : ∀ d ∈ U, T.af d y = c ^ ε d • y) : y ^ n ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [map_pow, h d o, smul_pow, pow_right_comm, z, one_pow, one_smul]
theorem act_act_div_eq_pow_appr_smul {c : Qb p} (z : c ^ p ^ 1 = 1) {E : Y.Q → ℤ_[p]} (g : Y.Q) {U : Subgroup Y.Q} (hU : ∀ d ∈ U, g⁻¹ * d * g ∈ U) (h : ∀ d ∈ U, T.af d y = c ^ (E d).appr 1 • y) :
    ∀ d ∈ U, T.af d (T.af g y / y) = c ^ (E (g⁻¹ * d * g) - E d).appr 1 • (T.af g y / y) := fun d o => by
  have e : T.af d (T.af g y) = T.af g (T.af (g⁻¹ * d * g) y) := by
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  have c0 : c ≠ 0 := by rintro rfl; simp [hp.out.ne_zero] at z
  rw [map_div₀, e, h _ (hU d o), h d o, fieldAction_smul, pow_appr_eq_pow_of_toZModPow_eq (a := (E (g⁻¹ * d * g) - E d).appr 1 + (E d).appr 1) z (by rw [Nat.cast_add]; exact (sub_add_cancel _ _).symm.trans (congrArg (· + _) (map_sub _ _ _).symm)), pow_add]
  have := (map_ne_zero (algebraMap _ T.KK)).2 (pow_ne_zero ((E d).appr 1) c0)
  simp only [Algebra.smul_def, map_mul]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ this]
theorem isOrdinaryLevelParameter_pow_of_succ (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {R : Subring T.KK} (hR : ∀ {a}, a ∈ OrdinaryDiscRegularFunctions T x W ↔ a ∈ R) (l0 : l ≠ 0) (h : IsOrdinaryLevelParameter T x ζ τ W (l + 1) u) : IsOrdinaryLevelParameter T x ζ τ W l (u ^ p) := by
  obtain ⟨-, k, a, b, c⟩ := h
  refine ⟨l0, ⟨pow_ne_zero _ k.1, fun d => ?_⟩, hR.2 (pow_mem (hR.1 a) p), hR.2 (inv_pow u p ▸ pow_mem (hR.1 b) p), ?_⟩
  · rw [map_pow, k.2 d, smul_pow, pow_right_comm, (z l).2, ← pow_appr_eq_pow_of_toZModPow_eq (z l).1.pow_eq_one ((PadicInt.cast_toZModPow l _ l.le_succ _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p l.le_succ) _))]
  · rw [← geom_sum_mul, map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (sum_mem fun _ _ => pow_mem (by simpa using add_mem ((W.valuation_le_one_iff _).1 c.le) (one_mem W)) _))).trans_lt c
end
theorem ordinary_disc_ring_levels_kummer_logDeriv (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (kU : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (c2 : ProPGrothendieck.CurveTowers.A.P.C2) (c3 : ProPGrothendieck.CurveTowers.A.P.C3) : ProPGrothendieck.CurveTowers.A.P.ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ _ _ W _ => ∃ R : Subring T.KK, (∀ {a}, a ∈ OrdinaryDiscRegularFunctions T x W ↔ a ∈ R) ∧ (∀ c, algebraMap (Qb p) _ c ∈ R) ∧ (∀ a ∈ R, (∀ d, T.af d a ∈ R) ∧ (v a < 1 → (1 + a)⁻¹ ∈ R)) ∧
    ∀ l u L, IsOrdinaryLevelParameter T x ζ τ W l u → L = fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l) → (∃ f : ℕ → T.KK, f l = u ∧ (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (f k) ∧ v (f k) = 1) ∧ ∀ k ≠ 0, IsOrdinaryLevelParameter T x ζ τ W k (f k)) ∧ IsSmoothWithCoordinate v D L u ∧
      (∀ a ∈ R, D a / D u ∈ R) ∧ (∀ a ∈ R, a ∈ L → v a ≤ 1 → a ∈ W) ∧ (∀ y ≠ 0, y ^ p ∈ L → ∃ g ∈ L, g ≠ 0 ∧ g * y ∈ R ∧ (g * y)⁻¹ ∈ R) ∧ (∀ y ∈ L, ∃ a ∈ R, a ∈ L ∧ ∀ c : Qb p, c • (y - a) ∈ W → v (c • (y - a)) < 1) ∧
      ∀ H : Subgroup Y.Q, IsOpen (H : Set Y.Q) → H ≤ OrdinaryCyclicTowerLevel τ l → (∀ d ∈ OrdinaryCyclicTowerLevel τ l, d ∈ DistinguishedElements T v → d ∈ H) → IsSmoothWithCoordinate v D (fx (Qb p) T.af H) u ∧
        ∀ (e : H →* Multiplicative ℤ_[p]) n, Continuous e → (∃ y, Km T ζ e n y) ∧ ∀ y, Km T ζ e n y → D y / y ∈ fx (Qb p) T.af H ∧ ∀ r, v (p ^ n * D u) < r → IsLeadApproximation T v D ζ e (p ^ n * D y / y) r := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 W s co wm
  obtain ⟨s0, t, H⟩ := deriv_parameter_ne_zero_and_exists_coord ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨p1, -, p3, -⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨k1, k2⟩ := c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 W s co wm
  obtain ⟨r, rt, rk, -⟩ := oy.2.2.2.1 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  obtain ⟨l1, l2⟩ := ls p Y T v D ζ r x na vc z rt vi (Set.ext_iff.1 rk) gd.1 dx
  refine ⟨regularAtPlacesSubring _, p3 _, ordinary_algebraMap_mem_regularAtPlacesSubring H, fun a m => ⟨fun d => ordinary_act_mem_regularAtPlacesSubring H d m, ordinary_inv_one_add_mem_regularAtPlacesSubring H m⟩, ?_⟩
  rintro l u _ uk rfl
  obtain ⟨v1, q1, q2, q3, q4, q5⟩ := (k2 l uk.1).2 u uk
  have fam : ∃ f : ℕ → T.KK, f l = u ∧ (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (f k) ∧ v (f k) = 1) ∧ ∀ k ≠ 0, IsOrdinaryLevelParameter T x ζ τ W k (f k) := by
    have : ∀ k, ∃ w, (k = l → w = u) ∧ (Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k w ∧ v w = 1) ∧ (k ≠ 0 → IsOrdinaryLevelParameter T x ζ τ W k w) := fun k => by
      obtain rfl | n := eq_or_ne k l
      · exact ⟨u, fun _ => rfl, ⟨uk.2.1, v1⟩, fun _ => uk⟩
      obtain rfl | o := eq_or_ne k 0
      · exact ⟨1, (n · |>.elim), ⟨⟨one_ne_zero, fun d => by simp [PadicInt.appr]⟩, v.map_one⟩, (· rfl |>.elim)⟩
      obtain ⟨w, h⟩ := (k2 k o).1
      exact ⟨w, (n · |>.elim), ⟨h.2.1, ((k2 k o).2 w h).1⟩, fun _ => h⟩
    choose f f1 f2 f3 using this
    exact ⟨f, f1 l rfl, f2, f3⟩
  obtain ⟨f, rfl, f2, -⟩ := id fam
  have th := fun a (b : a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l)) => (c2 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 ⊤ f l (fun _ _ => trivial) uk.1 f2 a ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ a).1 b d o.1)).1
  generalize f l = u at *
  have d0 : D u ≠ 0 := fun o => by simp [o] at q2
  have ku : ∀ d, T.af d u = ζ l ^ (τ d).toAdd.appr l • u := fun d => uk.2.1.2 ⟨d, trivial⟩
  have uU : u ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l) := (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [ku, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z l).1.pow_eq_one (by simpa using mem_iff_toZModPow_eq_zero.1 o), pow_zero, one_smul]
  have uq := (tower_mem_fixedField_top_iff T _).1 (ordinary_pow_mem_fixedField_of_act_eq_smul (z l).1.pow_eq_one fun d _ => ku d)
  let U : OpenSubgroup Y.Q := ⟨OrdinaryCyclicTowerLevel τ l, ordinary_isOpen_levelSubgroup_of_continuous_comp ld.1 l⟩
  have sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l)) u := by
    obtain ⟨w, h⟩ := (l2 U).1
    obtain ⟨-, a, b⟩ := (s0_holds p _ v D _ Y.odd na vc w h).2 u uU
    refine b ((a v1.le).2 (le_antisymm (by simpa [v1] using (h.2.2.2.2 u uU).2) ?_))
    have := (th w h.1.1).trans h.1.2.1
    rwa [ProPGrothendieck.CurveTowers.A.P.th, map_div₀, map_mul, v1, one_mul, div_le_one (v.pos d0)] at this
  have d1 : ∀ a ∈ regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W), D a / D u ∈ regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) := fun a m => div_mul_div_cancel₀ (a := D a) (c := D u) s0 ▸ (regularAtPlacesSubring _).mul_mem ((p3 _).1 (p1 a ((p3 a).2 m))) ((p3 _).1 q1)
  have pv : ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → ∃ y, IsOrdinaryPointOver T v x W y ∧ ∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l), ∀ c : Qb p, mxE V a c → y a = c := fun V sz => by
    obtain ⟨d, h⟩ := (k1 (vl (algebraMap (Qb p) ℂ_[p]) · V) ⟨fun c => placeValue_algebraMap₄ _ sz.1 c, fun a m b n => by
      obtain ⟨c, e⟩ := H.res sz ((p3 a).1 m V sz)
      obtain ⟨c', e'⟩ := H.res sz ((p3 b).1 n V sz)
      simp only [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e', placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_add_sub_lt_one e e'), placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_mul_sub_lt_one sz.1 e e'), map_add, map_mul, and_self], fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩).1
    have : ∀ i : ℕ, IsOrdinaryPointOver T v x W ((vl (algebraMap (Qb p) ℂ_[p]) · V) ∘ T.af (d * T₀ ^ i)) := fun i => by
      induction i with
      | zero => simpa using h
      | succ i k => rw [pow_succ, ← mul_assoc, map_mul]; exact ((k1 _ k.1).2 k T₀).2 t0
    refine ⟨_, this ((-(τ d).toAdd).appr l), fun a m c e => ?_⟩
    rw [Function.comp_apply, (tower_mem_fixedField_iff T _ _).1 m _ (mem_iff_toZModPow_eq_zero.2 (by simp [τ1, show ∀ y : ℤ_[p], (y.appr l : ZMod (p ^ l)) = PadicInt.toZModPow l y from fun _ => rfl])), placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e]
    rfl
  have n1 : ∀ V (c : Qb p), PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → mxE V u c → ‖c - 1‖ < 1 := fun V c sz e => by
    obtain ⟨y, a, b⟩ := pv V sz
    have := (q3 c).2 ⟨y, a, b u uU c e⟩
    rwa [PadicComplex.coe_eq, ← map_one (algebraMap (Qb p) ℂ_[p]), ← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
  have h2 : ∀ V V' (c : Qb p), PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V' → mxE V u c → mxE V' u c → ∃ d ∈ OrdinaryCyclicTowerLevel τ l, ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun V V' c sz sz' e e' => by
    obtain ⟨y, a, b⟩ := pv V sz
    obtain ⟨y', a', b'⟩ := pv V' sz'
    obtain ⟨g, -, i⟩ := H.t2 sz
    obtain ⟨g', -, i'⟩ := H.t2 sz'
    obtain ⟨d, -, o⟩ := (q4 y y' a a').2 ((b u uU c e).trans (b' u uU c e').symm)
    have mt := (tower_mem_fixedField_iff T (OrdinaryCyclicTowerLevel τ l) t).2 fun d _ => H.tM d
    have := o t ((p3 t).2 fun V k => let ⟨_, _, i⟩ := H.t2 k; mem_place_of_valuation_sub_lt_one₃ k.1 i)
    rw [Function.comp_apply, H.tM, b t mt g i, b' t mt g' i'] at this
    obtain rfl := (algebraMap (Qb p) ℂ_[p]).injective this
    obtain ⟨d, j⟩ := H.cj sz sz' i i'
    have := (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) j _).2 e'
    rw [RingHom.coe_coe, map_sub, T.lin.1, ku, Algebra.smul_def] at this
    have := (mul_eq_right₀ (by rintro rfl; simpa using n1 V 0 sz e)).1 (place_residue_unique sz.1 (place_valuation_mul_sub_lt_one sz.1 (c := ζ l ^ (τ d).toAdd.appr l) (by simp) e) this)
    exact ⟨d, mem_iff_toZModPow_eq_zero.2 ((ZMod.natCast_eq_zero_iff _ _).2 ((z l).1.dvd_of_pow_eq_one _ this)), j⟩
  have u1 := (p3 _).1 uk.2.2.1
  have u2 := (p3 _).1 uk.2.2.2.1
  refine ⟨fam, sm, d1, fun a m n o => ?_, fun y y0 m => ?_, fun y => exists_polar_part_mem_fixed H u1 u2 (NeZero.ne _) uq d0 d1 uU h2 co.1 fun V c sz e => ?_, fun K ko kl ki => ?_⟩
  · obtain ⟨c, -, b, g, -⟩ := q5 a ((p3 a).2 m) fun d k => (tower_mem_fixedField_iff T _ a).1 n d k.2
    simpa using add_mem ((W.valuation_le_one_iff _).1 (g o).le) (co.1.2.2.1 _ ((b.2 ⟨0, rfl⟩).trans o))
  · obtain ⟨g, a, h, b, k⟩ := ordinary_exists_valuation_mul_div_eq_one H u1 u2 (NeZero.ne _) uq d0 d1 uU h2 y0 m (M := (fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ l)).toSubmonoid) fun V c _ _ => (fx _ _ _).sub_mem uU (IntermediateField.algebraMap_mem _ c)
    rw [mul_div_right_comm] at k
    have o : g / h * y ≠ 0 := fun o => H.ne.elim fun V i => by simpa [o] using k V i
    exact ⟨_, (fx _ _ _).div_mem a b, left_ne_zero_of_mul o, fun V i => ((valuation_eq_one_iff_mem_and_inv_mem₂₁ o).1 (k V i)).1, fun V i => ((valuation_eq_one_iff_mem_and_inv_mem₂₁ o).1 (k V i)).2⟩
  · have w := W.valuation.map_sub_lt uk.2.2.2.2 (a0_lt co.1 ((vc _).trans_lt (n1 V c sz e)))
    rw [map_sub (algebraMap (Qb p) T.KK), map_one (algebraMap (Qb p) T.KK), sub_sub_sub_cancel_right] at w
    exact ⟨le_antisymm (co.1.1 _ ((W.valuation_le_one_iff _).1 w.le)) (by simpa [ProPGrothendieck.CurveTowers.A.P.th, d0, v1] using th _ (sub_mem uU (IntermediateField.algebraMap_mem _ c))), w⟩
  · have sm' := (l2 U).2 ⟨K, ko⟩ kl (fun d o => ki d o.1 (rk.le o.2)) u sm
    refine ⟨sm', fun e n ce => ?_⟩
    obtain ⟨a, b⟩ := kU p Y T v D ζ r x na vc z rt vi (Set.ext_iff.1 rk) gd.1 dx ⟨K, ko⟩ e u n ce sm'
    refine ⟨a, fun y k => ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => ?_, fun r => (b r).1 y k⟩⟩
    rw [map_div₀, ← l1, k.2 ⟨d, o⟩, D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((z n).1.ne_zero (NeZero.ne _))))]
end ProPGrothendieck.CurveTowers.A.P
