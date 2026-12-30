import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' τ : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α ζ : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {a k m : ℕ} {d : Y.Q} {V V' V'' : ValuationSubring T.KK} {U : Subgroup Y.Q} {y : T.KK}
theorem l3_cs (h : PlaceRelationOverLayer T U V V') : PlaceRelationOverLayer T U V' V := h.elim fun d o => ⟨d⁻¹, inv_mem o.1, by rw [← o.2, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1]⟩
theorem tower_conjugatePlaces_trans (h : PlaceRelationOverLayer T U V V') (h' : PlaceRelationOverLayer T U V' V'') : PlaceRelationOverLayer T U V V'' := h.elim fun d o => h'.elim fun c q => ⟨c * d, mul_mem q.1 o.1, by rw [translate_mul_eq_translate_translate, o.2, q.2]⟩
theorem logDeriv_pow_eq_mul {F : Type} [Field F] [Algebra (Qb p) F] (D : Derivation (Qb p) F F) {y : F} (y0 : y ≠ 0) (n : ℕ) : D (y ^ n) / y ^ n = n * D y / y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [div_eq_iff (pow_ne_zero _ y0)] at ih
    rw [pow_succ, D.leibniz, ih]; push_cast; simp only [smul_eq_mul]; field_simp; ring
theorem abv_natCast_mul_logDeriv_le {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {N s} (h : IsSmoothWithCoordinate w D N s) {y : F} (y0 : y ≠ 0) {n : ℕ} (m : y ^ n ∈ N) : w (n * D y / y) ≤ w (D s) := by
  rw [← logDeriv_pow_eq_mul D y0, map_div₀, div_le_iff₀ (w.pos (pow_ne_zero _ y0)), mul_comm]
  exact (h.2.2.2.2 _ m).2
section
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include z
theorem exists_action_eq_rootOfUnity_pow_smul (y0 : y ≠ 0) (h : T.af d (y ^ p) = y ^ p) : ∃ i < p, T.af d y = ζ 1 ^ i • y := by
  obtain ⟨i, l, o⟩ := ((pow_one p ▸ (z 1).1 :).map_of_injective (algebraMap (Qb p) T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af d y / y) (by rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ y0)])
  exact ⟨i, l, by rw [Algebra.smul_def, map_pow, o, div_mul_cancel₀ _ y0]⟩
theorem unramified_of_conjugatePlaces (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af U) (c : PlaceRelationOverLayer T U V V') (u : IsUnramifiedAtPlace T y V) : IsUnramifiedAtPlace T y V' := fun g o => by
  obtain ⟨d, m, rfl⟩ := c
  obtain ⟨i, -, q⟩ := exists_action_eq_rootOfUnity_pow_smul z y0 (tower_mem_fixedField_iff₂.1 h d m)
  have := congrArg (T.af d) (u (d⁻¹ * g * d) (by rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, o, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1]))
  rw [← RingAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, q, tower_action_smul₂] at this
  exact smul_right_injective _ (pow_ne_zero _ ((z 1).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))) this
theorem l3_fix (su : Function.Surjective (t.prod t')) (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k)) (hK : ∀ d ∈ t.ker ⊓ t'.ker, T.af d y = y) {ε σ} (e1 : t ε = ofAdd ((p : ℤ_[p]) ^ a)) (e2 : t' ε = 1)
    (s1 : t σ = 1) (s2 : t' σ = ofAdd ((p : ℤ_[p]) ^ k)) (hε : T.af ε y = y) (hσ : T.af σ y = y) : y ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) := tower_mem_fixedField_iff₂.2 fun d m => by
  let S := (MulAction.stabilizer _ y).comap T.af
  obtain ⟨⟨x, hx⟩, x', hx'⟩ := mem_lv_iff_pow_dvd.1 m
  obtain ⟨u, hu⟩ := g2_as x 1
  obtain ⟨u', hu'⟩ := g2_as x' 1
  obtain ⟨g, o⟩ := su (ofAdd (p ^ a * u), ofAdd (p ^ k * u'))
  have g1 : t g = _ := congrArg Prod.fst o
  have g2 : t' g = _ := congrArg Prod.snd o
  obtain ⟨i, -, q⟩ := exists_action_eq_rootOfUnity_pow_smul z y0 (tower_mem_fixedField_iff₂.1 h g (mem_lv_iff_pow_dvd.2 (by simp [g1, g2])))
  have pw : ∀ n : ℕ, T.af (g ^ n) y = (ζ 1 ^ n) ^ i • y := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, RingAut.mul_apply, q, tower_action_smul₂, ih, smul_smul, pow_succ', mul_pow]
  have m1 : ε ^ x.appr 1 * σ ^ x'.appr 1 * g ^ p ∈ S := mul_mem (mul_mem (pow_mem hε _) (pow_mem hσ _)) (show T.af _ y = y by rw [pw, (z 0).2, ← pow_one (ζ 0), ← pow_zero p, (z 0).1.1]; simp)
  refine (S.mul_mem_cancel_left (inv_mem m1)).1 (hK _ ⟨t.eq_iff.1 (toAdd.injective ?_), t'.eq_iff.1 (toAdd.injective ?_)⟩)
  · simp only [map_mul, map_pow, e1, s1, g1, hx, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]; linear_combination p ^ a * hu
  · simp only [map_mul, map_pow, e2, s2, g2, hx', toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]; linear_combination p ^ k * hu'
variable (h : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (m + 1) y)
include h
theorem action_eq_rootOfUnity_pow_smul_of_dvd {n : ℕ} (o : (p : ℤ_[p]) ^ (m + 1) ∣ (τ d).toAdd - p ^ m * n) : T.af d y = ζ 1 ^ n • y := by
  have q : ∀ m, ζ (m + 1) ^ p ^ m = ζ 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, (z _).2, ih]
  rw [← q m, ← pow_mul, ← g2_ap (z _).1.1 (z := (τ d).toAdd) (by exact_mod_cast o)]
  exact h.2 ⟨d, trivial⟩
theorem l3_k1 (o : τ d = 1) : T.af d y = y := by simpa using action_eq_rootOfUnity_pow_smul_of_dvd z h (n := 0) (by simp [o])
theorem action_pow_eq_of_dvd (o : (p : ℤ_[p]) ^ m ∣ (τ d).toAdd) : T.af d (y ^ p) = y ^ p := by
  obtain ⟨x, hx⟩ := o
  rw [map_pow, action_eq_rootOfUnity_pow_smul_of_dvd z h (n := x.appr 1) (by rw [hx, ← mul_sub, pow_add]; exact mul_dvd_mul_left _ (g2_as x 1)), smul_pow, ← pow_mul, mul_comm, pow_mul, show ζ 1 ^ p = 1 by simpa using (z 1).1.1, one_pow, one_smul]
theorem pow_prime_pow_succ_mem_fixedField_top : y ^ p ^ (m + 1) ∈ fx (Qb p) T.af ⊤ := tower_mem_fixedField_iff₂.2 fun d o => by
  rw [map_pow, h.2 ⟨d, o⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, (z _).1.1, one_pow, one_smul]
end
theorem l3_st (ab : IsUnramifiedClassBasis T t t') (h : IsPlaceTrivialOnConstants (Qb p) V) (o : mv T d V = V) : d ∈ t.ker ⊓ t'.ker := ab.2.2.2.2.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨V, h, o⟩))
theorem action_eq_self_of_unramified_everywhere (ab : IsUnramifiedClassBasis T t t') (h : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → IsUnramifiedAtPlace T y V) : ∀ d ∈ t.ker ⊓ t'.ker, T.af d y = y :=
  ab.2.2.2.2.le.trans (Subgroup.topologicalClosure_minimal _ (t := (MulAction.stabilizer _ y).comap T.af) ((Subgroup.closure_le _).2 fun d ⟨V, a, b⟩ => h V a d b) (Subgroup.isClosed_of_isOpen _ (T.lin.2 y)))
variable (t t' e α k) in
open Classical in
def l3c (V : ValuationSubring T.KK) (a : ℕ) : Qb p := if PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O V then 0 else if ‖us t t' e α k V a‖ ≤ 1 then 0 else -ws t t' e α k V a / us t t' e α k V a
variable (t t' e α k a) in
def towerFieldAddSubgroup : AddSubgroup T.KK := .closure {x | ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ x = p * (fs t t' e α k V a - algebraMap _ _ (l3c t t' e α k V a))}
variable (t t' e α k a) in
def towerFieldAuxAddSubgroup : AddSubgroup T.KK := towerFieldAddSubgroup t t' e α a k ⊔ (algebraMap (Qb p) T.KK).range.toAddSubgroup
theorem algebraMap_mem_towerFieldAuxAddSubgroup (c : Qb p) : algebraMap _ _ c ∈ towerFieldAuxAddSubgroup t t' e α a k := AddSubgroup.mem_sup_right (T := (algebraMap (Qb p) T.KK).range.toAddSubgroup) ⟨c, rfl⟩
theorem exists_sub_algebraMap_mem_towerFieldAddSubgroup (h : y ∈ towerFieldAuxAddSubgroup t t' e α a k) : ∃ c : Qb p, y - algebraMap _ _ c ∈ towerFieldAddSubgroup t t' e α a k := by
  obtain ⟨x, m, _, ⟨c, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
  exact ⟨c, by rwa [add_sub_cancel_right]⟩
theorem l3_y (h : IsPlaceTrivialOnConstants (Qb p) V) {n : ℤ} (o : (p : ℤ) ∣ n) : n • fs t t' e α k V a ∈ towerFieldAuxAddSubgroup t t' e α a k := by
  obtain ⟨n, rfl⟩ := o
  rw [mul_comm, mul_smul]
  have m : _ ∈ towerFieldAddSubgroup t t' e α a k := AddSubgroup.subset_closure ⟨V, h, rfl⟩
  refine zsmul_mem ?_ n
  convert add_mem (show _ ∈ towerFieldAuxAddSubgroup t t' e α a k from AddSubgroup.mem_sup_left m) (algebraMap_mem_towerFieldAuxAddSubgroup ((p : Qb p) * l3c t t' e α k V a)) using 1
  simp only [map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast]; ring
theorem logDeriv_sub_sum_mem_towerFieldAuxAddSubgroup (w5 : W5) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) {I : Type} [Fintype I] (W : I → ValuationSubring T.KK) (pl : ∀ i, IsPlaceTrivialOnConstants (Qb p) (W i))
    (ne : ∀ i j, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (W i) (W j) → i = j) (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k)) (u : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → IsUnramifiedAtPlace T y V ∨ ∃ i, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (W i) V) :
    ∃ m : I → ℤ, (p : ℤ) ∣ ∑ i, m i ∧ (∀ i, (p : ℤ) ∣ m i ↔ IsUnramifiedAtPlace T y (W i)) ∧ (α a)⁻¹ • (p * e.D y / y) - ∑ i, m i • fs t t' e α k (W i) a ∈ towerFieldAuxAddSubgroup t t' e α a k := by
  classical
  obtain ⟨n, V, r, r0, ⟨c, hc⟩, r1, r2⟩ := w5 p Y T t t' e ab ok (lvO ab a k) (ker_inf_ker_le_level a k) 1 y y0 (by rwa [pow_one])
  have w2 := (w2_holds p Y T t t' e ab ok (lvO ab a k) (ker_inf_ker_le_level a k)).2.1
  simp only [pow_one, lvO] at hc r1 r2 w2
  have key : ∀ (M : Type) [AddCommGroup M] (S : AddSubgroup M) (g : _ → M), (∀ j i, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (V j) (W i) → g (V j) = g (W i)) → (∀ j, (p : ℤ) ∣ r j → r j • g (V j) ∈ S) →
      ∑ j, r j • g (V j) - ∑ i, (∑ j, if PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (V j) (W i) then r j else 0) • g (W i) ∈ S := fun M _ S g g1 g2 => by
    simp only [sum_smul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    by_cases o : ∃ i, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (V j) (W i)
    · obtain ⟨i, o⟩ := o
      rw [sum_eq_single i (fun i' _ q => by rw [if_neg fun s => q (ne _ _ (tower_conjugatePlaces_trans (l3_cs s) o)), zero_smul]) (by simp), if_pos o, g1 j i o, sub_self]
      exact zero_mem _
    · rw [sum_eq_zero fun i _ => by rw [if_neg fun s => o ⟨i, s⟩, zero_smul], sub_zero]
      exact g2 j ((r1 j).2.1.2 ((u _ (r1 j).1).resolve_right fun ⟨i, s⟩ => o ⟨i, l3_cs s⟩))
  refine ⟨fun i => ∑ j, if PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (V j) (W i) then r j else 0, ?_, fun i => ?_, ?_⟩
  · simpa [r0, Int.mem_zmultiples_iff] using key ℤ (AddSubgroup.zmultiples p) 1 (fun _ _ _ => rfl) fun j o => by simpa [Int.mem_zmultiples_iff] using o
  · beta_reduce
    by_cases o : ∃ j, PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) (V j) (W i)
    · obtain ⟨j, o⟩ := o
      rw [sum_eq_single j (fun j' _ q => if_neg fun s => q ((r1 _).2.2 _ (tower_conjugatePlaces_trans s (l3_cs o)))) (by simp), if_pos o, (r1 j).2.1]
      exact ⟨unramified_of_conjugatePlaces z y0 h o, unramified_of_conjugatePlaces z y0 h (l3_cs o)⟩
    · rw [sum_eq_zero fun j _ => if_neg fun s => o ⟨j, s⟩]
      exact iff_of_true (dvd_zero _) ((r2 _ (pl i)).resolve_right o)
  · have := add_mem (key _ (towerFieldAuxAddSubgroup t t' e α a k) (fs t t' e α k · a) (fun j i o => ?_) fun j => l3_y (r1 j).1) (algebraMap_mem_towerFieldAuxAddSubgroup ((α a)⁻¹ * c))
    · convert this using 1
      rw [sub_eq_iff_eq_add.1 hc]
      simp only [fs, mul_add, mul_sum, Algebra.smul_def, map_mul, algebraMap_int_eq, eq_intCast]; ring_nf
    · by_cases q : PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) e.O (V j)
      · simp only [fs, El.φ, if_pos q, if_pos (tower_conjugatePlaces_trans q o)]
      · have q' := fun s => q (tower_conjugatePlaces_trans s (l3_cs o))
        have := (w2 _ _ (r1 j).1 (pl i) q q').1 o
        simp only [fs, El.φ, if_neg q, if_neg q', this.1, this.2]
section
omit [Algebra (Qb p) Ω]
variable (na : IsNonarchimedean v)
variable (p) in
def l3S : AddSubgroup Ω where
  carrier := {x | v x ^ 2 * p ≤ 1}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' := fun {x y} (h : v x ^ 2 * p ≤ 1) (h' : v y ^ 2 * p ≤ 1) => show v (x + y) ^ 2 * p ≤ 1 by
    rcases le_max_iff.1 (na x y) with o | o
    exacts [le_trans (by gcongr) h, le_trans (by gcongr) h']
variable (p2 : p ≠ 2)
include p2
theorem l3_p3 : (3 : ℝ) ≤ p := by have := hp.out.two_le; exact_mod_cast (by omega : 3 ≤ p)
theorem mem_of_abs_mul_le_three_halves {x : Ω} (h : v x * p ≤ 3 / 2) : x ∈ l3S p na := by
  have := l3_p3 p2
  refine le_of_mul_le_mul_right (a := (p : ℝ)) ?_ (by linarith)
  nlinarith [mul_nonneg (v.nonneg x) (by linarith : (0 : ℝ) ≤ p)]
omit p2 in
theorem l3_at : Tendsto (fun a : ℕ => p ^ a) L.F atTop := (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).mono_left L.le
omit p2 in
theorem l3_ev (C : ℝ) : ∀ᶠ a in L.F, ∀ r : ℝ, r ^ p ^ a ≤ C → r ≤ 3 / 2 :=
  (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).comp l3_at).eventually_ge_atTop C).mono fun _ o _ h => le_of_pow_le_pow_left₀ (pow_ne_zero _ hp.out.ne_zero) (by norm_num) (h.trans o)
theorem l3_big {g : ℕ → Ω} {M : ℝ} (h : ∀ a, v (g a) * p ^ (a + 1) ≤ M) : ∀ᶠ a in L.F, g a ∈ l3S p na :=
  ((tendsto_natCast_atTop_atTop.comp l3_at).eventually_ge_atTop M).mono fun a o => mem_of_abs_mul_le_three_halves na p2 (by
    have := l3_p3 p2
    refine le_trans (le_of_mul_le_mul_right (a := (p : ℝ) ^ a) ?_ (by positivity)) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [mul_assoc, ← pow_succ', one_mul]
    exact (h a).trans (by simpa using o))
theorem l3_null {g : ℕ → Ω} (h : ∀ᶠ a in L.F, g a ∈ l3S p na) : L.HasLimitInField g 0 :=
  LimitField₂.hasLimitInField_zero_of_tendsto (squeeze_zero' (.of_forall fun _ => by positivity) (h.mono fun a (o : _ ≤ (1 : ℝ)) => pow_le_pow_left₀ (v.nonneg _) (by have := l3_p3 p2; nlinarith [v.nonneg (g a), sq_nonneg (v (g a))]) _)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)).comp l3_at))
end
section
variable {w : AbsoluteValue T.KK ℝ} (hw : ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖)
omit hp in
theorem norm_prime_eq_inv₅ [Fact p.Prime] : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
include hw
theorem l3_wp : w p = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap (Qb p) _), hw, norm_prime_eq_inv₅]
theorem absoluteValue_inv_smul_eq_div_norm (c : Qb p) (x) : w (c⁻¹ • x) = w x / ‖c‖ := by rw [Algebra.smul_def, map_mul, hw, norm_inv, inv_mul_eq_div]
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (hα : TendsToPeriod t e w ζ α)
include z hα
theorem l3_t1 (lu : CurveTowers.T.K.SmoothLayersFormModPower) (na : IsNonarchimedean w) : ∃ M, ∀ a y, Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) y → w ((α a)⁻¹ • (p * e.D y / y) - 1) * p ^ (a + 1) ≤ M := by
  obtain ⟨⟨s, hs⟩, a0, h⟩ := hα
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have a1 := norm_pos_iff.2 a0
  have lu := fun m => (lu p Y T w e.D ζ ⊤ s na hw z hs).2.2.2 _ m (h 0).2.1
  refine ⟨(w (e.D s) + ‖α 0‖) / ‖α 0‖, fun a y o => ?_⟩
  obtain ⟨m, h1, h2⟩ := (((lu (a + 1)).2 ((w (e.D s) + ‖α 0‖) / p ^ (a + 1)) y o (by
    rw [map_mul, map_pow, l3_wp hw, inv_pow, inv_mul_eq_div]; gcongr; linarith)).2.and (h a).2.2).exists
  obtain ⟨x, hx⟩ := (lu m).1
  have := (na _ _).trans (max_le ((h2 x hx).le.trans (by gcongr; linarith [w.nonneg (e.D s)])) ((w.map_neg _).trans_le (h1 x hx).le))
  have a2 : algebraMap (Qb p) T.KK (α a) ≠ 0 := by simpa using norm_pos_iff.1 ((h a).1 ▸ by positivity)
  rw [show _ + _ = algebraMap (Qb p) T.KK (p ^ a * α a) * ((α a)⁻¹ • (p * e.D y / y) - 1) by simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, map_inv₀]; field_simp; ring,
    map_mul, hw, norm_mul, norm_pow, norm_prime_eq_inv₅, inv_pow, (h a).1, le_div_iff₀ (by positivity)] at this
  rw [le_div_iff₀ a1]
  refine le_of_eq_of_le ?_ this
  field_simp
theorem l3_t2 : ∃ M, ∀ a y, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (k + 1) y → w ((α a)⁻¹ • (p * e.D y / y)) * p ^ (a + 1) ≤ M := by
  obtain ⟨⟨s, hs⟩, a0, h⟩ := hα
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have a1 := norm_pos_iff.2 a0
  refine ⟨w (e.D s) * (p ^ (k + 1) / ‖α 0‖), fun a y o => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (abv_natCast_mul_logDeriv_le hs o.1 (pow_prime_pow_succ_mem_fixedField_top z o)) (by positivity))⟩
  simp only [absoluteValue_inv_smul_eq_div_norm hw, (h a).1, map_div₀, map_mul, Nat.cast_pow, map_pow, l3_wp hw, inv_pow]
  field_simp
  ring
end
end ProPGrothendieck.CurveTowers.U
