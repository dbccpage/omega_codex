import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionLimitTower.A
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {τ : Y.Q →* Multiplicative ℤ_[p]} {l : ℕ} {d : Y.Q} {ζ : ℕ → Qb p} {x u y : T.KK} {W : ValuationSubring T.KK}
theorem mem_kernel_iff_toZModPow_eq_zero : d ∈ CyclicTowerLevel τ l ↔ PadicInt.toZModPow l (τ d).toAdd = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; rfl
theorem isOpen_levelSubgroup_of_continuous_comp (h : Continuous (τ.comp (⊤ : Subgroup _).subtype)) (l : ℕ) : IsOpen (CyclicTowerLevel τ l : Set Y.Q) := by
  convert ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ l).comp_continuous (continuous_toAdd.comp (h.comp (continuous_id.subtype_mk fun _ => trivial)))).isOpen_fiber 0 using 1
  exact Set.ext fun _ => mem_kernel_iff_toZModPow_eq_zero
theorem fixedField_level_le_succ : fx (Qb p) T.af (CyclicTowerLevel τ l) ≤ fx (Qb p) T.af (CyclicTowerLevel τ (l + 1)) := fun a m => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ a).1 m d (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ l.le_succ) o)
theorem pow_mem_fixedField_of_act_eq_smul {U : Subgroup Y.Q} {c : Qb p} {n : ℕ} {ε : Y.Q → ℕ} (z : c ^ n = 1) (h : ∀ d ∈ U, T.af d y = c ^ ε d • y) : y ^ n ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [map_pow, h d o, smul_pow, pow_right_comm, z, one_pow, one_smul]
theorem act_act_div_eq_pow_appr_smul_on_level {c : Qb p} (z : c ^ p ^ 1 = 1) {E : Y.Q → ℤ_[p]} (g : Y.Q) (h : ∀ d ∈ CyclicTowerLevel τ l, T.af d y = c ^ (E d).appr 1 • y) :
    ∀ d ∈ CyclicTowerLevel τ l, T.af d (T.af g y / y) = c ^ (E (g⁻¹ * d * g) - E d).appr 1 • (T.af g y / y) := fun d o => by
  have e : T.af d (T.af g y) = T.af g (T.af (g⁻¹ * d * g) y) := by
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  have c0 : c ≠ 0 := by rintro rfl; simp [hp.out.ne_zero] at z
  rw [map_div₀, e, h _ (by simpa [mem_kernel_iff_toZModPow_eq_zero] using o), h d o, fieldAction_smul, pow_appr_eq_pow_of_toZModPow_eq (a := (E (g⁻¹ * d * g) - E d).appr 1 + (E d).appr 1) z (by rw [Nat.cast_add]; exact (sub_add_cancel _ _).symm.trans (congrArg (· + _) (map_sub _ _ _).symm)), pow_add]
  have := (map_ne_zero (algebraMap _ T.KK)).2 (pow_ne_zero ((E d).appr 1) c0)
  simp only [Algebra.smul_def, map_mul]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ this]
theorem isLevelParameter_pow_of_succ (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {R : Subring T.KK} (hR : ∀ {a}, a ∈ DiscRegularFunctions₂ T x W ↔ a ∈ R) (l0 : l ≠ 0) (h : IsLevelParameter T x ζ τ W (l + 1) u) : IsLevelParameter T x ζ τ W l (u ^ p) := by
  obtain ⟨-, k, a, b, c⟩ := h
  refine ⟨l0, ⟨pow_ne_zero _ k.1, fun d => ?_⟩, hR.2 (pow_mem (hR.1 a) p), hR.2 (inv_pow u p ▸ pow_mem (hR.1 b) p), ?_⟩
  · rw [map_pow, k.2 d, smul_pow, pow_right_comm, (z l).2, ← pow_appr_eq_pow_of_toZModPow_eq (z l).1.pow_eq_one ((PadicInt.cast_toZModPow l _ l.le_succ _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p l.le_succ) _))]
  · rw [← geom_sum_mul, map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (sum_mem fun _ _ => pow_mem (by simpa using add_mem ((W.valuation_le_one_iff _).1 c.le) (one_mem W)) _))).trans_lt c
end
theorem disc_ring_levels_kummer_logDeriv (ds : G.ResidueDiscLemma) (fr : G.TowerFrameLemma) (pt : O.DiscPointsLemma) (c2 : C2) (c3 : C3) : ForAllCyclicDiscData fun p _ _ T v D x ζ τ _ _ W _ => ∃ R : Subring T.KK, (∀ {a}, a ∈ DiscRegularFunctions₂ T x W ↔ a ∈ R) ∧ (∀ c, algebraMap (Qb p) _ c ∈ R) ∧ (∀ a ∈ R, (∀ d, T.af d a ∈ R) ∧ (v a < 1 → (1 + a)⁻¹ ∈ R)) ∧
    ∀ l u L, IsLevelParameter T x ζ τ W l u → L = fx (Qb p) T.af (CyclicTowerLevel τ l) → (∃ f : ℕ → T.KK, f l = u ∧ (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (f k) ∧ v (f k) = 1) ∧ ∀ k ≠ 0, IsLevelParameter T x ζ τ W k (f k)) ∧ IsSmoothWithCoordinate v D L u ∧
      (∀ a ∈ R, D a / D u ∈ R) ∧ (∀ a ∈ R, a ∈ L → v a ≤ 1 → a ∈ W) ∧ (∀ y ≠ 0, y ^ p ∈ L → ∃ g ∈ L, g ≠ 0 ∧ g * y ∈ R ∧ (g * y)⁻¹ ∈ R) ∧ (∀ y ∈ L, ∃ a ∈ R, a ∈ L ∧ ∀ c : Qb p, c • (y - a) ∈ W → v (c • (y - a)) < 1) ∧
      ∀ (e : CyclicTowerLevel τ l →* Multiplicative ℤ_[p]) n, Continuous e → (∃ y, Km T ζ e n y) ∧ ∀ y, Km T ζ e n y → D y / y ∈ L ∧ ∀ r, v (p ^ n * D u) < r → IsLeadApproximation T v D ζ e (p ^ n * D y / y) r := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 W s co wm
  obtain ⟨s0, t, H⟩ := deriv_ne_zero_and_exists_disc_parameter ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨p1, -, p3, -⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨k1, k2⟩ := c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 W s co wm
  obtain ⟨r, rt, rk, -⟩ := (fr p Y T v D x auxiliaryFullCondition na vc mx dx oy).2.2 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  obtain ⟨l1, l2⟩ := allLayersSmoothWithCoordinate_holds p Y T v D ζ r x na vc z rt vi (Set.ext_iff.1 rk) gd.1 dx
  refine ⟨regularAtPlacesSubring _, p3 _, algebraMap_mem_regularAtPlacesSubring H, fun a m => ⟨fun d => act_mem_regularAtPlacesSubring H d m, inv_one_add_mem_regularAtPlacesSubring H m⟩, ?_⟩
  rintro l u _ uk rfl
  obtain ⟨v1, q1, q2, q3, q4, q5⟩ := (k2 l uk.1).2 u uk
  have fam : ∃ f : ℕ → T.KK, f l = u ∧ (∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (f k) ∧ v (f k) = 1) ∧ ∀ k ≠ 0, IsLevelParameter T x ζ τ W k (f k) := by
    have : ∀ k, ∃ w, (k = l → w = u) ∧ (Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k w ∧ v w = 1) ∧ (k ≠ 0 → IsLevelParameter T x ζ τ W k w) := fun k => by
      obtain rfl | n := eq_or_ne k l
      · exact ⟨u, fun _ => rfl, ⟨uk.2.1, v1⟩, fun _ => uk⟩
      obtain rfl | o := eq_or_ne k 0
      · exact ⟨1, (n · |>.elim), ⟨⟨one_ne_zero, fun d => by simp [PadicInt.appr]⟩, v.map_one⟩, (· rfl |>.elim)⟩
      obtain ⟨w, h⟩ := (k2 k o).1
      exact ⟨w, (n · |>.elim), ⟨h.2.1, ((k2 k o).2 w h).1⟩, fun _ => h⟩
    choose f f1 f2 f3 using this
    exact ⟨f, f1 l rfl, f2, f3⟩
  obtain ⟨f, rfl, f2, -⟩ := id fam
  have th := fun a b => ((c2 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 f l uk.1 f2).1 a b).1
  generalize f l = u at *
  have d0 : D u ≠ 0 := fun o => by simp [o] at q2
  have ku : ∀ d, T.af d u = ζ l ^ (τ d).toAdd.appr l • u := fun d => uk.2.1.2 ⟨d, trivial⟩
  have uU : u ∈ fx (Qb p) T.af (CyclicTowerLevel τ l) := (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [ku, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z l).1.pow_eq_one (by simpa using mem_kernel_iff_toZModPow_eq_zero.1 o), pow_zero, one_smul]
  have uq := (tower_mem_fixedField_top_iff T _).1 (pow_mem_fixedField_of_act_eq_smul (z l).1.pow_eq_one fun d _ => ku d)
  let U : OpenSubgroup Y.Q := ⟨CyclicTowerLevel τ l, isOpen_levelSubgroup_of_continuous_comp ld.1 l⟩
  have sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af (CyclicTowerLevel τ l)) u := by
    obtain ⟨w, h⟩ := (l2 U).1
    obtain ⟨-, a, b⟩ := (s0_holds p _ v D _ Y.odd na vc w h).2 u uU
    refine b ((a v1.le).2 (le_antisymm (by simpa [v1] using (h.2.2.2.2 u uU).2) ?_))
    have := (th w h.1.1).trans h.1.2.1
    rwa [C.th, map_div₀, map_mul, v1, one_mul, div_le_one (v.pos d0)] at this
  have d1 : ∀ a ∈ regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W), D a / D u ∈ regularAtPlacesSubring (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) := fun a m => div_mul_div_cancel₀ (a := D a) (c := D u) s0 ▸ (regularAtPlacesSubring _).mul_mem ((p3 _).1 (p1 a ((p3 a).2 m))) ((p3 _).1 q1)
  have pv : ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → ∃ y, IsPointOverUnramifiedPoint T v x W y ∧ ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel τ l), ∀ c : Qb p, mxE V a c → y a = c := fun V sz => by
    obtain ⟨d, h⟩ := (k1 (vl (algebraMap (Qb p) ℂ_[p]) · V) ⟨fun c => placeValue_algebraMap₄ _ sz.1 c, fun a m b n => by
      obtain ⟨c, e⟩ := H.res sz ((p3 a).1 m V sz)
      obtain ⟨c', e'⟩ := H.res sz ((p3 b).1 n V sz)
      simp only [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e', placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_add_sub_lt_one e e'), placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_mul_sub_lt_one sz.1 e e'), map_add, map_mul, and_self], fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩).1
    have : ∀ i : ℕ, IsPointOverUnramifiedPoint T v x W ((vl (algebraMap (Qb p) ℂ_[p]) · V) ∘ T.af (d * T₀ ^ i)) := fun i => by
      induction i with
      | zero => simpa using h
      | succ i k => rw [pow_succ, ← mul_assoc, map_mul]; exact ((k1 _ k.1).2 k T₀).2 t0
    refine ⟨_, this ((-(τ d).toAdd).appr l), fun a m c e => ?_⟩
    rw [Function.comp_apply, (tower_mem_fixedField_iff T _ _).1 m _ (mem_kernel_iff_toZModPow_eq_zero.2 (by simp [τ1, show ∀ y : ℤ_[p], (y.appr l : ZMod (p ^ l)) = PadicInt.toZModPow l y from fun _ => rfl])), placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e]
    rfl
  have n1 : ∀ V (c : Qb p), PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → mxE V u c → ‖c - 1‖ < 1 := fun V c sz e => by
    obtain ⟨y, a, b⟩ := pv V sz
    have := (q3 c).2 ⟨y, a, b u uU c e⟩
    rwa [PadicComplex.coe_eq, ← map_one (algebraMap (Qb p) ℂ_[p]), ← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
  have h2 : ∀ V V' (c : Qb p), PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V' → mxE V u c → mxE V' u c → ∃ d ∈ CyclicTowerLevel τ l, ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun V V' c sz sz' e e' => by
    obtain ⟨y, a, b⟩ := pv V sz
    obtain ⟨y', a', b'⟩ := pv V' sz'
    obtain ⟨g, -, i⟩ := H.t2 sz
    obtain ⟨g', -, i'⟩ := H.t2 sz'
    obtain ⟨d, -, o⟩ := (q4 y y' a a').2 ((b u uU c e).trans (b' u uU c e').symm)
    have mt := (tower_mem_fixedField_iff T (CyclicTowerLevel τ l) t).2 fun d _ => H.tM d
    have := o t ((p3 t).2 fun V k => let ⟨_, _, i⟩ := H.t2 k; mem_place_of_valuation_sub_lt_one₃ k.1 i)
    rw [Function.comp_apply, H.tM, b t mt g i, b' t mt g' i'] at this
    obtain rfl := (algebraMap (Qb p) ℂ_[p]).injective this
    obtain ⟨d, j⟩ := H.cj sz sz' i i'
    have := (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) j _).2 e'
    rw [RingHom.coe_coe, map_sub, T.lin.1, ku, Algebra.smul_def] at this
    have := (mul_eq_right₀ (by rintro rfl; simpa using n1 V 0 sz e)).1 (place_residue_unique sz.1 (place_valuation_mul_sub_lt_one sz.1 (c := ζ l ^ (τ d).toAdd.appr l) (by simp) e) this)
    exact ⟨d, mem_kernel_iff_toZModPow_eq_zero.2 ((ZMod.natCast_eq_zero_iff _ _).2 ((z l).1.dvd_of_pow_eq_one _ this)), j⟩
  have u1 := (p3 _).1 uk.2.2.1
  have u2 := (p3 _).1 uk.2.2.2.1
  refine ⟨fam, sm, d1, fun a m n o => ?_, fun y y0 m => ?_, fun y => exists_polar_part_fixed H u1 u2 (NeZero.ne _) uq d0 d1 uU h2 co.1 fun V c sz e => ?_, fun e n ce => ?_⟩
  · obtain ⟨c, -, b, g, -⟩ := q5 a ((p3 a).2 m) fun d k => (tower_mem_fixedField_iff T _ a).1 n d k.2
    simpa using add_mem ((W.valuation_le_one_iff _).1 (g o).le) (co.1.2.2.1 _ ((b.2 ⟨0, rfl⟩).trans o))
  · obtain ⟨g, a, h, b, k⟩ := exists_valuation_mul_div_eq_one H u1 u2 (NeZero.ne _) uq d0 d1 uU h2 y0 m (M := (fx (Qb p) T.af (CyclicTowerLevel τ l)).toSubmonoid) fun V c _ _ => (fx _ _ _).sub_mem uU (IntermediateField.algebraMap_mem _ c)
    rw [mul_div_right_comm] at k
    have o : g / h * y ≠ 0 := fun o => H.ne.elim fun V i => by simpa [o] using k V i
    exact ⟨_, (fx _ _ _).div_mem a b, left_ne_zero_of_mul o, fun V i => ((valuation_eq_one_iff_mem_inv_mem₅ o).1 (k V i)).1, fun V i => ((valuation_eq_one_iff_mem_inv_mem₅ o).1 (k V i)).2⟩
  · have w := W.valuation.map_sub_lt uk.2.2.2.2 (a0_lt co.1 ((vc _).trans_lt (n1 V c sz e)))
    rw [map_sub (algebraMap (Qb p) T.KK), map_one (algebraMap (Qb p) T.KK), sub_sub_sub_cancel_right] at w
    exact ⟨le_antisymm (co.1.1 _ ((W.valuation_le_one_iff _).1 w.le)) (by simpa [C.th, d0, v1] using th _ (sub_mem uU (IntermediateField.algebraMap_mem _ c))), w⟩
  · obtain ⟨a, b⟩ := kummerFormExists_holds p Y T v D ζ r x na vc z rt vi (Set.ext_iff.1 rk) gd.1 dx U e u n ce sm
    refine ⟨a, fun y k => ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => ?_, fun r => (b r).1 y k⟩⟩
    rw [map_div₀, ← l1, k.2 ⟨d, o⟩, D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((z n).1.ne_zero (NeZero.ne _))))]
end ProPGrothendieck.CurveTowers.C
