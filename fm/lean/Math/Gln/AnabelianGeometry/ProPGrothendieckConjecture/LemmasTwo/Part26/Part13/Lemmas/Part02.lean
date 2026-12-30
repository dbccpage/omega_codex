import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (SetSubgroupPairCondition ClassHasFormWithBound)
open ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames (HomClassModule QuotientIsFreeProP IsClassesKilling IsFormOfClassModP LatticeFormSet)
open AbsoluteGrothendieck.L0 (Qb)
theorem e1_rep {α β : Type} [Finite β] (f : α → β) (a₀ : α) : ∃ (n : ℕ) (g : Fin (n + 1) → α), g 0 = a₀ ∧ ∀ a, ∃ i, f (g i) = f a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  exact ⟨n, Fin.cons a₀ fun i => (e.symm i).2.choose, rfl, fun a => ⟨(e ⟨_, a, rfl⟩).succ, (e.symm _).2.choose_spec.trans (congrArg Subtype.val (e.symm_apply_apply _))⟩⟩
theorem e1_cl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {W} (pt : IsSpecialFibrePoint₂ p v W) {a b : F} (h : v (a - b) < 1) (e : v b = 1) : W.valuation a = W.valuation b :=
  W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt h e)
theorem e1_g : CurvesPositiveChar.ForallCurveWithGoodReduction fun p _ _ F _ _ v D L x => (∀ a ∈ L, v (D a) ≤ v a) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → (∃ A : Subring F, A = ModelLocalRing L x W ∧ ∃ s ∈ A, IsParameterAt L W s) ∧ ∀ s, IsParameterAt L W s → s ≠ 0 ∧ v (D s) = 1 ∧ ∀ a ∈ L, a ∈ W → D a / D s ∈ W := by
  intro p _ F _ _ v D L p2 hv hc g x gn ga dx gd
  obtain ⟨x0, ch⟩ := CurvesPositiveChar.d0_chart p F v D L p2 hv hc g x gn ga dx gd
  have b : ∀ a ∈ L, v (D a) ≤ v a := fun a m => by simpa [dx] using (gd.1.2.2.2.2 a m).2
  refine ⟨b, fun W pt => ?_⟩
  obtain ⟨y, e, hy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W := (W.mem_or_inv_mem x).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have H := (ch y e).2 W pt hy
  refine ⟨⟨(chartLocalRing L y W).toSubring, chartLocalRing_eq_Lr x0 gd.1.1.1 hy e, H.par⟩, fun s u => ?_⟩
  have s1 := H.un1 u
  obtain ⟨t, ht, st⟩ := H.nor s u.1 ((W.valuation_le_one_iff _).1 u.2.1.le)
  have ut : IsParameterAt L W t := ⟨mem_field_of_mem_chartLocalRing ht, by rw [e1_cl pt ((v.map_sub _ _).trans_lt st) s1]; exact u.2⟩
  obtain ⟨t0, dv⟩ := H.dv ht ut
  have k : ∀ a ∈ L, a ∈ W → ∃ c ∈ W, v (D a - c * D t) < 1 := fun a m n => by
    obtain ⟨c, hc, l⟩ := H.nor a m n
    exact ⟨_, H.mem_valuationSubring_of_mem_localRing (dv c hc), by rw [mul_right_comm, inv_mul_cancel₀ t0, one_mul, ← map_sub]; exact (b _ (sub_mem m (mem_field_of_mem_chartLocalRing hc))).trans_lt l⟩
  have t1 : v (D t) = 1 := ((b t ut.1).trans (H.un1 ut).le).eq_of_not_lt fun l => by
    obtain ⟨c, m, o⟩ := k y H.sm.1.1 hy
    have i := (H.sm.2.2.2.2 x gd.1.1.1).2
    have j := hv (D y - c * D t) (c * D t)
    rw [sub_add_cancel, map_mul] at j
    rw [dx, map_one] at i
    exact i.not_gt (mul_lt_one_of_nonneg_of_lt_one_right gd.1.1.2.1 (v.nonneg _) (j.trans_lt (max_lt o (mul_lt_one_of_nonneg_of_lt_one_right (pt.1 c m) (v.nonneg _) l))))
  have q : W.valuation (D s) = W.valuation (D t) := e1_cl pt (by rw [← map_sub]; exact (b _ (sub_mem u.1 ut.1)).trans_lt st) t1
  refine ⟨fun o => by simp [o] at s1, ?_, fun a m n => ?_⟩
  · have := abv_eq_one_of_valuation_eq_one pt (a := D s / D t) (by rw [map_div₀, q, div_self (by simpa using t0)])
    rwa [map_div₀, t1, div_one] at this
  obtain ⟨c, hc, l⟩ := k a m n
  rw [← W.valuation_le_one_iff, map_div₀, q, ← map_div₀, W.valuation_le_one_iff, show D a / D t = c + (D a - c * D t) / D t by field_simp; ring]
  exact add_mem hc (pt.2.1 _ (by rwa [map_div₀, t1, div_one]))
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_continuous_monoidHom_toAdd_comp_eq {P : Type} [Group P] [TopologicalSpace P] {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) : ∃ e : P →* Multiplicative ℤ_[p], Continuous e ∧ toAdd ∘ e = E := by
  have : Continuous E ∧ ∀ a b, E (a * b) = E a + E b := by
    induction h using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨continuous_const, by simp⟩
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
    | smul c _ _ a => exact ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, a.2, smul_add]⟩
  exact ⟨MonoidHom.mk' (ofAdd ∘ E) this.2, continuous_ofAdd.comp this.1, rfl⟩
variable {X : Fr p} {ζ : ℕ → Qb p} {Λ : Submodule ℤ_[p] ((⊤ : Subgroup X.P) → ℤ_[p])} {N : Subgroup X.P}
theorem e1_fin {z : Qb p} (f : QuotientIsFreeProP p (N.subgroupOf ⊤)) (k : IsClassesKilling (N.subgroupOf ⊤) Λ) (b : ∀ a ∈ fx (Qb p) X.T.af ⊤, X.v (X.D a) ≤ X.v a) :
    ∃ (n : ℕ) (c : LatticeFormSet X z ⊤ Λ → Fin n → ZMod (p ^ 1)), ∀ a a', c a = c a' → X.v (a.1 - a'.1) < 1 := by
  obtain ⟨-, -, -, n, x, h⟩ := f
  choose E m l using fun a : LatticeFormSet X z ⊤ Λ => a.2
  refine ⟨n, fun a i => PadicInt.toZModPow 1 (E a (x i)), fun a a' o => ?_⟩
  choose e c t using fun a => exists_continuous_monoidHom_toAdd_comp_eq ((k _).1 (m a)).1
  have w : ∀ a, ∃ u : _ →* Multiplicative (ZMod (p ^ 1)), (∀ d, u d = ofAdd (PadicInt.toZModPow 1 (E a d))) ∧ IsLocallyConstant u ∧ N.subgroupOf ⊤ ≤ u.ker := fun a =>
    ⟨(PadicInt.toZModPow 1).toAddMonoidHom.toMultiplicative.comp (e a), fun d => by rw [← t]; rfl, (MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 1).comp_continuous (continuous_toAdd.comp (c a)), fun d i => by
      have : e a d = 1 := (congrFun (t a) d).trans (((k _).1 (m a)).2 d i)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, this, map_one]⟩
  choose u u1 u2 u3 using w
  have q := (h (Multiplicative (ZMod (p ^ 1))) (.of_card (n := 1) (Nat.card_zmod _)) (u a ∘ x)).unique ⟨u2 a, u3 a, rfl⟩ ⟨u2 a', u3 a', funext fun i => by simp only [Function.comp, u1, congrFun o i]⟩
  have r : ∀ t : ℤ_[p], t.appr 1 = (PadicInt.toZModPow 1 t).val := fun t => (ZMod.val_natCast_of_lt (t.appr_lt 1)).symm
  obtain ⟨y, y0, y1, y2⟩ := l a
  obtain ⟨y', y0', y1', y2'⟩ := l a'
  have j : y / y' ∈ fx (Qb p) X.T.af ⊤ := (tower_mem_fixedField_iff X.T _ _).2 fun d i => by
    have s : (E a ⟨d, i⟩).appr 1 = (E a' ⟨d, i⟩).appr 1 := by rw [r, r, ofAdd.injective ((u1 a _).symm.trans ((DFunLike.congr_fun q _).trans (u1 a' _)))]
    have g := y1' ⟨d, i⟩
    rw [map_div₀, y1 ⟨d, i⟩, s, g, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ fun o => (map_ne_zero (X.T.af d)).2 y0' (by rw [g, Algebra.smul_def, o, zero_mul])]
  have := b _ j
  rw [← div_le_one (X.v.pos (div_ne_zero y0 y0')), ← map_div₀] at this
  rw [y2, y2', show p * X.D y / y - p * X.D y' / y' = p * (X.D (y / y') / (y / y')) by rw [X.D.leibniz_div]; simp only [smul_eq_mul]; field_simp, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (X.v.nonneg _) (Z.value_prime_lt_one_and_ne_zero X).1 this
theorem isFormOfClassKillingN_action {U : Subgroup X.P} [u : U.Normal] [n : N.Normal] (o : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) U ⊤) {ξ c} (h : IsFormOfClassKillingN X ζ N U ξ c) (d : X.P) : IsFormOfClassKillingN X ζ N U (X.T.af d ξ) c := by
  obtain ⟨m, e, k, l⟩ := h
  have i : Continuous (e.comp (MulAut.conjNormal d⁻¹).toMonoidHom) := k.2.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
  refine ⟨(tower_mem_fixedField_iff X.T _ _).2 fun a j => ?_, _, ⟨k.1, i, fun a j => k.2.2 _ (n.conj_mem _ j d⁻¹)⟩, leafData_conj_action i (fun a => ⟨u.conj_mem _ a.2 d, congrArg e (Subtype.ext (by simp [mul_assoc]))⟩) (mk_lc o m l d)⟩
  rw [← towerAction_mul_apply, show a * d = d * (d⁻¹ * a * d⁻¹⁻¹) by group, towerAction_mul_apply, (tower_mem_fixedField_iff X.T _ _).1 m _ (u.conj_mem _ j d⁻¹)]
def e1T (X : Fr p) : OpenNormalSubgroup X.P := ⟨⊤, Subgroup.normal_top⟩
theorem not_prime_dvd_index_tameLayer : ¬ p ∣ (e1T X).toSubgroup.index := fun h => hp.out.not_dvd_one (Subgroup.index_top (G := X.P) ▸ h)
theorem forms_and_ratio_towers_one_system {c : ℝ} (c1 : c < 1) (T : ∀ (τ : (⊤ : Subgroup X.P) →* Multiplicative ℤ_[p]) m, toAdd ∘ τ ∈ Λ → IsFormOfClassModP X (ζ 1) ⊤ (toAdd ∘ τ) m → X.v m = 1 → IsLeadApproximation X.T X.v X.D ζ τ m c ∧ (∃ t, t.1 ∈ X.TowerInertiaSet X.v ∧ τ t = ofAdd 1) ∧
    ∀ E ∈ Λ, ∀ m' t, IsFormOfClassModP X (ζ 1) ⊤ E m' → τ t = ofAdd 1 → ∃ (e : ℕ → (⊤ : Subgroup X.P) → ℤ_[p]) (g : ℕ → X.T.KK), H.IsNormCompatibleClasses τ t e ∧ e 0 = E ∧ g 0 = m' / m ∧ ∀ a W, W = (LevelSubgroupAt τ a).map (⊤ : Subgroup X.P).subtype → (∀ d, d.1 ∈ N → e a d = 0) ∧ g a ∈ fx (Qb p) X.T.af W ∧
      X.v (g a) ≤ 1 ∧ X.v (g (a + 1) ^ p - g a) ≤ c ∧ ∃ l : W →* Multiplicative ℤ_[p], (∀ (d : (⊤ : Subgroup X.P)) (d' : W), d'.1 = d → (l d').toAdd = p ^ a * e a d) ∧ IsLeadApproximation X.T X.v X.D ζ l (m * g a) c)
    [N.Normal] (k : IsClassesKilling (N.subgroupOf ⊤) Λ) (o : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) N ⊤) (s : ∀ m ∈ LatticeFormSet X (ζ 1) ⊤ Λ, GoodReductionTowerFrames.IsSectionOfDegree X ⊤ 1 m) {m} (h : m ∈ LatticeFormSet X (ζ 1) ⊤ Λ) (m1 : X.v m = 1) :
    ∃ (τ : X.P →* Multiplicative ℤ_[p]) (t : _), ClassHasFormWithBound X X.v X.D ζ ⊤ (toAdd ∘ τ) m 1 ∧ ∀ m' ∈ LatticeFormSet X (ζ 1) ⊤ Λ, B.ClassWithFormAndTowers₂ X X.v X.D ζ τ t m' 1 ∧ ∃ g : ℕ → _, g 0 = m' / m ∧ (X.v (X.D (g 0)) = 1 → IsTowerOfRatios X ζ N τ m c g) := by
  have sm := s m h
  obtain ⟨E, i, l⟩ := h
  obtain ⟨σ, cs, rfl⟩ := exists_continuous_monoidHom_toAdd_comp_eq ((k _).1 i).1
  obtain ⟨τ, rfl⟩ : ∃ τ : X.P →* _, σ = τ.comp (⊤ : Subgroup _).subtype := ⟨σ.comp Subgroup.topEquiv.symm.toMonoidHom, rfl⟩
  obtain ⟨ld, ⟨t, -, t1⟩, T⟩ := T _ m i l m1
  have nk : N ≤ τ.ker := fun d j => ((k _).1 i).2 ⟨d, trivial⟩ j
  have nl : ∀ a, N ≤ LevelSubgroupAt τ a := fun a d j => (H.mem_level_iff_pow_dvd₂ τ a d).2 (by rw [show τ d = 1 from nk j]; exact dvd_zero _)
  have lv : ∀ a, LevelSubgroupAt τ a = (LevelSubgroupAt (τ.comp (⊤ : Subgroup _).subtype) a).map (⊤ : Subgroup X.P).subtype := fun a =>
    Subgroup.ext fun d => ⟨fun j => ⟨⟨d, trivial⟩, j, rfl⟩, by rintro ⟨d, j, rfl⟩; exact j⟩
  refine ⟨τ, t.1, ⟨_, fun _ => rfl, leafData_mono_radius ld c1.le⟩, fun m' j => ?_⟩
  have sm' := s m' j
  obtain ⟨E', i', l'⟩ := j
  obtain ⟨e, g, nc, -, g0, G⟩ := T E' i' m' t l' t1
  have mg : m * g 0 = m' := by rw [g0, mul_div_cancel₀ _ fun z => by simp [z] at m1]
  refine ⟨⟨e, nc, ?_⟩, g, g0, fun d1 => ⟨⟨cs.comp (continuous_id.subtype_mk fun _ => trivial), m1, sm, l.imp fun y a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩⟩, fun a _ => ?_, (G 0 _ rfl).2.2.1, d1, mg ▸ sm', nk,
    ⟨sm.1, _, ⟨le_top, cs, fun d j => nk j⟩, ld⟩, fun a d => ?_⟩⟩
  · obtain ⟨-, -, -, -, f, f1, f2⟩ := G 0 ⊤ (lv 0 ▸ (eq_top_iff.2 fun d _ => (H.mem_level_iff_pow_dvd₂ τ 0 d).2 (by simp)).symm)
    exact ⟨f, fun d => by simpa using f1 d d rfl, mg ▸ leafData_mono_radius f2 c1.le⟩
  · obtain ⟨-, a1, -, a2, -⟩ := G a _ (lv a)
    exact ⟨a1, a2.trans (le_mul_of_one_le_right ((X.v.nonneg _).trans a2) (le_max_left _ _))⟩
  obtain ⟨a0, a1, -, -, f, f1, f2⟩ := G a _ (lv a)
  have : (LevelSubgroupAt τ a).Normal := Subgroup.normal_comap τ
  have := isFormOfClassKillingN_action (N := N) (mk_on o le_rfl (nl a) le_top) ⟨mul_mem (tower_fixedField_top_le X.T _ sm.1) a1, f, ⟨nl a, f2.1, fun u j => toAdd.injective (by rw [f1 ⟨u, trivial⟩ u rfl, a0 _ j, mul_zero]; rfl)⟩, f2⟩ d
  rwa [map_mul, (tower_mem_fixedField_iff X.T _ _).1 sm.1 d trivial] at this
theorem exists_uniformizer_derivation_div_mem (km : Z.TowerLayersStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) {z : Qb p} (h : IsPrimitiveRoot z p) (V : OpenNormalSubgroup X.P) (i : ¬ p ∣ V.toSubgroup.index) {L} (e : L = fx (Qb p) X.T.af V.toSubgroup) : (∀ a ∈ L, X.v (X.D a) ≤ X.v a) ∧
    ∀ W, IsSpecialFibrePoint₂ p X.v W → (∃ A : Subring X.T.KK, A = ModelLocalRing L X.x W ∧ ∃ s ∈ A, IsParameterAt L W s) ∧ ∀ s, IsParameterAt L W s → s ≠ 0 ∧ X.v (X.D s) = 1 ∧ ∀ a ∈ L, a ∈ W → X.D a / X.D s ∈ W :=
  let ⟨_, _, a, b, _⟩ := km p X V.toOpenSubgroup L e
  e1_g p _ X.v X.D L X.odd X.gd.1 X.gd.2.1 _ X.x a b X.gd.2.2.1 (e ▸ ((tl p X z V h i).2 _ le_rfl).1)
theorem exists_eigenvector_valuation_div_pow_eq_one (km : Z.TowerLayersStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (oe : GoodReductionTowerFrames.SectionZerosOverOnePoint) {z : Qb p} (h : IsPrimitiveRoot z p) {W s} (pt : IsSpecialFibrePoint₂ p X.v W) (u : IsParameterAt (fx (Qb p) X.T.af ⊤) W s) : ∃ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index ∧ derivedSeries X.P 1 ≤ V.toSubgroup ∧
    ∀ᶠ a in atTop, ∃ (χ : X.P →* Qb p) (y : _), χ.ker = V.toSubgroup ∧ (∀ d, X.T.af d y = χ d • y) ∧ GoodReductionTowerFrames.IsSectionOfDegree X V.toSubgroup (p ^ a) y ∧ W.valuation (y / (s ^ (2 * X.g - 2) * X.D s) ^ p ^ a) = 1 := by
  obtain ⟨ψ, a, lc, i, y, f, H⟩ := oe p X z (e1T X) h not_prime_dvd_index_tameLayer W s _ rfl pt u
  let χ : X.P →* Qb p := ψ.comp Subgroup.topEquiv.symm.toMonoidHom
  let V : OpenNormalSubgroup X.P := ⟨⟨χ.ker, (lc.comp_continuous (continuous_id.subtype_mk fun _ => trivial)).isOpen_fiber 1⟩, χ.normal_ker⟩
  have j : ¬ p ∣ χ.ker.index := by rwa [← MonoidHom.comap_ker, Subgroup.index_comap_of_surjective _ Subgroup.topEquiv.symm.surjective]
  have G := (exists_uniformizer_derivation_div_mem km tl h (e1T X) not_prime_dvd_index_tameLayer (L := fx _ X.T.af ⊤) rfl).2
  refine ⟨V, j, fun d m => congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits m), eventually_atTop.2 ⟨a, fun b l => ?_⟩⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  have k : ∀ d, X.T.af d y = χ d • y := fun d => f ⟨d, trivial⟩
  refine ⟨χ ^ p ^ b, y ^ p ^ b, Subgroup.ext fun d => ⟨fun m => ?_, fun m => ?_⟩, fun d => by rw [map_pow, k, smul_pow]; rfl, ⟨pow_mem ((tower_mem_fixedField_iff X.T _ _).2 fun d m => by rw [k, show χ d = 1 from m, one_smul]) _, fun W' s' pt' u' => ?_⟩, ?_⟩
  · exact (pow_eq_one_iff_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp.out).2 j).pow_left b)).1 ⟨m, by rw [← map_pow]; exact χ.ker.pow_index_mem d⟩
  · show χ d ^ _ = 1
    rw [show χ d = 1 from m, one_pow]
  · obtain ⟨⟨-, -, t, -, ut⟩, q⟩ := G W' pt'
    have tw := (W'.valuation_le_one_iff _).1 ut.2.1.le
    have t0 : X.D t ≠ 0 := fun o => by simpa [o] using (q t ut).2.1
    have r : y / X.D t ^ p ^ a ∈ W' := (W'.valuation_le_one_iff _).1 ((em _).elim (fun o => ((H W' t pt' ut).1 o).trans_le (pow_le_one₀ zero_le ut.2.1.le)) fun o => ((H W' t pt' ut).2 o).le)
    convert pow_mem (mul_mem r (pow_mem ((((exists_uniformizer_derivation_div_mem km tl h V j rfl).2 W' pt').2 s' u').2.2 t (tower_fixedField_top_le X.T _ ut.1) tw) (p ^ a))) (p ^ b) using 1
    rw [div_pow (X.D t), div_mul_div_cancel₀ (pow_ne_zero _ t0), div_pow, ← pow_mul, ← pow_add]
  have r := (H W s pt u).1 fun _ _ => Iff.rfl
  rw [show (e1T X).toSubgroup.index = 1 from Subgroup.index_top, one_mul] at r
  rw [pow_add, pow_mul, ← div_pow, map_pow, mul_pow, mul_comm, ← div_div, map_div₀, r, ← pow_mul, map_pow, mul_comm, div_self (pow_ne_zero _ (by simpa using ((G W pt).2 s u).1)), one_pow]
theorem e1_of (_ : CurvesPositiveChar.ReductionBasicStatement) (_ : CurvesPositiveChar.ReductionExists) (_ : CurvesPositiveChar.ReductionPointsAndForms) (_ : CurvesPositiveChar.HS) (_ : CurvesPositiveChar.D0) (km : Z.TowerLayersStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (_ : CurvesPositiveChar.DeckGroupsReduce) (gf : GoodReductionTowerFrames.FramesStatement) (tw : GoodReductionTowerFrames.TowersOfRatios) (ef : GoodReductionTowerFrames.PointFormsAndSystems) (oe : GoodReductionTowerFrames.SectionZerosOverOnePoint) : E1 := by
  intro p hp X ζ z k _ ρ K N₁ N Λ L eL rc pg kk md le la vl
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨N₀, -, -, -, (fq : QuotientIsFreeProP p (N₀.subgroupOf ⊤)), (kd : IsClassesKilling (N₀.subgroupOf ⊤) Λ), (on : SetSubgroupPairCondition _ N₀ ⊤)⟩ := gf p X (ζ 1) (e1T X) z1 not_prime_dvd_index_tameLayer K N₁ ⊤ ⊤ le_rfl ⊥ Λ 1 1 kk le_rfl
    ⟨inferInstance, isClosed_univ, fun _ _ => trivial, 0, Fin.elim0, fun G _ _ _ α => ⟨1, ⟨.const 1, fun _ _ => rfl, Subsingleton.elim _ _⟩, fun t o => MonoidHom.ext fun d => o.2.1 trivial⟩⟩
    (fun E => ⟨by rintro rfl; exact ⟨zero_mem _, fun _ _ => rfl⟩, fun o => funext fun d => o.2 d trivial⟩) la (by rintro _ rfl; exact zero_mem Λ)
    ⟨⟨N, le, md, fun _ _ => rfl, continuous_id, fun d => (one_mul _).trans (mul_one _).symm, fun a => ⟨1, hp.out.not_dvd_one, rfl⟩⟩, rfl, fun a _ => by simp⟩ fun _ _ => trivial
  have : N₀.Normal := ⟨fun d m g => fq.1.conj_mem ⟨d, trivial⟩ m ⟨g, trivial⟩⟩
  obtain ⟨c, c1, tw⟩ := tw p
  obtain ⟨(sc : ∀ m ∈ _, GoodReductionTowerFrames.IsSectionOfDegree X ⊤ 1 m), W, s₀, 𝓃, pt, u₀, pn, ⟨m₁, i₁, e₁⟩, H⟩ := ef p X (ζ 1) (e1T X) z1 not_prime_dvd_index_tameLayer k ρ rc pg Λ (LatticeFormSet X (ζ 1) ⊤ Λ) L vl rfl eL
  have S := @forms_and_ratio_towers_one_system p _ X ζ Λ N₀ c c1 (tw p X (ζ 1) (e1T X) z1 not_prime_dvd_index_tameLayer k ρ rc ζ K N₁ Λ N₀ z rfl la le_top fq kd (mk_on on Set.inter_subset_left le_rfl le_top) rfl) _ kd (mk_on on (fun _ o => Z.mem_De_of_mem_In X o.1) le_rfl le_top) sc
  obtain ⟨b, G⟩ := exists_uniformizer_derivation_div_mem km tl z1 (e1T X) not_prime_dvd_index_tameLayer eL
  obtain ⟨⟨A, a, s, sA, u⟩, q⟩ := G W pt
  have lw : ∀ {s t}, IsParameterAt L W s → IsParameterAt L W t → W.valuation s ≤ W.valuation t ∧ W.valuation (X.D s) ≤ W.valuation (X.D t) := fun {s t} u u' => ⟨u'.2.2 s u.1 u.2.1, by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 fun o => by simpa [o] using (q t u').2.1)), ← map_div₀, W.valuation_le_one_iff]
    exact (q t u').2.2 s u.1 ((W.valuation_le_one_iff _).1 u.2.1.le)⟩
  simp only [map_div₀ W.valuation, (lw u₀ u).1.antisymm (lw u u₀).1, (lw u₀ u).2.antisymm (lw u u₀).2] at e₁ H
  simp only [← map_div₀] at e₁ H
  subst eL
  have v1 : ∀ {W : ValuationSubring X.T.KK} {s a}, IsSpecialFibrePoint₂ p X.v W → IsParameterAt (fx (Qb p) X.T.af ⊤) W s → W.valuation (a / X.D s) = 1 → X.v a = 1 := fun h u o => by simpa [((G _ h).2 _ u).2.1] using abv_eq_one_of_valuation_eq_one h o
  obtain ⟨n, f, F⟩ := e1_fin (z := ζ 1) fq kd b
  obtain ⟨m₀, i₀, m₀', i₀', j₀, -, j₀'⟩ := H W s pt u
  obtain ⟨n, r, r0, R⟩ := e1_rep (fun a : {a : LatticeFormSet X (ζ 1) ⊤ Λ × LatticeFormSet X (ζ 1) ⊤ Λ // W.valuation (a.1.1 / X.D s) = 1 ∧ X.v (X.D (a.2.1 / a.1.1)) = 1} => (f a.1.1, f a.1.2)) ⟨(⟨_, i₀⟩, ⟨_, i₀'⟩), j₀, v1 pt u j₀'⟩
  have r1 := fun i => v1 pt u (r i).2.1
  choose τ t lf T using fun i => S (r i).1.1.2 (r1 i)
  choose g g0 gt using fun i => (T i _ (r i).1.2.2).2
  refine ⟨N₀, ⟨W, A⟩, s, n, 𝓃, τ, fun i => (r i).1.1, g, t 0, m₁, c, c1, fq, kd, on, sA, pt, u, a, (q s u).2.1, fun W' s' pt' u' => ?_, fun i => ⟨gt i (g0 i ▸ (r i).2.2), lf i, (r i).2.1⟩,
    by rw [g0, r0]; exact j₀', pn, (sc _ i₁).1, e₁, ?_, exists_eigenvector_valuation_div_pow_eq_one km tl oe z1 pt u⟩
  · obtain ⟨m, i, m', i', j, l, l'⟩ := H W' s' pt' u'
    obtain ⟨x, o⟩ := R ⟨(⟨_, i⟩, ⟨_, i'⟩), j, v1 pt' u' l'⟩
    have o1 := F _ _ (congrArg Prod.fst o)
    have o2 := F _ _ (congrArg Prod.snd o)
    have m1 := v1 pt u j
    have m2 : X.v m' ≤ 1 := by simpa [(q s u).2.1] using pt.1 _ ((sc _ i').2 W s pt u)
    have y1 := r1 x
    have y2 := div_mem (sc _ (r x).1.2.2).1 (sc _ (r x).1.1.2).1
    refine ⟨x, ?_⟩
    simp only [g0] at o1 o2 ⊢
    generalize (r x).1.1.1 = μ at *
    generalize (r x).1.2.1 = μ' at *
    have : m ≠ 0 ∧ μ ≠ 0 := ⟨fun o => by simp [o] at m1, fun o => by simp [o] at y1⟩
    rw [map_div₀, map_div₀, e1_cl pt' o1 m1, e1_cl pt' (a := X.D (μ' / μ)) ?_ (v1 pt' u' l'), ← map_div₀ W'.valuation, ← map_div₀ W'.valuation]
    · exact ⟨l, l'⟩
    rw [← map_sub]
    refine (b _ (sub_mem y2 (div_mem (sc _ i').1 (sc _ i).1))).trans_lt ?_
    rw [show μ' / μ - m' / m = ((μ' - m') - m' / m * (μ - m)) / μ by field_simp [this.1, this.2]; ring, map_div₀, y1, div_one]
    exact (T1.H.val_sub_le_max tower_value_normalized _ _).trans_lt (max_lt o2 (by rw [map_mul, map_div₀, m1, div_one]; exact mul_lt_one_of_nonneg_of_lt_one_right m2 (X.v.nonneg _) o1))
  rintro _ (rfl | rfl | rfl)
  · exact (T 0 _ (r 0).1.1.2).1
  · exact (T 0 _ i₁).1
  rw [g0, mul_div_cancel₀ _ fun o => by simpa [o] using r1 0]
  exact (T 0 _ (r 0).1.2.2).1
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
