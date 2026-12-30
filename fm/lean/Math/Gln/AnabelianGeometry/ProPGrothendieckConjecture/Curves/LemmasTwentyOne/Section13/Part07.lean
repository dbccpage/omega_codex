import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
theorem cs_iff {x : T.KK} : EllipticElementCondition T x ↔ x ∈ (⊥ : IntermediateField (Qb p) T.KK) := by rw [IntermediateField.mem_bot]; exact exists_congr fun _ => eq_comm
theorem trace_two_pole_class_ne_zero (w5 : W5) (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker)) (s1 : t σ = 1) (s2 : t' σ = ofAdd 1) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {a : ℕ} {y z : T.KK}
    (hy : Km T ζ (t'.comp (⊤ : Subgroup _).subtype) 3 y) (hz : HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 2) {e.O, mv T σ e.O} z) (nu : ¬ IsUnramifiedAtPlace T z (mv T σ e.O))
    (h : ∀ d ∈ TowerLevelSubgroup t t' a 0, t' d = 1 → T.af d (∏ j ∈ range (p ^ 2), T.af (σ ^ j) z) = ∏ j ∈ range (p ^ 2), T.af (σ ^ j) z) : False := by
  classical
  have nm := lv_normal (t := t) (t' := t') a 2
  have lv : TowerLevelSubgroup t t' a 0 = TowerLevelSubgroup t t' a 2 ⊔ Subgroup.zpowers σ := by simpa using lv_eq_lv_add_sup_zpowers (a := a) (k := 0) s1 s2 2
  have sq : σ ^ p ^ 2 ∈ TowerLevelSubgroup t t' a 2 := (pow_mem_lv_iff_pow_dvd s1 s2 _).2 dvd_rfl
  have s0 := mem_level_zero_of_eq_one (t' := t') s1 a
  have z0 : HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) {e.O} z := hz.mono le_rfl (by rintro _ (rfl | rfl); exacts [⟨_, rfl, conjugatePlaces_refl⟩, ⟨_, rfl, σ, s0, rfl⟩]) (level_antitone₂ a (by omega))
  have hN := z0.nrm nm sq s0
  rw [← lv] at hN
  set N := ∏ j ∈ range (p ^ 2), T.af (σ ^ j) z with eN
  have root : ∀ {U} {x : T.KK} {d}, x ≠ 0 → x ^ p ∈ fx (Qb p) T.af U → d ∈ U → ∃ c : Qb p, c ^ p = 1 ∧ T.af d x = c • x := fun {U x d} x0 hx hd => by
    have q : (T.af d x / x) ^ p = 1 := by rw [div_pow, ← map_pow, tower_mem_fixedField_iff₂.1 hx d hd, div_self (pow_ne_zero _ x0)]
    obtain ⟨c, hc⟩ := cs_of_pow_eq_one hp.1.ne_zero q
    exact ⟨c, (algebraMap (Qb p) T.KK).injective (by rw [map_pow, ← hc, q, map_one]), by rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ x0]⟩
  have iter : ∀ {x : T.KK} {d} {c : Qb p}, T.af d x = c • x → ∀ n, T.af (d ^ n) x = c ^ n • x := fun {x d c} o n => by
    induction n with
    | zero => simp [tower_action_one]
    | succ n ih => rw [pow_succ', tower_action_mul₂, ih, tower_action_smul₂, o, smul_smul, pow_succ]
  have N2 : N ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 2) := tower_mem_fixedField_iff₂.2 fun d hd => by
    obtain ⟨h1, c, hc⟩ := mem_lv_iff_pow_dvd.1 hd
    obtain ⟨u, hu⟩ := ab.2.2.2.1 (1, ofAdd (p * c))
    have u1 : t u = 1 := congrArg Prod.fst hu
    have u2 : t' u = ofAdd (p * c) := congrArg Prod.snd hu
    obtain ⟨r, r1, r2⟩ := root hN.1 hN.2.1 (mem_level_zero_of_eq_one u1 a)
    rw [← inv_mul_cancel_right d (u ^ p), tower_action_mul₂, iter r2, r1, one_smul]
    exact h _ (mem_lv_iff_pow_dvd.2 (by simpa [u1] using h1)) (toAdd.injective (by simp [u2, hc]; ring))
  have hA := hasRootsUnramifiedOffOrbits_prod (range (p ^ 2)) fun j _ => (z0.tl nm (pow_mem s0 j)).zpow j
  set A := ∏ j ∈ range (p ^ 2), T.af (σ ^ j) z ^ (j : ℤ) with eA
  have eσ : T.af σ A * T.af σ N = A * T.af (σ ^ p ^ 2) (z ^ p) ^ p := by
    have := (prod_range_succ' (fun j => T.af (σ ^ j) z ^ j) (p ^ 2)).symm.trans (prod_range_succ _ (p ^ 2))
    simpa only [eA, eN, zpow_natCast, map_prod, map_pow (T.af _), ← tower_action_mul₂, ← pow_succ' σ, ← prod_mul_distrib, ← pow_succ (T.af _ z), pow_zero, mul_one, ← pow_mul, ← _root_.sq] using this
  obtain ⟨r, r1, r2⟩ := root hA.1 hA.2.1 sq
  have : NeZero p := ⟨hp.1.ne_zero⟩
  obtain ⟨j, -, rfl⟩ := (show IsPrimitiveRoot (ζ 1) p by simpa using (hζ 1).1).eq_pow_of_pow_eq_one r1
  have ky := af_kummer_generator_action hζ hy
  have hy' : HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 0) {e.O} y := lg_of_mem_fx_ker_inf ab hy.1 (tower_mem_fixedField_iff₂.2 fun d hd => (ky d).2.1 (mem_lv_iff_pow_dvd.1 hd).2) (tower_mem_fixedField_iff₂.2 fun d hd => (ky d).1 hd.2)
  have hB := hA.mul (hy'.zpow (-j))
  have ζ0 : ∀ m, algebraMap (Qb p) T.KK (ζ m) ≠ 0 := fun m => by simpa using (hζ m).1.ne_zero (pow_ne_zero _ hp.1.ne_zero)
  have y0 := hy.1
  have B2 : T.af (σ ^ p ^ 2) (A * y ^ (-j : ℤ)) = A * y ^ (-j : ℤ) := by
    have := ζ0 1
    rw [map_mul, map_zpow₀, r2, iter ((ky σ).2.2 s2), _root_.sq, pow_mul, (hζ 2).2, (hζ 1).2]
    simp only [Algebra.smul_def, map_pow, zpow_neg, zpow_natCast, mul_pow]; field_simp
  have B1 : T.af σ (A * y ^ (-j : ℤ)) / (A * y ^ (-j : ℤ)) ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 2) := by
    have n0 : T.af σ N ≠ 0 := by simpa using hN.1
    have := hA.1; have := ζ0 3
    convert mul_mem (div_mem (pow_mem (af_mem_fx_of_normal₂ nm hz.2.1 (σ ^ p ^ 2)) p) (af_mem_fx_of_normal₂ nm N2 σ)) (zpow_mem (IntermediateField.algebraMap_mem _ (ζ 3)) (-j)) using 1
    rw [map_mul, map_zpow₀, (ky σ).2.2 s2, eq_div_of_mul_eq n0 eσ, Algebra.smul_def, mul_zpow]; field_simp
  have uB : IsUnramifiedAtPlace T (A * y ^ (-j : ℤ)) e.O → IsUnramifiedAtPlace T A e.O := fun o => by simpa [y0] using IsUnramifiedAtPlace₂.mul o (IsUnramifiedAtPlace₂.zpow (ur_of_mem_fx_of_ker_inf_le ab le_rfl (tower_mem_fixedField_iff₂.2 fun d hd => (ky d).1 hd.2) ok.1) j)
  generalize A * y ^ (-j : ℤ) = B at hB B1 B2 uB
  have B0 := hB.1
  have Bi : ∀ i, T.af (σ ^ i) B / B ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 2) := fun i => by
    induction i with
    | zero => rw [pow_zero, tower_action_one, div_self B0]; exact one_mem _
    | succ i ih =>
      have : T.af σ B ≠ 0 := by simpa using B0
      convert mul_mem (af_mem_fx_of_normal₂ nm ih σ) B1 using 1; rw [pow_succ', tower_action_mul₂, map_div₀]; field_simp
  have xO : ∀ d, T.af d (e.x (TowerLevelSubgroup t t' a 2)) = e.x (TowerLevelSubgroup t t' a 2) → d ∈ TowerLevelSubgroup t t' a 2 := fun d o =>
    (w2_st ab (ker_inf_ker_le_level a 2) ok.1).1 ((conjugate_origin_iff_notMem ok (U := lvO ab a 2) (ker_inf_ker_le_level a 2) (translate_isPlace ok.1 d)).2 fun m => (ok.2.2 (lvO ab a 2) (ker_inf_ker_le_level a 2)).2.2.1 (w2_mv.1 (o.symm ▸ m)))
  obtain ⟨g, hg⟩ : ∃ g : fx (Qb p) T.af (TowerLevelSubgroup t t' a 2), ∑ i ∈ range (p ^ 2), T.af (σ ^ i) (g * B) ≠ 0 := by
    by_contra! hc
    have li := (linearIndependent_monoidHom (fx (Qb p) T.af (TowerLevelSubgroup t t' a 2)) T.KK).comp (fun i : Fin (p ^ 2) => ((towerActionAlgHom (T := T) (σ ^ i.1)).comp (fx (Qb p) T.af (TowerLevelSubgroup t t' a 2)).val).toRingHom.toMonoidHom) fun i i' o => by
      have q : T.af (σ ^ i.1) (e.x (TowerLevelSubgroup t t' a 2)) = T.af (σ ^ i'.1) (e.x (TowerLevelSubgroup t t' a 2)) := DFunLike.congr_fun o ⟨_, (coordinates_mem_fixed ok (U := lvO ab a 2) (ker_inf_ker_le_level a 2)).1⟩
      have := (zpow_mem_level_iff_dvd s1 s2 (i' - i)).1 (xO _ (by rw [sub_eq_neg_add, zpow_add, tower_action_mul₂, zpow_natCast, ← q, ← tower_action_mul₂, zpow_neg, zpow_natCast, inv_mul_cancel, tower_action_one]))
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (by exact_mod_cast this)) i.2 i'.2)
    have := Fintype.linearIndependent_iff.1 li (fun i => T.af (σ ^ i.1) B) (funext fun g => by
      rw [Pi.zero_apply, ← hc g, ← Fin.sum_univ_eq_sum_range (fun i => T.af (σ ^ i) (g * B)), Finset.sum_apply]; exact sum_congr rfl fun i _ => by rw [map_mul, mul_comm]; rfl) ⟨0, pow_pos hp.1.pos 2⟩
    exact B0 (by simpa [-map_pow] using this)
  set w := ∑ i ∈ range (p ^ 2), T.af (σ ^ i) (g * B) with ew
  have wσ : T.af σ w = w := by
    have := (sum_range_succ' (fun i => T.af (σ ^ i) (g * B)) (p ^ 2)).symm.trans (sum_range_succ _ _)
    rw [pow_zero, tower_action_one, map_mul (T.af (σ ^ p ^ 2)), B2, tower_mem_fixedField_iff₂.1 g.2 _ sq, add_left_inj] at this
    simpa only [ew, map_sum, ← tower_action_mul₂, ← pow_succ'] using this
  have wB : w / B ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 2) := by
    rw [ew, sum_div]; exact sum_mem fun i _ => by rw [map_mul, mul_div_assoc]; exact mul_mem (af_mem_fx_of_normal₂ nm g.2 _) (Bi i)
  have hw := (lg_of_mem_fx_ker_inf ab (div_ne_zero hg B0) (pow_mem wB p) (mem_fixedField_of_le₄ (ker_inf_ker_le_level a 2) wB)).mul hB
  rw [div_mul_cancel₀ _ B0] at hw
  have wp : w ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 0) := lv ▸ mem_fixedField_sup_zpowers hw.2.1 (by rw [map_pow, wσ])
  obtain ⟨n, W, m, m0, -, hW, hall⟩ := w5 p Y T t t' e ab ok (lvO ab a 0) (ker_inf_ker_le_level a 0) 1 w hg (by rwa [pow_one])
  have uw : IsUnramifiedAtPlace T w e.O := (hall _ ok.1).elim id fun ⟨i, hi⟩ => ur_of_cw_of_pow_mem_fx wp hi (((hW i).2.1).1 (by
    rw [← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at m0
    rw [m0, dvd_neg]
    refine dvd_sum fun l hl => (hW l).2.1.2 ((hw.2.2 _ (hW l).1).resolve_right ?_)
    rintro ⟨_, rfl, c⟩
    exact ne_of_mem_erase hl ((hW i).2.2 l (conjugatePlaces_trans hi c)).symm))
  have uA := uB (by simpa [hg] using IsUnramifiedAtPlace₂.mul (IsUnramifiedAtPlace₂.zpow (ur_of_mem_fx_of_ker_inf_le ab (ker_inf_ker_le_level a 2) wB ok.1) (-1)) uw)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 hp.1.ne_zero)
  have mi : ∀ i : ℕ, mv T (σ ^ i) (mv T (σ ^ i)⁻¹ e.O) = e.O := fun i => by rw [← translate_mul_eq_translate_translate, mul_inv_cancel, w2_m1]
  have uP : IsUnramifiedAtPlace T (∏ j ∈ range q, T.af (σ ^ j) z ^ (j : ℤ)) e.O := prod_induction _ (IsUnramifiedAtPlace T · e.O) (fun _ _ => IsUnramifiedAtPlace₂.mul) (fun _ _ => map_one _) fun i hi => by
    by_cases i0 : i = 0
    · exact fun d _ => by simp [i0]
    have hi := mem_range.1 hi
    refine IsUnramifiedAtPlace₂.zpow (mi i ▸ ur_af_mv_iff.2 ((hz.2.2 _ (translate_isPlace ok.1 _)).resolve_right ?_)) _
    rintro ⟨_, rfl | rfl, c⟩
    · have := Nat.le_of_dvd (by omega) ((pow_mem_lv_iff_pow_dvd s1 s2 i).1 (inv_mem_iff.1 ((w2_st ab (ker_inf_ker_le_level a 2) ok.1).1 c))); omega
    · have c' := conjugatePlaces_symm (cw_mv_of_normal nm c (σ ^ i))
      rw [mi, ← translate_mul_eq_translate_translate, ← pow_succ] at c'
      have := Nat.le_of_dvd (by omega) ((pow_mem_lv_iff_pow_dvd s1 s2 _).1 ((w2_st ab (ker_inf_ker_le_level a 2) ok.1).1 c')); omega
  have P0 : ∏ j ∈ range q, T.af (σ ^ j) z ^ (j : ℤ) ≠ 0 := prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (by simpa [-map_pow] using hz.1)
  have x0 : T.af (σ ^ q) z ≠ 0 := by simpa [-map_pow] using hz.1
  have xp : T.af (σ ^ q) z ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 2) := map_pow (T.af _) z p ▸ af_mem_fx_of_normal₂ nm hz.2.1 _
  have ux : IsUnramifiedAtPlace T (T.af (σ ^ q) z) e.O := by
    convert IsUnramifiedAtPlace₂.mul (IsUnramifiedAtPlace₂.mul uP (ur_of_mem_fx_of_ker_inf_le ab (ker_inf_ker_le_level a 2) (pow_mem xp p) ok.1)) (IsUnramifiedAtPlace₂.zpow uA (-1)) using 1
    rw [eA, ← pow_mul, ← _root_.sq, hq, prod_range_succ, zpow_natCast, pow_succ, zpow_neg_one]; field_simp
  exact nu (ur_af_mv_iff.1 (ur_of_cw_of_pow_mem_fx xp ⟨_, sq, by rw [← translate_mul_eq_translate_translate, ← pow_succ, hq]⟩ ux))
variable (t t' e α L) in
def L3c : Prop := ∀ k (y : ℕ → T.KK) n (V : Fin n → ValuationSubring T.KK), (∀ i, AreApartOnHighLevels t t' k e.O (V i) ∧ ∀ j ≠ i, AreApartOnHighLevels t t' k (V i) (V j)) → (∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a k) (insert e.O (Set.range V)) (y a)) → ∃ (m : Fin n → ℤ) (b : L.K),
    FamilyLimitCondition t t' e α L (lf e α y - ∑ i, m i • fs t t' e α k (V i)) b ∧ (∀ᶠ a in L.F, ((p : ℤ) ∣ ∑ i, m i ↔ IsUnramifiedAtPlace T (y a) e.O) ∧ ∀ i, (p : ℤ) ∣ m i ↔ IsUnramifiedAtPlace T (y a) (V i)) ∧
      ((∀ i, (p : ℤ) ∣ m i) → ∃ j : ℤ, b = j ∧ (b = 0 → ∀ᶠ a in L.F, ∀ d ∈ TowerLevelSubgroup t t' a k, t' d = 1 → T.af d (y a) = y a))
theorem exists_seq_of_eventually_exists {A : Type} {l : Filter ℕ} [Nonempty A] {P : ℕ → A → Prop} (h : ∀ᶠ a in l, ∃ y, P a y) : ∃ y : ℕ → A, ∀ᶠ a in l, P a (y a) := ⟨fun a => Classical.epsilon (P a), h.mono fun _ => Classical.epsilon_spec⟩
theorem limitField_intCast_eq_zero_iff {n : ℤ} : (n : L.K) = 0 ↔ (p : ℤ) ∣ n := CharP.intCast_eq_zero_iff L.K p n
namespace Fa
variable (F : Fa t t' e α L C) {y z : ℕ → T.KK} {b : L.K}
include F
theorem nlC (h : FamilyLimitCondition t t' e α L y b) : b ∈ C := (F.mem b).2 h.1
theorem exists_familyLimit_smul_iff_dvd (h : AreApartOnHighLevels t t' k e.O V) {n : ℤ} : (∃ b, FamilyLimitCondition t t' e α L (n • M.fs t t' e α k V) b) ↔ (p : ℤ) ∣ n := by
  obtain ⟨ι, G⟩ := F.ge
  refine ⟨fun ⟨b, o⟩ => (limitField_intCast_eq_zero_iff (L := L)).1 (by_contra fun n0 => F.point_function_not_mem_of_apart G h ?_), fun o => ⟨0, (F.mem 0).1 (zero_mem _), fun ι G => by simpa [limitField_intCast_eq_zero_iff.2 o] using (F.fs G h).zsmul n⟩⟩
  rw [(eq_inv_mul_iff_mul_eq₀ n0).2 (((F.fs G h).zsmul n).uq (o.2 ι G))]
  exact mul_mem (inv_mem (intCast_mem _ _)) (F.nlC o)
theorem nl0 (h : AreApartOnHighLevels t t' k e.O V) {n : ℤ} (o : (p : ℤ) ∣ n) : FamilyLimitCondition t t' e α L (n • M.fs t t' e α k V) 0 := ⟨(F.mem 0).1 (zero_mem _), fun ι G => by simpa [limitField_intCast_eq_zero_iff.2 o] using (F.fs G h).zsmul n⟩
theorem one (l3 : L3c t t' e α L) (h : AreApartOnHighLevels t t' k e.O V) (hy : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a k) {e.O, V} (y a)) : ∃ (m : ℤ) (b : L.K), FamilyLimitCondition t t' e α L (lf e α y - m • M.fs t t' e α k V) b ∧
    (∀ᶠ a in L.F, ((p : ℤ) ∣ m ↔ IsUnramifiedAtPlace T (y a) e.O) ∧ ((p : ℤ) ∣ m ↔ IsUnramifiedAtPlace T (y a) V)) ∧ ((p : ℤ) ∣ m → ∃ j : ℤ, b = j) := by
  obtain ⟨m, b, h1, h2, h3⟩ := l3 k y 1 (fun _ => V) (fun i => ⟨h, fun j o => absurd (Subsingleton.elim _ _) o⟩) (by simpa [-map_pow] using hy)
  exact ⟨m 0, b, by simpa [-map_pow] using h1, by simpa [-map_pow] using h2, fun o => (h3 (by simpa [-map_pow] using o)).imp fun _ q => q.1⟩
theorem two (l3 : L3c t t' e α L) {R} (rc : HasTwoBranchPointRoots T (t.ker ⊓ t'.ker) R) (m0 : e.O ∈ R) (m1 : V' ∈ R) (hV : V = mv T d V') (h : AreApartOnHighLevels t t' k e.O V) :
    ∃ z b, (∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a k) {e.O, V} (z a) ∧ ¬ IsUnramifiedAtPlace T (z a) V) ∧ FamilyLimitCondition t t' e α L (lf e α z - M.fs t t' e α k V) b := by
  subst hV
  obtain ⟨y, hy⟩ := exists_seq_of_eventually_exists ((h.2.2.filter_mono L.le).mono fun a o => rc (lvO F.ab a k) (ker_inf_ker_le_level a k) _ m0 _ m1 d o)
  obtain ⟨m, b, h1, h2, -⟩ := F.one l3 h (hy.mono fun _ o => o.1)
  obtain ⟨a, o, o'⟩ := (hy.and h2).exists
  have n := mt o'.1.1 o.2
  obtain ⟨c, m', q⟩ := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp.1)).2 n
  refine ⟨y ^ m', _, (hy.and h2).mono fun a o => ⟨o.1.1.zpow m', fun u => n (o.2.2.2 ?_)⟩, ((h1.zsmul m').sub (F.nl0 h (dvd_mul_left (p : ℤ) c))).cg (hy.mono fun a o => ?_)⟩
  · convert IsUnramifiedAtPlace₂.mul (IsUnramifiedAtPlace₂.zpow (ur_of_mem_fx_of_ker_inf_le F.ab (ker_inf_ker_le_level a k) o.1.1.2.1 h.2.1) c) (IsUnramifiedAtPlace₂.zpow u m) using 1
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ o.1.1.1, mul_comm, q, zpow_one]
  · rw [smul_sub, sub_sub, smul_smul, ← add_smul, add_comm, q, one_smul, Pi.sub_apply, Pi.sub_apply, lf_zpow_eq_zsmul o.1.1]
theorem li (h : AreApartOnHighLevels t t' k e.O V) (o : FamilyLimitCondition t t' e α L (y - M.fs t t' e α k V) b) (G : IsGenericPointOfLimitCurve t t' e α L ι 0) (hd : t d = 1) : IsTowerLimit L ι (T.af d ∘ y) (ph (XX t t' e α L k (tl ι d)) (LimitCoordinate t t' e α L k (tl ι d)) (uu t t' e α L k V) (ww t t' e α L k V) + b) := by
  have G' := G.tl F.ab F.ok hd
  exact li_tl_iff_li_af_comp.1 (by simpa [-map_pow] using (F.fs G' h).add (o.2 _ G'))
theorem familyLimitCondition_sum (hd : t d = 1) (N : ℕ) (o : FamilyLimitCondition t t' e α L (y - z) b) : FamilyLimitCondition t t' e α L (∑ j ∈ range N, T.af (d ^ j) ∘ y - ∑ j ∈ range N, T.af (d ^ j) ∘ z) (N * b) := by
  convert nullSequence_sum (range N) fun j _ => o.tl F.ab F.ok (d := d ^ j) (by simp [hd]) using 1
  · ext a; simp [-map_pow]
  · simp
theorem cs (hd : t d = 1) (N : ℕ) (hy : ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∃ x, IsTowerLimit L ι y x) (hz : ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∃ x, IsTowerLimit L ι z x) (h : ∀ a, EllipticElementCondition T (∑ j ∈ range N, T.af (d ^ j) (y a) - z a)) : ∃ b, FamilyLimitCondition t t' e α L (∑ j ∈ range N, T.af (d ^ j) ∘ y - z) b := by
  obtain ⟨ι, G⟩ := F.ge
  choose x hx using fun j => hy _ (G.tl F.ab F.ok (d := d ^ j) (by simp [hd]))
  obtain ⟨w, hw⟩ := hz ι G
  exact ⟨_, nullSequence_cs (.of_forall fun a => by simpa [-map_pow] using h a) ((isTowerLimit_sum _ fun j _ => li_tl_iff_li_af_comp.1 (hx j)).sub hw)⟩
omit F in
theorem css {U : ℕ → T.KK} {w : T.KK} {N} (c : Qb p) (h : EllipticElementCondition T (∑ j ∈ range N, T.af (d ^ j) (U 0) - w)) : EllipticElementCondition T (∑ j ∈ range N, T.af (d ^ j) (c • U 0) - c • w) := by
  simp only [tower_action_smul₂, ← smul_sum, ← smul_sub]; exact cs_iff.2 (IntermediateField.smul_mem _ (cs_iff.1 h))
variable (s1 : t σ = 1) (s2 : t' σ = ofAdd 1)
include s1 s2
theorem areApartOnHighLevels_of_not_dvd {N : ℕ} (n : ¬ p ^ k ∣ N) : AreApartOnHighLevels t t' k e.O (mv T (σ ^ N) e.O) := F.apart_move_of_eventually_not_mem F.ok.1 (.of_forall fun _ => mt (pow_mem_lv_iff_pow_dvd s1 s2 N).1 n)
theorem ap1 (s : ℕ) : AreApartOnHighLevels t t' (2 + s) e.O (mv T σ e.O) := by
  simpa [-map_pow] using F.areApartOnHighLevels_of_not_dvd s1 s2 (k := 2 + s) (N := 1) fun o => (Nat.one_lt_pow (by omega) hp.1.one_lt).ne' (Nat.dvd_one.1 o)
theorem sum {s} (o : FamilyLimitCondition t t' e α L (y - M.fs t t' e α (2 + s) (mv T σ e.O)) b) {N : ℕ} (n : ¬ p ^ (2 + s) ∣ N) : ∃ b, FamilyLimitCondition t t' e α L (∑ j ∈ range N, T.af (σ ^ j) ∘ y - M.fs t t' e α (2 + s) (mv T (σ ^ N) e.O)) b := by
  obtain ⟨c, hc⟩ := F.cs s1 N (fun ι G => ⟨_, F.fs G (F.ap1 s1 s2 s)⟩) (fun ι G => ⟨_, F.fs G (F.areApartOnHighLevels_of_not_dvd s1 s2 n)⟩) fun a => css (U := fun _ => _) _ (by
    clear n
    induction N with
    | zero => exact ⟨0, by simp [El.φ, w2_m1, conjugatePlaces_refl]⟩
    | succ N ih =>
      convert cs_iff.2 (add_mem (cs_iff.1 ih) (cs_iff.1 (((F.w2 a (2 + s)).2.2 (σ ^ N)).1 _ (translate_isPlace F.ok.1 σ)).2)) using 1
      rw [sum_range_succ, ← translate_mul_eq_translate_translate, ← pow_succ]; simp only [lvO]; ring)
  exact ⟨_, by simpa [-map_pow] using (F.familyLimitCondition_sum s1 N o).add hc⟩
variable (w3 : W3)
include w3
theorem w3' (a k s : ℕ) : type_of% (w3 p Y T t t' e F.ab F.ok (lvO F.ab a (k + s)) (ker_inf_ker_le_level a _) (σ ^ p ^ k) (p ^ s) (TowerLevelSubgroup t t' a k) (pow_ne_zero _ hp.1.ne_zero) (prime_pow_pow_mem_level_add_iff_dvd s1 s2 s) (lv_eq_lv_add_sup_zpowers s1 s2 s)) :=
  w3 p Y T t t' e F.ab F.ok (lvO F.ab a (k + s)) (ker_inf_ker_le_level a _) (σ ^ p ^ k) (p ^ s) (TowerLevelSubgroup t t' a k) (pow_ne_zero _ hp.1.ne_zero) (prime_pow_pow_mem_level_add_iff_dvd s1 s2 s) (lv_eq_lv_add_sup_zpowers s1 s2 s)
theorem exists_limit_trace_sub {s} (h : AreApartOnHighLevels t t' k e.O V) (o : FamilyLimitCondition t t' e α L (y - M.fs t t' e α (k + s) V) b) : ∃ b, FamilyLimitCondition t t' e α L (∑ j ∈ range (p ^ s), T.af ((σ ^ p ^ k) ^ j) ∘ y - M.fs t t' e α k V) b := by
  have hd : t (σ ^ p ^ k) = 1 := by simp [s1]
  obtain ⟨c, hc⟩ := F.cs hd (p ^ s) (fun ι G => ⟨_, F.fs G (AreApartOnHighLevels₂.up h (Nat.le_add_right k s))⟩) (fun ι G => ⟨_, F.fs G h⟩) fun a => css (U := fun _ => _) _ ((F.w3' s1 s2 w3 a k s).2.2 V h.2.1).1
  exact ⟨_, by simpa [-map_pow] using (F.familyLimitCondition_sum hd (p ^ s) o).add hc⟩
theorem sum_limitCoordinate_eq (s : ℕ) : ∃ b ∈ C, ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∑ j ∈ range (p ^ s), XX t t' e α L s (tl ι (σ ^ j)) - b = XX t t' e α L 0 ι ∧ ∑ j ∈ range (p ^ s), LimitCoordinate t t' e α L s (tl ι (σ ^ j)) = LimitCoordinate t t' e α L 0 ι := by
  have w : ∀ a, EllipticElementCondition T (∑ j ∈ range (p ^ s), T.af (σ ^ j) (e.x (TowerLevelSubgroup t t' a s)) - e.x (TowerLevelSubgroup t t' a 0)) := fun a => by simpa [-map_pow, lvO] using (F.w3' s1 s2 w3 a 0 s).1
  obtain ⟨c, hc⟩ := F.cs s1 (p ^ s) (fun ι G => ⟨_, (F.xy G s).1⟩) (fun ι G => ⟨_, (F.xy G 0).1⟩) fun a => css (U := fun _ => _) _ (w a)
  have q := fun ι (G : IsGenericPointOfLimitCurve t t' e α L ι 0) (j : ℕ) => F.xy (G.tl F.ab F.ok (d := σ ^ j) (by simp [s1])) s
  refine ⟨c, F.nlC hc, fun ι G => ⟨?_, ((isTowerLimit_sum _ fun j _ => li_tl_iff_li_af_comp.1 (q ι G j).2.1).cg (.of_forall fun a => ?_)).uq (F.xy G 0).2.1⟩⟩
  · rw [← ((isTowerLimit_sum _ fun j _ => li_tl_iff_li_af_comp.1 (q ι G j).1).sub (F.xy G 0).1).uq (hc.2 ι G)]; ring
  · obtain ⟨r, hr⟩ := w a
    have := congrArg e.D hr
    rw [Derivation.map_algebraMap, map_sub, map_sum, sub_eq_zero] at this
    simp only [Finset.sum_apply, Function.comp, ys, tower_action_smul₂, ← smul_sum, El.y, map_div₀, map_ofNat, ← sum_div, ← F.ok.2.1, this]
theorem prt (l3 : L3c t t' e α L) {s b'} (hy : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a (2 + s)) (TowerLevelSubgroup t t' a (2 + s)) {e.O, V} (y a)) (hz : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 2) {e.O, V} (z a)) (h : AreApartOnHighLevels t t' 2 e.O V)
    (o : FamilyLimitCondition t t' e α L (lf e α y - M.fs t t' e α (2 + s) V) b) (o' : FamilyLimitCondition t t' e α L (lf e α z - M.fs t t' e α 2 V) b') : ∃ j : ℤ, FamilyLimitCondition t t' e α L (∑ j ∈ range (p ^ s), T.af ((σ ^ p ^ 2) ^ j) ∘ lf e α y - lf e α z) j := by
  obtain ⟨c, hc⟩ := F.exists_limit_trace_sub s1 s2 w3 h o
  have hN : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 2) {e.O, V} ((∏ j ∈ range (p ^ s), T.af ((σ ^ p ^ 2) ^ j) ∘ y) a) := hy.mono fun a q => by
    have := (q.mono le_rfl (fun W m => ⟨W, m, conjugatePlaces_refl⟩) (level_antitone₂ a (Nat.le_add_right 2 s))).nrm (lv_normal a _) ((prime_pow_pow_mem_level_add_iff_dvd s1 s2 s _).2 dvd_rfl) ((pow_mem_lv_iff_pow_dvd s1 s2 _).2 dvd_rfl)
    rw [← lv_eq_lv_add_sup_zpowers s1 s2 s] at this; simpa [-map_pow] using this
  have e1 : ∀ᶠ a in L.F, lf e α ((∏ j ∈ range (p ^ s), T.af ((σ ^ p ^ 2) ^ j) ∘ y) * z ^ (-1 : ℤ)) a = (∑ j ∈ range (p ^ s), T.af ((σ ^ p ^ 2) ^ j) ∘ lf e α y - lf e α z) a := (hy.and (hN.and hz)).mono fun a q => by
    rw [logForm_mul₂ q.2.1.1 (zpow_ne_zero _ q.2.2.1), Pi.add_apply, lf_zpow_eq_zsmul q.2.2.1, logForm_prod _ fun j _ => by simpa [-map_pow] using q.1.1]
    simp [-map_pow, lf_af_comp_eq_af_comp_lf F.ok, sub_eq_add_neg]
  obtain ⟨m, r, h1, -, h3⟩ := F.one l3 h (y := (∏ j ∈ range (p ^ s), T.af ((σ ^ p ^ 2) ^ j) ∘ y) * z ^ (-1 : ℤ)) ((hN.and hz).mono fun a q => q.1.mul (q.2.zpow _))
  have dv := (F.exists_familyLimit_smul_iff_dvd h).1 ⟨_, ((hc.sub o').sub h1).cg (g := m • M.fs t t' e α 2 V) (e1.mono fun a q => by simp only [Pi.sub_apply] at q ⊢; rw [q]; ring)⟩
  obtain ⟨j, rfl⟩ := h3 dv
  exact ⟨j, by simpa [-map_pow] using ((sub_add_cancel (lf e α _) _ ▸ h1.add (F.nl0 h dv) :).cg e1)⟩
omit w3 in
theorem trc (l3 : L3c t t' e α L) (w5 : W5) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {u} (hu : Km T ζ (t'.comp (⊤ : Subgroup _).subtype) 3 u)
    (hz : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 2) (TowerLevelSubgroup t t' a 2) {e.O, mv T σ e.O} (z a) ∧ ¬ IsUnramifiedAtPlace T (z a) (mv T σ e.O)) : ∃ c : ℕ, (c : L.K) ≠ 0 ∧ FamilyLimitCondition t t' e α L (∑ j ∈ range (p ^ 2), T.af (σ ^ j) ∘ lf e α z) c := by
  obtain ⟨m, b, h1, -, h3⟩ := l3 0 (∏ j ∈ range (p ^ 2), T.af (σ ^ j) ∘ z) 0 ![] (fun i => i.elim0) (hz.mono fun a q => by
    have := (q.1.mono (R' := {e.O}) le_rfl (by rintro _ (rfl | rfl); exacts [⟨_, rfl, conjugatePlaces_refl⟩, ⟨_, rfl, σ, mem_level_zero_of_eq_one s1 a, rfl⟩]) (level_antitone₂ a (Nat.zero_le 2))).nrm (lv_normal a _) ((pow_mem_lv_iff_pow_dvd s1 s2 _).2 dvd_rfl) (mem_level_zero_of_eq_one s1 a)
    rw [← show TowerLevelSubgroup t t' a 0 = TowerLevelSubgroup t t' a 2 ⊔ Subgroup.zpowers σ by simpa [-map_pow] using lv_eq_lv_add_sup_zpowers (a := a) (k := 0) s1 s2 2] at this; simpa [-map_pow] using this)
  obtain ⟨j, rfl, h4⟩ := h3 fun i => i.elim0
  have q : (((j : ZMod p).val : ℕ) : L.K) = j := by rw [ZMod.natCast_val, ZMod.cast_intCast']
  refine ⟨(j : ZMod p).val, q ▸ fun n => ?_, q ▸ h1.cg (hz.mono fun a o => ?_)⟩
  · obtain ⟨a, o, o'⟩ := (hz.and (h4 n)).exists
    exact trace_two_pole_class_ne_zero w5 F.ab F.ok s1 s2 hζ hu o.1 o.2 (by simpa [-map_pow] using o')
  · rw [univ_eq_empty, sum_empty, sub_zero, logForm_prod _ fun j _ => by simpa [-map_pow] using o.1.1]; simp [-map_pow, lf_af_comp_eq_af_comp_lf F.ok]
end Fa
end ProPGrothendieck.CurveTowers.U.M
