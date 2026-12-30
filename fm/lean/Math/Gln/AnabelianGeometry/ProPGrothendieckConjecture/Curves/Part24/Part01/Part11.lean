import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part37
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part33

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
section
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.M (HasConjugateTails)
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
def ForAllCompleteTowersWithDisc (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → Subgroup Y.Q → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D x (ζ : ℕ → Qb p) (O : OpenSubgroup Y.Q), IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → IsSmoothWithCoordinate v D (fx _ T.af ⊤) x → D x = 1 →
    (∀ d, ∀ a ∈ fx (Qb p) T.af O, v (T.af d a) = v a) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T v D ζ O.toSubgroup
def CompleteDiscPointsLemma : Prop := ForAllCompleteTowersWithDisc fun p _ _ T v D _ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → (∀ a ∈ LocalDiscRegularFunctions T W, D a / D s ∈ LocalDiscRegularFunctions T W) ∧ (∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsLocalDiscPoint T W z ∧ z s = c) ∧ (∀ a, a ∈ LocalDiscRegularFunctions T W ↔ ∀ V, PlaceLiesInLocalDisc p W V → a ∈ V) ∧
  ∀ z, IsLocalDiscPoint T W z → (∀ a ∈ LocalDiscRegularFunctions T W, (∀ d, v (T.af d a) ≤ v a) → ‖z a‖ ≤ v a) ∧ (∀ d, (∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O) ∧ ∀ z', IsLocalDiscPoint T W z' → (z' s = z s → ∀ a ∈ W.A, z' a = z a) ∧
    ((∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → z' a = z a) → ∃ d ∈ O, ∀ a ∈ LocalDiscRegularFunctions T W, z' a = z (T.af d a))
end
section
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
theorem pt1_holds : CompleteDiscPointsLemma := by
  intro p _ Y T v D x ζ O na vc gd dx _ _ W t ⟨dk, ur⟩
  have hA := And.intro dk vc
  have ms := dk.sA
  have ht := (abv_eq_one_and_transcendental hA).2
  have := tower_isAlgebraic_adjoin_transcendental T ht
  have hR : ProPGrothendieck.CurveTowers.T.L.LocalDiscRegularFunctions T W = ptR p W.A := Set.ext fun _ => exists_isIntegral_smul_iff_mem hA
  have pn : ∀ z, ProPGrothendieck.CurveTowers.T.L.IsLocalDiscPoint T W z ↔ pointCondition p W.W W.A z := fun z => by simp only [ProPGrothendieck.CurveTowers.T.L.IsLocalDiscPoint, hR]; rfl
  simp only [hR, pn, SetLike.mem_coe]
  have cR := fun c => discSubring_le_discRing (discPoint_cM hA c)
  have fM : ∀ d, ∀ a ∈ ptM p W.A, T.af d a = a := fun d a m => (section12_lemma24 T a).1 (pt_MU (U := (fx (Qb p) T.af ⊤).toSubring) (fun _ m => dk.mL m) (IntermediateField.algebraMap_mem _) m) d
  let a : Y.Q → ptR p W.A →+* ptR p W.A := fun d => (T.af d).toRingHom.restrict _ _ fun _ i => IsIntegral.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun r => (fM d _ r.2).symm) i
  have am : ∀ s u x, a s (a u x) = a (s * u) x := fun s u x => Subtype.ext (show T.af s (T.af u x) = T.af (s * u) x by rw [map_mul]; rfl)
  have a1 : ∀ x, a 1 x = x := fun x => Subtype.ext (show T.af 1 x = x by rw [map_one]; rfl)
  have op : ∀ x, IsOpen {s | a s x = x} := fun x => by simp only [Subtype.ext_iff]; exact T.lin.2 x
  have iM : ∀ y, (∀ s, a s y = y) → y.1 ∈ ptM p W.A := fun y h => discPoint_LM hA ((section12_lemma24 T _).2 fun d => congrArg Subtype.val (h d)) y.2
  have fr : ∀ (φ : ptR p W.A →+* ℂ_[p]) s, (∀ x, φ (a s x) = φ x) → s = 1 := fun φ s h => by
    have : Algebra.IsAlgebraic (Algebra.adjoin (Qb p) {t}) T.KK := isAlgebraic_adjoin_iff_top.1 this
    have : IsPrincipalIdealRing (Algebra.adjoin (Qb p) {t}) := .of_surjective _ (Polynomial.algEquivOfTranscendental _ _ ht).surjective
    obtain e | ⟨V, v1, v2, v3⟩ := pt_fr (B := Algebra.adjoin (Qb p) {t}) (fun w h => isIntegral_of_forall_valuationSubring_mem fun U o => h U fun _ m => mem_valuationSubring_of_isIntegral₆ m U o)
      (fun c => Algebra.adjoin_induction (p := fun y _ => y ∈ ptR p W.A) (fun y (e : y = t) => e ▸ le_discRing₂ ms) cR (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) c.2) φ (T.af s) (fun y => ⟨_, h y⟩) (by
        rw [show (T.af s).symm = T.af s⁻¹ from (map_inv ..).symm]
        exact fun y => ⟨_, (h (a s⁻¹ y)).symm.trans (by rw [am, mul_inv_cancel, a1])⟩)
    · exact T.inj ((RingEquiv.ext e).trans (map_one _).symm)
    · exact ur V s (discPoint_sz hA (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed v1 fun c => v2 (cR c)) fun _ m => v2 (le_discRing₂ m)) fun w => (v3 w).symm
  have lip := fun z z' n n' a m => lipschitz_norm_point_sub_le_norm_parameter_sub (z := z) (z' := z') (a := a) (s := t) (b := 0) hA n n' ms dk.2.1.2.1 (exists_eq_algebraMap_add_mul_of_mem hA) (one_mem _) (map_one _) (by simp) m
  have dA : ∀ a ∈ W.A, (D t)⁻¹ * D a ∈ W.A := fun a m => by
    obtain ⟨b, o, e⟩ := dk.dA m
    rwa [← e, mul_comm b, inv_mul_cancel_left₀ (dk.d0 gd.1.1 dx)]
  refine ⟨fun y m => mem_ptR_of_forall_sz_mem hA fun V sz => ?_, exists_point_parameter_eq_of_norm_lt_one hA ms lip fun c l => ?_, fun y => ⟨fun m V sz => mem_valuationSubring_of_sz_of_mem_ptR hA sz m, mem_ptR_of_forall_sz_mem hA⟩, fun z n => ⟨fun y m iso => norm_point_le_abv hA n m fun c l => ?_,
    fun d h => pt_in am a1 op n.h (fr _) _ O.isOpen d fun y o => h _ y.2 ((section12_lemma19 T _ _).2 fun s m => congrArg Subtype.val (o s m)),
    fun z' n' => ⟨fun o y m => by simpa [o, sub_eq_zero] using lip z z' n n' y m, fun h => ?_⟩⟩⟩
  · rw [div_eq_inv_mul]
    refine pt_der (V := V.toSubring) (fun _ => mem_valuationSubring_of_sz_of_mem_ptR hA sz) am a1 op (ptN_vl_of_sz hA sz).h (fr _) (fun y o => (SurfaceActionLimitTower.A.placeValue_inv₃ _ t sz.1 (mem_valuationSubring_of_sz_of_mem_ptR hA sz y.2) o).1) ((D t)⁻¹ • D) (fun y o => ?_) ⟨y, m⟩
    obtain ⟨c, c0, -, o⟩ := iM y o
    have := mem_valuationSubring_of_sz_of_mem_ptR hA sz (mul_mem (cR c⁻¹) (le_discRing₂ (dA _ o)))
    rwa [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul, mul_smul_comm, inv_smul_smul₀ c0] at this
  · obtain ⟨V, sz, o⟩ := dk.2.2.2.2.2.snd.choose_spec.2.2.1 c l
    exact ⟨_, ptN_vl_of_sz hA sz, SurfaceActionLimitTower.A.placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 o⟩
  · obtain ⟨S, k, i⟩ := pt_orb am a1 op ⟨_, mul_mem (cR c) m⟩
    refine pt_lt na vc (discPoint_cM hA) discSubring_le_discRing n.h n.1 (fun _ => norm_point_lt_one_of_abv_lt_one hA n) S (fun y' o => ?_) (fun c => iM _ fun d => ?_) ((k _).2 ⟨1, a1 _⟩)
    · obtain ⟨d, rfl⟩ := (k y').1 o
      exact lt_of_le_of_lt (show v (T.af d (_ * y)) ≤ _ by rw [map_mul, T.lin.1, map_mul, map_mul]; exact mul_le_mul_of_nonneg_left (iso d) (v.nonneg _)) l
    · have f : a d ⟨_, cR c⟩ = ⟨_, cR c⟩ := Subtype.ext (T.lin.1 d c)
      simpa [Polynomial.eval_prod, Polynomial.map_prod, f] using congrArg (Polynomial.eval ⟨_, cR c⟩) (i d)
  · obtain ⟨d, m, o⟩ := exists_mem_eq_comp_act_of_eq_on_fixed am a1 op _ O.isOpen n.h n'.h fun y o => h _ y.2 ((section12_lemma19 T _ _).2 fun s m => congrArg Subtype.val (o s m))
    exact ⟨d, m, fun y k => o ⟨y, k⟩⟩
end
section
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
theorem AW1_mgH_Sz_of_Co : ForAllCompleteTowersWithDisc fun p _ _ T v D _ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → mgH T v O (PlaceLiesInLocalDisc p W) s := by
  intro p _ Y T v D x ζ O na vc gd dx vi z W t co
  obtain ⟨-, -, p3, p4⟩ := pt1_holds p Y T v D x ζ O na vc gd dx vi z W t co
  obtain ⟨-, un, -, -, -, ms, φ, -, -, h2, h3⟩ := id co.1
  obtain ⟨vt, ht⟩ := abv_eq_one_and_transcendental ⟨co.1, vc⟩
  have al := tower_isAlgebraic_adjoin_transcendental T ht
  have ur : ∀ {V} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V t c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c) := fun {V c} sz e =>
    valuation_le_parameter_of_trivial_stabilizer T sz.1 (fun d => co.2 V d sz) e (h3 V c sz e).1.2.2
  have aV : ∀ {V a}, PlaceLiesInLocalDisc p W V → a ∈ W.A → a ∈ V := fun sz m => (sz.2 _ m).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ sz.1 e.1
  have t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1 := fun c l => (abv_eq_of_abv_sub_lt₂ na (by simpa [vt, vc] using l)).trans vt
  have t2 : ∀ {V}, PlaceLiesInLocalDisc p W V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t c := fun sz => (sz.2 _ ms).imp fun _ e => ⟨e.2 un.2.1, e.1⟩
  have t0 : ∀ {V} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V t c → t - algebraMap _ _ c ≠ 0 := fun sz e => by
    obtain ⟨d, l, e'⟩ := t2 sz
    rw [place_residue_unique sz.1 e e', ← v.ne_zero_iff, t1 d l]; exact one_ne_zero
  have dv : ∀ {V y} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V t c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n := fun sz e y0 =>
    (exists_valuation_eq_sub_algebraMap_zpow al y0).elim fun _ h => (h.2 _ _ sz.1 e (t0 sz e) (ur sz e)).imp fun _ h => h.1
  have pn : ∀ {V}, PlaceLiesInLocalDisc p W V → IsLocalDiscPoint T W fun a => SurfaceActionLimitTower.A.vl (algebraMap _ ℂ_[p]) a V := fun {V} sz => ⟨fun c => placeValue_algebraMap₄ _ sz.1 c,
    fun a m b n => ⟨placeValue_add₃ _ t sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz), placeValue_mul₅ _ t sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz)⟩, fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩
  have mv : ∀ {V}, PlaceLiesInLocalDisc p W V → ∀ d, ∃ V', PlaceLiesInLocalDisc p W V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun {V} sz d => by
    refine ⟨V.comap (T.af d : T.KK →+* T.KK), ⟨place_of_ne_top_of_isAlgClosed (fun o => sz.1.1 (top_unique fun a _ => by simpa using o.ge (show (T.af d).symm a ∈ _ from trivial))) fun c => ?_, fun a m => (sz.2 a m).imp fun c e => ⟨?_, e.2⟩⟩, fun _ => .rfl⟩
    · exact show T.af d _ ∈ V from (T.lin.1 d c).symm ▸ place_algebraMap_mem sz.1 c
    · refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) (V := V) (fun _ => .rfl) _).1 ?_
      rw [RingHom.coe_coe, (section12_lemma24 T _).1 (sub_mem (co.1.mL m) (IntermediateField.algebraMap_mem _ c))]; exact e.1
  refine ⟨na, vc, vi, fun h => h.1, fun h m => place_exists_residue t h.1 m, (section12_lemma24 T _).1 un.1, t1, t2,
    fun {V V' c} sz sz' e e' => ?_, mv, ur, dv, fun y0 => ?_, fun {V d} sz n => ?_, fun {V a c} sz m i e => ?_, (h2 0 (by simp)).imp fun _ h => h.1⟩
  · have u0 := t0 sz e
    have k : ∀ n : ℕ, ∀ b ∈ W.A, V.valuation b = V.valuation (t - algebraMap _ _ c) ^ n → V'.valuation b = V'.valuation (t - algebraMap _ _ c) ^ n := fun n => by
      induction n with
      | zero =>
        intro b m o
        obtain ⟨β, -, b1, b2⟩ := (h3 V c sz e).2 ⟨b, m⟩
        have b3 : mxE V' b β := by
          rw [mxE, ← div_mul_cancel₀ (b - _) u0, map_mul]
          exact (mul_le_of_le_one_left' ((V'.valuation_le_one_iff _).2 (aV sz' b2))).trans_lt e'
        refine ((V'.valuation_le_one_iff _).2 (aV sz' m)).eq_of_not_lt fun l => ?_
        obtain rfl := place_residue_unique sz'.1 (c := 0) (by simpa using l) b3
        simp [o] at b1
      | succ n i =>
        intro b m o
        obtain ⟨β, -, b1, b2⟩ := (h3 V c sz e).2 ⟨b, m⟩
        obtain rfl := place_residue_unique sz.1 (c := 0) (by simpa [o] using pow_lt_one₀ zero_le e n.succ_ne_zero) b1
        rw [map_zero, sub_zero] at b2
        rw [pow_succ, ← i _ b2 (by rw [map_div₀, o, pow_succ, mul_div_cancel_right₀ _ ((map_ne_zero _).2 u0)]), ← map_mul, div_mul_cancel₀ _ u0]
    have k' : ∀ b ∈ W.A, b ≠ 0 → ∃ n : ℕ, V.valuation b = V.valuation (t - algebraMap _ _ c) ^ n ∧ V'.valuation b = V'.valuation (t - algebraMap _ _ c) ^ n := fun b m b0 => by
      obtain ⟨n, h⟩ := dv sz e b0
      lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0)) e).1 (h ▸ (V.valuation_le_one_iff _).2 (aV sz m))
      rw [zpow_natCast] at h
      exact ⟨n, h, k n b m h⟩
    refine (section12_lemma4 T ⊤ V' V fun a m => ?_).imp fun _ h => h.2
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨b, b1, b0, b2⟩ := (co.1.2.2.2.2.1 a m).1
    rw [mul_comm] at b2
    obtain ⟨i, i1, i2⟩ := k' _ b1 b0
    obtain ⟨j, j1, j2⟩ := k' _ b2 (mul_ne_zero b0 a0)
    have q : ∀ U : ValuationSubring T.KK, 0 < U.valuation (t - algebraMap _ _ c) := fun U => zero_lt_iff.2 ((map_ne_zero _).2 u0)
    rw [← mul_div_cancel_left₀ a b0, ← V.valuation_le_one_iff, ← V'.valuation_le_one_iff, map_div₀, map_div₀, i1, i2, j1, j2, div_le_one₀ (pow_pos (q _) _), div_le_one₀ (pow_pos (q _) _),
      pow_le_pow_iff_right_of_lt_one₀ (q _) e, pow_le_pow_iff_right_of_lt_one₀ (q _) e']
  · obtain ⟨S, f, h⟩ := exists_valuation_eq_sub_algebraMap_zpow al y0
    refine f.subset fun c ⟨V, sz, e, n⟩ => by_contra fun o => n ?_
    obtain ⟨k, k1, k2⟩ := h V c sz.1 e (t0 sz e) (ur sz e)
    rw [k1, k2 o, zpow_zero]
  · by_contra! o
    refine n ((p4 _ (pn sz)).2.1 d fun a m m' => ?_)
    obtain ⟨c, e⟩ := place_exists_residue t sz.1 ((p3 a).1 m V sz)
    rw [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (c := c)]
    simpa using V.valuation.map_add_lt (o a ((p3 a).1 m) m') e
  · have := (p4 _ (pn sz)).1 a ((p3 a).2 m) i
    rwa [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
end
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
open scoped Classical
theorem exists_logDeriv_add_eq_sum_div {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t : T.KK} (H : mgH T v O P t) [Fintype (Y.Q ⧸ O)]
    (δ : Derivation (Qb p) T.KK T.KK) (dR : ∀ a ∈ regularAtPlacesSubring P, δ a ∈ regularAtPlacesSubring P) {B : ℝ} (b1 : 1 ≤ B) (dL : ∀ a ∈ fx (Qb p) T.af O, δ a ∈ fx (Qb p) T.af O ∧ v (δ a) ≤ B * v a) :
    ∃ C : ℝ, B ≤ C ∧ ∀ y ≠ 0, (∀ d ∈ O, ∃ c : Qb p, c ≠ 0 ∧ T.af d y = c • y) → ∃ η ∈ fx (Qb p) T.af O, v η ≤ C ∧ (∀ (w : AbsoluteValue T.KK ℝ) (ρ : ℝ), IsNonarchimedean w → 1 ≤ ρ → (∀ a ∈ regularAtPlacesSubring P, a ∈ fx (Qb p) T.af O → w a ≤ v a) → (∀ c : Qb p, (w (t - algebraMap _ _ c))⁻¹ ≤ ρ) → w η ≤ C * ρ) ∧ ∀ Z : T.KK → Prop, ¬ Z 0 → (∀ e : Y.Q ⧸ O → T.KK, (∀ q, e q ∈ regularAtPlacesSubring P) → ∑ q, e q = 1 → ∃ q, Z (e q)) →
      ∃ g ∈ fx (Qb p) T.af O, ∃ (S : Finset (Qb p)) (u r : Qb p → T.KK) (N : ℕ), (∀ c, Z (u c) ∧ u c ∈ regularAtPlacesSubring P ∧ u c ∈ fx (Qb p) T.af O ∧ v (u c) ≤ C) ∧ (∀ c ∈ S, r c ∈ regularAtPlacesSubring P ∧ r c ∈ fx (Qb p) T.af O ∧ v (r c) ≤ C) ∧
        g ≠ 0 ∧ g * y ∈ regularAtPlacesSubring P ∧ (∏ c ∈ S, u c) ^ N / (g * y) ∈ regularAtPlacesSubring P ∧ δ g / g + η = ∑ c ∈ S, r c / u c := by
  obtain ⟨C, c1, h⟩ := exists_fibre_separating_functions H
  have c2 : C ≤ C * B := le_mul_of_one_le_right (zero_le_one.trans c1) b1
  have c3 : C * B ≤ C * (C * B) := le_mul_of_one_le_left (by positivity) c1
  have c4 := c1.trans (c2.trans c3)
  refine ⟨C * (C * B), (le_mul_of_one_le_left (zero_le_one.trans b1) c1).trans c3, fun y y0 hy => ?_⟩
  choose e n e1 e2 e3 using h y y0 hy
  obtain ⟨S, hS⟩ := (H.fn y0).exists_finset
  obtain ⟨t', ht⟩ : ∃ t' : Qb p → T.KK, ∀ c, t - algebraMap _ _ c = t' c := ⟨_, fun _ => rfl⟩
  have tL : ∀ c, t' c ∈ fx (Qb p) T.af O := fun c => ht c ▸ sub_mem ((section12_lemma19 T _ _).2 fun d _ => H.tM d) (IntermediateField.algebraMap_mem _ c)
  have t1 : ∀ c ∈ S, v (t' c) = 1 := fun c m => ((hS c).1 m).elim fun _ k => ht c ▸ abs_sub_value_eq_one H k.1 k.2.1
  have t0 : ∀ c ∈ S, t' c ≠ 0 := fun c m => v.ne_zero_iff.1 (t1 c m ▸ one_ne_zero)
  have t2 : ∀ c ∈ S, ∀ q, v (e c q * (δ (t' c) / t' c)) ≤ C * B := fun c m q => by
    rw [map_mul, map_div₀, t1 c m, div_one]
    exact mul_le_mul (e2 c q).2.2 (by simpa [t1 c m] using (dL _ (tL c)).2) (v.nonneg _) (zero_le_one.trans c1)
  have t3 : ∀ c q, e c q * (δ (t' c) / t' c) ∈ fx (Qb p) T.af O := fun c q => mul_mem (e2 c q).2.1 (div_mem (dL _ (tL c)).1 (tL c))
  refine ⟨∑ c ∈ S, ∑ q, n c q • (e c q * (δ (t' c) / t' c)), sum_mem fun c _ => sum_mem fun q _ => zsmul_mem (t3 c q) _,
    sum_mem (S := abvBallAddSubgroup H.na c4) fun c m => sum_mem fun q _ => zsmul_mem ((t2 c m q).trans c3) _, fun w ρ nw r1 r2 r3 => sum_mem (S := abvBallAddSubgroup nw (one_le_mul_of_one_le_of_one_le c4 r1)) fun c m => sum_mem fun q _ => zsmul_mem (show w _ ≤ _ by
      rw [← mul_div_assoc, map_div₀, div_eq_mul_inv]
      refine mul_le_mul ((r2 _ (mul_mem (e2 c q).1 (dR _ (ht c ▸ sub_algebraMap_mem_regularAtPlacesSubring H c))) (mul_mem (e2 c q).2.1 (dL _ (tL c)).1)).trans (LE.le.trans ?_ c3)) (ht c ▸ r3 c) (inv_nonneg.2 (w.nonneg _)) (zero_le_one.trans c4)
      simpa only [map_mul, map_div₀, t1 c m, div_one] using t2 c m q) _, fun Z z0 hZ => ?_⟩
  choose κ hκ using fun c => hZ (e c) (fun q => (e2 c q).1) (e1 c)
  have u0 : ∀ c, e c (κ c) ≠ 0 := fun c o => z0 (o ▸ hκ c)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ c ∈ S, ∀ q q', n c q - n c q' ≤ N := ⟨S.sup fun c => Finset.univ.sup fun i : (Y.Q ⧸ O) × (Y.Q ⧸ O) => (n c i.1 - n c i.2).toNat, fun c m q q' =>
    Int.toNat_le.1 (Finset.le_sup_of_le m (Finset.le_sup_of_le (Finset.mem_univ (q, q')) le_rfl))⟩
  have U0 := Finset.prod_ne_zero_iff.2 fun c (_ : c ∈ S) => u0 c
  have T0 := Finset.prod_ne_zero_iff.2 fun c m => zpow_ne_zero (-n c (κ c)) (t0 c m)
  have K : ∀ V, P V → V.valuation ((∏ c ∈ S, e c (κ c)) ^ N) ≤ V.valuation ((∏ c ∈ S, t' c ^ (-n c (κ c))) * y) ∧ V.valuation ((∏ c ∈ S, e c (κ c)) ^ N) ≤ (V.valuation ((∏ c ∈ S, t' c ^ (-n c (κ c))) * y))⁻¹ := fun V k => by
    have l : ∀ s : Finset (Qb p), V.valuation (∏ c ∈ s, e c (κ c)) ≤ 1 := fun s => (V.valuation_le_one_iff _).2 (prod_mem fun c _ => (e2 c _).1 V k)
    obtain ⟨c, -, o⟩ := H.t2 k
    have := valuation_prod_sub_const_zpow H k o S fun c => -n c (κ c)
    obtain ⟨q, q1, q2⟩ := e3 c V k o
    have ur := H.ur k o
    simp only [mxE, ht] at this q1 ur o
    rw [map_mul, map_pow, this]
    split_ifs with m
    · have p0 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 (t0 c m))
      rw [q1, ← zpow_add₀ p0.ne', ← zpow_neg]
      obtain rfl | j := eq_or_ne (κ c) q
      · simpa using pow_le_one' (l S) N
      have : V.valuation (∏ c ∈ S, e c (κ c)) ^ N ≤ V.valuation (t' c) ^ (N : ℤ) := by
        rw [zpow_natCast, ← Finset.prod_erase_mul _ _ m, map_mul]
        exact pow_le_pow_left' ((mul_le_of_le_one_left' (l _)).trans (ur _ (q2 _ j))) N
      have := hN c m q (κ c)
      have := hN c m (κ c) q
      constructor <;> exact le_trans ‹_› (zpow_le_zpow_right_of_le_one₀ p0 o.le (by omega))
    · rw [show V.valuation y = 1 from by_contra fun j => m ((hS c).2 ⟨V, k, by rwa [mxE, ht], j⟩)]
      simpa using pow_le_one' (l S) N
  refine ⟨(∏ c ∈ S, e c (κ c)) ^ N * ∏ c ∈ S, t' c ^ (-n c (κ c)), mul_mem (pow_mem (prod_mem fun c _ => (e2 c _).2.1) _) (prod_mem fun c _ => zpow_mem (tL c) _), S, fun c => e c (κ c),
    fun c => N • δ (e c (κ c)) + ∑ q, (n c q - n c (κ c)) • (e c (κ c) * (e c q * (δ (t' c) / t' c))), N + N, fun c => ⟨hκ c, (e2 c _).1, (e2 c _).2.1, (e2 c _).2.2.trans (c2.trans c3)⟩,
    fun c m => ⟨add_mem (nsmul_mem (dR _ (e2 c _).1) _) (sum_mem fun q _ => ?_), add_mem (nsmul_mem (dL _ (e2 c _).2.1).1 _) (sum_mem fun q _ => zsmul_mem (mul_mem (e2 c _).2.1 (t3 c q)) _),
      (abvBallAddSubgroup H.na c4).add_mem (nsmul_mem ((dL _ (e2 c _).2.1).2.trans (le_trans ?_ c3)) _) (sum_mem fun q _ => zsmul_mem ((v.map_mul _ _).trans_le (mul_le_mul (e2 c _).2.2 (t2 c m q) (v.nonneg _) (zero_le_one.trans c1))) _)⟩,
    mul_ne_zero (pow_ne_zero _ U0) T0, fun V k => ?_, fun V k => ?_, ?_⟩
  · obtain rfl | j := eq_or_ne (κ c) q
    · simp
    have := mul_mem (div_sub_algebraMap_mem_regularAtPlacesSubring H (c := c) (mul_mem (e2 c (κ c)).1 (e2 c q).1) fun V k o => by
      obtain ⟨q', -, q2⟩ := e3 c V k o
      rw [map_mul]
      obtain rfl | j' := eq_or_ne q q'
      · exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ((e2 c _).1 V k))).trans_lt (q2 _ j)
      · exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ((e2 c _).1 V k))).trans_lt (q2 _ j')) (dR _ (sub_algebraMap_mem_regularAtPlacesSubring H c))
    rw [ht] at this
    exact zsmul_mem (by convert this using 1; ring) _
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (e2 c _).2.2 (zero_le_one.trans b1)
  · rw [← V.valuation_le_one_iff, mul_assoc, map_mul]
    exact (mul_le_mul_left (K V k).2 _).trans (inv_mul_le_one_of_le₀ le_rfl zero_le)
  · rw [← V.valuation_le_one_iff, mul_assoc, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ U0), map_div₀]
    exact div_le_one_of_le₀ (K V k).1 zero_le
  · rw [logDeriv_mul_eq_add_of_ne_zero δ (pow_ne_zero _ U0) T0, derivation_pow_div δ U0, logDeriv_finset_prod_eq_sum δ S fun c _ => u0 c, logDeriv_finset_prod_eq_sum δ S fun c m => zpow_ne_zero _ (t0 c m), Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c m => ?_
    simp only [← mul_smul_comm _ (e c (κ c)), ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ (u0 c)]
    simp only [derivation_zpow_div δ (t0 c m), zsmul_eq_mul, nsmul_eq_mul, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1]
    push_cast; ring
end ProPGrothendieck.CurveTowers.T.L
