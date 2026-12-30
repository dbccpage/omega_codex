import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
theorem logDeriv_pow_prime {y : T.KK} (y0 : y ≠ 0) : D (y ^ p) / y ^ p = p * D y / y := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.out.ne_zero y, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ y0)]
include vc in
theorem absValue_natCast_prime_lt_one : v p < 1 := by
  rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
include na vc
theorem root_fixed_by_inertia_or_form_regular (a1 : A1) (hF : CentralizerFixesRootsOfUnity T) (hx : x ∈ fx (Qb p) T.af ⊤) (hD : D x = 1) (O : OpenSubgroup Y.Q) (oy : Gd v D (fx _ T.af O) x ∧ G.HasNoExactRegularForm v D (fx _ T.af O)) {y : T.KK} (y0 : y ≠ 0)
    (m : y ^ p ∈ fx (Qb p) T.af O) (ur : IsUnramifiedOverLayer T O y) : (∀ d ∈ O, d ∈ DistinguishedElements T v → T.af d y = y) ∨
      ¬ v (p * D y / y) < 1 ∧ ∃ g ∈ fx (Qb p) T.af O, g ≠ 0 ∧ ReducesToRegularForm v D (fx _ T.af O) (p * D (y / g) / (y / g)) := by
  have p0 := hp.out.ne_zero
  have : NeZero p := ⟨p0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have sm := oy.1.1
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := kummerNormalForm_of s0_holds p T.KK v D _ Y.odd na vc x ζ sm hζ (y ^ p) m (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow p0, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have w0 := div_ne_zero y0 g0
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · refine .inl fun d o i => ?_
    have dg := (tower_mem_fixedField_iff T _ _).1 hg d o
    have := a5_et na (hζ.map_of_injective (algebraMap (Qb p) T.KK).injective) (by rw [← map_one (algebraMap (Qb p) T.KK), ← map_sub, vc]; exact (norm_sub_one_pos_and_lt_one hζ).2) vG
      (e2.trans (by simp [Algebra.smul_def])) (T.af d).toRingHom (T.lin.1 d ζ) ((tower_mem_fixedField_iff T _ _).1 (by rw [div_pow]; exact div_mem m (pow_mem hg p)) d o) i
    change T.af d _ = _ at this
    rwa [map_div₀, dg, div_left_inj' g0] at this
  have r := (a1 p Y T v D x hF na vc hx hD O oy.1 ζ η G _ hζ hG vG e2 fun V a d o b => by rw [map_div₀, ur V a d o b, (tower_mem_fixedField_iff T _ _).1 hg d o]).1 h1 h2 h3
  have vD : v (D G) = 1 := by rw [(((s0_holds p T.KK v D _ Y.odd na vc x sm).2 G hG).2.1 vG).1 h3, hD, map_one]
  have vη : v (η ^ p • G) ≤ ‖η‖ ^ p := by
    rw [abv_smul_eq_norm_mul vc, norm_pow]
    exact mul_le_of_le_one_right (by positivity) vG
  have η1 : ‖η‖ = 1 := h2.eq_of_not_lt fun h => (oy.2 G hG vG ⟨(sm.2.2.2.2 G hG).1, fun W s pt un => by
    have := W.mul_mem _ _ (r.2 W s pt un) (W.add_mem _ _ W.one_mem (pt.2.1 _ (vη.trans_lt (pow_lt_one₀ (norm_nonneg _) h p0))))
    rwa [← e2, div_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ w0)] at this⟩).ne vD
  have e3 : p * D (y / g) / (y / g) = algebraMap _ _ (η ^ p) * (D G / (y / g) ^ p) := by
    rw [← logDeriv_pow_prime w0, ← mul_div_assoc, ← Algebra.smul_def, ← D.map_smul]
    nth_rewrite 1 [e2]
    simp
  refine .inr ⟨fun h => ?_, g, hg, g0, e3 ▸ ⟨mul_mem (IntermediateField.algebraMap_mem _ _) r.1, fun W s pt un => ?_⟩⟩
  · have k := abv_sub_lt_of_lt_of_lt na h ((kummerBound_le sm hg g0 p).trans_lt (by rw [hD, mul_one]; exact absValue_natCast_prime_lt_one vc))
    have e4 : p * D y / y - p * D g / g = p * D (y / g) / (y / g) := by
      rw [D.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [e4, e3, map_mul, vc, norm_pow, η1, one_pow, one_mul, map_div₀, vD, div_lt_one (v.pos (pow_ne_zero _ w0)), e2] at k
    exact k.not_ge (abv_add_le_of_le_of_le na (map_one v).le (by simpa [η1] using vη))
  · rw [mul_div_assoc]
    exact W.mul_mem _ _ (pt.2.2.1 _ (by simp [η1])) (r.2 W s pt un)
theorem index_prime_step_unramified_or_radicial {V : Subgroup Y.Q} {d : Y.Q} (hV : IsOpen (V : Set Y.Q)) (h : d ∉ V) (hn : d ∈ Subgroup.normalizer (V : Set Y.Q)) (hd : d ^ p ∈ V)
    (hs : CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) x) : (∃ ζ G y, IsPrimitiveRoot ζ p ∧ G ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V) ∧ v G ≤ 1 ∧ y ^ p = 1 + (ζ - 1 : Qb p) ^ p • G ∧
      (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V))⟮y⟯.restrictScalars (Qb p) = fx _ T.af V) ∨ ∀ a ∈ fx (Qb p) T.af V, a ≠ 0 → v (T.af d a - a) < v a := by
  obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV hn hd h
  have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
    rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
    refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
    exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := kummerNormalForm_of s0_holds p T.KK v D _ Y.odd na vc x ζ hs hζ (y ^ p)
    ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
  have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
  let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · exact .inl ⟨ζ, G, _, hζ, hG, vG, e2, e4⟩
  · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
    obtain ⟨-, -, -, a2⟩ := st_of s0_holds p T.KK v D _ Y.odd na vc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
      ⟨hζ, h1, h2, ((s0_holds p T.KK v D _ Y.odd na vc x hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
    exact .inr fun a ha a0 => lt_of_mul_lt_mul_right (a := ‖η‖) ((a2 a ha).2.1.trans_lt (by rw [mul_comm (v a)]; exact mul_lt_mul_of_pos_right h1 (v.pos a0))) η0.le
theorem exists_conj_valuation_extension {V : Subgroup Y.Q} (hV : IsOpen (V : Set Y.Q)) {d : Y.Q} (h : ∀ a ∈ fx (Qb p) T.af V, v (T.af d a) = v a) : ∃ c ∈ V, ∀ a, v (T.af (d * c) a) = v a := by
  have := tower_isGalois_fixedField_top T
  obtain ⟨R, r1, -⟩ := exists_valuationSubring_of_isNonarchimedean v na
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_fixing_smul_valuationSubring_eq (extendScalars (tower_fixedField_top_le T V)) R (R.comap (T.af d).toRingHom) fun a ha => by
    rw [ValuationSubring.mem_comap, r1, r1]
    exact (congrArg (· ≤ 1) (h a ha)).to_iff.symm
  obtain ⟨c, hc, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 V hV).2.2 τ.toRingEquiv t1
  have k : ∀ a, v (T.af (d * c) a) ≤ 1 ↔ v a ≤ 1 := fun a => by
    rw [← r1, ← r1, ← ValuationSubring.smul_mem_pointwise_smul_iff (g := τ) (x := a), t2, map_mul, ← e]
    rfl
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  refine ⟨c, hc, a5_iso (T.af (d * c)).toRingHom (c := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) (absValue_natCast_prime_lt_one vc) (map_natCast _ p) fun a => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  have := (k a⁻¹).not
  rwa [map_inv₀, map_inv₀, map_inv₀, not_le, not_le, one_lt_inv₀ (v.pos a0), one_lt_inv₀ (v.pos ((map_ne_zero _).2 a0))] at this
omit na vc in
theorem open_subgroup_index_prime_induction (R : Subgroup Y.Q → Prop) (S : Set Y.Q) (top : R ⊤) (h : ∀ (V : Subgroup Y.Q) d, IsOpen (V : Set Y.Q) → S ⊆ V → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V →
    R (Subgroup.zpowers d ⊔ V) → R V) (V : Subgroup Y.Q) (hV : IsOpen (V : Set Y.Q)) (s : S ⊆ V) : R V := by
  induction hn : V.index using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases (le_top (a := V)).eq_or_lt with rfl | hl
    · exact top
    obtain ⟨d, -, dV, dn, dp⟩ := P.exists_mem_normalizer_pow_mem_of_lt Y ⊤ V hV hl
    have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
    exact h V d hV s dV dn dp (ih _ (hn ▸ Subgroup.index_strictAnti l) _ (Subgroup.isOpen_mono l.le hV) (s.trans l.le) rfl)
end
theorem exists_regular_artinSchreier_of_trivial_on_inertia (a1 : A1) : ForAllCoverLayers fun p _ _ T v _ x O L => (∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ DistinguishedElements T v) → ∀ (f : O → ZMod p) (d : O), (∀ a b, f (a * b) = f a + f b) → Continuous f → (∀ d : O, d.1 ∈ DistinguishedElements T v → f d = 0) → f d = 1 →
    ∃ z, (∀ d : O, (f d = 0 → T.af d z = z) ∧ (f d = 1 → v (T.af d z - z) = 1)) ∧ ∀ t, t = x ∨ t = x⁻¹ → ∃ b ∈ L, z - b ∈ regularOnSpecialFibreChart p v t := by
  intro p hp Y T v D x auxiliaryFullCondition hv hc hx Dx O gd cI f d fa fc fi f1
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have := tower_isGalois_fixedField_top T
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have f0 : f 1 = 0 := by simpa using fa 1 1
  obtain ⟨y, y0, hy⟩ := exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ ^ (f d).val, by simp [f0]⟩, fun a b => by dsimp only; rw [fa, ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]⟩
    ((isOpen_discrete {a : ZMod p | ζ ^ a.val = 1}).preimage fc)
  replace hy : ∀ d : O.toSubgroup, T.af d y = ζ ^ (f d).val • y := hy
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := kummerNormalForm_of s0_holds p T.KK v D _ Y.odd hv hc x ζ gd.1 hζ (y ^ p)
    ((tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, hy ⟨d, o⟩, _root_.smul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_smul]) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 (d : O.toSubgroup) : T.af d (y / g) = ζ ^ (f d).val • (y / g) := by rw [map_div₀, hy, (tower_mem_fixedField_iff T _ _).1 hg d d.2, smul_div_assoc]
  have e0 := div_ne_zero y0 g0
  generalize y / g = u at e2 e3 e0
  have o := sub_ne_zero.2 ((hζ.map_of_injective (algebraMap _ T.KK).injective).ne_one hp.out.one_lt)
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · obtain ⟨z, k1, k2, -, k4, -⟩ := d3_z hv hc hζ vG e2
    refine ⟨z, fun c => ?_, fun t e => d3_chart hv hc hζ gd.1.1 e e0 k1 k2 fun W w => ((a1 p Y T v D x auxiliaryFullCondition hv hc hx Dx O gd ζ _ G u hζ hG vG e2 fun V a d o b => by rw [e3 ⟨d, o⟩, fi ⟨d, o⟩ (cI V d a b), ZMod.val_zero, pow_zero, one_smul]).2 rfl W w).1⟩
    have k := congrArg (T.af c) k1
    rw [e3, map_add, map_mul, map_sub, map_one, T.lin.1] at k
    refine ⟨fun h => mul_left_cancel₀ o ?_, fun h => (congrArg v (mul_left_cancel₀ o ?_)).trans k4⟩
    · rw [h, ZMod.val_zero, pow_zero, one_smul] at k
      linear_combination k1 - k
    · rw [h, ZMod.val_one, pow_one, Algebra.smul_def] at k
      linear_combination k1 - k
  exfalso
  have e4 : T.af d u = ζ • u := by rw [e3, f1, ZMod.val_one, pow_one]
  let σ : T.KK ≃ₐ[fx _ T.af O] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_iff T _ _).1 m.2 d d.2
  have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
  obtain ⟨-, -, -, a2⟩ := st_of s0_holds p T.KK v D _ Y.odd hv hc ζ η G u (η⁻¹ • (u - 1)) σ _ _
    ⟨hζ, h1, h2, ((s0_holds p T.KK v D _ Y.odd hv hc x gd.1).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e4⟩ rfl rfl
  have l1 : fx _ T.af O ≤ (fx _ T.af O)⟮u⟯.restrictScalars (Qb p) := fun z hz => IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : fx _ T.af O)
  obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R (extendScalars ((tower_fixedField_top_le T _).trans l1)) (AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_top_iff T _).1 m.2 d)
    fun a ha hR => (r2 _).2 (lt_of_mul_lt_mul_right (a := ‖η‖) ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((r1 a).1 hR)).trans_lt (by rwa [one_mul]))) η0.le)
  obtain ⟨c, m, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 O O.isOpen).2.2 τ.toRingEquiv fun z hz => (t2 z (l1 hz)).trans ((tower_mem_fixedField_iff T _ _).1 hz d d.2)
  have e' : ∀ z, T.af c z = τ z := fun z => by rw [← e]; rfl
  have k := e3 ⟨c, m⟩
  rw [fi ⟨c, m⟩ fun a ha => by rw [e']; exact (r2 _).1 (t1 a ((r1 a).2 ha)), ZMod.val_zero, pow_zero, one_smul, e', t2 u (mem_adjoin_simple_self _ u)] at k
  have := e4.symm.trans k
  rw [Algebra.smul_def, mul_eq_right₀ e0] at this
  exact o (sub_eq_zero.2 this)
theorem not_two_independent_classes_trivial_on_inertia (a1 : A1) (d1 : D1) : ForAllCoverLayers fun p _ _ T v _ _ O L => (∀ d a, v (T.af d a) = v a) → (∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ DistinguishedElements T v) → IsFunctionFieldOfGenus (Qb p) L 1 →
    ∀ (l g : O →* Multiplicative (ZMod p)) a b, (Continuous l ∧ ∀ d : O, d.1 ∈ DistinguishedElements T v → l d = 1) → (Continuous g ∧ ∀ d : O, d.1 ∈ DistinguishedElements T v → g d = 1) → l a = ofAdd 1 → g a = 1 → g b ≠ ofAdd 1 := by
  intro p hp Y T v D x auxiliaryFullCondition hv hc hx Dx O gd iv cI gn l g a₀ b₀ hl hg la ga gb
  obtain ⟨f, d, hf, fd⟩ : ∃ (f : Fin 2 → O.toSubgroup → ZMod p) (d : Fin 2 → O.toSubgroup), (∀ i, (∀ a b, f i (a * b) = f i a + f i b) ∧ Continuous (f i) ∧ ∀ d : O.toSubgroup, d.1 ∈ DistinguishedElements T v → f i d = 0) ∧
      ∀ i j, f j (d i) = (Pi.single i 1 : _ → ZMod p) j := by
    refine ⟨![fun d => (l d).toAdd - (l b₀).toAdd * (g d).toAdd, fun d => (g d).toAdd], ![a₀, b₀], Fin.forall_fin_two.2 ⟨⟨fun a b => ?_,
      (continuous_toAdd.comp hl.1).sub (continuous_const.mul (continuous_toAdd.comp hg.1)), fun d o => by simp [hl.2 d o, hg.2 d o]⟩, fun a b => by simp, hg.1, hg.2⟩, by simp [Fin.forall_fin_two, la, ga, gb]⟩
    simp only [Matrix.cons_val_zero, map_mul, toAdd_mul]
    ring
  choose z z1 z2 using fun i => exists_regular_artinSchreier_of_trivial_on_inertia a1 p Y T v D x auxiliaryFullCondition hv hc hx Dx O gd cI (f i) (d i) (hf i).1 (hf i).2.1 (hf i).2.2 (by simp [fd])
  choose b bL b1 using fun i => z2 i x (.inl rfl)
  choose b' bL' b2 using fun i => z2 i x⁻¹ (.inr rfl)
  obtain ⟨xL, x1, -⟩ := d3_x hv hc gd.1.1 (.inl rfl)
  have x0 : x ≠ 0 := fun o => by simp [o] at x1
  obtain ⟨k, hk⟩ := (Filter.eventually_all.2 fun i => d3_pow (b2 i)).exists
  choose β β1 β2 using fun i => d3_red hv hc gd (mul_mem (pow_mem xL k) (sub_mem (bL' i) (bL i))) (by
    convert sub_mem (mul_mem (pow_mem (show x ∈ regularOnSpecialFibreChart p v x from d3_in (.inl rfl)) k) (b1 i)) (hk i) using 1
    ring)
  obtain ⟨c, i, c1, c2, e, e1, e', e2, q⟩ := (d1 p Y T v D x auxiliaryFullCondition hv hc hx Dx O gd 2 gn two_ne_zero).2 (fun i => β i / x ^ k) k fun i => by
    rw [mul_div_cancel₀ _ (pow_ne_zero k x0)]; exact β1 i
  have β3 (i) : v (b' i - b i - β i / x ^ k) < 1 := by
    convert abv_mul_lt_of_lt_of_le_one (b := (x ^ k)⁻¹) (β2 i) (by simp [x1]) using 2
    field_simp
  simp only [Algebra.smul_def] at q
  obtain ⟨r, hr⟩ := d3_const hv hc (w := ∑ j, algebraMap _ _ (c j) * (z j - b j) - e) (sub_mem (sum_mem fun j _ => mul_mem (d3_k (c2 j)) (b1 j)) (mem_regularOnSpecialFibreChart_of_mem_modelChart e1)) (by
    convert add_mem (add_mem (sum_mem (t := Finset.univ) fun j _ => mul_mem (d3_k (c2 j)) (add_mem (b2 j) (d3_m (β3 j)))) (mem_regularOnSpecialFibreChart_of_mem_modelChart e2)) (d3_m q) using 1
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring)
  have fL {a} (m : a ∈ fx _ T.af O) : T.af (d i) a = a := (tower_mem_fixedField_iff T _ _).1 m _ (d i).2
  have := (iv (d i) _).trans_lt hr
  rw [v.map_sub] at hr
  rw [map_sub (T.af _), T.lin.1] at this
  refine (et_tr hv this hr).ne ?_
  rw [map_sub (T.af _), fL e1.1, sub_sub_sub_cancel_right, map_sum (T.af _), ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ n => by
    rw [map_mul, T.lin.1, map_sub, fL (bL j), (z1 j _).1 (by simp [fd, n]), sub_self]) (by simp),
    map_mul (T.af _), T.lin.1, map_sub (T.af _), fL (bL i), ← mul_sub, sub_sub_sub_cancel_right, map_mul, hc, c1, (z1 i _).2 (by simp [fd]), one_mul]
end ProPGrothendieck.CurveTowers.A.P
