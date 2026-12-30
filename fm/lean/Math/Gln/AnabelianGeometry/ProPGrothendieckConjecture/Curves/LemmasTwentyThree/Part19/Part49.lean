import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part14
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part45
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup MulAction
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open AbsoluteGrothendieck.L0 (Qb)
theorem part19_lemma3 {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A] [TopologicalSpace A] [ContinuousMul A] {H : Subgroup G} [H.FiniteIndex] (o : IsOpen (H : Set G)) {l : H →* A} (c : Continuous l) : Continuous l.transfer := by
  have := QuotientGroup.discreteTopology o
  refine Continuous.congr ?_ fun g => (l.transfer_def default g).symm
  refine continuous_finsetProd _ fun q _ => c.comp (Continuous.subtype_mk (continuous_const.mul ?_) _)
  simp only [smul_apply_eq_smul_apply_inv_smul]
  exact continuous_id.mul (continuous_subtype_val.comp ((continuous_of_discreteTopology (α := G ⧸ H)).comp (continuous_inv.smul continuous_const)))
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
theorem part19_lemma5 (B : OpenSubgroup Y.Q) : nb S B ≤ B.toSubgroup.index ∧ nb S B ≠ 0 := by
  have := B.toSubgroup.quotient_finite_of_isOpen B.isOpen
  have s : Function.Surjective fun q : Y.Q ⧸ B.toSubgroup => DoubleCoset.mk B.toSubgroup (S.c 0).toMonoidHom.range q.out⁻¹ := Quotient.ind fun a =>
    ⟨(a⁻¹ :), (CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨_, inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((a⁻¹ :) : Y.Q ⧸ B.toSubgroup))), 1, one_mem _, by simp⟩⟩
  exact ⟨Nat.card_le_card_of_surjective _ s, Nat.card_ne_zero.2 ⟨⟨Quotient.mk _ 1⟩, .of_surjective _ s⟩⟩
theorem part19_lemma6 (i o) (x : ℤ_[p]) (n : ℕ) : (o * S.c i (ofAdd x) * o⁻¹) ^ n = o * S.c i (ofAdd (n * x)) * o⁻¹ := by rw [conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
theorem part19_lemma2 {K : Subgroup Y.Q} (c : IsClosed (K : Set Y.Q)) {i o x} (h : o * S.c i (ofAdd x) * o⁻¹ ∈ K) (z : ℤ_[p]) : o * S.c i (ofAdd (z * x)) * o⁻¹ ∈ K :=
  PadicInt.denseRange_natCast.induction_on z (c.preimage ((continuous_const.mul ((S.c i).continuous.comp (continuous_ofAdd.comp (continuous_mul_const x)))).mul continuous_const)) fun n => part19_lemma6 S i o x n ▸ pow_mem h n
theorem part19_lemma4 (B : OpenSubgroup Y.Q) (i o) : ∃ f : ℕ, ∀ x, o * S.c i (ofAdd x) * o⁻¹ ∈ B ↔ (p : ℤ_[p]) ^ f ∣ x := by
  let I : Ideal ℤ_[p] := ⟨⟨⟨{x | o * S.c i (ofAdd x) * o⁻¹ ∈ B}, fun a b => by simpa [mul_assoc] using B.toSubgroup.mul_mem a b⟩, by simpa using one_mem B⟩, fun z _ h => part19_lemma2 S B.isClosed h z⟩
  obtain ⟨n, n0, -, h⟩ := exists_pow_mem_of_index_ne_zero ((Y.pro B).elim fun _ e => e ▸ pow_ne_zero _ hp.out.ne_zero : B.toSubgroup.index ≠ 0) (o * S.c i (ofAdd 1) * o⁻¹)
  rw [part19_lemma6] at h
  exact (PadicInt.ideal_eq_span_pow_p (s := I) fun e => n0.ne' (by simpa using e.le h)).imp fun f e x => (SetLike.ext_iff.1 e x).trans Ideal.mem_span_singleton
theorem nm_cu {B U O : OpenSubgroup Y.Q} (n : U.toSubgroup.Normal) (c : ∀ x, S.c 0 x ∈ U) (h : ∀ q, ∃ b ∈ B, q * b⁻¹ ∈ U) (hO : O = B ⊓ U) {o : Y.Q} {f : ℕ} {u : ℤ_[p]}
    (hf : ∀ x, o * S.c 0 (ofAdd x) * o⁻¹ ∈ B ↔ (p : ℤ_[p]) ^ f ∣ x) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (k : ClassKillsSubgroup (Kf S B {o} 0) l) (r1 : ∀ b ∈ B, ∀ d : O.toSubgroup, d = b * cu S 0 o ^ p ^ f * b⁻¹ → (p : ℤ_[p]) ∣ (l d).toAdd - u) :
    O.toSubgroup.relIndex U.toSubgroup = B.toSubgroup.index ∧ ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ NormCongruentModulo e l p ∧ ∀ q (d : U.toSubgroup), d = cu S 0 q → (p : ℤ_[p]) ∣ (e d).toAdd - u := by
  have ix : ∀ V : OpenSubgroup Y.Q, V.toSubgroup.index ≠ 0 := fun V => (Y.pro V).elim fun _ e => e ▸ pow_ne_zero _ hp.out.ne_zero
  have eO : O.toSubgroup = B.toSubgroup ⊓ U.toSubgroup := congrArg _ hO
  have le := eO.trans_le inf_le_right
  have a := (relIndex_mul_index le).trans (relIndex_mul_index (eO.trans_le inf_le_left)).symm
  nth_rw 2 [eO] at a
  rw [inf_relIndex_left, ← relIndex_sup_right B.toSubgroup, show B.toSubgroup ⊔ U.toSubgroup = ⊤ from top_unique fun q _ => (h q).elim fun b m => by simpa using mul_mem (mem_sup_right m.2) (mem_sup_left (S := B.toSubgroup) (T := U.toSubgroup) m.1),
    relIndex_top_right, mul_comm] at a
  replace a := mul_left_cancel₀ (ix U) a
  have : (O.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex := ⟨a.trans_ne (ix B)⟩
  refine ⟨a, _, part19_lemma3 (O.isOpen.preimage continuous_subtype_val) (k.2.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)), ⟨le, this, fun d => by rw [sub_self]; exact dvd_zero _⟩, fun q d e => ?_⟩
  have mH : ∀ y : U.toSubgroup, y ∈ O.toSubgroup.subgroupOf U.toSubgroup ↔ y.1 ∈ B := fun y => (SetLike.ext_iff.1 eO y.1).trans (and_iff_left y.2)
  have pw : ∀ m : ℕ, (d ^ m).1 = q * S.c 0 (ofAdd (m : ℤ_[p])) * q⁻¹ := fun m => by rw [coe_pow, e, cu, part19_lemma6, mul_one]
  have K : ∀ (y y' : U.toSubgroup) b b' a a' (m : ℕ), b ∈ B → b' ∈ B → y.1⁻¹ * q = b * o * S.c 0 a → y'.1⁻¹ * q = b' * o * S.c 0 a' →
      (d ^ m • (y : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup) = y' ↔ (p : ℤ_[p]) ^ f ∣ a.toAdd - a'.toAdd - m) := fun y y' b b' a a' m i j s t => by
    rw [Quotient.smul_coe, QuotientGroup.eq, mH, ← hf, sub_right_comm, ofAdd_sub, ofAdd_sub, map_div, map_div]
    refine .trans ?_ ((mul_mem_cancel_right (inv_mem j)).trans (mul_mem_cancel_left i))
    refine iff_of_eq (congrArg (· ∈ B) ((show _ = y.1⁻¹ * q * (S.c 0 (ofAdd (m : ℤ_[p])))⁻¹ * (y'.1⁻¹ * q)⁻¹ by simp [pw, -SubgroupClass.coe_pow, -SubmonoidClass.coe_pow, mul_assoc]).trans ?_))
    simp [s, t, mul_assoc, div_eq_mul_inv]
  obtain ⟨b, i, j⟩ := h (q * o⁻¹)
  obtain ⟨y, s⟩ : ∃ y : U.toSubgroup, y.1⁻¹ * q = b * o * S.c 0 1 := ⟨⟨_, j⟩, by simp [mul_assoc]⟩
  have := Fintype.ofFinite (Quotient (orbitRel (zpowers d) (_ ⧸ O.toSubgroup.subgroupOf U.toSubgroup)))
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Fintype.prod_eq_single (Quotient.mk _ (y : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup))]
  swap
  · exact fun w n => k.2.2 _ (le_topologicalClosure _ (Subgroup.subset_closure
      ⟨(mH _).1 (QuotientGroup.out_conj_pow_minimalPeriod_mem _ d w.out), 0, w.out.out.1⁻¹ * q, ofAdd (Function.minimalPeriod (d • ·) w.out : ℤ_[p]), fun ⟨_, z, u, b', v, a, t⟩ => n (w.out_eq.symm.trans (Quotient.sound (s := orbitRel (zpowers d) _) ⟨⟨d ^ (-a.toAdd).appr f, npow_mem_zpowers _ _⟩,
      ((K y _ b b' 1 a _ i v s (Finset.mem_singleton.1 u ▸ t)).2 (by simpa using g2_as (-a.toAdd) f)).trans w.out.out_eq'⟩)), show w.out.out.1⁻¹ * (d ^ _).1 * w.out.out.1 = _ by simp [pw, -SubgroupClass.coe_pow, -SubmonoidClass.coe_pow, mul_assoc]⟩))
  obtain ⟨⟨_, m, rfl⟩, t⟩ := Quotient.mk_out (s := orbitRel (zpowers d) _) (y : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup)
  generalize Quotient.out (Quotient.mk (orbitRel (zpowers d) _) (y : _ ⧸ O.toSubgroup.subgroupOf U.toSubgroup)) = w at t ⊢
  have v := mul_mem (inv_mem ((mH _).1 (QuotientGroup.eq.1 (t.trans w.out_eq'.symm)))) i
  generalize hb : _ * b = b' at v
  have z : w.out.1⁻¹ * q = b' * o * S.c 0 (ofAdd 1 ^ (-m)) := by
    rw [← hb, mul_assoc _ b, show b * o = _ from (mul_one _).symm.trans (map_one (S.c 0) ▸ s.symm)]
    change _ = ((d.1 ^ m * y.1)⁻¹ * w.out.1)⁻¹ * _ * _
    rw [e, cu, conj_zpow, map_zpow]
    group
  have P : ∀ m : ℕ, Function.minimalPeriod (d • ·) w ∣ m ↔ p ^ f ∣ m := fun m => by
    have := K _ _ _ _ _ _ m v v z z
    rwa [QuotientGroup.out_eq', pow_smul_eq_iff_minimalPeriod_dvd, sub_self, zero_sub, dvd_neg, ← Int.cast_natCast m, PadicInt.pow_p_dvd_int_iff, ← Nat.cast_pow, Int.natCast_dvd_natCast] at this
  refine r1 b' v _ (show w.out.1⁻¹ * (d ^ _).1 * w.out.1 = _ from ?_)
  rw [Nat.dvd_antisymm ((P _).2 dvd_rfl) ((P _).1 dvd_rfl), pw, cu, part19_lemma6, mul_one, show ∀ x, w.out.1⁻¹ * (q * x * q⁻¹) * w.out.1 = w.out.1⁻¹ * q * x * (w.out.1⁻¹ * q)⁻¹ by simp [mul_assoc], z, mul_assoc (b' * o), ← map_mul, mul_comm (_ ^ _), map_mul]
  simp only [mul_assoc, mul_inv_rev, mul_inv_cancel_left]
omit hp in
theorem part19_lemma1 (lu : K.SmoothLayersFormModPower) : ForAllRetractedTowers fun p _ Y T v D _ ζ _ _ S _ t => ∀ W s (τ : (⊤ : Subgroup Y.Q) →* _) m, L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s → ClassKillsSubgroup t.range τ → (∀ i q (d : (⊤ : Subgroup Y.Q)), d = cu S i q → τ d = 1) → IsLeadApproximation T v D ζ τ m 1 → v m = 1 →
    HasPowerOrderAt T v D (fx _ T.af ⊤) W s m 0 0 → IsBaseWithClosedClass S t τ T v D ζ W s 0 1 τ ∧ ∃ d, t d.1 = 1 ∧ IsUnit (τ d).toAdd := by
  rintro p hp Y T v D x - na cv - dx ζ γ r S V z mk t re - W s τ m dk kl k ld m1 ⟨κ, h, hL, h1, mo⟩
  have sm := mk.2.2.2.1.1
  have ds := (disc_parameter_abv_derivation_eq Y.odd na cv sm dk).2
  rw [dx, map_one] at ds
  have p1 : v (p ^ 1 * D x) < 1 := by simpa [dx] using g2_v1 cv (z 1).1
  have rd : ∀ y, Km T ζ τ 1 y → v (p * D y / y - m) < 1 := fun y o => by simpa using (K.leadApproximation_restrict_subgroup na cv z lu (O := ⊤) (O' := ⊤) le_rfl sm ld one_pos).1 x 1 y sm p1 o
  have n1 : nb S ⊤ = 1 := le_antisymm ((part19_lemma5 S ⊤).1.trans_eq index_top) (Nat.one_le_iff_ne_zero.2 (part19_lemma5 S ⊤).2)
  obtain ⟨⟨y, o⟩, l⟩ := (lu p Y T v D ζ ⊤ x na cv z sm).2.2.2 τ 1 ld.1
  obtain ⟨y, o, y1⟩ : ∃ y, Km T ζ τ 1 y ∧ v y = 1 := by
    obtain ⟨N, ϖ, -, a, -, b⟩ := sm.2.1 {⟨_, K.pow_mem_fixedField_of_kummerRoot z o⟩}
    obtain ⟨n, e⟩ := (b _ (a _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ o.1)
    obtain ⟨c, q⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n) (pow_pos hp.out.pos 1)
    rw [← norm_zpow, ← q, norm_pow, ← cv, map_pow, pow_left_inj₀ (v.nonneg _) (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)] at e
    exact ⟨y / algebraMap _ _ c, ⟨div_ne_zero o.1 (v.pos_iff.1 (e ▸ v.pos o.1)), fun d => by rw [map_div₀, T.lin.1, o.2, smul_div_assoc]⟩, by rw [map_div₀, ← e, div_self (v.pos o.1).ne']⟩
  have x1 : v (p * D y / y) = 1 := (HasSameLeadingTerm₂.eq na ((rd y o).trans_eq m1.symm)).trans m1
  have vh : v h = 1 := by
    have u : W.valuation h = 1 := by simpa using W.valuation.map_add_eq_of_lt_right (h1.trans_eq W.valuation.map_one.symm)
    exact le_antisymm (dk.1.1 _ ((W.W.valuation_le_one_iff _).1 u.le)) ((inv_le_one₀ (v.pos fun e => by simp [e] at u)).1 (map_inv₀ v h ▸ dk.1.1 _ ((W.W.valuation_le_one_iff _).1 (by simp [u]))))
  simp only [pow_zero, pow_one, zpow_zero, mul_one] at mo
  have e : v (κ • (h * D s)) = ‖κ‖ := by rw [Algebra.smul_def, map_mul, map_mul, cv, vh, ds, mul_one, mul_one]
  have k1 : 1 = ‖κ‖ := m1.symm.trans ((HasSameLeadingTerm₂.eq na (mo.trans_eq e.symm)).trans e)
  have cl : IsClosed (τ.ker.map (Subgroup.subtype ⊤) : Set Y.Q) := isClosed_univ.isClosedMap_subtype_val _ (isClosed_singleton.preimage ld.1)
  have : ((⊤ : Subgroup Y.Q).subgroupOf ⊤).FiniteIndex := by rw [subgroupOf_self]; infer_instance
  refine ⟨⟨⟨le_top, fun _ _ => trivial⟩, ⟨le_rfl, this, fun d => ?_⟩, ⟨by simp [CuspidalDiscAuxiliaryCondition], ⟨⟨le_top, ld.1, fun d u => (mem_map_iff_mem Subtype.val_injective).1 (topologicalClosure_minimal _ ((closure_le _).2 ?_) cl u)⟩, by simp⟩, kl, y, _, o, y1,
    K.absoluteValue_le_of_sub_le na (b := y ^ p) (by simp) (by simp [y1]), rfl, x1.symm ▸ pow_one (p : T.KK) ▸ l 1 y o p1, by rw [x1, mul_one], κ, h, hL, h1, by simpa [n1] using et_alt na ((rd y o).trans_eq k1) mo⟩,
    s, ⟨index_top, dk.2.1.1, by simp⟩, ds, 1, 1, one_mem _, by simp, by simp [n1]⟩, by_contra fun u => ?_⟩
  · have : Subsingleton ((⊤ : Subgroup Y.Q) ⧸ (⊤ : Subgroup Y.Q).subgroupOf ⊤) := by rw [subgroupOf_self]; exact QuotientGroup.subsingleton_quotient_top
    have := Fintype.ofFinite (Quotient (orbitRel (zpowers d) (_ ⧸ (⊤ : Subgroup Y.Q).subgroupOf ⊤)))
    rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Fintype.prod_subsingleton _ (Quotient.mk _ ((1 : (⊤ : Subgroup Y.Q)) : _ ⧸ _))]
    change _ ∣ (τ (_⁻¹ * d ^ _ * _)).toAdd - _
    simp [Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)]
  · rintro _ ⟨-, i, q, a, -, rfl⟩
    exact pow_mem (by simpa using part19_lemma2 S cl (x := 1) ⟨⟨_, trivial⟩, k i q _ rfl, rfl⟩ a.toAdd) _
  push Not at u
  simpa [m1] using rd 1 ⟨one_ne_zero, fun d => by
    have := u (d * ⟨t d, trivial⟩⁻¹) (by simp [re.2.1.2.1])
    rw [map_mul, map_inv, kl.2.2 ⟨t d, trivial⟩ ⟨d, rfl⟩, inv_one, mul_one, PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at this
    rw [map_one, (g2_c1 (z 1).1 _).2 (by rwa [pow_one]), one_smul]⟩
end ProPGrothendieck.CurveTowers.W
