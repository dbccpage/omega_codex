import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
  {n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (n + 1) Y.Q} {V : Fin (n + 1) → ValuationSubring T.KK} {C : Fin (n + 1) → ValuationSubring X.E} {ζ : ℕ → Qb p} {O : OpenSubgroup Y.Q} {y : T.KK}
variable (S V C ζ) in
structure p0C : Prop where
  kv : ∀ i d, Kv (T.af d) (V i) ↔ d ∈ Set.range (S.c i)
  br : ∀ V' d, IsPlaceTrivialOnConstants (Qb p) V' → d ≠ 1 → Kv (T.af d) V' → ∃ i q, ∀ a, T.af q a ∈ V' ↔ a ∈ V i
  u : ∀ i, p0U h (V i) (C i)
  ds : H.PlacesInDistinctOrbits X ⊤ C
  cu : ∀ i q, cu S i q ∈ DistinguishedElements T v
  ze : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
theorem dlog_pow_eq_mul_dlog (y0 : y ≠ 0) (m : ℕ) : D (y ^ m) / y ^ m = m * D y / y := by
  cases m with
  | zero => simp
  | succ m => rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp
theorem kummer_pow_mem_fixedField_and_fixed {e : O.toSubgroup →* Multiplicative ℤ_[p]} {m : ℕ} (z : IsPrimitiveRoot (ζ m) (p ^ m)) (k : Km T ζ e m y) : y ^ p ^ m ∈ fx (Qb p) T.af O ∧ ∀ d, e d = 1 → T.af d y = y :=
  ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, smul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_smul], fun d o => by rw [k.2, o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) z.pow_eq_one (by simp), pow_zero, one_smul]⟩
theorem primitiveRoot_pow_smul_eq_iff {ξ : Qb p} (z : IsPrimitiveRoot ξ p) (y0 : y ≠ 0) {a b : ℕ} : ξ ^ a • y = ξ ^ b • y ↔ (a : ZMod p) = b := by
  rw [(smul_left_injective _ y0).eq_iff, (z.isOfFinOrder hp.out.ne_zero).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ZMod.natCast_eq_natCast_iff]
theorem p0_ap (z : ℤ_[p]) : (z.appr 1 : ZMod p) = PadicInt.toZMod z := by
  have := z.appr_spec 1
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at this
  exact this.symm
theorem p0_k1 {e : O.toSubgroup →* Multiplicative ℤ_[p]} (z : IsPrimitiveRoot (ζ 1) (p ^ 1)) (k : Km T ζ e 1 y) (d : O.toSubgroup) : T.af d y ≠ y ↔ IsUnit (e d).toAdd := by
  rw [pow_one] at z
  have := primitiveRoot_pow_smul_eq_iff z k.1 (a := (e d).toAdd.appr 1) (b := 0)
  rw [pow_zero, one_smul] at this
  rw [k.2, Ne, this, p0_ap, Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal]
include h in
theorem p0_u1 {W} {w : ValuationSubring X.E} (P : IsSpecialFibrePoint₂ p v W) (e : ∀ a : A, a.1 ∈ W ↔ r a ∈ w) {a : A} (o : W.valuation a = 1) : w.valuation (r a) = 1 :=
  ((w.valuation_le_one_iff _).2 ((e a).1 ((W.valuation_le_one_iff _).1 o.le))).eq_of_not_lt fun l => ((p0_lt h P e a).2 l).ne o
variable {h} (c : p0C h S V C ζ)
include c
theorem mem_openSubgroup_of_cusp_conj_mem {V' d} (pl : IsPlaceTrivialOnConstants (Qb p) V') (k : Kv (T.af d) V') (K : OpenSubgroup Y.Q) (m : ∀ i q, (∀ a, T.af q a ∈ V' ↔ a ∈ V i) → cu S i q ∈ K) : d ∈ K := by
  by_cases o : d = 1
  · exact o ▸ one_mem _
  obtain ⟨i, q, e⟩ := c.br V' d pl o k
  obtain ⟨τ, f⟩ := (c.kv i (q⁻¹ * d * q)).1 fun a => by
    rw [← e, ← e a, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, k]
  simpa [f, mul_assoc] using p0_cl S K.isClosed (m i q e) τ.toAdd
theorem eq_and_mem_inertia_of_smul_cusp_eq {i k q s} (e : ρ s • C k = ρ q • C i) : k = i ∧ s * q⁻¹ ∈ DistinguishedElements T v := by
  rw [← inv_smul_eq_iff, ← mul_smul] at e
  obtain rfl := (c.ds _).2 _ _ trivial e
  exact ⟨rfl, h.k.le (show ρ _ = 1 by rw [map_mul, map_inv, ← inv_mul_eq_one.1 (p0_st h _ _ (c.ds _).1 e), mul_inv_cancel])⟩
theorem p0_sz (o : DistinguishedElements T v ⊆ O) {W w V' i q} (P : IsSpecialFibrePoint₂ p v W) (e : ∀ a : A, a.1 ∈ W ↔ r a ∈ w) (z : PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W V') (k : ∀ a, T.af q a ∈ V' ↔ a ∈ V i) : ∃ s, q * s⁻¹ ∈ O ∧ w = ρ s • C i := by
  obtain ⟨d, m, f⟩ := p0_U2 h (condition_smul_of_stabilizing h (c.u i) k) o P e z
  exact ⟨d * q, by simpa using m, by rw [f, map_mul, mul_smul]⟩
theorem logForm_mem_iff_root_fixed_by_cusps (ds : OrdinaryDiscs) (a0 : A0) (b0 : B0) (o : DistinguishedElements T v ⊆ O) (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {a : A} (ha : a.1 = p * D y / y) {w s} (u : X.IsParameterAtPlace w s) :
    r a / X.d s ∈ w ↔ ∀ i q, w = ρ q • C i → T.af (cu S i q) y = y := by
  obtain ⟨W, P, e⟩ := p0_up h u.1
  have gd := (h.oy O o).1
  obtain ⟨d0, dv⟩ := derivative_along_parameter_mem h ds u
  refine ⟨fun l i q f => by_contra fun n => ?_, fun k => ?_⟩
  · obtain ⟨s, s1, rfl⟩ := p0_K h ⊤ u.2.1
    have k : ∀ a, T.af q a ∈ (V i).comap (T.af q).symm.toRingHom ↔ a ∈ V i := fun a => by simp
    generalize (V i).comap (T.af q).symm.toRingHom = V' at k
    have := b0 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx O gd y W V' s _ (o (c.cu i q)) m P (uniformizer_and_residue_ne_zero h P e o (tower_fixedField_top_le T _ s1) u).1 (specializes_mono_field (p0_le h o) ((condition_smul_of_stabilizing h (c.u i) k).2.2 W P (f ▸ e)))
      ((T.af q).surjective.forall.2 fun a => by rw [← RingAut.mul_apply, ← map_mul, cu, inv_mul_cancel_right, map_mul, RingAut.mul_apply, k, k, (c.kv i _).2 ⟨_, rfl⟩]) n fun V'' z => or_iff_not_imp_left.2 fun g d _ j =>
        mem_openSubgroup_of_cusp_conj_mem c z.1 j (p0S T y) fun i' q' k' => (g fun a b => by
          obtain ⟨t, t1, t2⟩ := p0_sz c o P e z k'
          obtain ⟨rfl, t3⟩ := eq_and_mem_inertia_of_smul_cusp_eq c (t2.symm.trans f)
          obtain ⟨a, rfl⟩ := (T.af q).surjective a
          rw [k, ← k', ← (tower_mem_fixedField_iff T _ _).1 b _ (mul_mem t1 (o t3)), ← RingAut.mul_apply, ← map_mul]
          simp).elim
    rw [h.der s ⟨_, derivation_mem_subring h s⟩ rfl] at d0 l
    obtain ⟨b, b1, b2⟩ := p0_div h a d0
    rw [← ha, ← b1, map_mul, mul_comm] at this
    exact (mul_lt_one_of_lt_of_le ((p0_lt h P e s).2 u.2.2.1) ((W.valuation_le_one_iff _).2 ((e b).2 (b2 ▸ l)))).ne this
  obtain ⟨g, g1, G, G1, η, f, u1, -⟩ := a0 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx O gd (ζ 1) y W (by simpa using (c.ze 1).1) y0 m P fun V' z d _ j => mem_openSubgroup_of_cusp_conj_mem c z.1 j (p0S T y) fun i q k' =>
    let ⟨t, t1, t2⟩ := p0_sz c o P e z k'; p0_tr y0 m t1 (k i t t2)
  obtain ⟨b, hb⟩ : ∃ b : A, b.1 = 1 + η ^ p • G := ⟨⟨_, p0_A h o (add_mem (one_mem _) (IntermediateField.smul_mem _ (a0_L G1))) (a0_v1 P u1).le⟩, rfl⟩
  rw [← hb] at f u1
  have b1 := p0_u1 h P e u1
  obtain ⟨g0, b0⟩ := mul_ne_zero_iff.1 (f ▸ pow_ne_zero p y0)
  obtain ⟨t, t1, t2⟩ := p0_div h ⟨_, derivation_mem_subring h b⟩ (b := b) fun o => by simp [o] at b1
  rw [(p0_eq h (b := t)).2 ((congrArg v ?_).trans_lt ((kummerBound_le gd.1 g1 (ne_zero_pow hp.out.ne_zero g0) p).trans_lt (by rw [h.dx, mul_one, s0_nat h.vc]; exact Padic.norm_p_lt_one))), t2, ← h.der b _ rfl, div_right_comm, div_eq_mul_inv]
  · exact mul_mem (dv _ ((w.valuation_le_one_iff _).1 b1.le)) ((w.valuation_le_one_iff _).1 (by simp [b1]))
  rw [ha, t1, ← dlog_pow_eq_mul_dlog y0, f, ← dlog_pow_eq_mul_dlog (ne_zero_pow hp.out.ne_zero g0), D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
variable (ku : OrdinaryKummerFormExists) (o : DistinguishedElements T v ⊆ O)
include ku o
theorem exists_kummer_root_and_logDeriv {e : O.toSubgroup →* Multiplicative ℤ_[p]} (ce : Continuous e) : (∀ m, ∃ y, Km T ζ e m y) ∧ ∀ y, Km T ζ e 1 y → IsLeadApproximation T v D ζ e (p * D y / y) 1 := by
  obtain ⟨t, t1, t2, -⟩ := h.oz.2.2.2.1 ⊤ fun q => ⟨q, trivial, h.k.le (by simp)⟩
  have k := fun m => ku p Y T v D ζ t x h.na h.vc c.ze t1 h.iso (Set.ext_iff.1 t2) (p0_top h).1.1 h.dx O e x m ce (h.oy O o).1.1
  exact ⟨fun m => (k m).1, fun y l => pow_one (p : T.KK) ▸ ((k 1).2 1).1 y l (by rw [h.dx, mul_one, pow_one, s0_nat h.vc]; exact Padic.norm_p_lt_one)⟩
variable (rc : ClassesWithTwoPoles)
include rc
theorem isLogFormClassOfLayer_logDeriv_root (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {R} (hR : ∀ i q, R i q ↔ T.af (cu S i q) y ≠ y) : IsLogFormClassOfLayer T v D S ζ O (p * D y / y) R := by
  have z : IsPrimitiveRoot (ζ 1) p := by simpa using (c.ze 1).1
  choose k hk using fun d : O.toSubgroup => exists_act_eq_primitiveRoot_pow_smul z y0 m d.2
  let l : O.toSubgroup →* Multiplicative (ZMod p) := .mk' (fun d => .ofAdd (k d)) fun a b => by
    rw [← ofAdd_add, ← Nat.cast_add, ← (primitiveRoot_pow_smul_eq_iff z y0).1 (by rw [← hk, Subgroup.coe_mul, map_mul, RingAut.mul_apply, hk, fieldAction_smul, hk, smul_smul, ← pow_add, add_comm] : ζ 1 ^ k (a * b) • y = ζ 1 ^ (k a + k b) • y)]
  have l1 : ∀ d : O.toSubgroup, T.af d y = y → l d = 1 := fun d f => congrArg Multiplicative.ofAdd (((primitiveRoot_pow_smul_eq_iff z y0 (b := 0)).1 (by rw [← hk, f, pow_zero, one_smul])).trans Nat.cast_zero)
  obtain ⟨e, ce, f⟩ := ((rc p Y n S O).2 fun i q => o (c.cu i q)).1 l (continuous_of_continuousAt_one l ((continuousAt_const (y := 1)).congr
    (Filter.mem_of_superset (((p0S T y).isOpen.preimage continuous_subtype_val).mem_nhds (p0S T y).one_mem) fun d i => (l1 d i).symm)))
  have km : Km T ζ e 1 y := ⟨y0, fun d => by rw [hk, primitiveRoot_pow_smul_eq_iff z y0, p0_ap, (f d).1]; rfl⟩
  exact ⟨o, e, ⟨y, km, rfl⟩, (exists_kummer_root_and_logDeriv c ku o ce).2 y km, fun i q d g => by
    rw [hR, ← g]
    exact ⟨(p0_k1 (c.ze 1).1 km d).1, fun n => (f d).2 (l1 d (not_not.1 n)) i q g⟩⟩
theorem p0_tw {i j q t} (ne : ¬ (i = j ∧ q * t⁻¹ ∈ O)) : ∃ y ≠ 0, y ^ p ∈ fx (Qb p) T.af O ∧ T.af (cu S i q) y ≠ y ∧ ∀ k s, ¬ (k = i ∧ s * q⁻¹ ∈ O) → ¬ (k = j ∧ s * t⁻¹ ∈ O) → T.af (cu S k s) y = y := by
  obtain ⟨e, ce, f⟩ := ((rc p Y n S O).2 fun i q => o (c.cu i q)).2 i q j t ne
  obtain ⟨y, km⟩ := (exists_kummer_root_and_logDeriv c ku o ce).1 1
  obtain ⟨a, b⟩ := kummer_pow_mem_fixedField_and_fixed (c.ze 1).1 km
  exact ⟨y, km.1, by simpa using a, (p0_k1 (c.ze 1).1 km ⟨_, o (c.cu i q)⟩).2 (by rw [(f i q _ rfl).1 ⟨rfl, by simp⟩]; exact isUnit_one), fun k s u w => b ⟨_, o (c.cu k s)⟩ ((f k s _ rfl).2 u w)⟩
end ProPGrothendieck.CurveTowers.A.P
