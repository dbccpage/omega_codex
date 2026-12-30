import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part49
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part30

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity p0S p0_orb p0_fin mem_iff_mem_of_pow_sub_lt_one specializes_mono_field p0_mv p0_cg place_lies_in_unique_disc place_smul_of_place exists_act_eq_primitiveRoot_pow_smul exists_conj_valuationSubring_of_eq_on_fixedField dlog_pow_eq_mul_dlog kummer_pow_mem_fixedField_and_fixed primitiveRoot_pow_smul_eq_iff p0_ap p0_k1)
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
  {γ n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (n + 1) Y.Q} {V : Fin (n + 1) → ValuationSubring T.KK} {C : Fin (n + 1) → ValuationSubring X.E} {ζ : ℕ → Qb p} {O : OpenSubgroup Y.Q} {y : T.KK}
variable (S V C ζ) in
structure p0C : Prop where
  kv : ∀ i d, Kv (T.af d) (V i) ↔ d ∈ Set.range (S.c i)
  br : ∀ V' d, IsPlaceTrivialOnConstants (Qb p) V' → d ≠ 1 → Kv (T.af d) V' → ∃ i q, ∀ a, T.af q a ∈ V' ↔ a ∈ V i
  u : ∀ i, p0U h (V i) (C i)
  ds : CurveTowers.A.H.PlacesInDistinctOrbits X ⊤ C
  cu : ∀ i q, cu S i q ∈ DistinguishedElements T v
  ze : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
include h in
theorem p0_u1 {W} {w : ValuationSubring X.E} (P : IsSpecialFibrePoint₂ p v W) (e : ∀ a : A, a.1 ∈ W ↔ r a ∈ w) {a : A} (o : W.valuation a = 1) : w.valuation (r a) = 1 :=
  ((w.valuation_le_one_iff _).2 ((e a).1 ((W.valuation_le_one_iff _).1 o.le))).eq_of_not_lt fun l => ((p0_lt h P e a).2 l).ne o
variable {h} (c : p0C h S V C ζ)
include c
theorem mem_open_of_stabilizes_place {V' d} (pl : IsPlaceTrivialOnConstants (Qb p) V') (k : Kv (T.af d) V') (K : OpenSubgroup Y.Q) (m : ∀ i q, (∀ a, T.af q a ∈ V' ↔ a ∈ V i) → cu S i q ∈ K) : d ∈ K := by
  by_cases o : d = 1
  · exact o ▸ one_mem _
  obtain ⟨i, q, e⟩ := c.br V' d pl o k
  obtain ⟨τ, f⟩ := (c.kv i (q⁻¹ * d * q)).1 fun a => by
    rw [← e, ← e a, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, k]
  simpa [f, mul_assoc] using conj_cusp_ofAdd_mem_of_isClosed K.isClosed (m i q e) τ.toAdd
theorem eq_and_mem_inertia_of_smul_cusp_eq₂ {i k q s} (e : ρ s • C k = ρ q • C i) : k = i ∧ s * q⁻¹ ∈ DistinguishedElements T v := by
  rw [← inv_smul_eq_iff, ← mul_smul] at e
  obtain rfl := (c.ds _).2 _ _ trivial e
  exact ⟨rfl, h.k.le (show ρ _ = 1 by rw [map_mul, map_inv, ← inv_mul_eq_one.1 (p0_st h _ _ (c.ds _).1 e), mul_inv_cancel])⟩
theorem p0_sz (o : DistinguishedElements T v ⊆ O) {W w V' i q} (P : IsSpecialFibrePoint₂ p v W) (e : ∀ a : A, a.1 ∈ W ↔ r a ∈ w) (z : PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W V') (k : ∀ a, T.af q a ∈ V' ↔ a ∈ V i) : ∃ s, q * s⁻¹ ∈ O ∧ w = ρ s • C i := by
  obtain ⟨d, m, f⟩ := p0_U2 h (condition_smul_of_stabilizing h (c.u i) k) o P e z
  exact ⟨d * q, by simpa using m, by rw [f, map_mul, mul_smul]⟩
theorem logForm_div_mem_place_iff_unramified (ds : CurveTowers.A.P.OrdinaryDiscs) (a0 : CurveTowers.A.P.A0) (b0 : CurveTowers.A.P.B0) (o : DistinguishedElements T v ⊆ O) (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {a : A} (ha : a.1 = p * D y / y) {w s} (u : X.IsParameterAtPlace w s) :
    r a / X.d s ∈ w ↔ ∀ i q, w = ρ q • C i → T.af (cu S i q) y = y := by
  obtain ⟨W, P, e⟩ := p0_up h u.1
  have gd := (h.oy O o)
  obtain ⟨d0, dv⟩ := derivation_div_mem_of_parameter h ds u
  refine ⟨fun l i q f => by_contra fun n => ?_, fun k => ?_⟩
  · obtain ⟨s, s1, rfl⟩ := p0_K h ⊤ u.2.1
    have k : ∀ a, T.af q a ∈ (V i).comap (T.af q).symm.toRingHom ↔ a ∈ V i := fun a => by simp
    generalize (V i).comap (T.af q).symm.toRingHom = V' at k
    have := b0 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx O gd y W V' s _ (o (c.cu i q)) m P (uniformizer_of_residue_extendsImageOnConstants h P e o (tower_fixedField_top_le T _ s1) u).1 (specializes_mono_field (p0_le h o) ((condition_smul_of_stabilizing h (c.u i) k).2.2 W P (f ▸ e)))
      ((T.af q).surjective.forall.2 fun a => by rw [← RingAut.mul_apply, ← map_mul, cu, inv_mul_cancel_right, map_mul, RingAut.mul_apply, k, k, (c.kv i _).2 ⟨_, rfl⟩]) n fun V'' z => or_iff_not_imp_left.2 fun g d _ j =>
        mem_open_of_stabilizes_place c z.1 j (p0S T y) fun i' q' k' => (g fun a b => by
          obtain ⟨t, t1, t2⟩ := p0_sz c o P e z k'
          obtain ⟨rfl, t3⟩ := eq_and_mem_inertia_of_smul_cusp_eq₂ c (t2.symm.trans f)
          obtain ⟨a, rfl⟩ := (T.af q).surjective a
          rw [k, ← k', ← (tower_mem_fixedField_iff T _ _).1 b _ (mul_mem t1 (o t3)), ← RingAut.mul_apply, ← map_mul]
          simp).elim
    rw [h.der s ⟨_, derivation_mem_subring₂ h s⟩ rfl] at d0 l
    obtain ⟨b, b1, b2⟩ := p0_div h a d0
    rw [← ha, ← b1, map_mul, mul_comm] at this
    exact (mul_lt_one_of_lt_of_le ((p0_lt h P e s).2 u.2.2.1) ((W.valuation_le_one_iff _).2 ((e b).2 (b2 ▸ l)))).ne this
  obtain ⟨g, g1, G, G1, η, f, u1, -⟩ := a0 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx O gd (ζ 1) y W (by simpa using (c.ze 1).1) y0 m P fun V' z d _ j => mem_open_of_stabilizes_place c z.1 j (p0S T y) fun i q k' =>
    let ⟨t, t1, t2⟩ := p0_sz c o P e z k'; p0_tr y0 m t1 (k i t t2)
  obtain ⟨b, hb⟩ : ∃ b : A, b.1 = 1 + η ^ p • G := ⟨⟨_, p0_A h o (add_mem (one_mem _) (IntermediateField.smul_mem _ (a0_L G1))) (a0_v1 P u1).le⟩, rfl⟩
  rw [← hb] at f u1
  have b1 := p0_u1 h P e u1
  obtain ⟨g0, b0⟩ := mul_ne_zero_iff.1 (f ▸ pow_ne_zero p y0)
  obtain ⟨t, t1, t2⟩ := p0_div h ⟨_, derivation_mem_subring₂ h b⟩ (b := b) fun o => by simp [o] at b1
  rw [(p0_eq h (b := t)).2 ((congrArg v ?_).trans_lt ((kummerBound_le gd.1 g1 (ne_zero_pow hp.out.ne_zero g0) p).trans_lt (by rw [h.dx, mul_one, s0_nat h.vc]; exact Padic.norm_p_lt_one))), t2, ← h.der b _ rfl, div_right_comm, div_eq_mul_inv]
  · exact mul_mem (dv _ ((w.valuation_le_one_iff _).1 b1.le)) ((w.valuation_le_one_iff _).1 (by simp [b1]))
  rw [ha, t1, ← dlog_pow_eq_mul_dlog y0, f, ← dlog_pow_eq_mul_dlog (ne_zero_pow hp.out.ne_zero g0), D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
variable (ku : CurveTowers.A.P.OrdinaryKummerFormExists) (o : DistinguishedElements T v ⊆ O)
include ku o
theorem exists_kummerRoot_and_lead_logDeriv {e : O.toSubgroup →* Multiplicative ℤ_[p]} (ce : Continuous e) : (∀ m, ∃ y, Km T ζ e m y) ∧ ∀ y, Km T ζ e 1 y → IsLeadApproximation T v D ζ e (p * D y / y) 1 := by
  obtain ⟨t, t1, t2⟩ := h.rt
  have k := fun m => ku p Y T v D ζ t x h.na h.vc c.ze t1 h.iso (Set.ext_iff.1 t2) (p0_top h).1 h.dx O e x m ce (h.oy O o).1
  exact ⟨fun m => (k m).1, fun y l => pow_one (p : T.KK) ▸ ((k 1).2 1).1 y l (by rw [h.dx, mul_one, pow_one, s0_nat h.vc]; exact Padic.norm_p_lt_one)⟩
variable (g0 : γ ≠ 0) (rc : ClassesWithTwoPoles₂)
include g0 rc
theorem hasLogFormClassOfLayer_logDeriv (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {R} (hR : ∀ i q, R i q ↔ T.af (cu S i q) y ≠ y) : HasLogFormClassOfLayer T v D ζ S O (p * D y / y) R := by
  have z : IsPrimitiveRoot (ζ 1) p := by simpa using (c.ze 1).1
  choose k hk using fun d : O.toSubgroup => exists_act_eq_primitiveRoot_pow_smul z y0 m d.2
  let l : O.toSubgroup →* Multiplicative (ZMod p) := .mk' (fun d => .ofAdd (k d)) fun a b => by
    rw [← ofAdd_add, ← Nat.cast_add, ← (primitiveRoot_pow_smul_eq_iff z y0).1 (by rw [← hk, Subgroup.coe_mul, map_mul, RingAut.mul_apply, hk, fieldAction_smul, hk, smul_smul, ← pow_add, add_comm] : ζ 1 ^ k (a * b) • y = ζ 1 ^ (k a + k b) • y)]
  have l1 : ∀ d : O.toSubgroup, T.af d y = y → l d = 1 := fun d f => congrArg Multiplicative.ofAdd (((primitiveRoot_pow_smul_eq_iff z y0 (b := 0)).1 (by rw [← hk, f, pow_zero, one_smul])).trans Nat.cast_zero)
  obtain ⟨e, ce, f⟩ := ((rc p Y γ n S O g0).2 fun i q => o (c.cu i q)).1 l (continuous_of_continuousAt_one l ((continuousAt_const (y := 1)).congr
    (Filter.mem_of_superset (((p0S T y).isOpen.preimage continuous_subtype_val).mem_nhds (p0S T y).one_mem) fun d i => (l1 d i).symm)))
  have km : Km T ζ e 1 y := ⟨y0, fun d => by rw [hk, primitiveRoot_pow_smul_eq_iff z y0, p0_ap, (f d).1]; rfl⟩
  exact ⟨o, e, ⟨y, km, rfl⟩, (exists_kummerRoot_and_lead_logDeriv c ku o ce).2 y km, fun i q d g => by
    rw [hR, ← g]
    exact ⟨(p0_k1 (c.ze 1).1 km d).1, fun n => (f d).2 (l1 d (not_not.1 n)) i q g⟩⟩
theorem p0_tw (nO : O.toSubgroup.Normal) {i j q t} (ne : ¬ (i = j ∧ q * t⁻¹ ∈ O)) : ∃ y ≠ 0, y ^ p ∈ fx (Qb p) T.af O ∧ T.af (cu S i q) y ≠ y ∧ ∀ k s, ¬ (k = i ∧ s * q⁻¹ ∈ O) → ¬ (k = j ∧ s * t⁻¹ ∈ O) → T.af (cu S k s) y = y := by
  obtain ⟨e, ce, f⟩ := ((rc p Y γ n S O g0).2 fun i q => o (c.cu i q)).2 i q j t ne nO
  obtain ⟨y, km⟩ := (exists_kummerRoot_and_lead_logDeriv c ku o ce).1 1
  obtain ⟨a, b⟩ := kummer_pow_mem_fixedField_and_fixed (c.ze 1).1 km
  exact ⟨y, km.1, by simpa using a, (p0_k1 (c.ze 1).1 km ⟨_, o (c.cu i q)⟩).2 (by rw [(f i q _ rfl).1 ⟨rfl, by simp⟩]; exact isUnit_one), fun k s u w => b ⟨_, o (c.cu k s)⟩ ((f k s _ rfl).2 u w)⟩
theorem exists_root_ramified_at_two_cusps {i j q t} (ne : ¬ (i = j ∧ q * t⁻¹ ∈ O)) : ∃ y ≠ 0, y ^ p ∈ fx (Qb p) T.af O ∧ T.af (cu S i q) y ≠ y ∧ ∀ k s, ¬ (k = i ∧ s * q⁻¹ ∈ O) → ¬ (k = j ∧ s * t⁻¹ ∈ O) → T.af (cu S k s) y = y := by
  classical
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
  let N : OpenSubgroup Y.Q := ⟨H.toSubgroup ⊔ ρ.ker, Subgroup.isOpen_mono le_sup_left H.isOpen⟩
  have nN : N.toSubgroup.Normal := Subgroup.sup_normal _ _
  have NO : N.toSubgroup ≤ O.toSubgroup := sup_le hH fun d m => o (h.k.le m)
  have oN : DistinguishedElements T v ⊆ N := fun d m => (le_sup_right : ρ.ker ≤ H.toSubgroup ⊔ ρ.ker) (h.k.ge m)
  obtain ⟨y, y0, yp, ram, fixd⟩ := p0_tw c ku oN g0 rc nN (i := i) (j := j) (q := q) (t := t) fun e => ne ⟨e.1, NO e.2⟩
  have := p0_fin O.toSubgroup O.isClosed N
  have := Fintype.ofFinite (O.toSubgroup ⧸ N.toSubgroup.subgroupOf O.toSubgroup)
  have cj : ∀ k s (u : Y.Q) (a : T.KK), T.af (cu S k s) (T.af u a) = T.af u (T.af (cu S k (u⁻¹ * s)) a) := fun k s u a => by
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    simp only [cu]
    group
  have n0 : ∀ s : Finset (O.toSubgroup ⧸ N.toSubgroup.subgroupOf O.toSubgroup), ∏ c ∈ s, T.af c.out y ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero _).2 y0
  refine ⟨∏ c : O.toSubgroup ⧸ N.toSubgroup.subgroupOf O.toSubgroup, T.af c.out y, n0 _, (tower_mem_fixedField_iff T _ _).2 fun g m => ?_, fun e => ?_, fun k s a b => ?_⟩
  · rw [← Finset.prod_pow, map_prod]
    simp only [← map_pow]
    exact Fintype.prod_equiv (MulAction.toPerm (⟨g, m⟩ : O.toSubgroup)) _ _ fun c => (p0_orb O.toSubgroup N.toSubgroup yp ⟨g, m⟩ c).symm
  · let c0 : O.toSubgroup ⧸ N.toSubgroup.subgroupOf O.toSubgroup := QuotientGroup.mk 1
    have e1 : ∏ c ∈ Finset.univ.erase c0, T.af (cu S i q) (T.af c.out y) = ∏ c ∈ Finset.univ.erase c0, T.af c.out y := Finset.prod_congr rfl fun c m => by
      have cN : (c.out : Y.Q) ∉ N := fun k => (Finset.mem_erase.1 m).1 (c.out_eq'.symm.trans (QuotientGroup.eq.2 (by simpa using inv_mem (show c.out ∈ N.toSubgroup.subgroupOf O.toSubgroup from k))))
      rw [cj, fixd i _ (fun k => cN (by simpa using inv_mem k.2)) fun k => ne ⟨k.1, by simpa [mul_assoc] using mul_mem c.out.2 (NO k.2)⟩]
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c0), e1] at e
    conv_rhs at e => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c0)]
    have e2 := mul_right_cancel₀ (n0 _) e
    rw [cj] at e2
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (N.toSubgroup.subgroupOf O.toSubgroup) 1
    exact ram (p0_tr y0 yp (by
      have : (c0.out : Y.Q) ∈ N := by rw [show c0.out = 1 * u.1 from hu, one_mul]; exact u.2
      simpa using this) ((T.af _).injective e2))
  · rw [map_prod]
    exact Finset.prod_congr rfl fun c _ => by
      rw [cj, fixd k _ (fun e => a ⟨e.1, by simpa [mul_assoc] using mul_mem c.out.2 (NO e.2)⟩) fun e => b ⟨e.1, by simpa [mul_assoc] using mul_mem c.out.2 (NO e.2)⟩]
end ProPGrothendieck.CurveTowers.W
