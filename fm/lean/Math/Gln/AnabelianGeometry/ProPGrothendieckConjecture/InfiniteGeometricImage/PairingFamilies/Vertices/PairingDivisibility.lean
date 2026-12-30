import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.TorsionPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open MulAut (conj)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {F U O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem exists_linear_form_pairing_iff_eq_zero (o : IsOpen (U : Set Y.Q)) {ψ : Pt p U} (c : Continuous ψ) {v} (m : v ∈ ContinuousTwistedCocycles (invCharacter ψ)) : ∃ φ : (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ d ∈ ContinuousTwistedCocycles ψ, (∃ b, IsCupProductPrimitive₂ (invCharacter ψ) ψ v d b) ↔ φ d = 0 := by
  obtain ⟨h, x, ω, u⟩ := u_as' universalStatement_holds Y U o
  let θ : U →* Br p U := ⟨⟨fun y => uc p U y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩
  obtain ⟨κ, -, kq⟩ := u_as' primitivesFromValuesAndPairing_holds Y U h x ω U u (u_as' kf_holds Y U U o o).1 θ (uc p U) ⟨(·⁻¹), 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩ ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (vl_uc_apply _ _).trans (mul_one _).symm⟩
  refine ⟨∑ i, ∑ j, (vl ⟨ψ, c⟩ (κ i j) * v (x i)) • .proj (x j), fun d k => ?_⟩
  have := fun w => (kq ⟨ψ, c⟩ (invCharacter ψ) ψ (MonoidHom.ext fun y => (vl_uc_apply ⟨ψ, c⟩ y⁻¹).symm) (vl_comp_uc ⟨ψ, c⟩).symm).1 v m d k w
  simp only [invCharacter_mul_self, show ⇑(1 : Pt p U) ∘ x - 1 = 0 from sub_self _, mu, Pi.zero_apply, zero_mul, sub_self, Finset.sum_const_zero] at this
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact ⟨fun ⟨b, l⟩ => ((this _).1 ⟨b, l, rfl⟩).symm, fun l => ((this 0).2 l.symm).imp fun _ => And.left⟩
variable (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q)) (ab : IsOpenAbelianQuotient O U) [Fintype (U ⧸ O.subgroupOf U)]
include h ab
omit [Fintype (U ⧸ O.subgroupOf U)] in
theorem intersection_pairing_conj_conj (g : U) (y z : Y.Q) : I O (g * y * g⁻¹) (g * z * g⁻¹) = I O y z := by
  simpa using (h O ab.1).2.2.1 _ _ (hasMultiplier_conj_one g.1) ⟨ab.1, fun y => ((Subgroup.normal_subgroupOf_iff_le_normalizer ab.2.1).1 (.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient ab)) g.2 y).symm⟩ y z
theorem exists_cocycle_dual_to_evaluation {ψ : Pt p U} (z : ∀ y : U, y.1 ∈ O → ψ y = 1) {b : U} (b1 : b.1 ∈ O) : ∃ v ∈ ContinuousTwistedCocycles (invCharacter ψ), (∀ x : U, x.1 ∈ O → v x = ∑ γ : U ⧸ O.subgroupOf U, ψ γ.out * zC p (I O (γ.out⁻¹ * b * γ.out) x)) ∧
    ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ B, IsCupProductPrimitive₂ (invCharacter ψ) ψ v c B) → c b = 0 := by
  have nm := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient ab)
  have oO := ab.1
  have := QuotientGroup.discreteTopology (N := O.subgroupOf U) (oO.preimage continuous_subtype_val)
  have l := isForm_padicComplex_comp (u_ho h oO b1)
  have iv x : ψ x⁻¹ * ψ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have q {x y : U} : (x : U ⧸ O.subgroupOf U) = y ↔ (x * y⁻¹).1 ∈ O := QuotientGroup.eq_iff_div_mem.trans (by rw [div_eq_mul_inv]; rfl)
  let M (y : U) := zC p (I O b ↑(y * (y : U ⧸ O.subgroupOf U).out⁻¹))
  have M1 (x y : U) (e : x.1 ∈ O) : M (x * y) = zC p (I O b x) + M y := by
    simp only [M, show ((x * y : U) : U ⧸ O.subgroupOf U) = y from q.2 (by simpa), mul_assoc]
    exact l.2.2 _ e _ (q.1 (QuotientGroup.out_eq' _).symm)
  let A (g x : U) := ψ g * (M (g * x) - M g)
  have A1 (g x : U) : A (g : U ⧸ O.subgroupOf U).out x = A g x := by
    have e := q.1 (QuotientGroup.out_eq' (g : U ⧸ O.subgroupOf U))
    rw [← inv_mul_cancel_right (g : U ⧸ O.subgroupOf U).out g]
    simp only [A, map_mul ψ _ g, z _ e, mul_assoc _ g x, M1 _ _ e]; ring
  let v x := ∑ γ : U ⧸ O.subgroupOf U, A γ.out x
  have v1 : v ∈ ContinuousTwistedCocycles (invCharacter ψ) := Submodule.subset_span ⟨continuous_finsetSum _ fun γ _ => continuous_const.mul (Continuous.sub (Continuous.comp (g := M) (l.1.comp (continuous_subtype_val.comp (continuous_id.mul
    ((continuous_of_discreteTopology (f := fun q : U ⧸ O.subgroupOf U => q.out)).comp QuotientGroup.continuous_mk).inv))) (continuous_const.mul continuous_id)) continuous_const), fun x y => by
    simp only [v]
    rw [← Equiv.sum_comp (Equiv.mulRight (x : U ⧸ O.subgroupOf U)) (fun γ => A γ.out y), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [show Equiv.mulRight (x : U ⧸ O.subgroupOf U) γ = ↑(γ.out * x) by simp, A1]
    simp only [A, invCharacter_apply, map_mul, mul_assoc]
    linear_combination -(ψ γ.out * (M (γ.out * (x * y)) - M (γ.out * x))) * iv x⟩
  have v2 (x : U) (e : x.1 ∈ O) : v x = ∑ γ : U ⧸ O.subgroupOf U, ψ γ.out * zC p (I O (γ.out⁻¹ * b * γ.out) x) := Finset.sum_congr rfl fun γ _ => by
    have := intersection_pairing_conj_conj h ab γ.out (γ.out⁻¹ * b * γ.out) x
    simp only [A]
    rw [show γ.out * x = γ.out * x * γ.out⁻¹ * γ.out by simp, M1 _ _ (nm.conj_mem x e _), add_sub_cancel_right]
    exact congrArg (_ * zC p ·) (by simpa [mul_assoc] using this)
  refine ⟨v, v1, v2, fun c m ⟨B, _, B1⟩ => ?_⟩
  have ⟨c1, c2⟩ := continuous_and_cocycle_of_mem_Zc₂ m
  obtain ⟨g, x, y, e, r, w⟩ := mul_sum_pairing_generators_eq_neg h oO
  let j := Subgroup.inclusion ab.2.1
  have j1 (t : O) : ψ (j t) = 1 := z _ t.2
  have j2 (t : O) : invCharacter ψ (j t) = 1 := by rw [invCharacter_apply, ← map_inv, j1]
  have s := v3_rel (v := v ∘ j) (c := c ∘ j) (B := B ∘ j) (fun s t => by simp [(continuous_and_cocycle_of_mem_Zc₂ v1).2, j2]) (fun s t => by simp [c2, j1]) (fun s t => by simp [B1, j1, j2]) r
  replace w := w (lex (c ∘ j)) ⟨continuous_extension_by_zero oO (c1.comp (continuous_subtype_val.subtype_mk _)), fun _ => lex_out _, fun s a t d => by
    rw [show s * t = ↑((⟨s, a⟩ : O) * ⟨t, d⟩) from rfl, lex_in, lex_in _ ⟨s, a⟩, lex_in _ ⟨t, d⟩]; simp only [Function.comp, map_mul, c2, j1, one_mul]⟩
  have w1 (g : U) : (g⁻¹ * b * g).1 ∈ O := nm.conj_mem' b b1 g
  have w2 (g : U) := (w _ (w1 g)).trans (congrArg Neg.neg (lex_in (c ∘ j) ⟨_, w1 g⟩))
  have : ∑ γ : U ⧸ O.subgroupOf U, -c b = e * 0 := by
    rw [← s]
    simp only [Function.comp, fun t : O => v2 (j t) t.2, Finset.sum_mul, ← Finset.sum_sub_distrib, lex_in] at w2 ⊢
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have := w2 γ.out
    rw [show j ⟨_, w1 γ.out⟩ = γ.out⁻¹ * b * γ.out from rfl, c2, c2, map_mul, z b b1, twistedCocycle_inv c2] at this
    simp only [mul_assoc (ψ γ.out), ← mul_sub, ← Finset.mul_sum]
    exact .symm ((mul_left_comm ..).trans ((congrArg (ψ γ.out * ·) this).trans (by linear_combination -c b * iv γ.out)))
  simpa using this
omit [Fintype (U ⧸ O.subgroupOf U)] in
theorem pairing_conj_out_mk_eq {b : U} (b1 : b.1 ∈ O) (a : Y.Q) (g : U) : I O ((g : U ⧸ O.subgroupOf U).out⁻¹ * b * (g : U ⧸ O.subgroupOf U).out) a = I O (g⁻¹ * b * g) a := by
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (O.subgroupOf U) g
  have := (Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient ab)).conj_mem' b b1 g
  by_cases m : a ∈ O
  · obtain ⟨f, k⟩ := exists_monoidHom_eq_form (u_ho h ab.1 m)
    rw [e, (h O ab.1).2.1, (h O ab.1).2.1 _ a, neg_inj]
    refine (congrArg _ (by simp [mul_assoc])).trans ((k ((⟨_, n.2⟩ : O)⁻¹ * ⟨_, this⟩ * ⟨_, n.2⟩)).trans (.trans ?_ (k ⟨_, this⟩).symm))
    simp
  · rw [(h O ab.1).2.1, (h O ab.1).2.1 _ a, u_off h ab.1 m, u_off h ab.1 m]
include o
theorem sum_pairing_conj_eq_zero_of_perp_le_kernel {ψ : Pt p U} (c : Continuous ψ) (z : ∀ y : U, y.1 ∈ O → ψ y = 1) {a b : U} (a1 : a.1 ∈ O) (b1 : b.1 ∈ O) (a2 : a.1 ∈ F) (b2 : b.1 ∈ F) (k : pq (invCharacter ψ) (Kf F U ψ) ≤ Kf F U (invCharacter ψ)) :
    ∑ γ : U ⧸ O.subgroupOf U, ψ γ.out * zC p (I O (γ.out⁻¹ * b * γ.out) a) = 0 := by
  have nm := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient ab)
  have z' (y : U) (m : y.1 ∈ O) : invCharacter ψ y = 1 := z _ (inv_mem m)
  have kf {χ : Pt p U} {y : U} (m : y.1 ∈ F) (e : χ y = 1) : Kf F U χ ≤ ContinuousTwistedCocycles χ ⊓ LinearMap.ker (.proj y) := Submodule.span_le.2 fun d ⟨s, t, u⟩ => ⟨s, (u y m).trans (by rw [e, sub_self, mul_zero])⟩
  obtain ⟨v, v1, v2, v3⟩ := exists_cocycle_dual_to_evaluation h ab z b1
  by_cases e : ∀ d ∈ ContinuousTwistedCocycles ψ, d b = 0
  · obtain ⟨w, w1, w2, -⟩ := exists_cocycle_dual_to_evaluation h ab z' a1
    have := (w2 b b1).symm.trans (e w (invCharacter_invCharacter ψ ▸ w1))
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.inv _)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    obtain ⟨n, t⟩ := QuotientGroup.mk_out_eq_mul (O.subgroupOf U) γ.out⁻¹
    rw [show Equiv.inv _ γ = ↑(γ.out⁻¹) by simp, pairing_conj_out_mk_eq h ab b1, t, map_mul, z _ n.2, mul_one, invCharacter_apply, ← mul_neg, ← map_neg, ← (h O ab.1).2.1, ← intersection_pairing_conj_conj h ab γ.out _ b]
    simp [mul_assoc]
  push Not at e
  obtain ⟨d, d1, d2⟩ := e
  obtain ⟨φ, f⟩ := exists_linear_form_pairing_iff_eq_zero o c v1
  refine (v2 a a1).symm.trans (kf a2 (z' a a1) (k ((mem_pq_iff ((mul_comm _ _).trans (invCharacter_mul_self ψ))).2 ⟨v1, fun s m => ?_⟩))).2
  obtain ⟨s1, s2⟩ := kf b2 (z b b1) m
  refine ((f s s1).2 (by_contra fun n => d2 ?_)).elim fun _ t => ⟨_, pr_swap₂ v1 s1 t⟩
  have t := sub_mem d1 (Submodule.smul_mem _ (φ d / φ s) s1)
  simpa [show s b = 0 from s2] using v3 _ t ((f _ t).2 (by simp [n]))
theorem exists_pow_mem_and_dvd_pairing {a b y : U} (a1 : a.1 ∈ O) (b1 : b.1 ∈ O) (k : ∀ ψ : charactersTrivialOnSubgroup p ab.2.1, ψ.1 y ≠ 1 → ∑ γ : U ⧸ O.subgroupOf U, ψ.1 γ.out * zC p (I O (γ.out⁻¹ * b * γ.out) a) = 0) :
    ∃ n : ℕ, y.1 ^ n ∈ O ∧ (n : ℤ_[p]) ∣ I U b a := by
  have nm := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient ab)
  have := finite_characters_trivial_on_subgroup (p := p) ab
  have := Fintype.ofFinite (charactersTrivialOnSubgroup p ab.2.1)
  let f (γ : U ⧸ O.subgroupOf U) := I O (γ.out⁻¹ * b * γ.out) a
  have fo (g : U) : ∑ ψ : charactersTrivialOnSubgroup p ab.2.1, ψ.1 g⁻¹ * ∑ γ : U ⧸ O.subgroupOf U, ψ.1 γ.out * zC p (f γ) = O.relIndex U * zC p (f g) := by
    simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single (g : U ⧸ O.subgroupOf U) (fun γ _ n => by
      rw [← Finset.sum_mul, (sum_trivialOn_characters_orthogonality ab _).2 fun m => n ((QuotientGroup.out_eq' γ).symm.trans (QuotientGroup.eq.2 m).symm), zero_mul]) (by simp), ← Finset.sum_mul, (sum_trivialOn_characters_orthogonality ab _).1 ((QuotientGroup.eq (s := O.subgroupOf U)).1 (QuotientGroup.out_eq' _).symm)]
  have st (g : U) : f (g * y⁻¹ : U) = f g := zC_injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 (relIndex_ne_zero_of_isOpen₃ ab.1)) (by
    rw [← fo, ← fo]
    refine Finset.sum_congr rfl fun ψ _ => (em (ψ.1 y = 1)).elim (fun e => by rw [mul_inv_rev, inv_inv, map_mul, e, one_mul]) fun e => by rw [k ψ e, mul_zero, mul_zero]))
  have sp (γ : U ⧸ O.subgroupOf U) (t : Subgroup.zpowers (y⁻¹ : U ⧸ O.subgroupOf U)) : f (γ * t) = f γ := by
    obtain ⟨n, e⟩ := (mem_powers_iff_mem_zpowers).2 t.2
    rw [← e]
    clear e
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ, mul_assoc, ← ih] using st (γ * (y⁻¹ : U ⧸ O.subgroupOf U) ^ n).out
  refine ⟨orderOf (y⁻¹ : U ⧸ O.subgroupOf U), ?_, ?_⟩
  · rw [orderOf_inv]
    exact (QuotientGroup.eq_one_iff (y ^ _)).1 (pow_orderOf_eq_one (y : U ⧸ O.subgroupOf U))
  have := Fintype.ofFinite ((U ⧸ O.subgroupOf U) ⧸ Subgroup.zpowers (y⁻¹ : U ⧸ O.subgroupOf U))
  rw [(h U o).2.1, dvd_neg, ((h U o).2.2.2.1 O ab.2.1 ab.1 a a1).2.2 b fun g m => nm.conj_mem' b b1 ⟨g, m⟩, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, show ∑ γ : U ⧸ O.subgroupOf U, I O a (γ.out.1⁻¹ * b * γ.out.1) = ∑ γ, -f γ from Finset.sum_congr rfl fun γ _ => (h O ab.1).2.1 a _,
    Finset.sum_neg_distrib, dvd_neg, ← Function.Bijective.sum_comp (e := fun x : (_ ⧸ Subgroup.zpowers (y⁻¹ : U ⧸ O.subgroupOf U)) × Subgroup.zpowers (y⁻¹ : U ⧸ O.subgroupOf U) => x.1.out * x.2.1)
      ((Nat.bijective_iff_injective_and_card _).2 ⟨fun ⟨q, t⟩ ⟨q', t'⟩ e => by
        obtain rfl : q = q' := ((QuotientGroup.mk_mul_of_mem _ t.2).trans (QuotientGroup.out_eq' q)).symm.trans ((congrArg QuotientGroup.mk e).trans ((QuotientGroup.mk_mul_of_mem _ t'.2).trans (QuotientGroup.out_eq' q')))
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel e)), by rw [Nat.card_prod, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]⟩), Fintype.sum_prod_type]
  refine Finset.dvd_sum fun q _ => ⟨f q.out, ?_⟩
  refine (Finset.sum_congr rfl fun t _ => sp q.out t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_zpowers, nsmul_eq_mul]
omit h o ab [Fintype (U ⧸ O.subgroupOf U)]
theorem v4d_holds (k0 : K0) : V4D := by
  intro p _ Y G _ _ _ _ F U _ o ⟨a, a2, b, b2, n⟩ ⟨y, l, yl, dt⟩ le
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  rw [pairing_zero_iff h o] at n
  have a0 : a ∈ U := by_contra fun m => n (u_off h o m b)
  have b0 : b ∈ U := by_contra fun m => n ((u_ho h o a0).2.1 b m)
  lift a to U using a0
  lift b to U using b0
  have bK (ψ : Pt p U) (c : Continuous ψ) : TwistedCoboundaries ψ ≤ Kf F U ψ := Submodule.span_le.2 (by rintro _ rfl; exact Submodule.subset_span ⟨bc_le_zc c (sub_one_mem_bc ψ), 1, fun _ _ => (one_mul _).symm⟩)
  have ks := fun M => u_as' (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) Y U (uc p U) M o fun _ _ => rfl
  have s := (ks _ bK).1
  rw [VertexPerpFamily, ((ks (sat (Kf F U)) fun _ _ => le_sup_left).2.2.2 _ s s).2.2] at le
  obtain ⟨c, c0, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (Matrix.det_eq_zero_of_column_eq_zero (A := .of fun i => ![(l i a).toAdd, (l i b).toAdd, 0]) 2 fun _ => rfl)
  obtain ⟨j, j0⟩ := Function.ne_iff.1 (mt (Matrix.eq_zero_of_vecMul_eq_zero dt) c0)
  let L : U →* Multiplicative ℤ_[p] := .mk' (fun u => ofAdd (∑ i, c i * (l i u).toAdd)) fun u v => by simp [mul_add, Finset.sum_add_distrib]
  have cL : Continuous L := continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_toAdd.comp (yl i).2))
  refine n ((h U o).2.1 a b ▸ neg_eq_zero.2 ((mul_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun m => ?_ : I U b a * (L (y j)).toAdd = 0)).resolve_right j0))
  let N := ((PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative.comp L).ker
  have ab : IsOpenAbelianQuotient (N.map U.subtype) U := ⟨o.isOpenMap_subtype_val _ (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous cL).isOpen_fiber 0), Subgroup.map_subtype_le _, Subgroup.commutator_le.2 fun u s v t =>
    ⟨⟨u, s⟩ * ⟨v, t⟩ * (⟨u, s⟩ : U)⁻¹ * (⟨v, t⟩ : U)⁻¹, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel], rfl⟩⟩
  have := (N.map U.subtype).quotient_finite_of_isOpen ab.1
  have := (N.map U.subtype).finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U ⧸ (N.map U.subtype).subgroupOf U)
  have a1 : a.1 ∈ N.map U.subtype := ⟨a, (congrArg (PadicInt.toZModPow m) (congrFun e 0)).trans (map_zero _), rfl⟩
  have b1 : b.1 ∈ N.map U.subtype := ⟨b, (congrArg (PadicInt.toZModPow m) (congrFun e 1)).trans (map_zero _), rfl⟩
  obtain ⟨k, k1, r, k2⟩ := exists_pow_mem_and_dvd_pairing h o ab a1 b1 (y := y j) fun ψ u => have c := IsLocallyConstant.continuous (trivialOn_mem_finiteOrderCharacters ab ψ); sum_pairing_conj_eq_zero_of_perp_le_kernel h o ab c (fun _ => trivialCharacter_apply_eq_one_of_mem ab ψ) a1 b1 a2 b2 (by
    have := (k0 p Y F U o).2 _ ψ.1 (continuous_invCharacter c) ((mul_comm _ _).trans (invCharacter_mul_self ψ.1)) fun z => u (inv_inv (y j) ▸ z (x := (y j)⁻¹) (inv_mem (yl j).1))
    exact this.2.trans ((le _).trans this.1))
  have := (Subgroup.mem_map_iff_mem (f := U.subtype) (x := y j ^ k) U.subtype_injective).1 k1
  rw [MonoidHom.mem_ker, map_pow] at this
  rw [k2, mul_right_comm, map_mul, ← nsmul_eq_mul, map_nsmul, map_zero]
  exact mul_eq_zero_of_left this _
end ProPGrothendieck.SO.U
