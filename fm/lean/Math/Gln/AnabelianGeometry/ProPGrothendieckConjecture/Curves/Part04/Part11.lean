import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.LimitCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ConjugationCosetSums

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative
theorem exists_transfer_eq_prod_conjNormal {G A : Type} [Group G] [CommGroup A] (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)] : ∃ τ : G ⧸ N → G, ∀ (φ : N →* A) (s : N),
    φ.transfer s = ∏ q, φ (MulAut.conjNormal (τ q) s) := by
  let T : N.LeftTransversal := default
  refine ⟨fun q => (T.2.leftQuotientEquiv q : G)⁻¹, fun φ s => ?_⟩
  rw [MonoidHom.transfer_def φ T]
  refine Finset.prod_congr (by convert rfl) fun q _ => congrArg φ (Subtype.ext ?_)
  have e : (s : G)⁻¹ • q = q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem s.2), one_mul]
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, e, smul_eq_mul, MulAut.conjNormal_apply, inv_inv, mul_assoc]
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
omit [Fact p.Prime] in
theorem surfSys_top_of_surfSys {V : Subgroup G} {h : ℕ} {a b : Fin h → V} (S : SurfSys p V h a b) : SurfSys p ⊤ h (tp a) (tp b) := isProPSurfaceGroup_surfaceSystem_top
  ⟨S.1, S.2.1, fun P _ _ hP α β hr => by
    obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := S.2.2 P hP α β hr
    exact ⟨t, ⟨t1, funext t2, funext t3⟩, fun u ⟨u1, u2, u3⟩ => ht u ⟨u1, congrFun u2, congrFun u3⟩⟩⟩
theorem isHom_top_toAdd_of_continuous {e : G →* Multiplicative ℤ_[p]} (c : Continuous e) : IsHom p ⊤ fun d => (e d).toAdd :=
  ⟨(continuous_toAdd.comp c).continuousOn, fun x _ y _ => congrArg toAdd (map_mul e x y)⟩
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem form_conjNormal_comp_eq {g h : ℕ} {A B : Fin g → (⊤ : Subgroup G)} (S : SurfSys p ⊤ g A B) {N : Subgroup G} [N.Normal] [N.FiniteIndex] {a b : Fin h → N} (S' : SurfSys p N h a b)
    (e : ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = N.index * SecondMomentModules.om p A B l l') (q : G) {l m : G → ℤ_[p]} (hl : IsHom p N l) (hm : IsHom p N m) :
    SecondMomentModules.om p (MulAut.conjNormal q ∘ a) (MulAut.conjNormal q ∘ b) l m = SecondMomentModules.om p a b l m := by
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p S
  obtain ⟨z, hz⟩ := surfaceForm_proportional p G N _ _ a b (MulAut.conjNormal q ∘ a) (MulAut.conjNormal q ∘ b) S' (by
    have := congrArg (MulAut.conjNormal q : MulAut N) S'.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa only [Function.comp_def, map_mul, map_inv] using this)
  have k := hz _ _ (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
  have k2 : SecondMomentModules.om p (MulAut.conjNormal q ∘ a) (MulAut.conjNormal q ∘ b) l0 m0 = SecondMomentModules.om p a b l0 m0 := by
    simp [SecondMomentModules.om, IR.additive_on_subgroup_conj_eq hl0.2, IR.additive_on_subgroup_conj_eq hm0.2]
  rw [k2, e _ _ hl0 hm0, h1, mul_one] at k
  obtain rfl : z = 1 := (mul_eq_right₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)).1 k.symm
  rw [hz l m hl hm, one_mul]
theorem exists_continuous_transfer_toAdd_eq (hP : ProP p G) {g : ℕ} {A B : Fin g → (⊤ : Subgroup G)} (S : SurfSys p ⊤ g A B) (N : Subgroup G) [N.FiniteIndex] (hN : IsOpen (N : Set G))
    {χ η : G → ℤ_[p]} (hχ : IsHom p ⊤ χ) (hη : IsHom p ⊤ η) (hk : ∀ d, d ∈ N ↔ (p : ℤ_[p]) ∣ χ d) (hd : (p : ℤ_[p]) ∣ SecondMomentModules.om p A B η χ) :
    ∃ l : N →* Multiplicative ℤ_[p], Continuous l ∧ ∀ d, (l.transfer d).toAdd = η d := by
  classical
  have : N.Normal := ⟨fun n hn q => by rw [hk, IR.additive_on_subgroup_conj_eq hχ.2 trivial trivial, ← hk]; exact hn⟩
  have := N.fintypeQuotientOfFiniteIndex
  obtain ⟨h, a, b, S', e⟩ := IR.exists_system_form_eq_index_mul hP S N hN
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  obtain ⟨s, -, hs⟩ := exists_coords_eq_of_dual_homs p isOpen_univ π hπ he (Sum.elim (fun i => -η (B i)) fun i => η (A i))
  have ks : ∀ m, IsHom p ⊤ m → m s = SecondMomentModules.om p A B η m := fun m hm => by
    rw [u0_h2_rep p S hπ he hm s trivial, Fintype.sum_sum_type, SecondMomentModules.om, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, Sum.elim_inl, Sum.elim_inr]; ring
  obtain ⟨l, hl, kl⟩ := u0_h2_orthExists p S' (y := s) (by rw [hk, ks _ hχ]; exact hd)
  let L : N →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (l d)) fun x y => congrArg ofAdd (hl.2 _ x.2 _ y.2)
  have cL : Continuous L := continuous_ofAdd.comp hl.1.domRestrict
  obtain ⟨τ, hτ⟩ := exists_transfer_eq_prod_conjNormal (A := Multiplicative ℤ_[p]) N
  have cT : Continuous L.transfer := by
    have c : ContinuousOn L.transfer N := continuousOn_iff_continuous_domRestrict.2 ((continuous_finsetProd _ fun q _ =>
      cL.comp (Continuous.subtype_mk (f := fun s : N => τ q * s * (τ q)⁻¹) (by fun_prop) _)).congr fun s => (hτ L s).symm)
    exact continuous_of_continuousAt_one _ (c.continuousAt (hN.mem_nhds N.one_mem))
  have hT := isHom_top_toAdd_of_continuous cT
  have key : ∀ m, IsHom p ⊤ m → SecondMomentModules.om p A B (fun d => (L.transfer d).toAdd) m = SecondMomentModules.om p A B η m := fun m hm => by
    have k : SecondMomentModules.om p a b (fun d => (L.transfer d).toAdd) m = ∑ q, SecondMomentModules.om p (MulAut.conjNormal (τ q) ∘ a) (MulAut.conjNormal (τ q) ∘ b) l m := by
      simp only [SecondMomentModules.om, hτ, toAdd_prod, Finset.sum_mul, ← Finset.sum_sub_distrib, Function.comp, MulAut.conjNormal_apply, IR.additive_on_subgroup_conj_eq hm.2 trivial trivial]
      exact Finset.sum_comm
    simp only [form_conjNormal_comp_eq S S' e _ hl (h2_hom_restrict p hm), kl _ (h2_hom_restrict p hm), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at k
    rw [e _ _ hT hm, ks m hm] at k
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) k
  refine ⟨L, cL, fun d => isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p S) hT hη (fun j => ?_) d trivial⟩
  have k := key _ (hπ j.swap)
  have h1 : ∀ j i, π j (A i) = if .inl i = j then 1 else 0 := fun j i => he j (.inl i)
  have h2 : ∀ j i, π j (B i) = if .inr i = j then 1 else 0 := fun j i => he j (.inr i)
  cases j <;> simpa [SecondMomentModules.om, h1, h2] using k
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem exists_index_eq_prime_pow_of_isOpen₂ (hP : ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ e, U.index = p ^ e) {H : Subgroup G} (hH : IsOpen (H : Set G)) (U : Subgroup H) (hU : IsOpen (U : Set H)) : ∃ e, U.index = p ^ e := by
  obtain ⟨e, he⟩ := hP (U.map H.subtype) (hH.isOpenMap_subtype_val _ hU)
  rw [Subgroup.index_map_subtype] at he
  exact ((Nat.dvd_prime_pow Fact.out).1 ⟨_, he.symm⟩).imp fun _ h => h.2
theorem exists_isOpen_ne_top_forall_mem {h : ℕ} {A B : Fin h → (⊤ : Subgroup G)} (S : SurfSys p ⊤ h A B) {ι : Type} [Fintype ι] (c : Fintype.card ι < h + h) (w : ι → G) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U ≠ ⊤ ∧ ∀ i, w i ∈ U := by
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of fun i j => PadicInt.toZMod (π j (w i))).mulVecLin) (by simpa using c))
  obtain ⟨l, hl, el⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p S) fun j => ((x j).val : ℤ_[p])
  let L : G →* Multiplicative (ZMod p) := .mk' (fun d => ofAdd (PadicInt.toZMod (l d))) fun a b => by rw [hl.2 a trivial b trivial, map_add, ofAdd_add]
  have m : ∀ d, d ∈ L.ker ↔ PadicInt.toZMod (l d) = 0 := fun d => Iff.rfl
  refine ⟨L.ker, ?_, fun t => x0 (funext fun j => ?_), fun i => ?_⟩
  · convert (FreeQuotientUniqueCurveFinGen.a2_op 1).preimage (continuousOn_univ.1 hl.1) using 1
    ext d
    exact (m d).trans ((FreeQuotientUniqueCurveFinGen.a2_z _).trans (by simp))
  · have := (m (Sum.elim A B j : (⊤ : Subgroup G))).1 (t.ge trivial)
    simpa [el] using this
  · rw [m, u0_h2_rep p S hπ he hl _ trivial, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (congrFun hx i)
    simp [el, mul_comm]
omit [TopologicalSpace G] in
theorem relIndex_eq_prime_pow_mul_prime_pow (e e' : G →* Multiplicative ℤ_[p]) {U V : Subgroup G} (a b : U) (j : ℕ) (h : PadicInt.toZMod ((e a).toAdd * (e' b).toAdd - (e' a).toAdd * (e b).toAdd) = 1)
    (hV : ∀ d, d ∈ V ↔ d ∈ U ∧ (p : ℤ_[p]) ^ j ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' d).toAdd) : V.relIndex U = p ^ j * p ^ j := by
  let r := PadicInt.toZModPow (p := p) j
  let φ : U →* Multiplicative (ZMod (p ^ j) × ZMod (p ^ j)) := .mk' (fun d => ofAdd (r (e d).toAdd, r (e' d).toAdd)) fun x y => by
    simp only [Subgroup.coe_mul, map_mul, toAdd_mul, map_add]; rfl
  have z : ∀ x, r x = 0 ↔ (p : ℤ_[p]) ^ j ∣ x := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have k : V.subgroupOf U = φ.ker := Subgroup.ext fun d => by
    rw [Subgroup.mem_subgroupOf, hV, ← z, ← z, and_iff_right d.2]
    exact (Prod.mk_eq_zero).symm
  obtain ⟨D, hD⟩ := (IsLocalRing.notMem_maximalIdeal.1 (show (e a).toAdd * (e' b).toAdd - (e' a).toAdd * (e b).toAdd ∉ _ by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, h]; exact one_ne_zero)).exists_right_inv
  have hD' := congrArg r hD
  simp only [map_mul, map_sub, map_one] at hD'
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have s : Function.Surjective φ := fun x => ⟨a ^ ((x.toAdd.1 * r (e' b).toAdd - x.toAdd.2 * r (e b).toAdd) * r D).val * b ^ ((x.toAdd.2 * r (e a).toAdd - x.toAdd.1 * r (e' a).toAdd) * r D).val, by
    refine toAdd.injective ?_
    rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, φ, MonoidHom.mk'_apply, toAdd_ofAdd]
    · linear_combination x.toAdd.1 * hD'
    · linear_combination x.toAdd.2 * hD'⟩
  rw [Subgroup.relIndex, k, Subgroup.index_ker, MonoidHom.range_eq_top.2 s]
  simp
theorem exists_isHom_toAdd_eq_pow_mul (e : G →* Multiplicative ℤ_[p]) (c : Continuous e) (V : Subgroup G) (j : ℕ) (h : ∀ d ∈ V, (p : ℤ_[p]) ^ j ∣ (e d).toAdd) :
    ∃ η : V → ℤ_[p], IsHom p ⊤ η ∧ ∀ d : V, (e d).toAdd = p ^ j * η d := by
  choose η hη using fun d : V => h d d.2
  have i := mul_right_injective₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℤ_[p]) ≠ 0))
  refine ⟨η, ⟨Continuous.continuousOn ?_, fun x _ y _ => i ?_⟩, hη⟩
  · exact ((continuous_const_mul _).isClosedEmbedding i).isEmbedding.continuous_iff.2 ((continuous_toAdd.comp (c.comp continuous_subtype_val)).congr hη)
  · simp only [mul_add, ← hη, Subgroup.coe_mul, map_mul, toAdd_mul]
theorem leadNormsLemma_holds : LeadNormsLemma := by
  intro p hp Y t O e e' ⟨_, _, z, hz⟩ oO nO le ce ce' sj
  have P0 : ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∃ e, U.index = p ^ e := fun U h => Y.pro ⟨U, h⟩
  have P1 := exists_index_eq_prime_pow_of_isOpen₂ P0 oO
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  obtain ⟨h, a, b, S, gen⟩ := exists_surfSys_genus_add_index p (SurfaceActionWeightCriterion.proP_su_group Y) _ _ (isProPSurfaceGroup_surfaceSystem_top Y.sf) O oO
  have S := surfSys_top_of_surfSys S
  have i2 : 2 ≤ O.index := by
    obtain ⟨n, hn⟩ := P0 O oO
    have : O.index ≠ 0 := hn ▸ pow_ne_zero _ hp.out.ne_zero
    have := Subgroup.index_eq_one.not.2 nO
    omega
  have zt : ∀ i, z i ∈ t.range := fun i => show z i ∈ (t.range : Set Y.Q) from hz ▸ subset_closure (Subgroup.subset_closure ⟨i, rfl⟩)
  obtain ⟨x, x1, x2⟩ := sj 1 0
  obtain ⟨y, y1, y2⟩ := sj 0 1
  obtain ⟨U, oU, nU, wU⟩ := exists_isOpen_ne_top_forall_mem S (ι := Fin Y.g ⊕ Fin 2) (by
    have := Y.sf.1
    simp only [Fintype.card_sum, Fintype.card_fin]
    nlinarith [Nat.zero_le ((O.index - 2) * (Y.g - 1)), Nat.sub_add_cancel i2, Nat.sub_add_cancel (show 1 ≤ Y.g by omega)]) (Sum.elim (fun i => ⟨z i, le (zt i)⟩) ![x, y])
  refine ⟨U, oU, fun d hd => ?_, fun j V W hV hW _ => ?_⟩
  · have k : (t.range : Set Y.Q) ⊆ U.map O.subtype := by
      rw [hz]
      refine closure_minimal ((Subgroup.closure_le _).2 ?_) (Subgroup.isClosed_of_isOpen _ (oO.isOpenMap_subtype_val _ oU))
      rintro _ ⟨i, rfl⟩
      exact ⟨_, wU (.inl i), rfl⟩
    obtain ⟨u, hu, k'⟩ := k hd
    exact Subtype.ext k' ▸ hu
  have oV : IsOpen (V : Set O) := by
    convert oU.inter (((FreeQuotientUniqueCurveFinGen.a2_op j).preimage (continuous_toAdd.comp ce)).inter ((FreeQuotientUniqueCurveFinGen.a2_op j).preimage (continuous_toAdd.comp ce'))) using 1
    exact Set.ext hV
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen oV).isCompact
  obtain ⟨χ, hχ, eχ⟩ := exists_isHom_toAdd_eq_pow_mul e ce V j fun d m => ((hV d).1 m).2.1
  obtain ⟨η, hη, eη⟩ := exists_isHom_toAdd_eq_pow_mul e' ce' V j fun d m => ((hV d).1 m).2.2
  have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hk : ∀ d, d ∈ W.subgroupOf V ↔ (p : ℤ_[p]) ∣ χ d := fun d => by
    rw [Subgroup.mem_subgroupOf, hW, and_iff_right d.2, eχ, pow_succ, mul_dvd_mul_iff_left p0]
  obtain ⟨h', a', b', S', f⟩ := IR.exists_system_form_eq_index_mul (fun N o _ => P1 N o) S V oV
  obtain ⟨l, cl, el⟩ := exists_continuous_transfer_toAdd_eq (fun N o _ => exists_index_eq_prime_pow_of_isOpen₂ P1 oV N o) (surfSys_top_of_surfSys S') (W.subgroupOf V) (by
    convert (FreeQuotientUniqueCurveFinGen.a2_op 1).preimage (continuousOn_univ.1 hχ.1) using 1
    ext d
    exact (hk d).trans (by simp)) hχ hη hk (by
    have k := f _ _ (isHom_top_toAdd_of_continuous ce') (isHom_top_toAdd_of_continuous ce)
    obtain ⟨n, hn⟩ := P1 U oU
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) fun o => nU (Subgroup.index_eq_one.1 (by rw [hn, o, pow_zero]))
    rw [← Subgroup.relIndex_mul_index (K := U) fun d m => ((hV d).1 m).1, relIndex_eq_prime_pow_mul_prime_pow e e' ⟨x, wU (.inr 0)⟩ ⟨y, wU (.inr 1)⟩ j (by simp [x1, x2, y1, y2]) hV, hn] at k
    refine ⟨p ^ n * SecondMomentModules.om p (tp a) (tp b) (fun d => (e' d).toAdd) fun d => (e d).toAdd, mul_left_cancel₀ (mul_ne_zero p0 p0) (Eq.trans ?_ (k.trans (by rw [Nat.pow_succ]; push_cast; ring)))⟩
    simp only [SecondMomentModules.om, eχ, eη, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring)
  exact ⟨l, cl, fun d => by rw [el, eη]⟩
end ProPGrothendieck.CurveTowers.F
