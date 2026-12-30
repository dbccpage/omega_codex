import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProPQuotientSignature.OpenSubgroupCusps

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProPQuotientSignature
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.CurveSurfaceGroup
variable (p : ℕ) [Fact p.Prime]

theorem exists_isLocallyConstant_hom_of_character {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} {U : Subgroup F} {l : F → ZMod m} (h : IsLocallyConstantCharacter m U l) :
    ∃ t : U →* Multiplicative (ZMod m), IsLocallyConstant t ∧ ∀ u : U, t u = Multiplicative.ofAdd (l u) :=
  ⟨MonoidHom.mk' (fun u => Multiplicative.ofAdd (l u)) fun a b => by
    rw [Subgroup.coe_mul, h.2 a a.2 b b.2, ofAdd_add], h.1.comp Multiplicative.ofAdd, fun _ => rfl⟩

theorem openSubgroupProPQuotientType_of_markingTheorem (hF : Fr_Cut) (hUp : Up_Cut) (hR : Rank_Cut) (hV : Val_Cut) (hCup : CupProductNondegenerate p) (hMk : MarkingTheorem p) :
    OpenSubgroupProPQuotientType p := by
  classical
  intro F _ _ _ _ _ _ g n α β x U h1 h3 hP hU
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨(hUp p F U hU).1, exists_lst_of_isOpen hU, fun F1 _ _ _ _ _ _ q n1 cb tb hq hL => ?_⟩
  obtain ⟨hpro, -, fac, -, -⟩ := (hUp p F U hU).2 F1 q hq
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  let v0 : Fin n1 → U := fun b => ⟨_, cu_mem_of_isOpen hU (tb b) (x (cb b))⟩
  have vals : Vals p fun b => q (v0 b) := fun e a => by
    have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [← hV F g n α β x U n1 cb tb (p ^ e) a (pow_pos hp.pos e) hP hU hL]
    constructor
    · rintro ⟨l, hl, ha⟩
      obtain ⟨t, t1, t2⟩ := exists_monoidHom_of_isLocallyConstantCharacter hl
      refine ⟨fun f => if h : f ∈ U then l (q ⟨f, h⟩) else 0, ⟨?_, fun u hu v hv => ?_⟩, fun b => ?_⟩
      · convert (t1.comp_continuous hq.1).comp Multiplicative.toAdd using 2 with u
        exact (dif_pos u.2).trans (congrArg Multiplicative.toAdd (t2 (q u))).symm
      · simp only [dif_pos hu, dif_pos hv, dif_pos (U.mul_mem hu hv)]
        rw [← hl.2 _ trivial _ trivial, ← map_mul]
        rfl
      · exact (dif_pos (v0 b).2).trans (ha b)
    · rintro ⟨l, hl, ha⟩
      obtain ⟨t, t1, t2⟩ := exists_isLocallyConstant_hom_of_character hl
      obtain ⟨t', s1, s2⟩ := fac _ t (IsPGroup.of_card (n := e) (by simp)) t1
      exact ⟨_, character_of_isLocallyConstant t' s1, fun b => by
        change Multiplicative.toAdd (t' (q _)) = _
        rw [s2, t2, toAdd_ofAdd]
        exact ha b⟩
  have valsU : CuspValuesSumZeroOnKernel p fun b => q (v0 b) := fun κ U1 k1 k2 k3 k4 a ha => by
    obtain ⟨κ1, m1, m2⟩ := exists_monoidHom_of_isLocallyConstantCharacter k1
    obtain ⟨s, hs⟩ : ∃ s : U, (κ1.comp q) s = Multiplicative.ofAdd 1 := by
      obtain ⟨w, hw⟩ := Function.ne_iff.1 k2
      obtain ⟨v, rfl⟩ := hq.2.1 w
      refine ⟨v ^ (κ (q v))⁻¹.val, ?_⟩
      rw [map_pow, MonoidHom.comp_apply, m2, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hw]
    let e := (Finite.equivFin (Fin n1 × ZMod p)).symm
    obtain ⟨o1, o2, o3⟩ := cuspElement_quotientKernel_eq_conj hU hL (κ1.comp q) (m1.comp_continuous hq.1) s hs
      (fun b => by rw [MonoidHom.comp_apply, m2, k4 b, ofAdd_zero]) e
    obtain ⟨l, hl, hla⟩ := (hV F g n α β x _ _ _ _ p (fun i => a (e i).1 (e i).2) hp.pos hP o1 o2).2 (by
      rw [Equiv.sum_comp e fun z => a z.1 z.2, Fintype.sum_prod_type, ha])
    obtain ⟨χ, c1, c2⟩ := exists_isLocallyConstant_hom_of_character hl
    let ρ : QuotientKernel (κ1.comp q) →* U := Subgroup.inclusion quotientKernel_le
    have hK : IsOpen (χ.ker.map ρ : Set U) := by
      have h := (o1.isOpenEmbedding_subtypeVal.isOpenMap _ (c1.isOpen_fiber 1)).preimage
        (continuous_subtype_val (p := (· ∈ U)))
      convert h using 1
      ext u
      exact ⟨fun ⟨d, h, h'⟩ => ⟨d, h, congrArg Subtype.val h'⟩, fun ⟨d, h, h'⟩ => ⟨d, h, Subtype.ext h'⟩⟩
    have pw : ∀ w : Multiplicative (ZMod p), w ^ p = 1 := fun w => by
      simpa using pow_card_eq_one' (x := w)
    have hk : q.ker ≤ χ.ker.map ρ := fun u hu => by
      have : Finite (U ⧸ χ.ker.map ρ) := Subgroup.quotient_finite_of_isOpen _ hK
      have : (χ.ker.map ρ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have hc : IsOpen ((χ.ker.map ρ).normalCore : Set U) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
        (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hK))
      refine Subgroup.normalCore_le _ ((hq.2.2 u).1 hu _ inferInstance hc (IsPGroup.iff_card.1 fun w => ⟨2, ?_⟩))
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      intro t
      rw [← conj_pow, pow_two, pow_mul]
      exact ⟨⟨_, (coe_mem_quotientKernel_iff (q := κ1.comp q) ((t * w * t⁻¹) ^ p)).2 (by rw [map_pow, pw])⟩ ^ p, (map_pow χ _ p).trans (pw _), rfl⟩
    obtain ⟨l1, d1, d2⟩ := exists_character_descend_image ρ (Subgroup.inclusion_injective _) q
      (hq.1.isClosedMap.isQuotientMap hq.1 hq.2.1) χ hK hk U1 fun w hw => by
        obtain ⟨v, rfl⟩ := hq.2.1 w
        exact ⟨⟨v, (coe_mem_quotientKernel_iff (q := κ1.comp q) v).2 (by rw [MonoidHom.comp_apply, m2, (k3 _).1 hw, ofAdd_zero])⟩, rfl⟩
    refine ⟨l1, d1, fun b t => ?_⟩
    obtain ⟨v, rfl⟩ := hq.2.1 t
    have f1 : ((v * (s ^ (κ (q v)).val)⁻¹ : U) : F) ∈ QuotientKernel (κ1.comp q) := (coe_mem_quotientKernel_iff _).2 (by
      rw [map_mul, map_inv, map_pow, hs, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, MonoidHom.comp_apply, m2,
        mul_inv_cancel])
    have f2 := hla (e.symm (b, κ (q v)))
    simp only [Equiv.apply_symm_apply] at f2
    have f3 := d2 (⟨_, f1⟩ * ⟨_, cu_mem_of_isOpen o1 (((s ^ (κ (q v)).val : U) : F) * tb b) (x (cb b))⟩ * ⟨_, f1⟩⁻¹)
    rw [map_mul χ, map_mul χ, map_inv, mul_inv_cancel_comm, c2, toAdd_ofAdd, f2] at f3
    rw [← f3, ← map_inv, ← map_mul, ← map_mul]
    congr 2
    refine Subtype.ext ?_
    change (v : F) * cu U _ _ * (v : F)⁻¹ = (v * ((s ^ (κ (q v)).val : U) : F)⁻¹) * cu _ _ _ *
      (v * ((s ^ (κ (q v)).val : U) : F)⁻¹)⁻¹
    rw [o3]
    group
  have hfr := hF F g n α β x h1 hP
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℕ, 2 * g + n - 1 = r + 1 ∧ 1 ≤ r ∧ 2 * g + n - 2 = r :=
    ⟨2 * g + n - 2, by omega, by omega, rfl⟩
  rw [hr] at hfr
  obtain ⟨e, he⟩ := hfr
  obtain ⟨⟨b, hb⟩, -⟩ := hR p F r e U F1 q he hU hq
  have hn1 : 1 ≤ n1 := (hL ⟨0, h1⟩ 1).exists.elim fun b _ => b.pos
  obtain ⟨g1, α1, β1, y, y1, y2, y3⟩ := hMk F1 _ n1 b _ hpro hb hn1 vals fun c0 => hCup F1 n1 _ c0 valsU
  choose c hc using fun b => isConj_iff.1 (y2 b)
  choose u hu using fun b => hq.2.1 (c b)
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have hi : 1 ≤ U.index * r := Nat.mul_pos (Nat.pos_of_ne_zero U.index_ne_zero_of_finite) hr1
  refine ⟨hpro, g1, α1, β1, y, u, listsCuspDoubleCosets_mul_left hL u, fun b v hv => ?_, ⟨hn1, by omega, y3⟩, by rw [hr2]; omega⟩
  rw [cu_mul_eq_conj (U := U) _ _ _ fun i => ⟨fun h => by
    simpa [mul_assoc] using U.mul_mem (U.mul_mem (U.inv_mem (u b).2) h) (u b).2,
    fun h => U.mul_mem (U.mul_mem (u b).2 h) (U.inv_mem (u b).2)⟩] at hv
  rw [← hc, ← hu, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg q (Subtype.ext hv)

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProPQuotientSignature
