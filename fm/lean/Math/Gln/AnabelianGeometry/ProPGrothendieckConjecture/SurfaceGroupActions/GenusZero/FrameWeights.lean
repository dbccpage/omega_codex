import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FrameData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MarkedGroupLemmas

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData trivialModPSubgroup)
theorem existsUnique_locallyConstant_hom_to_pGroup {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin (n + 1) → Q} (h : ProPGrothendieck.IsProPPuncturedSphereGroup p x) (P : Type) [Group P] [Finite P] (o : IsPGroup p P) (α : Fin n → P) :
    ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ (fun c => x c.succ) = α := by
  refine (existsUnique_congr fun t => and_congr_right fun _ => ⟨fun e => funext fun c => congrFun e c.succ, ?_⟩).1
    (h.2.2 P o (Fin.cons (List.ofFn α).prod⁻¹ α) (by simp [List.ofFn_succ]))
  rintro rfl
  refine funext (Fin.cases (eq_inv_of_mul_eq_one_left ?_) fun _ => rfl)
  simpa [List.ofFn_succ, map_list_prod, List.map_ofFn] using congrArg t h.2.1
theorem WF_of_ZF_ZW1_PT_WZ : GenusZeroFramedGroupExists → WeightsFromOperators → SectionOperators → MarkedLineWeightsZeroOne → FramesAndWeightsAtPoint := by
  intro zf zw pt wz p _ Γ Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r B In n x j π κ hp h3 mk hP P cj ij cπ sπ kπ i1 ine st ps
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : T2Space Q := .of_injective_continuous ij cj
  have := sπ.compactSpace cπ
  have ck : Continuous fun x : E × Q => κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have i2 : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by simp [i1])
  have i3 : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  choose u uc u1 _ using (st 1).2.choose_spec
  obtain rfl : x = (u · (.ofAdd 1)) := (funext u1).symm
  let χ := padicCyclotomicChar.comp (r.comp π)
  have x1 : ∀ e, r (π e) = 1 → χ e = 1 := fun e h => show padicCyclotomicChar (r (π e)) = 1 by rw [h, map_one]
  obtain ⟨Z⟩ := zf p Q E _ u κ χ mk hP uc ck (continuous_padicCyclotomicChar.comp (P.cr.comp cπ))
  obtain ⟨g, cg, gf⟩ := Z.ret
  have mv : ∀ e (t : _ → Q), (∀ c, κ e (u c (.ofAdd 1)) = t c * u c (.ofAdd (χ e)) * (t c)⁻¹) → ∃ a, π (Z.μ a) = π e ∧ Z.τ a = fun c => (t 0)⁻¹ * t c.succ := fun e t h => by
    have k : χ (j (t 0)⁻¹ * e) = χ e := by simp [χ, i3]
    obtain ⟨a, a1, a2⟩ := Z.sur (j (t 0)⁻¹ * e) (fun c => (t 0)⁻¹ * t c.succ) (by rw [k, map_mul, i2]; simp [h, mul_assoc]) fun c => by rw [k, map_mul, i2]; simp [h, mul_assoc]
    exact ⟨a, by simp [a1, i3], a2⟩
  have sμ : Function.Surjective (π.comp Z.μ) := sπ.forall.2 fun e => by
    obtain ⟨t, h⟩ := (st e).2
    exact (mv e t fun c => by rw [MarkedLine.g1_u (a := χ e) ⟨u c, uc c, rfl, rfl⟩ (h c)]; simp [mul_assoc]).imp fun _ k => k.1
  let A := trivialModPSubgroup p Z.κ'
  have : CompactSpace A := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ Z.opn).isCompact
  have DX : isFrameData r B In Z.z (Z.κ'.comp A.subtype) ((π.comp Z.μ).comp A.subtype) := ⟨hp, Z.pro, Z.fr, P, Z.con.2.2.comp (continuous_subtype_val.prodMap continuous_id),
    (cπ.comp Z.con.2.1).comp continuous_subtype_val, ((π.comp Z.μ).isOpenMap_of_sigmaCompact sμ (cπ.comp Z.con.2.1)).comp Z.opn.isOpenMap_subtype_val, fun a => a.2, fun a h => by
      obtain ⟨q, k⟩ := ine _ h
      have k : κ (Z.μ a) = _ := k
      have c1 : χ (j q) = χ (Z.μ a) := by rw [(Z.cen _ q k).1, x1 _ (by rw [i3, map_one])]
      obtain ⟨b, b1, b2⟩ := Z.sur (j q) (Z.τ a) (by rw [c1, i2, ← k, (Z.act _).2.1, mul_one]) fun c => by rw [c1, i2, ← k, ((Z.act _).2.2 c).2, mul_one]
      have e := Z.ext a b (by rw [k, b1, i2]) b2.symm
      exact ⟨⟨b, fun l c q => e ▸ a.2 l c q⟩, show π (Z.μ b) = 1 by rw [b1, i3], e⟩⟩
  let U := ((π.comp Z.μ).comp A.subtype).range.comap π
  have o : IsOpen (U : Set E) := DX.op.isOpen_range.preimage cπ
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have dc : ∀ e : U, ∃ (q : Q) (a : A), e = j q * Z.μ a := fun ⟨e, a, h⟩ => by
    obtain ⟨q, k⟩ := kπ.le (show π (e * (Z.μ a)⁻¹) = 1 by rw [map_mul, map_inv, mul_inv_eq_one]; exact h.symm)
    exact ⟨q, a, by simp [k]⟩
  let jU : Q →* U := j.codRestrict U fun q => ⟨1, (map_one _).trans (i3 q).symm⟩
  let μU : A →* U := (Z.μ.comp A.subtype).codRestrict U fun a => ⟨a, rfl⟩
  have DB : isFrameData r B In (fun c : Fin (m + 2) => u c.succ (.ofAdd 1)) (κ.comp U.subtype) (π.comp U.subtype) := ⟨hp, hP, existsUnique_locallyConstant_hom_to_pGroup mk, P, ck.comp (continuous_subtype_val.prodMap continuous_id),
    cπ.comp continuous_subtype_val, (π.isOpenMap_of_sigmaCompact sπ cπ).comp o.isOpenMap_subtype_val, fun e => by
      obtain ⟨q, a, k⟩ := dc e
      refine show e.1 ∈ trivialModPSubgroup p κ from k ▸ mul_mem (fun l _ y => by simp [i2]) fun l c y => ?_
      simpa [← (Z.act _).1, gf] using a.2 (l.comp g) (c.comp cg) (Z.f y), fun e h => let ⟨q, k⟩ := ine _ h; ⟨jU q, i3 q, k.trans (i2 q).symm⟩⟩
  have sq := QuotientGroup.mk_surjective (s := frameKernel r (Z.κ'.comp A.subtype) ((π.comp Z.μ).comp A.subtype))
  have : Nontrivial (Fin (m + 2) ⊕ Fin (m + 2)) := ⟨.inl 0, .inr 0, by simp⟩
  let φ : (quotientFrame DX).E →* (quotientFrame DB).E := QuotientGroup.map (frameKernel r (Z.κ'.comp A.subtype) ((π.comp Z.μ).comp A.subtype)) (frameKernel r (κ.comp U.subtype) (π.comp U.subtype)) μU fun a h => Prod.ext (MulEquiv.ext fun y => by
    have k : Z.κ' a = 1 := congrArg Prod.fst h
    exact show κ (Z.μ a) y = y by simpa [k, gf] using congrArg g ((Z.act a).1 y)) (congrArg Prod.snd (MonoidHom.mem_ker.1 h) :)
  have cφ : Continuous φ := QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (QuotientGroup.continuous_mk.comp ((Z.con.2.1.comp continuous_subtype_val).subtype_mk _))
  let i : (quotientFrame DB).Q →* (quotientFrame DB).J := jU.codRestrict _ i3
  have fu : IsFibreMap (quotientFrame DB) i := ⟨(cj.subtype_mk _).subtype_mk _, fun y => (kπ.le y.2).imp fun q k => Subtype.ext (Subtype.ext k),
    QuotientGroup.mk_surjective.forall.2 fun e q => ⟨congrArg (QuotientGroup.mk' _) (show jU _ = e * jU q * e⁻¹ from Subtype.ext (i1 e q)), i2 q⟩⟩
  let M : MarkedLineFrame (quotientFrame DX) :=
    { k := m + 2, o := .last _, B := quotientFrame DB, e := .refl _, e' := .refl _, i := i, f := Z.f, φ := φ, big := h3
      u := fun c => c.elim (Z.f.comp (u 0)) fun c => (MulAut.conj (Z.z (.inr c))⁻¹).toMonoidHom.comp (Z.f.comp (u c.succ))
      v := fun c => c.elim (u 0) fun c => u c.succ
      con := ⟨by
        rintro (_ | c)
        exacts [⟨Z.con.1.comp (uc 0), uc 0⟩, ⟨(continuous_const.mul (Z.con.1.comp (uc c.succ))).mul continuous_const, uc _⟩], Z.con.1, cφ⟩
      gen := ⟨fun c => ⟨Z.gen c, rfl, fun s => show Z.z (.inr c) * ((Z.z (.inr c))⁻¹ * Z.f (u c.succ s) * (Z.z (.inr c))⁻¹⁻¹) = Z.f (u c.succ s) * Z.z (.inr c) by group⟩,
        (List.prod_cons.symm.trans (congrArg List.prod List.ofFn_succ.symm)).trans mk.2.1, rfl⟩
      lop := sq.forall.2 fun a c => ⟨fun s => by
        rcases c with _ | c
        · exact ((Z.act a).1 _).symm.trans (congrArg Z.f ((Z.act a).2.1 s))
        · change Z.κ' a ((Z.z (.inr c))⁻¹ * Z.f (u c.succ _) * (Z.z (.inr c))⁻¹⁻¹) = (Z.z (.inr c))⁻¹ * Z.f (u c.succ (.ofAdd (χ (Z.μ a) * s))) * (Z.z (.inr c))⁻¹⁻¹
          simp [← (Z.act _).1, (Z.act _).2.2 c, mul_assoc], fun d => ⟨Z.τ a d, eq_mul_inv_of_mul_eq ((Z.act a).2.2 d).1.symm⟩⟩
      cen := fun y => sq.forall.2 fun a h => by
        obtain ⟨q, k⟩ := kπ.le (show π (Z.μ y.1) = 1 from y.2)
        exact ext_of_quotientAction_quotientGaloisMap (show Z.κ' (y.1 * a) = Z.κ' (a * y.1) by rw [map_mul, map_mul]; exact (Z.cen _ q (k ▸ i2 q)).2 a (x1 _ h))
          (show r (π (Z.μ (y.1 * a))) = r (π (Z.μ (a * y.1))) by simp [← k, i3])
      auxiliaryFullCondition := ⟨fu, sq.forall.2 fun a => (Z.act a).1, MonoidHom.ext (sq.forall.2 fun _ => rfl), Subgroup.map_le_iff_le_comap.2 (sq.forall.2 fun _ h => h),
        eq_top_iff.2 (QuotientGroup.mk_surjective.forall.2 fun e _ => by
          obtain ⟨q, a, k⟩ := dc e
          obtain rfl : e = jU q * μU a := Subtype.ext k
          exact show (quotientFrame DB).j (i q) * φ (QuotientGroup.mk a) ∈ φ.range ⊔ (quotientFrame DB).j.range from mul_mem (Subgroup.mem_sup_right ⟨_, rfl⟩) (Subgroup.mem_sup_left ⟨_, rfl⟩))⟩
      psh := fun d h => by
        obtain ⟨e, t, b, e1, b0, k⟩ := ps d.succ (by simpa [← Fin.succ_last] using h)
        obtain ⟨a, a1, a2⟩ := mv e t fun c => by rw [x1 e e1]; exact (k c).1
        obtain ⟨w1, w2⟩ := Z.pow a (x1 _ (a1 ▸ e1))
        refine ⟨QuotientGroup.mk ⟨a ^ p, w1⟩, show r (π (Z.μ (a ^ p))) = 1 by simp [a1, e1], p * b, mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) b0, fun (l : Z.Q' →* _) cl c => ?_⟩
        change (l (Z.κ' (a ^ p) (Z.z (.inr c)) / Z.z (.inr c))).toAdd = if c = d then p * b * (l (Z.z (.inl (.last _)))).toAdd else if c = .last _ then p * b * (l (Z.z (.inl d))).toAdd else 0
        have cl' : Continuous (l.comp Z.f) := cl.comp Z.con.1
        have k0 := (k 0).2 _ cl'
        have k1 := (k c.succ).2 _ cl'
        rw [if_neg d.succ_ne_zero.symm, if_neg (Fin.last_pos.ne)] at k0
        simp only [← Fin.succ_last, Fin.succ_inj] at k1
        rw [((Z.act _).2.2 c).1, mul_div_cancel_right, ← MonoidHom.comp_apply, w2 _ cl', a2, toAdd_pow, map_mul, map_inv, toAdd_mul, toAdd_inv, k0, k1, ← Z.gen, ← Z.gen]
        simp [mul_assoc] }
  obtain ⟨⟨H, s, oH, cs, hs⟩, p2⟩ := pt p _ Γ A r B In _ _ _ (frameData_Dd_holds DX)
  obtain ⟨Θ, t1, t2, -⟩ := p2 H s oH cs hs
  obtain ⟨Θ', t3, t4, t5⟩ := (pt p _ Γ U r B In _ _ _ (frameData_Dd_holds DB)).2 H (φ.comp s) oH (cφ.comp cs) fun t => by
    obtain ⟨v1, a, v2, v3⟩ := hs t
    rw [MonoidHom.comp_apply, ← v1, ← v2]
    exact ⟨rfl, μU a, rfl, v3⟩
  refine fun O f cf => Submodule.span_mono ?_ (zw p _ i fu U _ _ _ Θ' (frameData_Dd_holds DB).2.1 (wz p _ M H s Θ Θ' t1 t2 t3 t4) t5 O f cf)
  rintro ψ ⟨v1, v2, l, v3, v4⟩
  refine ⟨v1, v2, l, v3, ?_⟩
  filter_upwards [o.isOpenMap_subtype_val.image_mem_nhds v4]
  rintro _ ⟨e, k, rfl⟩
  exact k
end ProPGrothendieck.SurfaceGroupOuterActions.K
