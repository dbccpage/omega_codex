import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.DualNumberTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.CocycleExtension.Cocycles

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Filter Module LinearMap ProPGrothendieck.MeasureValuedCocycles DualNumber TrivSqZeroExt
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.MarkedExtensions₂.B (IsWeaklyContinuous weaklyContinuous_linearMap_of_apply sh_iff continuous_dual_apply_of_pointwise)
theorem snd_eq_zero_of_quotient_commutator_add_smul (di : InnerDerivationScalarDeformation) {K O : Type} [NormedField K] [Group O] [TopologicalSpace O] {ψ : O →* K[ε]} {φ : O →* K} {l : O → K} (h : ∀ y, (ψ y).fst = φ y ∧ (ψ y).snd = φ y * l y) [Module.Finite K (TwistedFirstCohomology φ)] (cφ : Continuous φ)
    (S : ContinuousTwistedCocycles φ →ₗ[K] O → K) (hS : ∀ c, Continuous (S c) ∧ (∀ x y, S c (x * y) = S c x + φ x * S c y + l x * φ x * c.1 y) ∧ (c.1 = ⇑φ - 1 → S c = l * ⇑φ)) {k : O → O} {R Z : End K (TwistedFirstCohomology φ)} {t : K} (u : IsUnit R)
    (o : ∀ c : ContinuousTwistedCocycles φ, ∃ c' d : ContinuousTwistedCocycles φ, c'.1 = c.1 ∘ k ∧ d.1 = S c ∘ k - S c' ∧ R (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' ∧ (Z * R - R * Z + t • R) (Submodule.Quotient.mk c) = Submodule.Quotient.mk d) {γ} (g : IsTracePowerOverDet ψ k γ) : γ.snd = 0 := by
  obtain ⟨A, a, g⟩ := g
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ContinuousTwistedCocycles φ →+ ContinuousTwistedCocycles ψ, ∀ c y, ((Φ c).1 y).fst = c.1 y ∧ ((Φ c).1 y).snd = S c y := ⟨.mk' (fun c => ⟨fun y => TrivSqZeroExt.inl (c.1 y) + TrivSqZeroExt.inr (S c y),
    mem_Zc_iff_continuous_cocycle.2 ⟨(TrivSqZeroExt.continuous_inl.comp (mem_Zc_iff_continuous_cocycle.1 c.2).1).add (TrivSqZeroExt.continuous_inr.comp (hS c).1), fun x y => TrivSqZeroExt.ext (by simp [h, (mem_Zc_iff_continuous_cocycle.1 c.2).2]) (by simp [h, (hS c).2.1]; ring)⟩⟩)
    fun c d => Subtype.ext (funext fun y => TrivSqZeroExt.ext (by simp) (by simp)), fun c y => by simp⟩
  have f : ∀ c d y, ((Φ c + (ε : K[ε]) • Φ d).1 y).fst = c.1 y ∧ ((Φ c + (ε : K[ε]) • Φ d).1 y).snd = S c y + d.1 y := fun c d y => by simp [hΦ]
  have s : ∀ (a : K) c, Φ (a • c) = (TrivSqZeroExt.inl a : K[ε]) • Φ c := fun a c => Subtype.ext (funext fun y => TrivSqZeroExt.ext (by simp [hΦ]) (by simp [hΦ]))
  let z : ContinuousTwistedCocycles φ := ⟨_, character_sub_one_mem_Zc cφ⟩
  have z1 := (hS z).2.2 rfl
  have b : ∀ c : ContinuousTwistedCocycles φ, (Submodule.Quotient.mk c : TwistedFirstCohomology φ) = 0 ↔ ∃ a : K, a • z = c := fun c => (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_span_singleton.trans (exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩))
  have b' : ∀ c : ContinuousTwistedCocycles ψ, (Submodule.Quotient.mk c : TwistedFirstCohomology ψ) = 0 ↔ ∃ a : K[ε], a • Φ z = c := fun c => (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_span_singleton.trans (exists_congr fun _ => by
    rw [show (fun u => ψ u - 1) = (Φ z).1 from funext fun y => TrivSqZeroExt.ext (by simp [hΦ, z, h]) (by simp [hΦ, z1, h, mul_comm])]; exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩))
  let Θ : TwistedFirstCohomology φ →+ TwistedFirstCohomology ψ := QuotientAddGroup.lift _ ((Submodule.mkQ _).toAddMonoidHom.comp Φ) fun c m => by
    obtain ⟨a, rfl⟩ := (b c).1 ((Submodule.Quotient.mk_eq_zero _).2 m)
    exact (b' _).2 ⟨_, (s a z).symm⟩
  have su := Submodule.Quotient.mk_surjective ((TwistedCoboundaries φ).submoduleOf (ContinuousTwistedCocycles φ))
  refine snd_eq_zero_of_mul_det_eq_trace_pow (Z := Z) (t := t) di Θ (fun a => su.forall.2 fun c => congrArg Submodule.Quotient.mk (s a c)) (su.forall₂.2 fun c d e => ?_) ((Submodule.Quotient.mk_surjective _).forall.2 fun C => ?_) u (su.forall.2 fun c => ?_) g
  · obtain ⟨a, e⟩ := (b' (Φ c + (ε : K[ε]) • Φ d)).1 e
    obtain rfl : a.fst • z = c := Subtype.ext (funext fun y => by rw [← (f c d y).1, ← e]; simp [hΦ])
    refine ⟨(b _).2 ⟨_, rfl⟩, (b _).2 ⟨a.snd, Subtype.ext (funext fun y => add_left_cancel (a := S (a.fst • z) y) ?_)⟩⟩
    rw [← (f _ d y).2, ← e]; simp [hΦ, mul_comm]
  · obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 C.2
    let c : ContinuousTwistedCocycles φ := ⟨fun y => (C.1 y).fst, mem_Zc_iff_continuous_cocycle.2 ⟨_root_.continuous_fst.comp c1, fun x y => by simp [c2, h]⟩⟩
    let d : ContinuousTwistedCocycles φ := ⟨fun y => (C.1 y).snd - S c y, mem_Zc_iff_continuous_cocycle.2 ⟨(_root_.continuous_snd.comp c1).sub (hS c).1, fun x y => by simp [c2, h, (hS c).2.1, c]; ring⟩⟩
    exact ⟨Submodule.Quotient.mk c, Submodule.Quotient.mk d, congrArg Submodule.Quotient.mk (Subtype.ext (funext fun y => TrivSqZeroExt.ext (f c d y).1.symm ((f c d y).2.trans (add_sub_cancel _ _)).symm) : C = Φ c + (ε : K[ε]) • Φ d)⟩
  obtain ⟨c', d, e1, e2, e3, e4⟩ := o c
  obtain ⟨C, e5, e6⟩ := a (Φ c)
  rw [e3, e4]
  exact e6.trans (congrArg Submodule.Quotient.mk (Subtype.ext (e5.trans (funext fun y => TrivSqZeroExt.ext (by simp [hΦ, e1]) (by simp [hΦ, e2]))) : C = Φ c' + (ε : K[ε]) • Φ d))
set_option maxHeartbeats 800000 in
theorem lowWeightStableSpaceIsDirections_of_steps (e0 : E0) (pr : CupProductPrimitivesExist) (di : InnerDerivationScalarDeformation) : LowWeightStableSpaceIsDirections := by
  rintro p _ Y E _ _ _ W j κ ax cj hZ kj cκ O A w cr le lt st wt l m ψ φ n cψ φ1 φn h sp k' tk γ
  have inn : ∀ {T}, ForallSurfaceGroupAutomorphisms T → T p Y.Q MulAut.conj.range := fun a => a p Y.Q _ Y.a Y.b _ Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf le_rfl (by
    rintro _ ⟨q, rfl⟩; exact ⟨(continuous_const.mul continuous_id).mul continuous_const, fun l m _ _ => by simp [om, mul_comm (l q), mul_comm (m q)]⟩)
  obtain ⟨g, x, χ, uv⟩ := inn universalStatement_holds O cr.1
  have cφ : Continuous φ := (_root_.continuous_fst.comp cψ).congr fun y => (h y).1
  have fx := inn foxVectorStatement_holds O g x χ cr uv
  have ev : ∀ φ : O →* PadicAlgCl p, Continuous φ → ∃ ev : SurfacePowerSeriesRing p g →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = φ := fun φ c =>
    let ⟨e, a, b⟩ := inn e0 O g x χ cr uv ((inlHom _ _).toMonoidHom.comp φ) (TrivSqZeroExt.continuous_inl.comp c); ⟨(fstHom ℤ _ _).toRingHom.comp e, _root_.continuous_fst.comp a, MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun b y)⟩
  have fin : ∀ φ : O →* PadicAlgCl p, Continuous φ → Module.Finite (PadicAlgCl p) (ContinuousTwistedCocycles φ) := fun φ c => by
    obtain ⟨e, a, rfl⟩ := ev φ c
    refine .of_injective (funLeft _ _ x ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (funext fun y => ?_))
    obtain ⟨α, b, -⟩ := fx.1 y
    exact (b _ e a c c.2).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun z i))
  have tq : ∀ k ∈ HomologyTrivialStabilizer₂ p (cs (W.G.map κ)) O, ∀ φ : O →* (PadicAlgCl p)[ε], Continuous φ → ∀ y, φ (k y) = φ y := fun k a φ c y => by
    obtain ⟨e, -, rfl⟩ := inn e0 O g x χ cr uv φ c
    exact congrArg e (universal_character_eq_of_padicInt_homs_eq uv (fun ψ a b => (fx.2.2.2 _ ψ a b).exists) fun l c => a.2 l c y)
  have := fin φ cφ
  have := fin 1 continuous_const
  obtain ⟨S, hS⟩ := inn pr O g x χ cr uv φ cφ φ1
  have ad : ∀ l : A, Continuous l.1 ∧ ∀ u v, l.1 (u * v) = l.1 u + l.1 v := fun l => by simpa using mem_Zc_iff_continuous_cocycle.1 (le l.2)
  let L : A →ₗ[PadicAlgCl p] ContinuousTwistedCocycles (1 : O →* PadicAlgCl p) := (funLeft _ _ (↑) ∘ₗ A.subtype).codRestrict _ fun l => mem_Zc_iff_continuous_cocycle.2 ⟨(ad l).1.comp continuous_subtype_val, fun u v => by simpa using (ad l).2 u v⟩
  have Li : Function.Injective L := (injective_iff_map_eq_zero _).2 fun l z => Subtype.ext (funext fun y => by
    have := O.quotient_finite_of_isOpen cr.1
    obtain ⟨r, r0, -, t⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
    exact (smul_eq_zero_iff_right r0.ne').1 ((map_pow (MonoidHom.mk' (fun y => Multiplicative.ofAdd (l.1 y)) (ad l).2) y r).symm.trans (congrFun (congrArg Subtype.val z) ⟨_, t⟩)))
  have := Module.Finite.of_injective L Li
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  let k (e : E) : O →* O := ((κ e).toMonoidHom.comp O.subtype).codRestrict O fun y => cr.2 _ (cκ.comp (.prodMk_right e)) _ y.2
  have ck : Continuous fun z : E × O => k z.1 z.2 := (cκ.comp (_root_.continuous_fst.prodMk (continuous_subtype_val.comp _root_.continuous_snd))).subtype_mk _
  have km : ∀ a b y, k (a * b) y = k a (k b y) := fun a b y => Subtype.ext (DFunLike.congr_fun (map_mul κ a b) y.1)
  have k1 : ∀ y, k 1 y = y := fun y => Subtype.ext (DFunLike.congr_fun (map_one κ) y.1)
  have lc : IsLocallyConstant φ := fun s => isClosed_compl_iff.1 (by
    convert (((Polynomial.nthRoots (p ^ n) (1 : PadicAlgCl p)).finite_toSet.inter_of_left sᶜ).isClosed.preimage cφ) using 1
    exact Set.ext fun y => (and_iff_right ((Polynomial.mem_nthRoots (NeZero.pos _)).2 (DFunLike.congr_fun φn y))).symm)
  let U : Subgroup E := ⟨⟨⟨{e | ∀ y, φ (k e y) = φ y}, fun a b y => by rw [km, a, b]⟩, fun y => by rw [k1]⟩, fun a y => by rw [← a, ← km, mul_inv_cancel, k1]⟩
  have oU : IsOpen (U : Set E) := U.isOpen_of_mem_nhds (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun x y => φ (k x y) = φ y) fun y _ =>
    (((lc.comp_continuous ck).eventually_eq (1, y)).and ((lc.comp_continuous _root_.continuous_snd).eventually_eq (1, y))).mono fun z e => e.1.trans ((congrArg φ (k1 y)).trans e.2.symm)).mono fun x e y => e y trivial)
  have ci : ∀ y, Continuous fun x : U => k x⁻¹.1 y := fun y => ck.comp ((continuous_subtype_val.comp continuous_inv).prodMk continuous_const)
  let r : U →* End (PadicAlgCl p) (ContinuousTwistedCocycles φ) := ⟨⟨fun e => (funLeft _ _ (k e⁻¹.1)).restrict fun c a => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 a).1.comp (ck.comp (.prodMk_right _)), fun u v =>
    (congrArg c (map_mul _ u v)).trans (((mem_Zc_iff_continuous_cocycle.1 a).2 _ _).trans (by rw [e⁻¹.2]; rfl))⟩, LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (by rw [inv_one]; exact k1 y))⟩,
    fun a b => LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (by rw [mul_inv_rev]; exact km ..))⟩
  let σ : U →* End (PadicAlgCl p) A := ⟨⟨fun e => (funLeft _ _ (κ e⁻¹.1)).restrict (st _), LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (by simp))⟩,
    fun a b => LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (by simp))⟩
  let z : ContinuousTwistedCocycles φ := ⟨_, character_sub_one_mem_Zc cφ⟩
  have rz : ∀ e, r e z = z := fun e => Subtype.ext (funext fun y => congrArg (· - 1) (e⁻¹.2 y))
  let N := (TwistedCoboundaries φ).submoduleOf (ContinuousTwistedCocycles φ)
  have b : ∀ c, c ∈ N ↔ ∃ a : PadicAlgCl p, a • z = c := fun c => Submodule.mem_span_singleton.trans (exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)
  let ρ : U →* End (PadicAlgCl p) (TwistedFirstCohomology φ) := Representation.quotient r N fun e c a => by obtain ⟨t, rfl⟩ := (b c).1 a; exact (b _).2 ⟨t, by rw [map_smul, rz]⟩
  have su := N.mkQ_surjective
  have nr : ∀ᶠ e : U in nhds 1, e.1 ∈ W.Z → ∃ q : O, φ q = 1 ∧ ∀ y, κ e⁻¹.1 y = q * y * q⁻¹ := by
    let V := ((φ.ker.map O.subtype).map j).comap j
    have : IsOpen (V : Set Y.Q) := Subgroup.isOpen_mono (Subgroup.le_comap_map j _) (cr.1.isOpenMap_subtype_val _ (lc {1}))
    filter_upwards [(continuous_subtype_val.tendsto' 1 1 rfl).eventually ((this.isClosed_compl.isCompact.image cj).isClosed.isOpen_compl.mem_nhds fun ⟨q, a, b⟩ => a (Subgroup.mem_comap.2 (b ▸ one_mem _)))] with e u v
    obtain ⟨q, a⟩ := hZ.le v
    obtain ⟨_, ⟨q', c, rfl⟩, d⟩ : q ∈ V := by_contra fun c => u ⟨q, c, a⟩
    exact ⟨q'⁻¹, φ.ker.inv_mem c, fun y => by rw [Subgroup.coe_inv, ← a, ← d, ← map_inv, kj]; rfl⟩
  have z0 : ∀ c : ContinuousTwistedCocycles φ, c.1 1 = 0 := fun c => by simpa using (mem_Zc_iff_continuous_cocycle.1 c.2).2 1 1
  have rq : ∀ (e : U) (q : O), φ q = 1 → (∀ y, κ e⁻¹.1 y = q * y * q⁻¹) → (∀ y, k e⁻¹.1 y * q = q * y) ∧ (∀ c, r e c = c - c.1 q • z) ∧ σ e = 1 := fun e q a d =>
    have f : ∀ y, k e⁻¹.1 y * q = q * y := fun y => eq_mul_inv_iff_mul_eq.1 (Subtype.ext (d y))
    ⟨f, fun c => Subtype.ext (funext fun y => by
      have := congrArg c.1 (f y)
      rw [(mem_Zc_iff_continuous_cocycle.1 c.2).2, (mem_Zc_iff_continuous_cocycle.1 c.2).2, e⁻¹.2, a] at this
      show c.1 (k _ y) = c.1 y - c.1 q * (φ y - 1)
      linear_combination this), LinearMap.ext fun l => Subtype.ext (funext fun y => add_right_cancel (b := l.1 q) (show l.1 (κ _ y) + _ = l.1 y + _ by rw [← (ad l).2, d, Subgroup.coe_inv, inv_mul_cancel_right, (ad l).2, add_comm]))⟩
  have wr : ∀ c, IsWeaklyContinuous (PadicAlgCl p) (r · c) := fun c => continuous_dual_apply_of_pointwise _ _ fun y => (mem_Zc_iff_continuous_cocycle.1 c.2).1.comp (ci y)
  have ws : ∀ l, IsWeaklyContinuous (PadicAlgCl p) (σ · l) := fun l => continuous_dual_apply_of_pointwise _ _ fun y => (ad l).1.comp (cκ.comp ((continuous_subtype_val.comp continuous_inv).prodMk continuous_const))
  have ρ1 : ∀ e q a d, ρ e = 1 := fun e q a d => LinearMap.ext (su.forall.2 fun c => (Submodule.Quotient.eq N).2 ((b _).2 ⟨-c.1 q, by rw [(rq e q a d).2.1, sub_sub_cancel_left, neg_smul]⟩))
  have s1 : W.IsSheafRepresentation ρ := sh_iff.2 ⟨oU, inferInstance, weaklyContinuous_linearMap_of_apply (su.forall.2 fun c => (wr c).lin N.mkQ), nr.mono fun e u v => (u v).elim fun q a => ρ1 e q a.1 a.2⟩
  have s2 : W.IsSheafRepresentation σ := sh_iff.2 ⟨oU, inferInstance, weaklyContinuous_linearMap_of_apply ws, nr.mono fun e u v => (u v).elim fun q a => (rq e q a.1 a.2).2.2⟩
  have tu : ∀ k' ∈ HomologyTrivialStabilizer₂ p (cs (W.G.map κ)) O, ∃ e : U, e.1 ∈ W.G ∧ k' = k e⁻¹.1 := fun k' a => by
    obtain ⟨_, ⟨_, ⟨e, c, rfl⟩, rfl⟩, d⟩ := a.1
    obtain rfl : k' = k e := funext fun y => Subtype.ext (d y)
    exact ⟨⟨e, fun y => (h _).1.symm.trans ((congrArg TrivSqZeroExt.fst (tq _ a ψ cψ y)).trans (h y).1)⟩⁻¹, inv_mem c, by rw [inv_inv]⟩
  obtain ⟨v, t1⟩ := (ax.2.2.2.2.2.2.2.2.2 U _ ρ s1).2.1 fun D a => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun y _ => by
    obtain ⟨u, u1, u0⟩ := (Submodule.ne_bot_iff D).1 d
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one (PadicAlgCl p) u0
    have : ⊤ ≤ Submodule.comap (M := End (PadicAlgCl p) (TwistedFirstCohomology φ)) (applyₗ u) D := sp.ge.trans (Submodule.span_le.2 fun B ⟨k', c, e⟩ => by
      obtain ⟨x, -, rfl⟩ := tu k' c
      obtain ⟨u, rfl⟩ := su u
      obtain ⟨c', e1, e2⟩ := e u
      obtain rfl : c' = r x u := Subtype.ext e1
      exact Set.mem_of_eq_of_mem (s := D) e2 (a x _ u1))
    simpa [hf] using this (x := f.smulRight y) trivial
  let B (e : U) : A →ₗ[PadicAlgCl p] ContinuousTwistedCocycles φ →ₗ[PadicAlgCl p] O → PadicAlgCl p := (S ∘ₗ L).compr₂ (funLeft _ _ (k e⁻¹.1)) - (S ∘ₗ L ∘ₗ σ e).compl₂ (r e)
  have hB : ∀ e l c y, B e l c y = S (L l) c (k e⁻¹.1 y) - S (L (σ e l)) (r e c) y := fun _ _ _ _ => rfl
  have mB : ∀ e l c, B e l c ∈ ContinuousTwistedCocycles φ := fun e l c => mem_Zc_iff_continuous_cocycle.2 ⟨((hS _ _).1.comp (ck.comp (.prodMk_right _))).sub (hS _ _).1, fun u v => by
    rw [hB, hB, hB, map_mul, (hS _ _).2.1, (hS _ _).2.1, e⁻¹.2, show (L (σ e l)).1 u = (L l).1 (k e⁻¹.1 u) from rfl, show (r e c).1 v = c.1 (k e⁻¹.1 v) from rfl]; ring⟩
  have Bz : ∀ e l, B e l z = 0 := fun e l => funext fun y => by
    rw [hB, rz, (hS _ z).2.2 rfl, (hS _ z).2.2 rfl, Pi.mul_apply, e⁻¹.2]; exact sub_self _
  obtain ⟨P, hP⟩ := (ContinuousTwistedCocycles φ).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨q, hq⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  obtain ⟨β, hβ⟩ : ∃ β : U → A →ₗ[PadicAlgCl p] End (PadicAlgCl p) (TwistedFirstCohomology φ), ∀ e l c, β e l (N.mkQ c) = N.mkQ ⟨_, mB e l c⟩ := ⟨fun e => ((B e).compl₂ q).compr₂ (N.mkQ ∘ₗ P), fun e l c => by
    obtain ⟨a, d⟩ := (b _).1 ((Submodule.Quotient.eq N).1 (LinearMap.congr_fun hq (N.mkQ c)))
    refine congrArg N.mkQ (Eq.trans (congrArg P ?_) (LinearMap.congr_fun hP _))
    show B e l (q _) = B e l c
    rw [← sub_eq_zero, ← map_sub, ← d, map_smul, Bz, smul_zero]⟩
  obtain ⟨e, eG, rfl⟩ := tu k' tk
  have fl : σ e ⟨l, m⟩ = ⟨l, m⟩ := Li (Subtype.ext (funext fun y => mul_left_cancel₀ ((Group.isUnit y).map φ).ne_zero (by
    have := congrArg TrivSqZeroExt.snd (tq _ tk ψ cψ y)
    rwa [(h _).2, (h _).2, e⁻¹.2] at this)))
  obtain ⟨Z, t, hz⟩ := exists_eq_commutator_add_smul ax s1 s2 t1 (w'' := w) (fun x q α a c => c.exists_hasEigenvector.elim fun l d => ⟨_, rfl, wt x q α l l.2 a (fun o => d.2 (Subtype.ext o))
    ((congrArg (l.1 ∘ κ ·) (inv_inv x.1).symm).trans (congrArg Subtype.val d.apply_eq_smul))⟩) lt β (weaklyContinuous_linearMap_of_apply fun l => weaklyContinuous_linearMap_of_apply (su.forall.2 fun c => by
      simp only [hβ]
      exact IsWeaklyContinuous.lin (c := fun e => (⟨_, mB e l c⟩ : ContinuousTwistedCocycles φ)) (fun d => continuous_dual_apply_of_pointwise _ _ (fun y => ((hS (L l) c).1.comp (ci y)).sub ((ws l).bil (wr c) (S ∘ₗ L) (proj y))) d) N.mkQ)) (fun x y l => LinearMap.ext (su.forall.2 fun c => by
      show _ = ρ x (β y l _) + β x _ (N.mkQ (r y c))
      rw [hβ, hβ, hβ]
      refine congrArg N.mkQ (show _ = r x _ + _ from Subtype.ext (funext fun u => ?_))
      show B _ l c u = B y l c (k x⁻¹.1 u) + B x _ _ u
      rw [hB, hB, hB, map_mul, map_mul, mul_inv_rev, Subgroup.coe_mul, km]
      exact (sub_add_sub_cancel ..).symm)) (nr.mono fun x u v l => (u v).elim fun q a => ⟨(L l).1 q, LinearMap.ext (su.forall.2 fun c => by
      obtain ⟨f1, f2, f3⟩ := rq x q a.1 a.2
      rw [hβ, ρ1 x q a.1 a.2]
      refine (Submodule.Quotient.eq N).2 ((b _).2 ⟨-S (L l) c q, Subtype.ext (funext fun y => ?_)⟩)
      have := congrArg (S (L l) c) (f1 y)
      rw [(hS _ _).2.1, (hS _ _).2.1, x⁻¹.2, a.1, show (L l).1 (k x⁻¹.1 y) = (L (σ x l)).1 y from rfl, f3] at this
      show _ * (φ y - 1) = B x l c y - _ * c.1 y
      rw [hB, f2, f3, map_sub, map_smul, (hS _ z).2.2 rfl]
      simp only [End.one_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at this ⊢
      linear_combination -this)⟩) e eG ⟨l, m⟩ (by rw [← fl, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, fl]; rfl)
  exact snd_eq_zero_of_quotient_commutator_add_smul di h cφ (S (L ⟨l, m⟩)) (hS _) ((Group.isUnit e).map ρ) fun c => ⟨r e c, ⟨_, mB e ⟨l, m⟩ c⟩, rfl, funext fun y => (hB ..).trans (by rw [fl]; rfl), rfl, hz ▸ hβ e _ c⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
