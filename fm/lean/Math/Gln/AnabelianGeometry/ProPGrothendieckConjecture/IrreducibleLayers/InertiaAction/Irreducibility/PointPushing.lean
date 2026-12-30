import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.ConjugateCusp

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MarkedExtensions₂ ProPGrothendieck.IR.J2 AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries
open scoped commutatorElement MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {D : Subgroup X.E} (U : Up X) {O : Subgroup X.F}
theorem normal_of_stable_subgroup (s : IsOpenStableSubgroup X O) : O.Normal := ⟨fun y m q => by simpa [kernelConj_j_eq_conj] using s.2 (X.M.j q) y m⟩
theorem hasInfiniteOrderInHomology_of_isConj {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} [O.Normal] {y z : Q} (h : HasInfiniteOrderInHomology p O y) (c : IsConj y z) : HasInfiniteOrderInHomology p O z ∧ z ∈ O ∧ z ≠ 1 ∧ ∀ m, ∃ l : O →ₜ* Multiplicative ℤ_[p], l ⟨z, m⟩ ≠ 1 := by
  obtain ⟨q, rfl⟩ := isConj_iff.1 c.symm
  obtain ⟨l, ⟨a, b, d⟩, e⟩ := h
  have i : ∀ y, q * y * q⁻¹ ∈ O ↔ y ∈ O := fun y => by rw [Subgroup.Normal.mem_comm_iff ‹_›, inv_mul_cancel_left]
  have d' : ∀ x ∈ O, ∀ y ∈ O, l (q * (x * y) * q⁻¹) = l (q * x * q⁻¹) + l (q * y * q⁻¹) := fun x s y t => by rw [← conj_mul, d _ ((i x).2 s) _ ((i y).2 t)]
  exact ⟨⟨fun y => l (q * y * q⁻¹), ⟨by fun_prop, fun y o => b _ (mt (i y).1 o), d'⟩, e⟩, (i z).1 (by_contra fun o => e (b _ o)), fun o => e (by simpa [o] using d 1 O.one_mem 1 O.one_mem),
    fun _ => ⟨⟨.mk' (fun y => ofAdd (l (q * y * q⁻¹))) fun x y => congrArg ofAdd (d' _ x.2 _ y.2), continuous_ofAdd.comp (by fun_prop)⟩, e⟩⟩
theorem i2_f (g2 : 2 ≤ g) : ∃ f : X.F →* Multiplicative (ZMod p), Continuous f ∧ f ≠ 1 ∧ ∀ i t, f (X.M.S.c i t) = 1 := by
  obtain ⟨f, ⟨a, b, -, c⟩, -⟩ := X.M.S.univ (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel, List.prod_ofFn])
  refine ⟨f, a.continuous, fun o => zero_ne_one' (ZMod p) ((DFunLike.congr_fun o _).symm.trans (b ⟨0, by omega⟩)), fun i t => ?_⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => f (X.M.S.c i (ofAdd t)) = 1) t.toAdd (isClosed_eq (a.continuous.comp ((X.M.S.c i).continuous.comp continuous_ofAdd)) continuous_const) fun k => ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, c i, Pi.one_apply, one_pow]
theorem exists_push_fixing_characters_on_ker (gm : X.IsGeometricSubgroup D) (sb : IsOpenStableSubgroup X O) (sb' : IsOpenStableSubgroup U.fo (O.comap U.A.φ.toMonoidHom)) (s : O) : ∃ e ∈ up D U, U.A.f e = 1 ∧ U.A.N.π e = X.M.j s ∧
    ∀ l : O.comap U.A.φ.toMonoidHom →* Multiplicative ℤ_[p], Continuous l → ∀ v, U.A.φ v.1 = 1 → l (restrictActionToStable (KernelConj U.A.N) sb'.2 e v) = l v := by
  have := normal_of_stable_subgroup sb
  obtain ⟨d, d1, d2, -⟩ := U.A.pt (X.M.j s)
  obtain ⟨a, o⟩ := U.A.onto s
  have t : U.A.N.π ((U.A.N.j a)⁻¹ * d) = X.M.j s := by rw [map_mul, map_inv, Mx_proj_comp_j, d1, inv_one, one_mul]
  have f : U.A.f ((U.A.N.j a)⁻¹ * d) = 1 := by rw [map_mul, map_inv, U.A.fj, d2, o]; exact inv_mul_cancel _
  generalize (U.A.N.j a)⁻¹ * d = e at t f
  have m : e ∈ up D U := show U.A.N.π e ∈ D from t ▸ gm.2.2.1 _
  refine ⟨e, m, f, t, fun l c => i2_ker U sb.1 ((l.comp (restrictActionToStable (KernelConj U.A.N) sb'.2 e).toMonoidHom).eqLocus l) (isClosed_eq (c.comp ((continuous_kernelConj_apply _ continuous_const continuous_subtype_val).subtype_mk _)) c) fun v i _ => ?_⟩
  obtain ⟨q, i⟩ := isConj_iff.1 i
  obtain ⟨w, w1, w2⟩ := i2_mv U gm m q⁻¹
  replace w2 := w2 1
  rw [inv_inv, pow_one, ← mul_assoc, i] at w2
  rw [f, t, one_mul, ← map_inv X.M.j, ← map_inv X.M.j, ← map_mul, ← map_mul] at w1
  have mw : U.A.φ w ∈ O := X.M.inj w1 ▸ this.conj_mem' _ (inv_mem s.2) _
  exact (congrArg l (Subtype.ext w2 : _ = ⟨w, mw⟩ * v * ⟨w, mw⟩⁻¹)).trans (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])
end
set_option maxHeartbeats 800000 in
theorem i1_of (uv : UV) (fx : FX) (gi : FreeIrreducibleIffGram) (ta : TA) (fk : LayerFreeFaithfulOnHomology) (u0 : U0) (rs : ClassWithResidueExists) (ic : IC) : I1 := by
  classical
  intro p _ g n X D O hp g2 gm sb n1 ph U sg
  obtain ⟨gm', sb', -⟩ := u0 p g n X D O hp g2 gm sb n1 ph U
  replace rs := rs p g n X D O hp g2 gm sb n1 ph U
  obtain ⟨k1, -, k3⟩ := fk p g _ U.fo _ _ hp g2 gm' sb'
  obtain ⟨-, k2, k4⟩ := fk p g n X D O hp g2 gm sb
  obtain ⟨r, a, fe⟩ := k1 n.succ_ne_zero
  obtain ⟨f, f1, f2, f3⟩ := i2_f (X := X) g2
  have nO := normal_of_stable_subgroup sb
  replace k4 := k4 f f1 f2 f3 (ph f f1)
  replace k3 := k3 (f.comp U.A.φ.toMonoidHom) (f1.comp U.A.φ.continuous) (fun o => f2 (MonoidHom.ext (U.A.onto.forall.2 (DFunLike.congr_fun o)))) (fun i t => by
    refine PadicInt.denseRange_natCast.induction_on (p := fun t => f (U.A.φ (U.A.N.S.c i (ofAdd t))) = 1) t.toAdd (isClosed_eq (f1.comp (U.A.φ.continuous.comp ((U.A.N.S.c i).continuous.comp continuous_ofAdd))) continuous_const) fun k => ?_
    rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, map_pow, show f (U.A.φ (U.A.N.S.c i (ofAdd 1))) = 1 from i.lastCases (by rw [phi_last_cusp_generator_eq_one, map_one]) fun i => (isConj_iff_eq.1 (f.map_isConj (U.A.old i))).symm.trans (f3 i _), one_pow]) fun _ m => ph f f1 m
  rw [← O.index_comap_of_surjective (f := U.A.φ.toMonoidHom) U.A.onto] at k4
  set O₁ := O.comap U.A.φ.toMonoidHom
  have pp : ProP p U.P := fun N o _ => U.A.N.S.pro ⟨N, o⟩
  have := O₁.quotient_finite_of_isOpen sb'.1
  have := Fintype.ofFinite (U.P ⧸ O₁)
  let κ := (KernelConj U.A.N).comp (up D U).subtype
  have eG : kernelConjSet U.fo (up D U) = cs κ.range := Set.ext fun k => ⟨fun ⟨e, m, o⟩ => ⟨_, ⟨⟨e, m⟩, rfl⟩, o⟩, by rintro ⟨_, ⟨e, rfl⟩, o⟩; exact ⟨e, e.2, o⟩⟩
  have inn : MulAut.conj.range ≤ κ.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨_, gm'.2.2.1 q⟩, kernelConj_j_eq_conj _ q⟩
  have hG : ∀ k ∈ κ.range, Continuous k := by
    rintro _ ⟨e, rfl⟩
    exact continuous_kernelConj_apply _ continuous_const continuous_id
  have cr : IsOpenAndStable (cs κ.range) O₁ := ⟨sb'.1, by rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; exact sb'.2 e⟩
  obtain ⟨h, x, χ, u⟩ := uv p U.P r a _ hp pp fe inn hG O₁ sb'.1
  have : CompactSpace (up D U) := isCompact_iff_compactSpace.1 gm'.2.1.isCompact
  have : CompactSpace O₁ := isCompact_iff_compactSpace.1 (O₁.isClosed_of_isOpen sb'.1).isCompact
  let A := (restrictActionToStable (KernelConj U.A.N) sb'.2).comp (up D U).subtype
  let κ₀ := (KernelConj X.M).comp (U.A.f.toMonoidHom.comp (up D U).subtype)
  let B := restrictActionToStable κ₀ fun e => sb.2 _
  have cA : ∀ e, Continuous (A e) := fun e => (continuous_kernelConj_apply _ continuous_const continuous_subtype_val).subtype_mk _
  obtain ⟨x1, x2, -⟩ := fx p U.P r a _ hp pp fe inn hG O₁ h x χ cr u
  have cc := WithPiTopology.continuous_constantCoeff (σ := FreeGeneratorIndex h) ℤ_[p]
  have c1 : ∀ y, constantCoeff (χ y) = 1 := fun y => (x1 y).elim fun α o => sub_eq_zero.1 (by simpa using (congrArg constantCoeff o.2).symm)
  choose L L1 L2 using fun i => x2 _ constantCoeff cc (Pi.single i 1)
  obtain ⟨τ₀, t1, t2⟩ := i2_tau x L (fun i => ⟨(continuous_and_cocycle_of_mem_twistedCocycles₂ (L1 i)).1, fun u v => by simpa [c1] using (continuous_and_cocycle_of_mem_twistedCocycles₂ (L1 i)).2 u v, L2 i⟩) (fun l c d y => (x1 y).elim fun α o => by
    rw [o.1 _ _ cc l (Submodule.subset_span ⟨c, by simpa [c1] using d⟩)]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (by simpa [show ∀ j, L i (x j) = _ from congrFun (L2 i), Pi.single_apply] using (o.1 _ _ cc _ (L1 i)).symm)) A
    (fun y => (continuous_kernelConj_apply _ continuous_subtype_val continuous_const).subtype_mk _) cA
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (X.M.j.continuous.isClosedMap _ sb.1.isClosed_compl).isOpen_compl
    fun ⟨q, o, e⟩ => o (X.M.inj (e.trans (map_one _).symm) ▸ O.one_mem)
  obtain ⟨e, τ, s1, s2⟩ := ta p (up D U) (W.toOpenSubgroup.comap (U.A.f.toMonoidHom.comp (up D U).subtype) (U.A.f.continuous.comp continuous_subtype_val) ⊓
    W.toOpenSubgroup.comap (U.A.N.π.toMonoidHom.comp (up D U).subtype) (U.A.N.π.continuous.comp continuous_subtype_val)) _ (τ₀.comp (Subgroup.subtype _)) (t1.comp continuous_subtype_val)
  replace s2 : ∀ e ∈ τ.ker, (U.A.f e.1 ∈ W.toSubgroup ∧ U.A.N.π e.1 ∈ W.toSubgroup) ∧ τ₀ e = 1 := fun e m => (s2 m).elim fun d o => o.2 ▸ ⟨d.2, o.1⟩
  have cj : ∀ (q c : U.P), IsConj c (q⁻¹ * (c * q)) := fun q c => isConj_iff.2 ⟨q⁻¹, by group⟩
  let y : Fin (n + 1) × U.P ⧸ O₁ → O₁ := fun j => ⟨j.2.out⁻¹ * (cuspGeneratorAt U j.1 ^ O₁.index * j.2.out), (hasInfiniteOrderInHomology_of_isConj (k3 j.1) (cj _ _)).2.1⟩
  let φ := U.A.φ.toMonoidHom.subgroupComap O
  have od : ∀ (i : Fin n) q, HasInfiniteOrderInHomology p O (φ (y (i.castSucc, q))).1 ∧ φ (y (i.castSucc, q)) ≠ 1 := fun i q =>
    have := hasInfiniteOrderInHomology_of_isConj (k4 i) (((U.A.old i).pow _).trans (map_pow U.A.φ _ _ ▸ U.A.φ.toMonoidHom.map_isConj (cj q.out _)))
    ⟨this.1, fun o => this.2.2.1 (congrArg Subtype.val o)⟩
  have nw : ∀ j, φ (y j) = 1 ↔ j.1 = Fin.last n := fun ⟨i, q⟩ => i.lastCases (iff_of_true (Subtype.ext (show U.A.φ _ = 1 by simp [y, phi_last_cusp_generator_eq_one])) rfl) fun i => iff_of_false (od i q).2 (Fin.castSucc_ne_last i)
  let N : Subgroup (up D U) := ⟨⟨⟨{e | ∀ l : O₁ →* Multiplicative ℤ_[p], Continuous l → ∀ v, l (A e v) = l v}, fun {_ _} a b l c v => by rw [map_mul]; exact (a l c _).trans (b l c v)⟩, fun l _ v => by rw [map_one]; rfl⟩,
    fun {e} a l c v => (a l c _).symm.trans (by rw [map_inv]; exact congrArg l ((A e).apply_symm_apply v))⟩
  have cφ : Continuous φ := (U.A.φ.continuous.comp continuous_subtype_val).subtype_mk _
  have sφ : Function.Surjective φ := MonoidHom.subgroupComap_surjective_of_surjective _ _ U.A.onto
  have fB : ∀ e v, φ (A e v) = B e (φ v) := fun e v => Subtype.ext (phi_kernelConj_eq_kernelConj_phi U.A e.1 v.1)
  let Z : LayerPushforwardData p O₁ O N _ :=
    { φ := φ, a := A.comp N.subtype, b := B.comp N.subtype, M := τ.ker.subgroupOf N, y := y, γ := fun j => MulAut.conjNormal (U.A.φ j.2.out)⁻¹
      con := ⟨cφ, sφ, fun e => ⟨(continuous_kernelConj_apply _ continuous_const continuous_subtype_val).subtype_mk _, fB e⟩⟩
      sum := fun R _ l d => Eq.trans (Finset.sum_congr rfl fun j _ => (dif_pos (t := fun m => l ⟨_, m⟩) (y j).2).symm) (i2_sum U.A.N.S.one O₁ (fun _ => O₁.pow_index_mem _) (fun z => if m : z ∈ O₁ then l ⟨z, m⟩ else 0)
        fun s a t b => by rw [dif_pos a, dif_pos b, dif_pos (mul_mem a b), ← d]; rfl)
      per := fun e => by
        choose w hw using fun i => isConj_iff.1 (isConj_cuspGeneratorAt_action U gm e.1.2 n1 (fun i o => (hasInfiniteOrderInHomology_of_isConj (k4 i) (.refl _)).2.2.1 (by rw [o, one_pow])) i)
        let s : Fin (n + 1) × U.P ⧸ O₁ → Fin (n + 1) × U.P ⧸ O₁ := fun j => (j.1, QuotientGroup.mk ((w j.1)⁻¹ * κ e j.2.out))
        refine ⟨.ofBijective s (Finite.injective_iff_bijective.1 fun ⟨i, q⟩ ⟨i', q'⟩ o => ?_), fun j => ?_⟩
        · obtain ⟨rfl, o⟩ := Prod.mk.inj o
          have := sb'.2 e.1.1⁻¹ _ (QuotientGroup.eq.1 o)
          exact Prod.ext rfl (q.out_eq.symm.trans ((QuotientGroup.eq.2 (by simpa [κ, mul_assoc] using this)).trans q'.out_eq))
        · obtain ⟨z, o⟩ := QuotientGroup.mk_out_eq_mul O₁ ((w j.1)⁻¹ * κ e j.2.out)
          refine isConj_iff.2 ⟨z, Subtype.ext ?_⟩
          change z * ((s j).2.out⁻¹ * (cuspGeneratorAt U j.1 ^ _ * (s j).2.out)) * z.1⁻¹ = κ e (_ * (_ * _))
          rw [o, map_mul, map_mul, map_pow, show κ e _ = _ from (hw j.1).symm, conj_pow, map_inv]; group
      fix := fun e m ⟨i, q⟩ o => by
        obtain rfl := (nw _).1 o
        obtain ⟨w, w1, w2⟩ := i2_mv U gm e.1.2 q.out
        refine isConj_iff.2 ⟨⟨w, by_contra fun t => hW ?_ ⟨_, t, w1⟩⟩, Subtype.ext (w2 _).symm⟩
        rw [mul_assoc, mul_assoc, ← mul_assoc _⁻¹]
        exact mul_mem (s2 _ m).1.1 (W.isNormal'.conj_mem' _ (inv_mem (s2 _ m).1.2) _)
      des := fun θ m c z => cocycle_descends_of_surjective cφ sφ c fun v o => by
        obtain ⟨c, d⟩ := continuous_and_cocycle_of_mem_twistedCocycles₂ c
        have m1 : m 1 = 0 := by simpa using d 1 1
        refine (i2_ker U sb.1 ⟨⟨⟨{v | φ v = 1 ∧ m v = 0}, fun a b => ⟨by rw [map_mul, a.1, b.1, one_mul], by rw [d, a.2, b.2, mul_zero, add_zero]⟩⟩, map_one φ, m1⟩, fun {v} a => ⟨by rw [map_inv, a.1, inv_one], by simpa only [a.1, a.2, m1, mul_inv_cancel, MonoidHom.comp_apply, map_one, one_mul, zero_add] using (d v v⁻¹).symm⟩⟩
          ((isClosed_eq cφ continuous_const).inter (isClosed_eq c continuous_const)) (fun v i o => ⟨Subtype.ext o, ?_⟩) v (congrArg Subtype.val o)).2
        obtain ⟨q, i⟩ := isConj_iff.1 i
        obtain ⟨t, w⟩ := QuotientGroup.mk_out_eq_mul O₁ q⁻¹
        refine cocycle_eq_zero_of_conj_pow_eq_zero d (show θ (φ v) = 1 by rw [show φ v = 1 from Subtype.ext o, map_one]) O₁.index_ne_zero_of_finite t ((congrArg m (Subtype.ext ?_)).trans (z (_, QuotientGroup.mk q⁻¹) ((nw _).2 rfl)))
        change t.1⁻¹ * (v.1 ^ _ * t) = (Quotient.out _)⁻¹ * (_ * Quotient.out _)
        rw [w, ← i, conj_pow]; group; rfl
      push := fun s t => by
        obtain ⟨d, d1, d2, d3, d4⟩ := exists_push_fixing_characters_on_ker U gm sb sb' t
        obtain ⟨e, e1, e2, e3, e4⟩ := exists_push_fixing_characters_on_ker U gm sb sb' s
        have b1 : ∀ e : up D U, U.A.f e.1 = 1 → B e = 1 := fun e o => MulEquiv.ext fun v => Subtype.ext (show KernelConj X.M (U.A.f e.1) _ = _ by rw [o, map_one]; rfl)
        have sw : ∀ d e : up D U, U.A.f e.1 = 1 → ∀ l : O₁ →* Multiplicative ℤ_[p], (∀ v, U.A.φ v.1 = 1 → l (A d v) = l v) → ∀ v, l (A d (A e v)) = l (A d v) * l (A e v) * (l v)⁻¹ := fun d e o l q v => by
          have := q (v⁻¹ * A e v) (congrArg Subtype.val (show φ _ = 1 by rw [map_mul, fB, b1 e o, map_inv]; exact inv_mul_cancel _))
          simp only [map_mul, map_inv] at this
          rw [mul_assoc, mul_comm (l (A e v)), ← this, mul_inv_cancel_left]
        have f1 : U.A.f ⁅d, e⁆ = 1 := by rw [map_commutatorElement, d2, commutatorElement_one_left]
        refine ⟨⟨⁅(⟨d, d1⟩ : up D U), ⟨e, e1⟩⁆, fun l c v => ?_⟩, b1 _ f1, fun ⟨i, q⟩ o => ?_⟩
        · obtain ⟨v, rfl⟩ := (A (⟨e, e1⟩ * ⟨d, d1⟩)).surjective v
          rw [← MulAut.mul_apply, ← map_mul, show ∀ a b : up D U, ⁅a, b⁆ * (b * a) = a * b from fun a b => by group, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply,
            sw _ ⟨e, e1⟩ e2 l (d4 l c), sw _ ⟨d, d1⟩ d2 l (e4 l c), mul_comm (l (A ⟨d, d1⟩ v))]
        obtain rfl := (nw _).1 o
        obtain ⟨w, w1, w2⟩ := i2_mv U gm (⁅(⟨d, d1⟩ : up D U), (⟨e, e1⟩ : up D U)⁆).2 q.out
        have w3 : U.A.φ w = (MulAut.conjNormal (U.A.φ q.out)⁻¹ ⁅s, t⁆).1 := X.M.inj (w1.trans (by
          change U.A.f ⁅d, e⁆ * _ * (U.A.N.π ⁅d, e⁆)⁻¹ * _ = _
          simp [f1, d3, e3, commutatorElement_def, mul_assoc, d2]))
        exact ⟨⟨w, show U.A.φ w ∈ O from w3 ▸ Subtype.prop _⟩, Subtype.ext w3, Subtype.ext (w2 _)⟩
      dir := (exists_character_ne_one_on_finset y .univ fun j _ => (hasInfiniteOrderInHomology_of_isConj (k3 j.1) (cj _ _)).2.2.2 _).elim fun l o => ⟨l, l.continuous, fun j _ => o j (Finset.mem_univ j)⟩ }
  choose! α a1 a2 using k2
  let β : X.F → O := fun q => if m : q ∈ O then 1 else ⟨_, (hasInfiniteOrderInHomology_of_isConj (a2 q m) (.refl _)).2.1⟩
  obtain ⟨q₀, n0⟩ : ∃ q, q ∉ O := by_contra fun o => f2 (MonoidHom.ext fun q => ph f f1 (not_not.1 (not_exists.1 o q)))
  let ρ : (U.P ⧸ O₁) × (U.P ⧸ O₁) → X.F := fun j => U.A.φ (j.1.out⁻¹ * j.2.out)
  obtain ⟨ψ, ψ', p1, p2, p3, p4, p5⟩ := sg (up D U) κ₀ e τ ((Finset.univ.image fun j : Fin n × _ => φ (y (j.1.castSucc, j.2))) ∪ ((insert q₀ (Finset.univ.image ρ)).filter (· ∉ O)).image β) s1
    (continuous_kernelConj_apply _ (U.A.f.continuous.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd) (Set.ext fun k => ⟨fun ⟨d, m, o⟩ => (U.A.pt d).elim fun e t =>
      ⟨_, ⟨⟨e, show U.A.N.π e ∈ D from t.1.symm ▸ m⟩, rfl⟩, o ▸ congrArg (fun z => ⇑(KernelConj X.M z)) t.2.1⟩, by
        rintro ⟨_, ⟨e, rfl⟩, o⟩
        obtain ⟨a, -, t⟩ := i2_pt U gm e.2
        exact ⟨U.A.f e.1, eq_mul_inv_iff_mul_eq.1 t ▸ mul_mem (gm.2.2.1 _) e.2, o⟩⟩) fun z m => (Finset.mem_union.1 m).elim (fun m => (Finset.mem_image.1 m).elim fun j o => o.2 ▸ (od _ _).1) fun m =>
      (Finset.mem_image.1 m).elim fun q o => o.2 ▸ by rw [show β q = _ from dif_neg (Finset.mem_filter.1 o.1).2]; exact a2 q (Finset.mem_filter.1 o.1).2
  have ge : ∀ θ : O →* ℂ_[p], Continuous θ → (∀ z, θ z = 1 → ψ z = 1) → IsIrreducibleAlongCharacter p (cs (τ.ker.map κ₀)) O θ → Z.IsGeneralCharacter θ := fun θ c t w => by
    have nb : ∀ q ∈ insert q₀ (Finset.univ.image ρ), q ∉ O → θ (β q) ≠ 1 := fun q m o z => p3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_filter.2 ⟨m, o⟩))) (t _ z)
    refine ⟨c, fun o => nb q₀ (Finset.mem_insert_self ..) n0 (by rw [o]; rfl), w.1, fun S b z s => w.2 S b z ?_, fun ⟨i, q⟩ => ⟨i.lastCases (fun _ => (nw _).2 rfl) fun i o =>
      (p3 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, q)))) (t _ o)).elim, fun ⟨i', q'⟩ o o' z => Prod.ext (((nw _).1 o).trans ((nw _).1 o').symm) (by_contra fun m => ?_)⟩⟩
    · rintro k ⟨⟨_, ⟨_, ⟨e, m, rfl⟩, rfl⟩, o⟩, -⟩
      obtain rfl : k = B e := funext fun v => Subtype.ext (o v)
      exact s _ ⟨⟨e, t2 e (s2 e m).2⟩, m, rfl⟩
    have m' : ρ (q', q) ∉ O := fun o => m (q'.out_eq.symm.trans ((QuotientGroup.eq.2 o).trans q.out_eq))
    refine nb _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ρ (Finset.mem_univ _))) m' ?_
    let v := MulAut.conjNormal (U.A.φ q.out) (⟨_, a1 _ m'⟩ : O)
    rw [show β (ρ (q', q)) = Z.γ (i', q') v * (Z.γ (i, q) v)⁻¹ from (dif_neg m').trans (Subtype.ext (by simp [Z, v, ρ, mul_assoc])), map_mul, show θ (Z.γ (i', q') v) = _ from congrFun z v]
    exact (map_mul θ _ _).symm.trans ((congrArg θ (mul_inv_cancel _)).trans (map_one θ))
  have iv : ∀ z, ψ z * ψ' z = 1 := DFunLike.congr_fun p2
  rw [eG]
  refine (gi p U.P r a _ hp pp fe inn hG O₁ h x χ cr u).2 (ic p U.P r a _ hp pp fe inn hG O₁ h x χ cr u O N _ Z ψ ψ' (fun e => ⟨⟨_, ⟨_, ⟨e.1, rfl⟩, rfl⟩, fun _ => rfl⟩, e.2⟩) p2 (ge ψ p1 (fun _ => id) p4)
    (ge ψ' ((p1.comp continuous_inv).congr fun z => (map_inv ψ z).trans (inv_eq_of_mul_eq_one_right (iv z))) (fun z o => by simpa [o] using iv z) p5) ((rs _ (p1.comp cφ)).imp fun m => And.imp_right (Exists.imp fun v => And.imp_left fun i => Subtype.ext ?_)))
  exact isConj_one_right.1 (phi_last_cusp_generator_eq_one U.A 1 ▸ U.A.φ.toMonoidHom.map_isConj i)
end ProPGrothendieck.IR.LogKillsPowerClasses
