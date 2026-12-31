import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.ElementaryGroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.InvariantClassLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.TreeFunction

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology MulAction Multiplicative Subgroup AbsoluteGrothendieck.ProcyclicUniformWeights ProPGrothendieck.SO.V
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
abbrev gq {E : Type} [Group E] (N : Subgroup E) [n : N.Normal] (X : Type) [MulAction E X] : MulAction E (orbitRel.Quotient N X) where
  smul g := Quotient.map' (g • ·) (by rintro _ b ⟨⟨w, m⟩, rfl⟩; exact ⟨⟨_, n.conj_mem w m g⟩, by simp [mul_smul]⟩)
  one_smul := Quotient.ind' fun x => congrArg Quotient.mk'' (one_smul E x)
  mul_smul a b := Quotient.ind' fun x => congrArg Quotient.mk'' (mul_smul a b x)
theorem exists_action_on_level₃ {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] [Group E] (l : UnmarkedLevel p Q) (cr : IsOpenCharacteristicSubgroup l.O.toSubgroup) (κ' : E →* MulAut Q) (c : ∀ e, Continuous (κ' e)) :
    ∃ α : E →* MulAut l.Y.Q, (∀ d, Continuous (α d)) ∧ ∀ d (u v : l.O.toSubgroup), v.1 = κ' d u → α d (l.q u) = l.q v := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let κ : E →* Monoid.End l.O.toSubgroup := ⟨⟨fun d => ((κ' d).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun u => cr.2 _ (c d) _ u.2, MonoidHom.ext fun u => Subtype.ext (DFunLike.congr_fun (map_one κ') u.1)⟩, fun a b => MonoidHom.ext fun u => Subtype.ext (DFunLike.congr_fun (map_mul κ' a b) u.1)⟩
  have kc : ∀ d, Continuous (κ d) := fun d => ((c d).comp continuous_subtype_val).subtype_mk _
  have : ∀ d, ∃ e : l.Y.Q →* l.Y.Q, ∀ u, e (l.q u) = l.q (κ d u) := fun d =>
    ⟨l.q.liftOfSurjective l.sur ⟨l.q.comp (κ d), fun u h => l.ker.ge (klA (κ d) (kc d) (by
      rintro y ⟨_, rfl, m⟩
      exact ⟨_, rfl, show κ' d y.1 = 1 by rw [show y.1 = 1 from m, map_one]⟩) (l.ker.le h))⟩, l.q.liftOfRightInverse_comp_apply _ _ _⟩
  choose e he using this
  have m : ∀ a b y, e (a * b) y = e a (e b y) := fun a b => l.sur.forall.2 fun u => by rw [he, he, he, map_mul]; rfl
  have o : ∀ y, e 1 y = y := l.sur.forall.2 fun u => by rw [he, map_one]; rfl
  refine ⟨.mk' (fun d => ⟨⟨e d, e d⁻¹, fun y => by rw [← m, inv_mul_cancel, o], fun y => by rw [← m, mul_inv_cancel, o]⟩, map_mul (e d)⟩) fun a b => MulEquiv.ext (m a b),
    fun d => (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((l.con.comp (kc d)).congr fun u => (he d u).symm), fun d u v h => (he d u).trans (congrArg _ (Subtype.ext h.symm))⟩
set_option maxHeartbeats 800000 in
theorem deepGraphsGiveFiniteOrbit_of (lu : LevelsCofinal₂) : DeepGraphsGiveFiniteOrbit := by
  intro p hp P Q E _ _ _ _ _ _ j p2 pP rf cj i n l₀ c₀ H ng
  replace lu : ∀ U : OpenSubgroup Q, hasSurfaceQuotient p U.toSubgroup := fun U => (lu p P Q E j p2 pP rf cj i n U).1
  have := profinite_t2Space (B := E)
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr (MonoidHom.ofInjective i).symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val ((MonoidHom.ofInjective i).apply_symm_apply (MulAut.conjNormal e (MonoidHom.ofInjective i q)))⟩
  have kc : ∀ e, Continuous (κ e) := fun e => (cj.isClosedEmbedding i).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have kd : ∀ q, Continuous (κ · q) := fun e => (cj.isClosedEmbedding i).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have kj : ∀ q z, κ (j q) z = q * z * q⁻¹ := fun q z => i (by simp [hκ])
  have oW := wf_o l₀.O.isOpen (lu l₀.O.toOpenSubgroup)
  have kW := fun e => map_mem_of_continuous_of_mapsTo (p := p) (κ e) (kc e) (c₀.2 _ (kc e))
  have mW := @wf_m p _ _ _ _ l₀.O.toSubgroup
  have WO : wF p l₀.O.toSubgroup ≤ l₀.O.toSubgroup := map_subtype_le _
  generalize wF p l₀.O.toSubgroup = W at oW kW mW WO
  have qW : hasSurfaceQuotient p W := lu ⟨W, oW⟩
  have o1 := wf_o oW qW
  have := profinite_of_isClosed₃ (isClosed_of_isOpen W oW)
  have := profinite_of_isClosed₃ l₀.O.isClosed
  let E₁ : Subgroup E :=
    { carrier := {e | ∀ (χ : continuousModPCharacter p W) (w : W), χ.1 ⟨_, kW e w w.2⟩ = χ.1 w}
      mul_mem' := fun {a b} u v χ w => ((congrArg χ.1 (Subtype.ext (by simp))).trans (u χ ⟨_, kW b w w.2⟩)).trans (v χ w)
      one_mem' := fun χ w => congrArg χ.1 (Subtype.ext (by simp))
      inv_mem' := fun {a} u χ w => (u χ ⟨_, kW a⁻¹ w w.2⟩).symm.trans (congrArg χ.1 (Subtype.ext (by simp))) }
  have oE : IsOpen (E₁ : Set E) := by
    obtain ⟨g, a, b, -, -, k⟩ := two_le_genus_and_existsUnique_character qW
    have := finite_characters₂ qW
    have t : ∀ w : W, ∀ᶠ e in 𝓝 1, ∀ χ : continuousModPCharacter p W, χ.1 ⟨_, kW e w w.2⟩ = χ.1 w := fun w => eventually_all.2 fun χ => ((isOpen_discrete {χ.1 w}).preimage (χ.2.comp ((kd w).subtype_mk fun e => kW e w w.2))).mem_nhds (one_mem E₁ χ w)
    exact isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((eventually_all.2 fun i => t (a i)).and (eventually_all.2 fun i => t (b i))) fun e m χ => DFunLike.congr_fun (congrArg Subtype.val ((k _ _).unique
      (y₁ := ⟨χ.1.comp (((κ e).toMonoidHom.comp W.subtype).codRestrict W fun w => kW e w w.2), χ.2.comp (((kc e).comp continuous_subtype_val).subtype_mk _)⟩) ⟨funext fun i => m.1 i χ, funext fun i => m.2 i χ⟩ ⟨rfl, rfl⟩)))
  refine (exists_invariant_class_limit (p := p) (fun e : E₁ => κ e) (fun e => kc e) ((isClosed_of_isOpen W oW).sdiff o1) fun N => ?_).elim fun s ⟨a, b, c⟩ => (ng s (fun e => a.2 (e ▸ one_mem _)) b ⟨E₁, oE⟩).elim fun e ⟨u, _, v⟩ => (c ⟨e, u⟩).elim fun q r => v q ⟨_, r, hκ e s⟩
  obtain ⟨l, le, cr, k, G, -, hG, hR, pe, nv⟩ := H (N.toOpenSubgroup ⊓ ⟨_, o1⟩)
  have lW : l.O.toSubgroup ≤ W := fun u m => map_subtype_le _ (le m).2
  have := profinite_of_isClosed₃ l.O.isClosed
  have nO := l.O.isNormal'
  obtain ⟨α, αc, hα⟩ := exists_action_on_level₃ l cr κ kc
  obtain ⟨V, X, _, _, o, t, T, sv, sx⟩ := exists_tree_with_cyclic_edge_stabilizers (j.comp l.O.toSubgroup.subtype) l.q l.con l.sur α αc (fun u => l.sur.forall.2 fun w => (hα _ w (u * w * u⁻¹) (kj u w).symm).trans (by simp)) G hG hR
    fun e => pe e _ fun u v r => (hα e u v (i (r.trans (hκ ..).symm))).symm
  have mv := @exists_tree_function_cocycle p _ _ _ _ _ _ _ _ _ W _ _ _ _ T _ _ _ (inclusion lW) (j.comp W.subtype) (fun _ => rfl) (l.O.isOpen.isOpenMap_subtype_val.subtype_mk _)
    fun w => ⟨fun u => ⟨_, nO.conj_mem _ u.2 w.1⟩, ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _, fun u => Subtype.ext (inv_mul_cancel_right _ _).symm⟩
  have : (W.map j).Normal := ⟨by rintro _ ⟨w, m, rfl⟩ e; exact ⟨_, kW e w m, hκ e w⟩⟩
  let _ := gq (W.map j) V
  let _ := gq (W.map j) X
  have eq : ∀ {Z : Type} [MulAction E Z] {x y : Z}, (Quotient.mk'' x : orbitRel.Quotient (W.map j) Z) = Quotient.mk'' y ↔ ∃ w : W, j w • y = x := Quotient.eq''.trans ⟨fun ⟨⟨_, w, m, r⟩, e⟩ => ⟨⟨w, m⟩, r ▸ e⟩, fun ⟨w, e⟩ => ⟨⟨_, w, w.2, rfl⟩, e⟩⟩
  have fi : ∀ (Z : Type) [MulAction E Z], (∃ s : Set Z, s.Finite ∧ ∀ x, ∃ u, ∃ y ∈ s, x = (j.comp l.O.toSubgroup.subtype) u • y) → Finite (orbitRel.Quotient (W.map j) Z) := fun Z _ ⟨s, a, b⟩ =>
    Set.finite_univ_iff.1 ((a.image Quotient.mk'').subset (Quotient.ind' fun x _ => (b x).elim fun u ⟨y, c, d⟩ => ⟨y, c, (eq.2 ⟨inclusion lW u, d.symm⟩).symm⟩))
  let _ : DecidableEq (orbitRel.Quotient (W.map j) X) := fun _ _ => Classical.propDecidable _
  have := @Fintype.ofFinite _ (fi V T.2.1)
  have := @Fintype.ofFinite _ (fi X T.2.2.1)
  obtain ⟨v₀⟩ := T.1
  have : Nonempty (orbitRel.Quotient (W.map j) V) := ⟨Quotient.mk'' v₀⟩
  let D : (X →[E] V) → orbitRel.Quotient (W.map j) X →[E] orbitRel.Quotient (W.map j) V := fun f => ⟨Quotient.map' f (by rintro _ b ⟨w, rfl⟩; exact ⟨w, (map_smul f w.1 b).symm⟩), fun g => Quotient.ind' fun x => congrArg Quotient.mk'' (map_smul f g x)⟩
  have con : ∀ f, gD p (D o) (D t) f = 0 → ∀ v w, f v = f w := fun f z => Quotient.ind₂' (T.2.2.2.1 (fun v => f (Quotient.mk'' v)) (fun x => (funext fun u => congrArg f (eq.2 ⟨inclusion lW u, rfl⟩) :).symm ▸ .const (f (Quotient.mk'' x))) (funext fun x => sub_eq_zero.1 (congrFun z (Quotient.mk'' x))))
  have ds : ∀ (f : V → ZMod p) h, (∀ (w : W) v, f (j w • v) = f v) → (∀ x, f (t x) - f (o x) = h (Quotient.mk'' x)) → h ∈ (gD p (D o) (D t)).range := fun f h a b =>
    ⟨Quotient.lift f (by rintro _ v ⟨⟨_, w, m, rfl⟩, rfl⟩; exact a ⟨w, m⟩ v), funext (Quotient.ind' b)⟩
  have ch : ∀ h : orbitRel.Quotient (W.map j) X → ZMod p, ∃ (f : V → ZMod p) (χ : continuousModPCharacter p W), locallyConstantAlongOrbits (j.comp l.O.toSubgroup.subtype) f ∧ (∀ x, f (t x) - f (o x) = h (Quotient.mk'' x)) ∧ ∀ (w : W) v, f (j w • v) = f v + (χ.1 w).toAdd := fun h => by
    obtain ⟨f, y, a, b, c, d⟩ := mv (k := fun x => h (Quotient.mk'' x)) (f := 0) (fun _ => .const 0) 0 (fun _ => rfl) fun w x => by simpa using congrArg h (eq.2 ⟨w, rfl⟩)
    replace d : ∀ (w : W) v, f (j w • v) = f v + y w := by simpa using d
    exact ⟨f, ⟨.mk' (fun w => ofAdd (y w)) fun g k => add_left_cancel (a := f v₀) ((d _ _).symm.trans (by rw [Subgroup.coe_mul, map_mul, mul_smul, d, d, add_assoc, add_comm (y k)]; rfl)), continuous_of_isOpen_ker (isOpen_of_mem_nhds _ (g := 1) c)⟩, a, congrFun b, d⟩
  have cy := fun x (U : Subgroup Q) => exists_cyclic_sylow_at_level lu l (U ⊓ (stabilizer E x).comap j) fun u m => ((sx x).choose_spec u).1 m.2
  have pw : ∀ (Z : Type) [MulAction E Z], ∀ a ∈ l₀.O.toSubgroup, ∀ x : Z, (Quotient.mk'' (j a ^ p • x) : orbitRel.Quotient (W.map j) Z) = Quotient.mk'' x := fun Z _ a m x =>
    eq.2 ⟨⟨_, (mW (u := ⟨a, m⟩ ^ p)).2 fun χ => (map_pow ..).trans (multiplicative_zmod_pow_prime₂ _)⟩, congrArg (· • x) (map_pow j a p)⟩
  obtain ⟨x, n0, rk⟩ := edge_not_mem_range_of_elementary con p2 (l₀.O.toSubgroup.map j) (by rintro _ ⟨a, m, rfl⟩; exact ⟨Quotient.ind' (pw V a m), Quotient.ind' (pw X a m)⟩) (Quotient.ind' fun v => by_contra fun z => by
      obtain ⟨r, w, h⟩ := sv v
      have : MeasureValuedCocycles.Pf l₀.Y.Q := {}
      let S := (stabilizer E (j w.1⁻¹ • v)).comap (j.comp l₀.O.toSubgroup.subtype)
      have de : Dense (S.map l₀.q : Set l₀.Y.Q) := by_contra fun d => by
        obtain ⟨χ, c, u, k⟩ := exists_character_of_not_dense (C.proP_surfaceGroup l₀.Y) d
        obtain ⟨a, e⟩ := (u.comp l₀.sur) (ofAdd 1)
        obtain ⟨b, f⟩ := eq.1 (not_not.1 fun q => z ⟨_, ⟨a, a.2, rfl⟩, q⟩)
        have := k ⟨(inclusion (lW.trans WO) w)⁻¹ * ((inclusion WO b)⁻¹ * a) * inclusion (lW.trans WO) w, show j (w.1⁻¹ * (b.1⁻¹ * a) * w) • _ = _ by simp [mul_smul, ← f], rfl⟩
        simp [show χ (l₀.q a) = _ from e, show χ (l₀.q (inclusion WO b)) = 1 from mW.1 b.2 ⟨χ.comp l₀.q, c.comp l₀.con⟩] at this
      let K := ((G.D r).comap l.q).map (l₀.q.comp (inclusion (lW.trans WO)))
      have cK : IsClosed (K : Set l₀.Y.Q) := (((hG.1.1 r).1.preimage l.con).isCompact.image (l₀.con.comp (continuous_inclusion (lW.trans WO)))).isClosed
      have : (l.O.toSubgroup.comap (l₀.O.toSubgroup.subtype.comp S.subtype)).FiniteIndex := ⟨by rw [index_comap]; exact (@instFiniteIndex_subgroupOf _ _ _ _ (finiteIndex_of_isOpen_subgroup l.O.isOpen)).1⟩
      have : Finite (l₀.Y.Q ⧸ K) := .of_surjective (fun c : S ⧸ l.O.toSubgroup.comap (l₀.O.toSubgroup.subtype.comp S.subtype) => (l₀.q c.out : l₀.Y.Q ⧸ K)) (QuotientGroup.mk_surjective.forall.2 fun y => by
        simpa only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, ← QuotientGroup.eq] using closure_minimal (by
          rintro _ ⟨s, m, rfl⟩
          have q := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := l.O.toSubgroup.comap (l₀.O.toSubgroup.subtype.comp S.subtype)) (⟨s, m⟩ : S))
          refine Set.mem_iUnion.2 ⟨(⟨s, m⟩ : S), ⟨_, q⟩, ?_, (map_mul l₀.q _ s).trans (congrArg (· * l₀.q s) (map_inv l₀.q _))⟩
          generalize (Quotient.out _ : S)⁻¹ * ⟨s, m⟩ = g at q
          simpa [mul_assoc] using h (w * ⟨_, q⟩ * w⁻¹) (show j (w * g.1.1 * w.1⁻¹) • v = v by rw [map_mul, map_mul, mul_smul, mul_smul, show j g.1.1 • _ = _ from g.2, map_inv, smul_inv_smul]))
          (isClosed_iUnion_of_finite fun c : S ⧸ l.O.toSubgroup.comap (l₀.O.toSubgroup.subtype.comp S.subtype) => cK.preimage (continuous_const_mul (l₀.q c.out)⁻¹)) (de y))
      have := K.finiteIndex_of_finite_quotient
      exact nv r (by convert isOpen_of_isClosed_of_finiteIndex K cK using 1; exact Set.ext fun y => ⟨fun ⟨u, ⟨u', a, b⟩, c⟩ => ⟨u', b, (congrArg l₀.q (Subtype.ext a)).trans c⟩, fun ⟨u, a, b⟩ => ⟨_, ⟨u, rfl, a⟩, b⟩⟩))
    (Quotient.ind' fun x => by
      obtain ⟨s, m, -, -, h⟩ := cy x l₀.O.toSubgroup
      obtain ⟨χ, a, b⟩ := exists_two_independent_characters_eq_one (lu l₀.O.toOpenSubgroup) ⟨s, m.1⟩
      let ε := l₀.O.toSubgroup.equivMapOfInjective j i
      refine ⟨fun r => (χ r).1.comp ε.symm.toMonoidHom, a.map' (LinearMap.funLeft _ _ ε.symm) (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ ε.symm.surjective)), fun r => ε.surjective.forall.2 fun u z => ?_⟩
      obtain ⟨w, f⟩ := eq.1 z
      have := h _ inf_le_left (χ r).1 (fun y q => q.elim (fun q => mW.1 (lW q) _) fun q => (congrArg _ (Subtype.ext q)).trans (b r)) ((inclusion WO w)⁻¹ * u) ⟨Subtype.property _, show j (w.1⁻¹ * u) • x = x by rw [map_mul, mul_smul, map_inv, inv_smul_eq_iff]; exact f.symm⟩
      simpa [show (χ r).1 (inclusion WO w) = 1 from mW.1 w.2 _] using this)
  induction x using Quotient.ind' with | _ x => ?_
  obtain ⟨s, m, a, b, c⟩ := cy x W
  refine ⟨s, ⟨m.1, fun q => ?_⟩, a.imp fun _ r => (le r).1, fun e => ?_⟩
  · obtain ⟨f, χ, f1, f2, f3⟩ := ch (Pi.single (Quotient.mk'' x) 1)
    refine n0 (ds f _ (fun w v => (f3 w v).trans (add_eq_left.2 (DFunLike.congr_fun (eq_one_of_forall_product_coboundary qW χ fun ψ => ?_) w))) f2)
    clear w v
    have z : ∀ w w' : W, j w • x = j w' • x → ψ.1 w' = ψ.1 w := fun w w' r => by
      simpa [inv_mul_eq_one] using c W inf_le_left ψ.1 (fun y q' => wf_m.1 (q'.elim (fun r => (le r).2) (· ▸ q)) ψ) (w'⁻¹ * w) ⟨Subtype.property _, show j (w'.1⁻¹ * w) • x = x by rw [map_mul, mul_smul, r, map_inv, inv_smul_smul]⟩
    obtain ⟨F, y, -, -, y0, y1⟩ := mv (k := fun y => if r : ∃ w : W, j w • x = y then (ψ.1 r.choose).toAdd else 0) f1 (fun w => (ψ.1 w).toAdd) (fun u => wf_m.1 (le u.2).2 ψ) fun w y => by
      rw [f2, Pi.single_apply]
      simp only [eq]
      by_cases r : ∃ w : W, j w • x = y
      · have r' : j (w * r.choose).1 • x = (j.comp W.subtype) w • y := by rw [Subgroup.coe_mul, map_mul, mul_smul, r.choose_spec]; rfl
        rw [dif_pos r, if_pos r, dif_pos ⟨_, r'⟩, z _ _ (r'.trans (Exists.choose_spec (⟨_, r'⟩ : ∃ g : W, j g • x = _)).symm), map_mul, toAdd_mul, mul_one, add_comm]
      · rw [dif_neg r, if_neg r, dif_neg fun ⟨g, e⟩ => r ⟨w⁻¹ * g, by rw [Subgroup.coe_mul, map_mul, mul_smul, e]; simp⟩]; simp
    refine ⟨y, y0, fun g k => ?_⟩
    have := y1 (g * k) v₀
    rw [map_mul, mul_smul, y1, y1, show f ((j.comp W.subtype) k • v₀) = _ from f3 k v₀, map_mul, toAdd_mul] at this
    linear_combination -this
  obtain ⟨w, r⟩ := eq.1 (smul_edge_eq_of_ne_top con p2 (g := e.1) n0 (fun y => by
    obtain ⟨f, χ, -, f2, f3⟩ := ch (Pi.single y 1)
    refine ds (fun v => f v - f (e.1⁻¹ • v)) _ (fun w v => ?_) fun z => ?_
    · beta_reduce
      rw [show e.1⁻¹ • j w • v = j (κ e.1⁻¹ w) • e.1⁻¹ • v by rw [hκ, inv_inv, mul_smul, mul_smul, smul_inv_smul], f3, f3 ⟨_, kW _ w w.2⟩, inv_mem e.2 χ w]; ring
    · rw [sub_sub_sub_comm, ← map_smul, ← map_smul, f2, f2]
      simp only [Pi.sub_apply, Pi.single_apply, ← inv_smul_eq_iff (g := e.1)]; rfl) rk)
  replace r : ((j w)⁻¹ * e.1) • x = x := by rw [mul_smul, inv_smul_eq_iff]; exact r.symm
  obtain ⟨q, -, i, u⟩ := b (κ ((j w)⁻¹ * e) s) ⟨kW _ _ m.1, show j _ • x = x by
    rw [hκ, mul_smul, mul_smul _ (j s), inv_smul_eq_iff.2 r.symm, show j s • x = x from m.2, r]⟩ (a.imp fun n v => map_pow (κ _) s _ ▸ cr.2 _ (kc _) _ v)
  refine ⟨w * q, i, ?_⟩
  rw [map_mul, ← map_inv, MulAut.mul_apply, kj] at u
  exact Set.mem_of_eq_of_mem (by group) (N.isNormal'.conj_mem _ (le u).1 w)
end ProPGrothendieck.SO.W
