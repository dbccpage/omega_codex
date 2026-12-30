import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (Up differenceDegreeBelow toZMod_eq_zero_iff_norm_lt_one isLocallyConstant_toZMod₃)
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem isLocallyConstant_Dl_append_singleton {h : Q → ZMod p} (c : IsLocallyConstant h) (l : List Q) (y) : IsLocallyConstant fun q => IteratedDifference₂ (l ++ [q]) h y := by
  induction l generalizing y with
  | nil => exact (c.comp_continuous (continuous_id.mul continuous_const)).sub (.const _)
  | cons x l ih => exact (ih _).sub (ih _)
variable (p) in
def fixesHomsModP (κ : Q → Q) : Prop := ∀ ψ : Q → ZMod p, IsLocallyConstant ψ → (∀ a b, ψ (a * b) = ψ a + ψ b) → ∀ q, ψ (κ q) = ψ q
theorem differenceDegreeBelow_comp_sub_of_fixes_homs (κ : MulAut Q) (hκ : fixesHomsModP p κ) (k : ℕ) : ∀ h : Q → ZMod p, IsLocallyConstant h → differenceDegreeBelow (k + 1) h → differenceDegreeBelow k (h ∘ κ - h) := by
  induction k with
  | zero =>
    intro h _ K l n
    obtain rfl := List.length_eq_zero_iff.1 n
    funext y
    simpa [IteratedDifference₂] using congrFun (K [κ y * y⁻¹] rfl) y
  | succ k ih =>
    intro h c K l n
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at n)
    have n' : l.length = k := by simpa using n
    have E : IteratedDifference₂ [x] (h ∘ κ - h) = (IteratedDifference₂ [κ x] h ∘ κ - IteratedDifference₂ [κ x] h) + (IteratedDifference₂ [κ x] h - IteratedDifference₂ [x] h) := funext fun y => by
      simp only [IteratedDifference₂, Pi.sub_apply, Pi.add_apply, Function.comp, map_mul]; ring
    rw [SurfaceGroupOuterActions.B.dl_append, E, SurfaceGroupOuterActions.B.iteratedDifference_add₄, ih (IteratedDifference₂ [κ x] h) ((c.comp_continuous (continuous_const.mul continuous_id)).sub c) (fun m a => by rw [← SurfaceGroupOuterActions.B.dl_append]; exact K _ (by simp [a])) l n',
      zero_add, SurfaceGroupOuterActions.B.iteratedDifference_sub₅, ← SurfaceGroupOuterActions.B.dl_append, ← SurfaceGroupOuterActions.B.dl_append, sub_eq_zero]
    refine funext fun y => hκ _ (isLocallyConstant_Dl_append_singleton c l y) (fun a b => ?_) x
    have : IteratedDifference₂ [a * b] h = IteratedDifference₂ [b, a] h + (IteratedDifference₂ [a] h + IteratedDifference₂ [b] h) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
    rw [SurfaceGroupOuterActions.B.dl_append, this, SurfaceGroupOuterActions.B.iteratedDifference_add₄, SurfaceGroupOuterActions.B.iteratedDifference_add₄, ← SurfaceGroupOuterActions.B.dl_append, ← SurfaceGroupOuterActions.B.dl_append, ← SurfaceGroupOuterActions.B.dl_append, K _ (by simp [n']), zero_add, Pi.add_apply]
theorem additiveBound_up {N : Subgroup Q} [N.Normal] {L : ℕ} (ly : ∀ f : Q → ZMod p, (∀ y, ∀ q ∈ N, f (y * q) = f y) → differenceDegreeBelow L f) {Γ ι : Type} [Fintype ι] [DecidableEq ι] (κ : Γ → MulAut Q)
    (ck : ∀ s, Continuous (κ s) ∧ fixesHomsModP p (κ s)) {ρ : Γ → Matrix ι ι ℚ_[p]} {φ : ι → Q → ℤ_[p]} {x x' : ι → Q} (cφ : ∀ i, Continuous (φ i))
    (tf : ∀ i s q, (φ i (κ s q) : ℚ_[p]) = ∑ k, ρ s k i * φ k q) (w : ∀ i, ∀ n ∈ N, ∀ y, φ i (n * y) = φ i n + φ i y)
    (hx : ∀ i j, (φ i (x j) - φ i (x' j) : ℚ_[p]) = if j = i then 1 else 0) : Up ρ (L + 1) := by
  have ev : ∀ {f : Q → ℤ_[p]} {a : ι → ℚ_[p]}, (∀ q, (f q : ℚ_[p]) = ∑ k, a k * φ k q) → ∀ i, ‖a i‖ = ‖f (x i) - f (x' i)‖ := fun {f a} v i => by
    rw [PadicInt.norm_def, PadicInt.coe_sub, v, v, ← Finset.sum_sub_distrib]
    simp [← mul_sub, hx]
  refine ⟨fun s i j => (ev (f := φ j ∘ κ s) (tf j s) i).trans_le (PadicInt.norm_le_one _), fun l n i j => ?_⟩
  have key (l : List Γ) : ∀ k, l.length + k = L + 1 → ∃ f : Q → ℤ_[p], Continuous f ∧ (∀ q, (f q : ℚ_[p]) = ∑ i, (l.map fun s => ρ s - 1).prod i j * φ i q) ∧
      ∀ m : List Q, m.length = k → IteratedDifference₂ m (toZMod ∘ f) = 0 := by
    induction l with
    | nil =>
      intro k n
      refine ⟨φ j, cφ j, fun q => by simp [Matrix.one_apply], fun m a => ?_⟩
      obtain _ | ⟨u, m⟩ := m
      · simp at a n; omega
      funext y
      have := ly ((fun v => (toZMod ∘ φ j) (v * (y⁻¹ * u * y))) - toZMod ∘ φ j) (fun v q a => by
        simp only [Pi.sub_apply, Function.comp]
        rw [show v * q = v * q * v⁻¹ * v by simp, mul_assoc _ v, w j _ (Subgroup.Normal.conj_mem ‹_› q a v), w j _ (Subgroup.Normal.conj_mem ‹_› q a v), map_add, map_add]
        ring) m (by simp at a n; omega)
      rw [SurfaceGroupOuterActions.B.iteratedDifference_sub₅, SurfaceGroupOuterActions.B.iteratedDifference_mul_right₃] at this
      simpa [IteratedDifference₂, mul_assoc] using congrFun this y
    | cons s l ih =>
      intro k n
      obtain ⟨f, c, v, K⟩ := ih (k + 1) (by simp at n; omega)
      refine ⟨f ∘ κ s - f, (c.comp (ck s).1).sub c, fun q => ?_, fun m a => ?_⟩
      · rw [List.map_cons, List.prod_cons, sub_mul, one_mul]
        simp only [Pi.sub_apply, Function.comp, PadicInt.coe_sub, v, tf, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_left_comm]
      · rw [← differenceDegreeBelow_comp_sub_of_fixes_homs (κ s) (ck s).2 k _ (isLocallyConstant_toZMod₃.comp_continuous c) K m a]
        congr 1
        exact funext fun y => map_sub _ _ _
  obtain ⟨f, -, v, K⟩ := key l 0 n
  have z : ∀ q, toZMod (f q) = 0 := congrFun (K [] rfl)
  rw [ev v i, ← toZMod_eq_zero_iff_norm_lt_one, map_sub, z, z, sub_zero]
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem map_mul_eq_add_quotient_out {A : Type} [AddCommGroup A] {N : Subgroup Q} [N.Normal] {f : Q → A} (h : ∀ n ∈ N, ∀ y, f (n * y) = f n + f y) (x y : Q) :
    f (x * y) = f x + (f ((x : Q ⧸ N).out * y) - f (x : Q ⧸ N).out) := by
  obtain ⟨n, m, e⟩ : ∃ n ∈ N, (x : Q ⧸ N).out = n * x := ⟨_, QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (x : Q ⧸ N)), (div_mul_cancel _ _).symm⟩
  rw [e, mul_assoc, h n m, h n m]; abel
end
variable (Y : InertiaTripod p)
theorem locallyConstant_hom_ext_two_generators {D : Type} [Group D] {t t' : Y.T →* D} (a : IsLocallyConstant t) (b : IsLocallyConstant t') (h : ∀ i : Fin 2, t (Y.x i.castSucc) = t' (Y.x i.castSucc)) (y) : t y = t' y :=
  tr_ind Y (C := {y | t y = t' y}) ⟨(a.prodMk b) {z | z.1 = z.2}ᶜ⟩ (by simp) (fun i y => by simp only [Set.mem_ofPred_eq, map_mul, h, mul_left_inj]) y
theorem finite_locallyConstant_homs (D : Type) [Group D] [Finite D] : Finite {t : Y.T →* D // IsLocallyConstant t} :=
  .of_injective (fun t (i : Fin 2) => t.1 (Y.x i.castSucc)) fun a b e => Subtype.ext (MonoidHom.ext (locallyConstant_hom_ext_two_generators Y a.2 b.2 (congrFun e)))
theorem continuous_tau_action (e : Y.H) : Continuous (Y.τ e) := Y.ct.1.comp (Continuous.prodMk_right e)
theorem exists_open_fixesHomsModP : ∃ H ≤ Y.H, IsOpen (H : Set (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)) ∧ ∀ e : Y.H, e.1 ∈ H → fixesHomsModP p (Y.τ e) := by
  let H : Subgroup Y.H := ⟨⟨⟨{e | fixesHomsModP p (Y.τ e)}, fun a b ψ c h q => by rw [map_mul, MulAut.mul_apply, a ψ c h, b ψ c h]⟩, fun ψ c h q => by simp⟩,
    fun {e} a ψ c h q => by rw [← a ψ c h, map_inv, MulAut.apply_inv_self]⟩
  have := finite_locallyConstant_homs Y (Multiplicative (ZMod p))
  refine ⟨H.map Y.H.subtype, Subgroup.map_subtype_le _, Y.op.isOpenMap_subtype_val _ (H.isOpen_of_mem_nhds (g := 1) ?_), fun e ⟨e', m, o⟩ => Subtype.ext o ▸ m⟩
  filter_upwards [eventually_all.2 fun t : {t : Y.T →* Multiplicative (ZMod p) // IsLocallyConstant t} => eventually_all.2 fun i : Fin 2 =>
    (t.2.comp_continuous (Y.ct.1.comp (Continuous.prodMk_left (Y.x i.castSucc)))).eventually_eq 1] with e o ψ c h
  let t : Y.T →* Multiplicative (ZMod p) := .mk' (fun y => ofAdd (ψ y)) h
  exact locallyConstant_hom_ext_two_generators Y (t := t.comp (Y.τ e).toMonoidHom) (t' := t) (c.comp_continuous (continuous_tau_action Y e)) c fun i => by simpa using o ⟨t, c⟩ i
theorem exists_open_le_stable_continuous_mulAut (V : OpenSubgroup Y.T) : ∃ O ≤ V.toSubgroup, IsOpen (O : Set Y.T) ∧ ∀ κ : MulAut Y.T, Continuous κ → ∀ y ∈ O, κ y ∈ O := by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one V.isOpen V.one_mem
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : DiscreteTopology (Y.T ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  have := finite_locallyConstant_homs Y (Y.T ⧸ U.toSubgroup)
  refine ⟨⨅ t : {t : Y.T →* Y.T ⧸ U.toSubgroup // IsLocallyConstant t}, t.1.ker, fun y m => hU ((QuotientGroup.eq_one_iff y).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)), ?_,
    fun κ c y m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun t => t.2.isOpen_fiber 1
theorem exists_abelian_tower_differenceDegreeBelow (V : OpenSubgroup Y.T) : ∃ c, ∀ n, ∃ N : OpenNormalSubgroup Y.T, (N : Set Y.T) ⊆ AbsoluteGrothendieck.SecondMomentDistributions.NN p n V.toSubgroup ∧ (∀ e, ∀ y ∈ N, Y.τ e y ∈ N) ∧
    ∀ f : Y.T → ZMod p, (∀ y, ∀ q ∈ N.toSubgroup, f (y * q) = f y) → differenceDegreeBelow (c * p ^ n) f := by
  obtain ⟨O, le, o, cr⟩ := exists_open_le_stable_continuous_mulAut Y V
  have cj : ∀ g : Y.T, Continuous (MulAut.conj g) := fun g => show Continuous fun v => g * v * g⁻¹ by fun_prop
  have : O.Normal := ⟨fun u hu g => cr _ (cj g) u hu⟩
  obtain ⟨r, hr⟩ := Y.S.pro ⟨O, o⟩
  have := O.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Y.T ⧸ O)
  have : DiscreteTopology (Y.T ⧸ O) := QuotientGroup.discreteTopology o
  obtain ⟨c, hc⟩ := SurfaceGroupOuterActions.C.exists_iteratedDifference_eq_zero_of_isPGroup p (Y.T ⧸ O) (.of_card hr)
  refine ⟨c * (3 * (Fintype.card (Fin 2 × Y.T ⧸ O) + 1)), fun n => ?_⟩
  let M : AddSubgroup (Y.T → ZMod (p ^ n)) :=
    { carrier := {f | IsLocallyConstant f ∧ ∀ u ∈ O, ∀ y, f (u * y) = f u + f y}
      add_mem' := fun a b => ⟨a.1.add b.1, fun u m y => by simp only [Pi.add_apply, a.2 u m, b.2 u m]; ring⟩
      zero_mem' := ⟨.const _, by simp⟩
      neg_mem' := fun a => ⟨a.1.neg, fun u m y => by simp only [Pi.neg_apply, a.2 u m]; ring⟩ }
  have m1 : ∀ f ∈ M, f 1 = 0 := fun f a => by simpa using a.2 1 (one_mem _) 1
  obtain ⟨k, hk, s, hs⟩ := SurfaceGroupOuterActions.C.exists_generators_le_card_of_injective_zmod (M := M) (L := Fin 2 × Y.T ⧸ O) (p ^ n) (.mk' (fun f z => f.1 (z.2.out * Y.x z.1.castSucc) - f.1 z.2.out) fun f g => funext fun z => by simp; ring)
    ((injective_iff_map_eq_zero _).2 fun f h => Subtype.ext (funext (tr_eq Y (G := 0) (f := 0) (f.2.1.isClosed_fiber 0) (m1 _ f.2)
      (fun i y => (map_mul_eq_add_quotient_out f.2.2 y _).trans (congrArg _ (congrFun h (i, y)))) (by simp))))
  have gen : ∀ y, (∀ i, (s i).1 y = 0) → ∀ f ∈ M, f y = 0 := fun y h f m => hs ((Pi.evalAddMonoidHom _ y).comp M.subtype).ker h ⟨f, m⟩
  let N : Subgroup Y.T := ⟨⟨⟨{y | y ∈ O ∧ ∀ f ∈ M, f y = 0}, fun a b => ⟨mul_mem a.1 b.1, fun f m => by rw [m.2 _ a.1, a.2 f m, b.2 f m, add_zero]⟩⟩, one_mem _, m1⟩,
    fun {y} a => ⟨inv_mem a.1, fun f m => by simpa [a.2 f m, m1 f m] using (m.2 _ a.1 y⁻¹).symm⟩⟩
  have st : ∀ κ : MulAut Y.T, Continuous κ → ∀ y ∈ N, κ y ∈ N := fun κ c y a => ⟨cr κ c y a.1, fun f m => a.2 (f ∘ κ) ⟨m.1.comp_continuous c, fun u v y => by
    simp only [Function.comp, map_mul]; exact m.2 _ (cr κ c u v) _⟩⟩
  refine ⟨⟨⟨N, N.isOpen_of_mem_nhds (g := 1) ?_⟩, ⟨fun u a g => st _ (cj g) u a⟩⟩, fun y a => ⟨le a.1, fun f h => ?_⟩, fun e => st _ (continuous_tau_action Y e),
    fun f hf => SurfaceGroupOuterActions.C.differenceDegreeBelow_mono (differenceDegreeBelow_mul O hc ((2 + 1) * (k * p ^ n + 1)) f fun x y l e => ?_) ?_⟩
  · filter_upwards [o.mem_nhds O.one_mem, eventually_all.2 fun i => (s i).2.1.eventually_eq 1] with y a b using ⟨a, gen y fun i => (b i).trans (m1 _ (s i).2)⟩
  · have m : ∀ y : Y.T, y / (y : Y.T ⧸ O).out ∈ V.toSubgroup := fun y => le (QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' _).symm)
    have k : ∀ n ∈ O, ∀ y : Y.T, f (n * y / ((n * y : Y.T) : Y.T ⧸ O).out) = f n + f (y / (y : Y.T ⧸ O).out) := fun n u y => by
      rw [← h.2 n (le u) _ (m y), QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 u, one_mul, mul_div_assoc]
    have e : ∀ n ∈ O, f (n / (n : Y.T ⧸ O).out) - f (1 / ((1 : Y.T) : Y.T ⧸ O).out) = f n := fun n u => by
      have := k n u 1
      rw [mul_one] at this
      rw [this]; ring
    have := a.2 (fun y => toZModPow n (f (y / (y : Y.T ⧸ O).out) - f (1 / ((1 : Y.T) : Y.T ⧸ O).out))) ⟨(MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous
      ((h.1.comp_continuous (continuous_id.div' (continuous_of_discreteTopology.comp QuotientGroup.continuous_mk)) m).sub continuous_const), fun u v y => by
        simp only [e u v, k u v, ← map_add, add_sub_assoc]⟩
    simp only [e y a.1] at this
    simpa only [sub_zero] using (MeasureValuedCocycles.toZModPow_eq_iff_norm_sub_le₃ n _ 0).1 (this.trans (map_zero _).symm)
  · have := SurfaceGroupOuterActions.C.differenceDegreeBelow_of_factorsThrough p n k 2 (fun (u : O) i => (s i).1 u) (fun l e => by
        obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 e
        funext y i
        simp [IteratedDifference₂, (s i).2.2 _ u.2, (s i).2.2 _ v.2]) ((fun v => f (x * (v * y))) ∘ O.subtype) (fun u v w => by
        have := hf (x * (u * y)) _ (st _ (cj y⁻¹) _ ⟨(u⁻¹ * v).2, gen _ fun i => by simpa [congrFun w i] using (s i).2.2 _ u.2 (u⁻¹ * v)⟩)
        simpa [mul_assoc] using this.symm) l e
    rw [SurfaceGroupOuterActions.C.iteratedDifference_comp_monoidHom, SurfaceGroupOuterActions.B.iteratedDifference_mul_right₃ _ y fun v => f (x * v)] at this
    simpa using congrFun this 1
  · have : 1 ≤ p ^ n := pow_pos (Fact.out : p.Prime).pos n
    rw [mul_assoc, mul_assoc, add_one_mul (Fintype.card _)]
    gcongr
theorem tripodOperatorBound_of : ProPGrothendieck.IR.J2.TripodTreeStatement → ProPGrothendieck.IR.J2.TripodOperatorBound := by
  classical
  intro _ p _ Y δ dz
  obtain ⟨H, le, oH, hH⟩ := exists_open_fixesHomsModP Y
  obtain ⟨C, A, lp⟩ := SurfaceGroupOuterActions.C.lp_holds.1 p H Y.odd oH
  refine ⟨A, fun V => ?_⟩
  obtain ⟨c, hc⟩ := exists_abelian_tower_differenceDegreeBelow Y V
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨c', hc'⟩ := pow_unbounded_of_one_lt (|C| * (c + 1) ^ A) p1
  refine ⟨c', fun n => (hc n).imp fun N ⟨a, st, ly⟩ => ⟨a, fun F zn b y => ?_⟩⟩
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Y.T ⧸ N.toSubgroup)
  choose G g0 g1 g2 using fun z : Fin 2 × Y.T ⧸ N.toSubgroup => tr_int Y N fun i q => if (i, q) = z then 1 else 0
  have w : ∀ z, ∀ u ∈ N.toSubgroup, ∀ y, G z (u * y) = G z u + G z y := fun z u m => tr_eq Y (F := fun y => G z (u * y)) (G := fun y => G z u + G z y)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [g1]) (fun i y => by rw [← mul_assoc, g2, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 m, one_mul]) fun i y => by rw [g2, add_assoc]
  have ex : ∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℚ_[p] R] {F : Y.T → R}, Continuous F → (∀ u ∈ N.toSubgroup, ∀ y, F (u * y) = F u + F y) →
      ∀ y, F y = ∑ z, (G z y : ℚ_[p]) • (F (z.2.out * Y.x z.1.castSucc) - F z.2.out) := fun {R} _ _ F c h =>
    tr_eq Y (isClosed_eq c (continuous_finsetSum _ fun z _ => (continuous_subtype_val.comp (g0 z)).smul continuous_const)) (by simpa [g1] using h 1 (one_mem _) 1) (fun i y => map_mul_eq_add_quotient_out h y _) fun i y => by
      simp only [g2, PadicInt.coe_add, add_smul, Finset.sum_add_distrib, add_right_inj]
      rw [Finset.sum_eq_single (i, (y : Y.T ⧸ N.toSubgroup)) (fun z _ o => by simp [o.symm]) (by simp)]
      simp
  have hx : ∀ i j : Fin 2 × Y.T ⧸ N.toSubgroup, (G i (j.2.out * Y.x j.1.castSucc) - G i j.2.out : ℚ_[p]) = if j = i then 1 else 0 := fun i j => by
    rw [g2, QuotientGroup.out_eq']
    split_ifs <;> simp
  let r : Y.H → Matrix _ _ ℚ_[p] := fun e => .of fun k i : Fin 2 × Y.T ⧸ N.toSubgroup => (G i (Y.τ e⁻¹ (k.2.out * Y.x k.1.castSucc)) : ℚ_[p]) - G i (Y.τ e⁻¹ k.2.out)
  have tf : ∀ i e q, (G i (Y.τ e⁻¹ q) : ℚ_[p]) = ∑ k, r e k i * G k q := fun i e q =>
    (ex (F := fun q => (G i (Y.τ e⁻¹ q) : ℚ_[p])) (continuous_subtype_val.comp ((g0 i).comp (continuous_tau_action Y _))) (fun u m y => by rw [map_mul, w i _ (st _ u m), PadicInt.coe_add]) q).trans
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  let ρ : Y.H →* Matrix _ _ ℚ_[p] := ⟨⟨r, Matrix.ext fun k i => by simpa only [r, Matrix.one_apply, Matrix.of_apply, inv_one, map_one, MulAut.one_apply] using hx i k⟩, fun e e' => Matrix.ext fun k i => by
    change (G i _ : ℚ_[p]) - G i _ = ∑ j, r e k j * r e' j i
    rw [mul_inv_rev, map_mul Y.τ, MulAut.mul_apply, MulAut.mul_apply, tf, tf, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm.trans (mul_comm _ _)⟩
  have cy : ∀ i q, Continuous fun e : Y.H => (G i (Y.τ e⁻¹ q) : ℚ_[p]) := fun i q => continuous_subtype_val.comp ((g0 i).comp (Y.ct.1.comp (continuous_inv.prodMk continuous_const)))
  have cρ : Continuous ρ := continuous_matrix fun k i => (cy _ _).sub (cy _ _)
  have ci : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  have bd := lp _ (ρ.comp (Subgroup.inclusion le)) _ _ (cρ.comp ci) (additiveBound_up ly (fun s : H => Y.τ (Subgroup.inclusion le s)⁻¹) (fun s => ⟨continuous_tau_action Y _, hH _ (inv_mem s.2)⟩) g0 (fun i s => tf i _) w hx)
    ((dz.2.2 _ ρ cρ).imp fun P o => (ci.tendsto' 1 1 (map_one _)).eventually o)
  have e : (fun e : Y.H => F (Y.τ e⁻¹ y)) = ∑ i, ∑ k, ((G k y : ℚ_[p]) • (F (i.2.out * Y.x i.1.castSucc) - F i.2.out)) • fun e => algebraMap ℚ_[p] ℂ_[p] (ρ e k i) := funext fun e => by
    rw [ex zn.1 zn.2.2]
    simp only [tf, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Algebra.smul_def (r _ _ _)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  change ‖δ fun e : Y.H => F (Y.τ e⁻¹ y)‖ ≤ _
  rw [e]
  simp only [map_sum, map_smul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_smul, norm_smul, sub_eq_add_neg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (G k y).2 (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b _) (by rw [norm_neg]; exact b _))))).trans ((bd k i).trans ?_)
  have : (1 : ℝ) ≤ p ^ n := one_le_pow₀ p1.le
  calc _ ≤ |C| * ((c + 1) * p ^ n) ^ A := by
        gcongr
        · exact le_abs_self C
        · push_cast; linarith
    _ ≤ _ := by
        rw [mul_pow, ← mul_assoc, ← pow_mul, mul_comm n, add_comm (A * n), pow_add]
        gcongr
end ProPGrothendieck.IR.J2
