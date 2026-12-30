import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.TwoLevelNodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.InvariantClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology Multiplicative Subgroup ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR ProPGrothendieck.SO.V ProPGrothendieck.SO.D
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
def PW : Prop := ForallSurfaceGroups fun p _ Y => ∀ (u : MulAut Y.Q) (a : ℕ) z (V : Subgroup Y.Q) (l : Bool → Y.Q →* Multiplicative ℤ_[p]), Continuous u → IsOpen (V : Set Y.Q) → (∀ y ∈ V, (u ^ p ^ a) y = z * y * z⁻¹) →
  (∀ b, Continuous (l b) ∧ l b z = 1 ∧ ∀ y, l b (u y) = l b y) → IsUnit (om p Y.a Y.b (l true) (l false)) → u ∈ In Y
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q]
omit [MeasureValuedCocycles.Pf Q] in
theorem steps_lemma1 {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {q : Q →* Y.Q} (c : Continuous q) : primeSetResidualKernel {p} {1} ≤ q.ker := fun x m => by_contra fun n => by
  obtain ⟨O, o, l⟩ := C.exists_Cr_subset_of_isOpen Y (isOpen_compl_singleton (x := q x)) (Ne.symm n)
  exact l (mem_sInf.1 (klA (J := {1}) q c (by simp) m) O ⟨C.normal_of_Cr o, o.1, fun r a b => (Y.pro ⟨O, o.1⟩).elim fun e d => (Nat.prime_dvd_prime_iff_eq a hp.1).1 (a.dvd_of_dvd_pow (d ▸ b)), by simp⟩) rfl
omit [MeasureValuedCocycles.Pf Q] in
theorem in_kl (l : UnmarkedLevel p Q) : l.q.ker = primeSetResidualKernel {p} {1} := l.ker.trans (congrArg _ (Set.ext (by simp)))
theorem steps_lemma2 (pw : PW) (l₀ l : UnmarkedLevel p Q) {U : Subgroup Q} (a : l.O.toSubgroup ≤ U) (b : U ≤ l₀.O.toSubgroup) (i : ¬ p ∣ U.relIndex l₀.O.toSubgroup) (i' : ∀ x ∈ U, ∃ n, x ^ p ^ n ∈ l.O) {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {q : U →* Y.Q} (cq : Continuous q)
    (sq : Function.Surjective q) (kq : q.ker ≤ primeSetResidualKernel {p} {1}) {k : MulAut Q} (ck : Continuous k) (e : ∀ x, k x ∈ U ↔ x ∈ U) {d} (h₀ : l₀.In k (conj d)) {n : ℕ} {z : l.O.toSubgroup} (eO : ∀ x ∈ l.O, (k ^ p ^ n) x ∈ l.O)
    (h : l.In ⇑(k ^ p ^ n) (conj (l.q z))) : ∃ y ∈ U, l.In ⇑(conj y⁻¹ * k) id := by
  have oU := isOpen_mono a l.O.isOpen
  have := profinite_of_isClosed₃ (U.isClosed_of_isOpen oU)
  have := profinite_of_isClosed₃ l.O.isClosed
  have := profinite_of_isClosed₃ l₀.O.isClosed
  have := profinite_t2Space (B := U)
  have ds {A : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (f : U →* A.Q) (c : Continuous f) := exists_continuous_factor_of_ker_le q cq sq f c (kq.trans (steps_lemma1 c))
  let r (k : MulAut Q) (e : ∀ x ∈ U, k x ∈ U) : U →* U := (k.toMonoidHom.comp U.subtype).codRestrict U fun x => e x x.2
  have := profinite_t2Space (B := Q)
  obtain ⟨f, cf, hf⟩ := ds (q.comp (r k fun x => (e x).2)) (cq.comp ((ck.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨g, -, hg⟩ := ds (q.comp (r k⁻¹ fun x m => (e _).1 (by simpa))) (cq.comp (((C.continuous_inv_mulAut_of_t2 ck).comp continuous_subtype_val).subtype_mk _))
  let u : MulAut Y.Q := f.toMulEquiv g (MonoidHom.ext (sq.forall.2 fun x => (congrArg g (hf x)).trans ((hg _).trans (congrArg q (Subtype.ext (k.symm_apply_apply _))))))
    (MonoidHom.ext (sq.forall.2 fun x => (congrArg f (hg x)).trans ((hf _).trans (congrArg q (Subtype.ext (k.apply_symm_apply _))))))
  have hu (m : ℕ) : ∀ x y : U, y.1 = (k ^ m) x → (u ^ m) (q x) = q y := m.rec (fun x y w => congrArg q (Subtype.ext w.symm)) fun m v x y w => by
    rw [pow_succ] at w ⊢; exact (congrArg (u ^ m) (hf x)).trans (v _ y w)
  obtain ⟨π, cπ, hπ⟩ := ds (l₀.q.comp (inclusion b)) (l₀.con.comp (continuous_inclusion b))
  obtain ⟨m, m1, m2⟩ := exists_two_forms_killing_om_eq_one (π (q (inclusion a z)))
  have cι : Continuous (q.comp (inclusion a)) := cq.comp (continuous_inclusion a)
  have oι : IsOpen ((inclusion a).range : Set U) := inclusion_range a ▸ l.O.isOpen.preimage continuous_subtype_val
  obtain ⟨y, w⟩ := pw p Y u n (q (inclusion a z)) ((inclusion a).range.map q) (fun t => (m t).comp π) cf ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (cq.isClosedMap.isQuotientMap cq sq)).isOpenMap _ oι) (by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      have := (in_kl l).trans_le (steps_lemma1 cι) (show (z * x * z⁻¹)⁻¹ * ⟨_, eO _ x.2⟩ ∈ l.q.ker by rw [MonoidHom.mem_ker, map_mul, h x ⟨_, eO _ x.2⟩ rfl]; simp [mul_assoc])
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv] at this
      exact (hu _ _ (inclusion a ⟨_, eO _ x.2⟩) rfl).trans this.symm)
    (fun t => ⟨(m1 t).1.comp cπ, (m1 t).2, sq.forall.2 fun x => (congrArg (m t) ((congrArg π (hf x)).trans ((hπ _).trans (h₀ (inclusion b x) _ rfl)))).trans (by simp [hπ])⟩) (by_contra fun o =>
      not_isUnit_om_of_hb_comp (fun t => (m1 t).1) l₀.con l₀.sur (in_kl l₀).le (hb_of_comp_subtype_of_not_dvd_index (O := U.subgroupOf _) (oU.preimage continuous_subtype_val) i (by
        obtain ⟨v, c, s⟩ := hb_of_not_isUnit_om (m := fun t => (m t).comp π) (fun t => (m1 t).1.comp cπ) o
        exact ⟨fun x => v (q (subgroupOfEquivOfLe b x)), c.comp (cq.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)), fun x y => by simp only [map_mul, s, MonoidHom.comp_apply, hπ]; rfl⟩)) (m2 ▸ isUnit_one))
  obtain ⟨y, rfl⟩ := sq y
  refine ⟨y, y.2, fun x x' v => (inv_mul_eq_one.1 (((map_mul l.q x⁻¹ x').trans (by rw [map_inv]; rfl)).symm.trans ((in_kl l).ge (klB (J := {1}) (P := {p}) (inclusion a) (continuous_inclusion a) (inclusion_injective a) oι (sInf_le ⟨?_, oι, fun s c d => ?_, by simp⟩) (by simp)
    (fun t o => inclusion_injective a (o.trans (map_one _).symm)) le_rfl (t := x⁻¹ * x') (kq ?_))))).symm⟩
  · exact inclusion_range a ▸ l.O.isNormal'.subgroupOf U
  · rw [inclusion_range] at d oι
    have := quotient_finite_of_isOpen _ oι
    obtain ⟨j, o⟩ := IsPGroup.exists_card_eq (p := p) (G := U ⧸ l.O.toSubgroup.subgroupOf U) (QuotientGroup.mk_surjective.forall.2 fun x => (i' _ x.2).imp fun _ => (QuotientGroup.eq_one_iff (x ^ _)).2)
    exact (Nat.prime_dvd_prime_iff_eq c hp.1).1 (c.dvd_of_dvd_pow (d.trans o.dvd))
  have := (DFunLike.congr_fun w _).trans (hu 1 (inclusion a x) (y * inclusion a x' * y⁻¹) (show _ * x'.1 * _ = _ by rw [v]; simp [mul_assoc]))
  simpa [inv_mul_eq_one] using this
theorem in_of (pw : PW) (lu : LevelsCofinal₂) (fa : ForallExtensionsForPrimeSets fun p _ Q _ _ _ _ _ _ _ => ∀ l : UnmarkedLevel p Q, l.IsFaithfulLevel) : InfiniteLevelOfNoFiniteOrbit := by
  intro p hp P Q E _ _ _ _ _ _ j p2 pP rf cj ij nj G cG jG ng
  replace lu := lu p P Q E j p2 pP rf cj ij nj
  replace fa := fa p P Q E j p2 pP rf cj ij nj
  by_contra! H
  have := profinite_t2Space (B := E)
  have := profinite_t2Space (B := Q)
  obtain ⟨κ, hκ⟩ := SurfaceActionWeightCriterion.exists_mulAut_conj_of_normal_range j ij nj
  have cκ : Continuous fun z : E × Q => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have kc (e) : Continuous (κ e) := cκ.comp (.prodMk_right e)
  have kj (y) : κ (j y) = conj y := MulEquiv.ext fun x => ij (by simp [hκ])
  have lv (l : UnmarkedLevel p Q) (c : IsOpenCharacteristicSubgroup l.O.toSubgroup) : ∃ M : Subgroup E, M.Normal ∧ M.relIndex G ≠ 0 ∧ ∀ e, e ∈ M ↔ ∃ z, l.In (κ e) (conj (l.q z)) := by
    obtain ⟨α, h⟩ := exists_action_on_level₂ l kc (fun e x m => by simpa using m) fun e => c.2 _ (kc e)
    have : (In l.Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨g q, by ext; simp⟩⟩
    refine ⟨(In l.Y).comap α, inferInstance, fun z => H l ⟨c, fun S => ?_⟩, fun e => l.sur.exists.trans (exists_congr fun z => (((h e).2 _).trans DFunLike.coe_fn_eq).symm)⟩
    obtain ⟨_, ⟨e, m, rfl⟩, w⟩ := (infinite_outer_classes_iff_relIndex_eq_zero _).2 (relIndex_comap _ α G ▸ z) S
    exact ⟨e, m, fun a b y o => w a b y (((h e).2 _).1 fun u v t => o u v (t ▸ hκ e u))⟩
  obtain ⟨-, l₀, -, c₀⟩ := lu ⊤
  obtain ⟨M₀, -, i₀, h₀⟩ := lv l₀ c₀
  have := profinite_of_isClosed₃ l₀.O.isClosed
  obtain ⟨χ, ⟨χ1, χ2, -⟩, -⟩ := existsUnique_character_of_generators l₀.Y 1 1
  let F := χ.comp l₀.q
  have cF : IsLocallyConstant F := χ1.comp_continuous l₀.con
  let θ : l₀.O.toSubgroup →* ↥(G ⊓ M₀) := (j.comp (Subgroup.subtype _)).codRestrict _ fun y => ⟨jG ⟨_, rfl⟩, (h₀ _).2 ⟨y, fun u v t => by rw [show v = y * u * y⁻¹ from Subtype.ext (t.trans (DFunLike.congr_fun (kj y) u.1))]; simp⟩⟩
  have tc (g : ↥(G ⊓ M₀)) (y) : g * θ y * g⁻¹ = θ ⟨_, c₀.2 _ (kc g) _ y.2⟩ := Subtype.ext (hκ g y).symm
  have : ∀ N : OpenNormalSubgroup Q, ∃ x : l₀.O.toSubgroup, F x ≠ 1 ∧ (∃ k, x.1 ^ p ^ k ∈ N) ∧ ∀ g ∈ G ⊓ M₀, ∃ h, (h * x * h⁻¹)⁻¹ * κ g x ∈ N := fun N => by
    obtain ⟨-, l, le, c⟩ := lu (N.toOpenSubgroup ⊓ ⟨F.ker.map (Subgroup.subtype _), l₀.O.isOpen.isOpenMap_subtype_val _ (cF.isOpen_fiber 1)⟩)
    obtain ⟨M, _, i, h⟩ := lv l c
    have := Nat.finite_of_card_ne_zero (mt (relIndex_eq_zero_of_le_right (inf_le_left (b := M₀))) i)
    obtain ⟨Φ, _, _, π, sπ, kπ⟩ : ∃ (Φ : Type) (_ : Group Φ) (_ : Finite Φ) (π : ↥(G ⊓ M₀) →* Φ), Function.Surjective π ∧ ∀ g, π g = 1 ↔ g.1 ∈ M := ⟨_, _, this, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff⟩
    have k (y) : π (θ y) = 1 ↔ y.1 ∈ l.O := (kπ _).trans ((h _).trans ⟨fun ⟨z, w⟩ => (fa l (z.1⁻¹ * y) fun u v t => by
      simpa using w u (z * v * z⁻¹) (show _ * v.1 * _ = κ (j y) u by rw [t, kj]; simp [mul_assoc])).elim fun u t => (mul_mem_cancel_left (inv_mem z.2)).1 (t.1 ▸ u.2),
      fun m => ⟨⟨y, m⟩, fun u v t => by rw [show v = ⟨y, m⟩ * u * ⟨y, m⟩⁻¹ from Subtype.ext (t.trans (DFunLike.congr_fun (kj y) u.1))]; simp⟩⟩)
    have : (π.comp θ).range.Normal := ⟨by rintro _ ⟨y, rfl⟩; exact sπ.forall.2 fun g => ⟨_, (congrArg π (tc g y)).symm.trans (by simp)⟩⟩
    obtain ⟨f, w⟩ : ∃ f : (π.comp θ).range →* Multiplicative (ZMod p), ∀ y, f ((π.comp θ).rangeRestrict y) = F y := ⟨_, (π.comp θ).rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (π.comp θ).rangeRestrict_surjective) ⟨F, fun y m => (mem_map_iff_mem Subtype.val_injective).1 (le ((k y).1 (congrArg Subtype.val m))).2⟩⟩
    obtain ⟨S⟩ : Nonempty (Sylow p Φ) := inferInstance
    have sy : S.1 ≤ (π.comp θ).range := sπ.forall.2 fun g m => by
      let U := (S.1.comap (π.comp θ)).map (Subgroup.subtype _)
      have b : U ≤ l₀.O.toSubgroup := map_subtype_le _
      have mU (y : l₀.O.toSubgroup) : y.1 ∈ U ↔ π (θ y) ∈ S.1 := mem_map_iff_mem Subtype.val_injective
      have a : l.O.toSubgroup ≤ U := fun y o => (mU ⟨y, map_subtype_le _ (le o).2⟩).2 ((k ⟨y, map_subtype_le _ (le o).2⟩).2 o ▸ one_mem _)
      have kU (g) (m : π g ∈ S.1) (y) (o : y ∈ U) : κ g y ∈ U := (mU ⟨_, c₀.2 _ (kc g) _ (b o)⟩).2 (by rw [← tc g ⟨y, b o⟩, map_mul, map_mul, map_inv]; exact mul_mem (mul_mem m ((mU _).1 o)) (inv_mem m))
      obtain ⟨⟨Y, q, cq, sq, kq⟩, -⟩ := lu ⟨U, isOpen_mono a l.O.isOpen⟩
      obtain ⟨n, o⟩ := S.2 ⟨_, m⟩
      obtain ⟨z, o⟩ := (h _).1 ((kπ (g ^ p ^ n)).1 ((map_pow ..).trans (congrArg Subtype.val o)))
      have := profinite_of_isClosed₃ (U.isClosed_of_isOpen (isOpen_mono a l.O.isOpen))
      obtain ⟨y, yU, v⟩ := steps_lemma2 pw l₀ l a b (by
          rw [relIndex, show U.subgroupOf _ = _ from comap_map_eq_self_of_injective Subtype.val_injective _, index_comap]
          obtain ⟨d, t⟩ := relIndex_dvd_index_of_normal (π.comp θ).range S.1
          have u := (relIndex_mul_index (inf_le_right (a := S.1) (b := (π.comp θ).range))).trans (relIndex_mul_index inf_le_left).symm
          rw [inf_relIndex_right, inf_relIndex_left, t, mul_left_comm] at u
          exact fun o => S.not_dvd_index (mul_left_cancel₀ index_ne_zero_of_finite u ▸ o.mul_right d)) (fun y o => (S.2 ⟨_, (mU ⟨y, b o⟩).1 o⟩).imp fun n t => (k (⟨y, b o⟩ ^ p ^ n)).1 ((map_pow (π.comp θ) _ _).trans (congrArg Subtype.val t))) cq sq
        (le_sInf fun N t => have := t.1; (kq ⟨⟨N, t.2.1⟩, t.1⟩).2 ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (finiteIndex_of_isOpen_subgroup t.2.1).1 (t.2.2.1 _)⟩) (kc g)
        (fun y => ⟨fun o => by simpa using kU g⁻¹ (map_inv π g ▸ inv_mem m) _ o, kU g m y⟩) ((h₀ _).1 g.2.2).choose_spec (c.2 _ (C.continuous_coe_pow (kc g) _)) (map_pow κ _ _ ▸ o)
      exact ⟨⟨y, b yU⟩, inv_mul_eq_one.1 (by simpa using (kπ ((θ ⟨y, b yU⟩)⁻¹ * g)).2 ((h _).2 ⟨1, fun s t d => (v s t (d.trans (show κ ((j y)⁻¹ * g) s = _ by rw [map_mul, ← map_inv, kj]))).trans (by simp)⟩))⟩
    obtain ⟨⟨_, x, rfl⟩, x1, ⟨n, x2⟩, x3⟩ := exists_invariant_class_pElement (p := p) (fun a n o e => toAdd_eq_zero.1 ((mul_eq_zero.1 ((nsmul_eq_mul n a.toAdd).symm.trans e)).resolve_left (mt (ZMod.natCast_eq_zero_iff _ _).1 o))) _
      (mt (dvd_trans · (index_dvd_of_le sy)) S.not_dvd_index) f (fun o => (l₀.sur (l₀.Y.a ⟨0, zero_lt_two.trans_le l₀.Y.sf.1⟩)).elim fun y e =>
        one_ne_zero (α := ZMod p) ((congrFun χ2 _).symm.trans ((congrArg χ e).symm.trans ((w y).symm.trans (by rw [o]; rfl))))) (sπ.forall.2 fun g => (π.comp θ).rangeRestrict_surjective.forall.2 fun y =>
        (congrArg f (Subtype.ext ((congrArg π (tc g y)).symm.trans (by simp)).symm)).trans ((w _).trans (((h₀ _).1 g.2.2).elim fun z o => (congrArg χ (o y _ rfl)).trans (by simpa [F] using (w y).symm))))
    refine ⟨x, fun o => x1 ((w x).trans o), ⟨n, (le ((k (x ^ p ^ n)).1 (by simpa using congrArg Subtype.val x2))).1⟩, fun g m => ?_⟩
    obtain ⟨_, ⟨y, rfl⟩, o⟩ := x3 (π ⟨g, m⟩)
    exact ⟨y, (le ((k ((y * x * y⁻¹)⁻¹ * ⟨_, c₀.2 _ (kc g) _ x.2⟩)).1 (by rw [map_mul, ← tc ⟨g, m⟩, map_mul, map_inv, map_inv, inv_mul_eq_one]; simpa using o.symm))).1⟩
  choose x x1 x2 x3 using this
  have : Nonempty (OpenNormalSubgroup Q) := ⟨l₀.O⟩
  let 𝒰 := Ultrafilter.of (atBot : Filter (OpenNormalSubgroup Q))
  obtain ⟨y, t⟩ : ∃ y, Tendsto x 𝒰 (𝓝 y) := ⟨_, (𝒰.map x).le_nhds_lim⟩
  have nr (k : Q → Q) (c : Continuous k) (N : OpenNormalSubgroup Q) : ∀ᶠ A in 𝒰, A ≤ N ∧ ((k (x A) : Q) : Q ⧸ N.toSubgroup) = k y := have := QuotientGroup.discreteTopology N.isOpen
    Eventually.and (Ultrafilter.of_le _ (eventually_le_atBot N)) (t.eventually (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (c.comp continuous_subtype_val))).eventually_eq y))
  have cM : IsClosed (M₀ : Set E) := by
    convert isClosedMap_fst_of_compactSpace {w : E × l₀.O.toSubgroup | ∀ s : l₀.O.toSubgroup, l₀.q ⟨_, c₀.2 _ (kc w.1) _ s.2⟩ = l₀.q (w.2 * s * w.2⁻¹)} (by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_eq (l₀.con.comp ((cκ.comp (continuous_fst.prodMk continuous_const)).subtype_mk _)) (l₀.con.comp (by fun_prop))) using 1
    exact Set.ext fun e => (h₀ e).trans ⟨fun ⟨z, w⟩ => ⟨(e, z), fun s => (w s _ rfl).trans (by simp), rfl⟩, fun ⟨w, c, d⟩ => ⟨w.2, fun s v o => (congrArg l₀.q (Subtype.ext (d ▸ o))).trans ((c s).trans (by simp))⟩⟩
  have : (M₀.subgroupOf G).FiniteIndex := ⟨i₀⟩
  obtain ⟨W, w1, w2⟩ := isOpen_induced_iff.1 ((M₀.subgroupOf G).isOpen_of_isClosed_of_finiteIndex (cM.preimage continuous_subtype_val))
  obtain ⟨V, v1, -, v2⟩ := exists_open_normal_subset₂ w1 (w2.ge (one_mem _))
  obtain ⟨e, e1, e2, e3⟩ := ng y (fun o => (t.eventually (cF.eventually_eq y)).exists.elim fun A w => x1 A (w.trans ((congrArg F (Subtype.ext o)).trans F.map_one))) (tendsto_nhds.2 fun s a b => by
    obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one a b
    obtain ⟨A, u, v⟩ := (nr id continuous_id N).exists
    obtain ⟨k, w⟩ := x2 A
    filter_upwards [eventually_ge_atTop k] with i d
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le d
    exact n (show y.1 ^ p ^ (k + i) ∈ N.toSubgroup by rw [pow_add, pow_mul]; exact pow_mem ((QuotientGroup.eq_one_iff (y.1 ^ p ^ k)).1 ((congrArg (· ^ p ^ k) v).symm.trans ((QuotientGroup.eq_one_iff (_ ^ p ^ k)).2 (u w)))) _)) ⟨V, v1⟩
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isCompact_range (show Continuous fun q : Q => (q * y * q⁻¹)⁻¹ * κ e y by fun_prop)).isClosed.isOpen_compl fun ⟨q, o⟩ =>
    e3 q ⟨_, le_topologicalClosure _ (mem_zpowers _), (congrArg j (inv_mul_eq_one.1 o)).trans (hκ e y)⟩
  obtain ⟨A, ⟨u, v⟩, -, v'⟩ := ((nr id continuous_id N).and (nr _ (kc e) N)).exists
  obtain ⟨q, o⟩ := x3 A e ⟨e2, w2.le (show (⟨e, e2⟩ : G) ∈ _ ⁻¹' W from v2 e1)⟩
  exact n (QuotientGroup.eq.1 (((congrArg (fun a => (q : Q ⧸ N.toSubgroup) * a * (q : Q ⧸ N.toSubgroup)⁻¹) v).symm.trans (QuotientGroup.eq.2 (u o))).trans v')) ⟨q, rfl⟩
end ProPGrothendieck.SO.W
