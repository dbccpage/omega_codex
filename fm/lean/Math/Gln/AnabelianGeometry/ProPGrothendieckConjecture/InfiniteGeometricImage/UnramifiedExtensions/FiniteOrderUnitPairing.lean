import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Degree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Norm

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.SO.D ProPGrothendieck.SO.V ProPGrothendieck.SO.U ProPGrothendieck.SO.C MulAction Multiplicative Subgroup
open scoped Classical
theorem b0_c (ci : InfiniteIndexClosedSubgroups) (tr : D.ProductIsTransfer) (dy : DualOfFormAlongLevels) (mx : MaximalFiniteSubgroups) {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [FirstCountableTopology B] (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p B) {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {j : Y.Q →* B} (c : Continuous j)
    (i : Function.Injective j) (o : IsOpen (j.range : Set B)) (f : centralizer (j.range : Set B) = ⊥) (κ : B → MulAut Y.Q) (hκ : ∀ e, HasMultiplier₂ (κ e) 1 ∧ ∀ q, j (κ e q) = e⁻¹ * j q * e) (ne : j.range ≠ ⊤)
    (α : B →* Multiplicative ℤ_[p]) (cα : Continuous α) {σ} (e : α (j σ) = ofAdd 1) : ∃ y, IsPairingDual ⊤ y (α.comp (j.comp (Subgroup.subtype ⊤))) ∧ ∀ β : B →* Multiplicative (ZMod p), Continuous β → β (j y) = 1 := by
  have n : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, ((hκ g⁻¹).2 q).trans (by rw [inv_inv])⟩⟩
  obtain ⟨r, M, m1, m2⟩ := mx p B pr Y j c i o n f α cα fun z => one_ne_zero (α := ℤ_[p]) (e.symm.trans (by rw [z]; rfl))
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_t2Space (B := B)
  have := profinite_of_isClosed₃ (isClosed_of_isOpen (⊤ : Subgroup Y.Q) isOpen_univ)
  have := profinite_of_isClosed₃ (U := α.ker) (isClosed_singleton.preimage cα)
  let π := j.comp (Subgroup.subtype ⊤)
  have cπ : Continuous π := c.comp continuous_subtype_val
  obtain ⟨y, y1, y2, -⟩ := dy p Y ⊤ (α.comp π) isOpen_univ (cα.comp cπ) (surjective_of_eq_ofAdd_one (cα.comp cπ) (g := ⟨σ, trivial⟩) e)
  refine ⟨y.1, y1, fun β cβ => ?_⟩
  have fo : IsOpen ((j.range.subgroupOf α.ker : Subgroup _) : Set α.ker) := o.preimage continuous_subtype_val
  have := finiteIndex_of_isOpen_subgroup fo
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ fo)
  let M' : Option (Fin r) → Subgroup B := fun x => x.elim ⊥ M
  have m3 : ∀ x, Finite (M' x) := fun x => x.rec (inferInstanceAs (Finite (⊥ : Subgroup B))) m1
  have := fun x => totallySeparatedSpace_quotient_finite (M' x)
  have : ContinuousSMul B (Σ x, B ⧸ M' x) := ⟨(Homeomorph.sigmaProdDistrib.symm.trans (.prodComm _ _)).comp_continuous_iff'.1 (continuous_sigma fun x => continuous_sigmaMk.comp (continuous_snd.smul continuous_fst))⟩
  have st : ∀ (x : Σ x, B ⧸ M' x) g, g ∈ stabilizer B x ↔ g ∈ stabilizer B x.2 := fun x g => sigma_mk_injective.eq_iff
  have cj : ∀ x (t g : B), g ∈ stabilizer B (t : B ⧸ M' x) → t⁻¹ * g * t ∈ M' x := fun x t g h => mul_assoc _ g t ▸ QuotientGroup.eq.1 (Eq.symm h)
  obtain ⟨γ, δ, cγ, cδ, h⟩ := tr p B pr (Σ x, B ⧸ M' x) j.range o n ⟨⟨none, (1 : B)⟩⟩ (fun A a b => by
      obtain ⟨s, s1, s2⟩ := m2 A a b
      refine ⟨⟨some s.1, s.2⟩, fun g m => (st ..).2 (s1 m), ?_⟩
      rintro ⟨_ | x, ⟨t⟩⟩ h
      · exact (b (eq_bot_iff.2 fun g m => by simpa [M', mul_assoc, inv_mul_eq_one] using cj _ t g ((st ..).1 (h m)))).elim
      · rw [← s2 ⟨x, t⟩ fun g m => (st ..).1 (h m)]; rfl) α β _ cα cβ e
    (openCentralizer_h2 c i o ci (α.ker.subtype.comp (Subgroup.subtype _)) (continuous_subtype_val.comp continuous_subtype_val) (Subtype.val_injective.comp Subtype.val_injective) (fun g => g.2) fun q => by
      obtain ⟨k, k0, -, x, w⟩ := exists_pow_mem_of_index_ne_zero (finiteIndex_of_isOpen_subgroup q).1 (j σ)
      exact one_ne_zero (α := ℤ_[p]) (e.symm.trans (multiplicative_padicInt_eq_one_of_pow k0.ne' ((map_pow ..).symm.trans (w ▸ x.1.2))))) fun ⟨x, t⟩ => ⟨0, .const 0, fun g m k _ => by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
      have := multiplicative_padicInt_eq_one_of_pow (Nat.card_pos (α := M' x)).ne' ((map_pow (α.comp (M' x).subtype) ⟨_, cj _ t g ((st ..).1 m)⟩ _).symm.trans (by rw [pow_card_eq_one', map_one]))
      simp [show α g = 1 by simpa using this]⟩
  let ρ : (α.comp π).ker →* j.range.subgroupOf α.ker := (π.subgroupComap α.ker).codRestrict _ fun z => ⟨_, rfl⟩
  have cρ : Continuous ρ := ((cπ.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have a (g q) : α (j (κ g q)) = α (j q) := by simp [(hκ g).2]
  have k (g : B) (t : j.range.subgroupOf α.ker →* Multiplicative (ZMod p)) (d : Continuous t) (x : j.range.subgroupOf α.ker) (w : x.1.1 = g⁻¹ * j y.1 * g) : t x = t (ρ y) :=
    (congrArg t (Subtype.ext (Subtype.ext (w.trans ((hκ g).2 _).symm)))).trans (y2 (κ g) (t.comp ρ) ⟨⟨_, trivial⟩, (a g _).trans y.2⟩ (hκ g).1 (fun _ => .rfl) (fun z z' w => (congrArg (α <| j ·) w).trans (a g z)) (d.comp cρ) rfl)
  have := h (ρ y) ⟨_, α.normal_ker.conj_mem' _ (ρ y).1.2 (j σ)⟩ rfl
  rw [show γ ⟨_, α.normal_ker.conj_mem' _ (ρ y).1.2 (j σ)⟩ = γ (ρ y) from k (j σ) (γ.comp (Subgroup.subtype _)) (cγ.comp continuous_subtype_val) ⟨_, n.conj_mem' _ ⟨_, rfl⟩ _⟩ rfl, div_self', one_mul] at this
  refine this.trans (toAdd_eq_zero.1 ?_)
  have := Fintype.ofFinite (α.ker ⧸ j.range.subgroupOf α.ker)
  rw [SO.U.transfer_toAdd_eq_finsum δ fun x => n.conj_mem' _ ⟨_, rfl⟩ x.1, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => congrArg toAdd (k q.out.1 δ cδ _ rfl), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  obtain ⟨_ | m, w⟩ := pro_sub pr α.ker _ fo inferInstance
  · refine (ne (eq_top_iff.2 fun g _ => ?_)).elim
    obtain ⟨z, u⟩ := surjective_of_eq_ofAdd_one (cα.comp c) (t := α.comp j) e (α g)
    exact (j.range.mul_mem_cancel_left (j.range.inv_mem ⟨z, rfl⟩)).1 ((index_eq_one.1 w).ge (mem_top ⟨(j z)⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, map_inv, ← u]; exact inv_mul_cancel _⟩))
  exact mul_eq_zero_of_left ((congrArg Nat.cast w).trans (by simp)) _
theorem eq_one_of_commute_open {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {B : Type} [Group B] [TopologicalSpace B] {j : Y.Q →* B} (_ : Continuous j) (i : Function.Injective j) (n : j.range.Normal) (f : centralizer (j.range : Set B) = ⊥) {e : B} {V : Subgroup Y.Q}
    (o : IsOpen (V : Set Y.Q)) (h : ∀ y ∈ V, Commute (j y) e) : e = 1 := by
  obtain ⟨O, a, l⟩ := exists_Cr_subset_of_isOpen Y o (one_mem _)
  have b := normal_of_Cr a
  refine f.le (mem_centralizer_iff.2 ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨q, w⟩ := mul_mem (n.conj_mem _ ⟨g, rfl⟩ e) (inv_mem ⟨g, rfl⟩)
  have := O.quotient_finite_of_isOpen a.1
  obtain rfl : q = 1 := surfaceGroup_eq_one_of_pow_eq_one O.index_ne_zero_of_finite (by_contra fun z => (exists_not_commute_conj z).elim fun s t => t (Commute.pow_left (i (by
    have x := b.conj_mem _ (O.pow_index_mem q) s
    rw [map_mul, map_mul j _ q, w, mul_assoc e, mul_assoc e]
    exact ((h _ (l x)).mul_right (by simpa [mul_assoc, -map_pow] using ((h _ (l (b.conj_mem' _ x g))).inv_right.conj (j g)))).symm.eq)) _))
  exact (commutatorElement_eq_one_iff_mul_comm.1 (w.symm.trans (map_one j))).symm
set_option maxHeartbeats 600000 in
theorem inner_of_fixes_unit_pairing (ci : InfiniteIndexClosedSubgroups) (tr : D.ProductIsTransfer) (dy : DualOfFormAlongLevels) (mx : MaximalFiniteSubgroups) (au : S.CompactAutomorphismMultiplier) {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {u : MulAut Y.Q} (cu : Continuous u) {a : ℕ} {z} {V : Subgroup Y.Q} (oV : IsOpen (V : Set Y.Q)) (e : ∀ y ∈ V, (u ^ p ^ a) y = z * y * z⁻¹)
    (l : Bool → Y.Q →* Multiplicative ℤ_[p]) (h : ∀ b, Continuous (l b) ∧ l b z = 1 ∧ ∀ y, l b (u y) = l b y) (n : IsUnit (om p Y.a Y.b (l true) (l false))) : u ∈ In Y := by
  obtain ⟨-, C, _, _, _, L, J, η, -, li, lift, LJ, cJ, -, hη, -, iJ, -⟩ := au p Y
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  have Jn : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, JL e q⟩⟩
  have := profinite_t2Space (B := C)
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have cL (e) : Continuous (L e) := (cJ.isClosedEmbedding iJ).isInducing.continuous_iff.2 (by simp only [Function.comp_def, JL]; fun_prop)
  obtain ⟨c, rfl⟩ := lift u cu
  replace e : c ^ p ^ a = J z := inv_mul_eq_one.1 (eq_one_of_commute_open cJ iJ Jn (eq_bot_iff.2 fun g m => li (MulEquiv.ext fun q => iJ ((JL _ q).trans (by simpa [mul_inv_eq_iff_eq_mul] using (m _ ⟨q, rfl⟩).symm)))) oV fun y m => by
    have := (JL _ y).symm.trans (congrArg J (map_pow L c _ ▸ e y m))
    rw [map_mul, map_mul, map_inv] at this
    exact show _ * (_ * _) = _ * _ * _ by rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, this, inv_mul_cancel_right])
  obtain ⟨B, hB⟩ : ∃ B, B = J.range ⊔ zpowers c := ⟨_, rfl⟩
  let j := J.codRestrict B fun q => hB ▸ mem_sup_left ⟨q, rfl⟩
  let b : B := ⟨c, hB ▸ mem_sup_right (mem_zpowers c)⟩
  have dec (g : B) : ∃ (q : _) (i : Fin (p ^ a)), g = j q * b ^ i.1 := by
    obtain ⟨_, ⟨q, rfl⟩, _, ⟨i, rfl⟩, w⟩ := mem_sup_of_normal_left.1 (hB.le g.2)
    have o : (0 : ℤ) < (p ^ a : ℕ) := Nat.cast_pos.2 (pow_pos hp.1.pos a)
    refine ⟨q * z ^ (i / (p ^ a : ℕ)), ⟨(i % (p ^ a : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg i o.ne')).2 (Int.emod_lt_of_pos i o)⟩, Subtype.ext (w.symm.trans (show _ = J _ * c ^ _ from ?_))⟩
    rw [map_mul, map_zpow, ← e, ← zpow_natCast c, ← zpow_natCast c, Int.toNat_of_nonneg (Int.emod_nonneg i o.ne'), ← zpow_mul, mul_assoc, ← zpow_add, Int.mul_ediv_add_emod]
  have cj : Continuous j := cJ.subtype_mk _
  have i : Function.Injective j := fun _ _ w => iJ (congrArg Subtype.val w)
  have : CompactSpace B := Function.Surjective.compactSpace (f := fun x : Y.Q × Fin (p ^ a) => j x.1 * b ^ x.2.1) ((cj.comp continuous_fst).mul ((continuous_of_discreteTopology (f := fun i : Fin (p ^ a) => b ^ i.1)).comp continuous_snd))
    fun g => let ⟨q, i, w⟩ := dec g; ⟨(q, i), w.symm⟩
  have : MeasureValuedCocycles.Pf B := {}
  have hκ (g : B) (q) : j (L g⁻¹ q) = g⁻¹ * j q * g := Subtype.ext ((JL _ q).trans (by simp [j]))
  have nj : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, (hκ g⁻¹ q).trans (by rw [inv_inv])⟩⟩
  have : Finite (B ⧸ j.range) := .of_surjective (fun i : Fin (p ^ a) => (b ^ i.1 : B)) (QuotientGroup.mk_surjective.forall.2 fun g => let ⟨q, i, w⟩ := dec g; ⟨i, by simp [w]⟩)
  have := j.range.finiteIndex_of_finite_quotient
  have o := j.range.isOpen_of_isClosed_of_finiteIndex (isCompact_range cj).isClosed
  have := (ci p Y).1
  have : (nhds (1 : B)).IsCountablyGenerated := map_one j ▸ (isOpenMap_inclusion_hom cj i o).map_nhds_eq cj.continuousAt ▸ inferInstance
  have : FirstCountableTopology B := ⟨fun x => map_mul_left_nhds_one x ▸ inferInstance⟩
  have bp : b ^ p ^ a = j z := Subtype.ext e
  have iv (t) (g : B) : ∀ y, l t (L g y) = l t y := by
    obtain ⟨q, i, rfl⟩ := dec g
    exact fun y => (show l t (L (J q * c ^ i.1) y) = _ by simp [LJ]).trans (congrFun (comp_pow_eq_of_comp_eq (l := l t) (funext (h t).2.2) i.1) y)
  have : ∀ t, ∃ ψ : B →* Multiplicative ℤ_[p], Continuous ψ ∧ ψ.comp j = l t := fun t => by
    obtain ⟨μ, m1, m2⟩ := exists_continuous_factor_of_ker_le j.rangeRestrict (cj.subtype_mk _) j.rangeRestrict_surjective (l t) (h t).1 fun y m => by rw [show y = 1 from i ((congrArg (·.1) m).trans (map_one j).symm)]; exact one_mem _
    have := Fintype.ofFinite (B ⧸ j.range)
    have r (y) : (μ.transfer (j y)).toAdd = j.range.index * (l t y).toAdd := by
      rw [SO.U.transfer_toAdd_eq_finsum μ (nj.conj_mem' _ ⟨_, rfl⟩), finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => congrArg toAdd ((congrArg μ (Subtype.ext (hκ q.out y).symm)).trans ((m2 _).trans (iv t q.out⁻¹ y))),
        Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, index]
    have i0 : (j.range.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 FiniteIndex.index_ne_zero
    obtain ⟨ψ, s1, s2⟩ := exists_character_div_of_dvd μ.transfer (continuous_transfer₂ o m1) i0 fun g => by
      obtain ⟨q, i, rfl⟩ := dec g
      rw [map_mul, map_pow, multiplicative_padicInt_eq_one_of_pow (pow_ne_zero a hp.1.ne_zero) (show μ.transfer b ^ p ^ a = 1 by rw [← map_pow, bp, ← toAdd_eq_zero, r, (h t).2.1]; simp), one_pow, mul_one, r]
      exact dvd_mul_right _ _
    exact ⟨ψ, s1, MonoidHom.ext fun y => toAdd.injective (mul_left_cancel₀ i0 ((s2 _).symm.trans (r y)))⟩
  choose ψ c1 c2 using this
  obtain ⟨I, pa⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨p1, p2, -, -, p3⟩ := pa ⊤ isOpen_univ
  obtain ⟨ε, p3⟩ := p3 _ _ _ (isProPSurfaceGroup_comp_equiv (topEquiv (G := Y.Q)).symm (continuous_id.subtype_mk _) continuous_subtype_val Y.sf)
  choose w _ hw using fun t => (p1 fun y => (l t y).toAdd).1 ⟨(h t).1, by simp, by simp⟩
  replace p3 : (l true (w false)).toAdd = ε * om p Y.a Y.b (l true) (l false) := (congrFun (hw true) _).symm.trans ((p3 _ _).trans (by rw [hw, hw]; rfl))
  obtain ⟨s, cs, hs⟩ := exists_character_div_of_dvd (l true) (h _).1 (p3 ▸ (ε.isUnit.mul n).ne_zero) fun _ => p3 ▸ (ε.isUnit.mul n).dvd
  obtain ⟨σ, hσ⟩ := surjective_of_eq_ofAdd_one cs (g := w false) (toAdd.injective (mul_left_cancel₀ (p3 ▸ (ε.isUnit.mul n).ne_zero) ((hs _).symm.trans (mul_one _).symm))) (ofAdd (ε.isUnit.mul n).unit⁻¹.1)
  refine by_contra fun k => ?_
  obtain ⟨y, y1, y2⟩ := b0_c ci tr dy mx (B := B) (fun N oN nN => have := nN; have := N.quotient_finite_of_isOpen oN; IsPGroup.exists_card_eq (G := B ⧸ N) (QuotientGroup.mk_surjective.forall.2 fun g => by
      obtain ⟨q, i, rfl⟩ := dec g
      obtain ⟨x, v⟩ : (j q * b ^ i.1) ^ p ^ a ∈ j.range := (QuotientGroup.eq_one_iff _).1 (by
        rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := j.range) (j q)).2 ⟨q, rfl⟩, one_mul, ← QuotientGroup.mk_pow, pow_right_comm, bp, QuotientGroup.eq_one_iff]; exact j.range.pow_mem ⟨z, rfl⟩ _)
      obtain ⟨r, d⟩ := proP_surfaceGroup Y (N.comap j) (oN.preimage cj) inferInstance
      exact ⟨a + r, by rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, ← v, ← QuotientGroup.mk_pow, ← map_pow, QuotientGroup.eq_one_iff, ← d]; exact (N.comap j).pow_index_mem x⟩)) cj i o
    (eq_bot_iff.2 fun g m => Subtype.ext (li (MulEquiv.ext fun q => iJ ((JL _ q).trans ((mul_inv_eq_iff_eq_mul.2 (congrArg Subtype.val (m _ ⟨q, rfl⟩).symm)).trans (by simp; rfl)))))) (fun g => L g⁻¹) (fun g => ⟨by
      obtain ⟨v, d⟩ := exists_hasMultiplier_of_continuous pa (cL g⁻¹)
      rwa [show v = 1 from Units.ext (mul_right_cancel₀ n.ne_zero ((d.2 _ _ (h _).1 (h _).1).symm.trans (by simp only [om, Function.comp_apply, fun t => show ∀ y, l t (L g⁻¹ y) = _ from iv t g⁻¹, Units.val_one, one_mul])))] at d, hκ g⟩)
    (fun t => k ((t.ge (mem_top b)).imp fun q v => (LJ q).symm.trans (congrArg L (congrArg Subtype.val v)))) (ψ true) (c1 _) (σ := σ) ((DFunLike.congr_fun (c2 _) σ).trans ((hs σ).trans (by rw [hσ, p3]; exact (ε.isUnit.mul n).mul_val_inv)))
  obtain ⟨v, d⟩ := (isPairingDual_iff pa isOpen_univ (mem_top y) _).1 y1
  have := congrArg PadicInt.toZMod (p3.symm.trans ((congrArg toAdd (DFunLike.congr_fun (c2 _) _)).symm.trans (d ⟨w false, trivial⟩)))
  rw [p2, hw, map_mul _ v.1, map_neg, ← c2 false, show PadicInt.toZMod ((ψ false).comp j y).toAdd = 0 from y2 ((AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp (ψ false)) (continuous_padicInt_toZMod₂.comp (c1 _)), neg_zero, mul_zero, c2] at this
  exact ((ε.isUnit.mul n).map _).ne_zero this
end ProPGrothendieck.SO.W
