import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical Topology
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U O : Subgroup Q}

theorem exists_extension_of_continuous_additive {A : Type} [AddGroup A] [TopologicalSpace A] (o : IsOpen (U : Set Q)) {m : U → A} (c : Continuous m) (a : ∀ x y, m (x * y) = m x + m y) :
    ∃ l : Q → A, IsZeroExtendedHom U l ∧ ∀ x : U, l x = m x := by
  refine ⟨fun y => if h : y ∈ U then m ⟨y, h⟩ else 0, ⟨continuous_iff_continuousAt.2 fun y => ?_, fun x h => dif_neg h, fun x h y h' => ?_⟩, fun x => dif_pos x.2⟩
  · by_cases h : y ∈ U
    · refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (o.mem_nhds h)
      exact c.congr fun x => (show (if h : x.1 ∈ U then m ⟨x.1, h⟩ else 0) = m x from dif_pos x.2).symm
    · exact (continuousAt_const (y := 0)).congr (mem_of_superset ((U.isClosed_of_isOpen o).isOpen_compl.mem_nhds h) fun x h => (show (if h : x ∈ U then m ⟨x, h⟩ else 0) = 0 from dif_neg h).symm)
  · simp only [dif_pos h, dif_pos h', dif_pos (mul_mem h h')]
    exact a ⟨x, h⟩ ⟨y, h'⟩

omit [IsTopologicalGroup Q] in
theorem additive_on_subgroup_map_pow₄ {l : Q → ℤ_[p]} (h : IsZeroExtendedHom U l) {x : Q} (m : x ∈ U) (n : ℕ) : l (x ^ n) = n * l x := by
  induction n with
  | zero => simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
  | succ n ih => rw [pow_succ, h.2.2 _ (pow_mem m n) _ m, ih]; push_cast; ring

theorem normal_of_cr₂ (h : IsOpenCharacteristicSubgroup O) : O.Normal := ⟨fun u m s => h.2 (MulAut.conj s) (show Continuous fun x => s * x * s⁻¹ by fun_prop) u m⟩

omit hp [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem isPGroup_quotient_subgroupOf [O.Normal] {n : ℕ} (i : O.index = p ^ n) (U : Subgroup Q) : IsPGroup p (U ⧸ O.subgroupOf U) := fun q => by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨n, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← i]; exact O.pow_index_mem g.1⟩

theorem isLocallyConstant_quotient_mk_of_isOpen₆ [O.Normal] (o : IsOpen (O : Set Q)) : IsLocallyConstant (QuotientGroup.mk' O) := by
  have := QuotientGroup.discreteTopology o
  exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

omit hp in
theorem classUpToUnit_cnt [CompactSpace Q] {g : ℕ} {a b : Fin g → Q} (pp : ProP p Q) (h : IsProPSurfaceGroup p a b) : {N : Subgroup Q | IsOpenCharacteristicSubgroup N}.Countable := by
  refine (Set.countable_iUnion fun k : ℕ => Set.countable_iUnion fun P : {P : Subgroup (Equiv.Perm (Fin k)) // IsPGroup p P} =>
    ((Set.Finite.of_injOn (f := fun t : Q →* P.1 => (t ∘ a, t ∘ b)) (s := {t | IsLocallyConstant t}) (Set.mapsTo_univ _ _)
      (fun s hs t ht e => FinitelyGeneratedFields.et_uniq h P.2 s t hs ht (congrArg Prod.fst e) (congrArg Prod.snd e)) Set.finite_univ).image MonoidHom.ker).countable).mono fun N c => ?_
  have := normal_of_cr₂ c
  have := N.quotient_finite_of_isOpen c.1
  obtain ⟨n, hn⟩ := pp N c.1 inferInstance
  let t := (Finite.equivFin (Q ⧸ N)).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (Q ⧸ N) (Q ⧸ N))
  have i : Function.Injective t := fun _ _ e => MulAction.toPerm_injective ((Finite.equivFin (Q ⧸ N)).permCongrHom.injective e)
  exact Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨⟨t.range, (IsPGroup.of_card (G := Q ⧸ N) hn).of_surjective _ t.rangeRestrict_surjective⟩,
    t.rangeRestrict.comp (QuotientGroup.mk' N), (isLocallyConstant_quotient_mk_of_isOpen₆ c.1).comp t.rangeRestrict,
      by rw [← MonoidHom.comap_ker, MonoidHom.ker_rangeRestrict, t.ker_eq_bot_iff.2 i, MonoidHom.comap_bot, QuotientGroup.ker_mk']⟩⟩

variable (p U) in
def dsK (t : Q) : Set Q := {y | ∃ u : ℤ_[p], ‖u‖ = 1 ∧ y ∈ U ∧ ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l y = u * l t}

theorem isClosed_classUpToUnit (o : IsOpen (U : Set Q)) (t : Q) : IsClosed (dsK p U t) := by
  have : IsClosed {z : ℤ_[p] × Q | ‖z.1‖ = 1 ∧ z.2 ∈ U ∧ ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l z.2 = z.1 * l t} := by
    refine (isClosed_eq (by fun_prop) continuous_const).inter (((U.isClosed_of_isOpen o).preimage continuous_snd).inter ?_)
    change IsClosed {z : ℤ_[p] × Q | ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l z.2 = z.1 * l t}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun h => isClosed_eq (h.1.comp continuous_snd) (by fun_prop)
  convert isClosedMap_snd_of_compactSpace _ this using 1
  ext y
  exact ⟨fun ⟨u, h⟩ => ⟨(u, y), h, rfl⟩, by rintro ⟨⟨u, _⟩, h, rfl⟩; exact ⟨u, h⟩⟩

theorem classUpToUnit_subset_of_le {U' : Subgroup Q} (o : IsOpen (U' : Set Q)) (le : U' ≤ U) {t t' : Q} (m : t' ∈ U') {c : ℤ_[p]} (c1 : ‖c‖ = 1)
    (h : ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l t' = c * l t) : dsK p U' t' ⊆ dsK p U t := by
  rintro y ⟨u, u1, y1, y2⟩
  refine ⟨u * c, by rw [norm_mul, u1, c1, one_mul], le y1, fun l hl => ?_⟩
  obtain ⟨l', h1, h2⟩ := exists_extension_of_continuous_additive o (m := fun x => l x) (hl.1.comp continuous_subtype_val) fun x y => hl.2.2 _ (le x.2) _ (le y.2)
  have := y2 l' h1
  rw [h2 ⟨y, y1⟩, h2 ⟨t', m⟩] at this
  rw [this, h l hl, mul_assoc]

theorem exists_zpow_inv_mul_mem_of_characters (o : IsOpen (U : Set Q)) {g : ℕ} {a b : Fin g → U} (sf : IsProPSurfaceGroup p a b) [O.Normal] (oO : IsOpen (O : Set Q)) {n : ℕ} (i : O.index = p ^ n)
    {t y : Q} (m : t ∈ U) (k : y ∈ dsK p U t) (h : ∀ f : Q → ZMod p, IsZeroExtendedHom U f → (∀ z ∈ O, f z = 0) → f t = 0 → f = 0) :
    ∀ q ∈ U, ∃ j : ℤ, (y ^ j)⁻¹ * q ∈ O := by
  have : O.FiniteIndex := ⟨i ▸ pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨u, u1, y1, y2⟩ := k
  have top : Subgroup.zpowers (QuotientGroup.mk' (O.subgroupOf U) ⟨y, y1⟩) = ⊤ := by
    by_contra ne
    obtain ⟨φ, f1, f2⟩ := HyperbolicCurves.gr_char (isPGroup_quotient_subgroupOf i U) ne
    let ψ := φ.comp (QuotientGroup.mk' _)
    have lc : IsLocallyConstant ψ := (isLocallyConstant_quotient_mk_of_isOpen₆ (O := O.subgroupOf U) (oO.preimage continuous_subtype_val)).comp φ
    obtain ⟨f, g1, g2⟩ := exists_extension_of_continuous_additive o (m := fun x => (ψ x).toAdd) (lc.comp Multiplicative.toAdd).continuous fun x y => by simp
    obtain ⟨L, cL, l1, l2⟩ := FinitelyGeneratedFields.et_ex sf (fun i => ((ψ (a i)).toAdd.val : ℕ)) fun i => ((ψ (b i)).toAdd.val : ℕ)
    obtain ⟨l, h1, h2⟩ := exists_extension_of_continuous_additive o (m := fun x => (L x).toAdd) (continuous_toAdd.comp cL) fun x y => by simp
    let r : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative
    have er : ∀ z, (r z).toAdd = PadicInt.toZMod z.toAdd := fun _ => rfl
    have e : r.comp L = ψ := FinitelyGeneratedFields.et_uniq sf (IsPGroup.of_card (n := 1) (by simp)) _ _
      ((HyperbolicCurves.gr_lc.comp_continuous (continuous_toAdd.comp cL)).comp Multiplicative.ofAdd) lc
      (funext fun i => Multiplicative.toAdd.injective (by simp [er, l1])) (funext fun i => Multiplicative.toAdd.injective (by simp [er, l2]))
    have e2 : ∀ x : U, f x = PadicInt.toZMod (l x) := fun x => by rw [g2, h2, ← e]; rfl
    have fy : f y = 0 := (g2 ⟨y, y1⟩).trans (congrArg Multiplicative.toAdd (f1 (Subgroup.mem_zpowers _)))
    have ft : f t = 0 := by
      rw [e2 ⟨y, y1⟩, y2 l h1, map_mul] at fy
      exact (e2 ⟨t, m⟩).trans ((mul_eq_zero.1 fy).resolve_left ((PadicInt.isUnit_iff.2 u1).map _).ne_zero)
    have f0 := h f g1 (fun z hz => by
      by_cases o : z ∈ U
      · rw [g2 ⟨z, o⟩]
        have : QuotientGroup.mk' (O.subgroupOf U) ⟨z, o⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hz
        simp only [ψ, MonoidHom.comp_apply, this, map_one, toAdd_one]
      · exact g1.2.1 z o) ft
    refine f2 (eq_top_iff.2 fun q _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact Multiplicative.toAdd.injective ((g2 x).symm.trans (congrFun f0 _))
  intro q hq
  obtain ⟨j, hj⟩ := top.ge (Subgroup.mem_top (QuotientGroup.mk' (O.subgroupOf U) ⟨q, hq⟩))
  simp only [← map_zpow] at hj
  exact ⟨j, (QuotientGroup.eq (s := O.subgroupOf U)).1 hj⟩

theorem exists_transfer_relIndex_formula (o : IsOpen (U : Set Q)) [O.Normal] [O.FiniteIndex] (oO : IsOpen (O : Set Q)) {l : Q → ℤ_[p]} (h : IsZeroExtendedHom O l) :
    ∃ m : Q → ℤ_[p], IsZeroExtendedHom U m ∧ ∀ y ∈ U, ∀ n : ℕ, y ^ n ∈ O → (∀ q ∈ U, ∃ j : ℤ, (y ^ j)⁻¹ * q ∈ O) → n * m y = O.relIndex U * l (y ^ n) := by
  let _ := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have l1 : l 1 = 0 := by simpa using additive_on_subgroup_map_pow₄ h (one_mem _) 0
  obtain ⟨m, c, a, e⟩ := AbsoluteGenusZero.N.exists_transfer_additive_map (O.subgroupOf U) ((oO.preimage continuous_subtype_val).mem_nhds O.one_mem) (φ := fun x => l x)
    (fun x hx y hy => h.2.2 _ hx _ hy) ((h.1.comp continuous_subtype_val).tendsto' _ _ l1)
  obtain ⟨M, h1, h2⟩ := exists_extension_of_continuous_additive o c a
  refine ⟨M, h1, fun y hy n hn g => ?_⟩
  rw [← additive_on_subgroup_map_pow₄ h1 hy, h2 ⟨_, pow_mem hy n⟩, e _ hn, Finset.sum_congr rfl (g := fun _ => l (y ^ n)) fun q _ => ?_]
  · simp [Subgroup.relIndex, Subgroup.index]
  obtain ⟨j, hj⟩ := g _ q.out.2
  have i := h.2.2 _ (inv_mem hj) _ hj
  rw [inv_mul_cancel, l1] at i
  have : (q.out.1⁻¹ * y ^ n * q.out.1 : Q) = ((y ^ j)⁻¹ * q.out.1)⁻¹ * y ^ n * ((y ^ j)⁻¹ * q.out.1) := by group
  change l (q.out.1⁻¹ * y ^ n * q.out.1) = _
  rw [this, h.2.2 _ (mul_mem (inv_mem hj) hn) _ hj, h.2.2 _ (inv_mem hj) _ hn]
  linear_combination -i

theorem fo_pow_of_cyclic_quotient {P : Subgroup (MulAut Q)} (cP : ∀ k ∈ P, Continuous k) (o : IsOpen (U : Set Q)) (cr : IsOpenCharacteristicSubgroup O) [O.FiniteIndex] {t y : Q} (k : y ∈ dsK p U t)
    (fo : HomologyLineHasFiniteOrbit p P U t) (g : ∀ q ∈ U, ∃ j : ℤ, (y ^ j)⁻¹ * q ∈ O) {n : ℕ} (hn : y ^ n ∈ O) : HomologyLineHasFiniteOrbit p P O (y ^ n) := by
  have := normal_of_cr₂ cr
  obtain ⟨P', le, i, h⟩ := fo
  obtain ⟨u, -, y1, y2⟩ := k
  refine ⟨P', le, i, fun k hk => ⟨fun z => ⟨fun m => by simpa using cr.2 _ (cP _ (le (inv_mem hk))) _ m, cr.2 k (cP _ (le hk)) z⟩, fun l m hl hm => ?_⟩⟩
  obtain ⟨k1, k2⟩ := h k hk
  have y3 : ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l (k y) = u * l (k t) := fun l hl => y2 (l ∘ k) ⟨hl.1.comp (cP _ (le hk)), fun x n => hl.2.1 _ (mt (k1 x).1 n),
    fun x a z b => by simp only [Function.comp_apply, map_mul]; exact hl.2.2 _ ((k1 x).2 a) _ ((k1 z).2 b)⟩
  have g' : ∀ q ∈ U, ∃ j : ℤ, (k y ^ j)⁻¹ * q ∈ O := fun q hq => (g (k.symm q) ((k1 _).1 (by simpa using hq))).imp fun j a => by
    simpa using cr.2 k (cP _ (le hk)) _ a
  have hn' : k y ^ n ∈ O := by simpa using cr.2 k (cP _ (le hk)) _ hn
  obtain ⟨L, l1, l2⟩ := exists_transfer_relIndex_formula o cr.1 hl
  obtain ⟨M, m1, m2⟩ := exists_transfer_relIndex_formula o cr.1 hm
  have a1 := l2 y y1 n hn g
  have a2 := l2 _ ((k1 y).2 y1) n hn' g'
  have a3 := m2 y y1 n hn g
  have a4 := m2 _ ((k1 y).2 y1) n hn' g'
  have a5 := k2 L M l1 m1
  rw [y2 L l1] at a1
  rw [y3 L l1] at a2
  rw [y2 M m1] at a3
  rw [y3 M m1] at a4
  have d : (O.relIndex U : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero d d)
  rw [map_pow, mul_mul_mul_comm, ← a1, ← a4, mul_mul_mul_comm (O.relIndex U : ℤ_[p]), ← a2, ← a3]
  linear_combination (n * u) ^ 2 * a5
end

theorem classUpToUnit_holds : DescentAlongLayers := by
  intro p hp Q _ _ _ _ _ _ g a b G p2 pp sf cG hG P _ cP S ne hS
  obtain ⟨⟨U₀, t₀, a₀⟩, m₀, mn⟩ := (measure fun s : Subgroup Q × Q × ℕ => s.2.2).wf.has_min S ne
  let T := {s : Subgroup Q × Q // (s.1, s.2, a₀) ∈ S}
  have st : ∀ (O : Subgroup Q) (s : T), ∃ s' : T, dsK p s'.1.1 s'.1.2 ⊆ dsK p s.1.1 s.1.2 ∧
      (IsOpenCharacteristicSubgroup O → ∀ y ∈ dsK p s'.1.1 s'.1.2, ∀ n : ℕ, y ^ n ∈ O → HomologyLineHasFiniteOrbit p P O (y ^ n)) := by
    intro O s
    by_cases cr : IsOpenCharacteristicSubgroup O
    swap
    · exact ⟨s, subset_rfl, fun h => absurd h cr⟩
    have := normal_of_cr₂ cr
    obtain ⟨n, hn⟩ := pp O cr.1 this
    have : O.FiniteIndex := ⟨hn ▸ pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨⟨⟨U, t⟩, m⟩, k, mi⟩ := (InvImage.wf (fun s : T => s.1.1.map (QuotientGroup.mk' O)) wellFounded_lt).has_min
      {s' : T | dsK p s'.1.1 s'.1.2 ⊆ dsK p s.1.1 s.1.2} ⟨s, fun _ h => h⟩
    obtain ⟨o, tU, -, fo, nx⟩ := hS U t a₀ m
    obtain ⟨h, x, χ, uv⟩ := IR.universalStatement_holds p Q g a b G p2 pp sf cG hG U o
    refine ⟨⟨(U, t), m⟩, k, fun _ y hy n hn' => fo_pow_of_cyclic_quotient cP o cr hy fo (exists_zpow_inv_mul_mem_of_characters o uv.2.1 cr.1 hn tU hy fun f f1 f2 f3 => by_contra fun f0 => ?_) hn'⟩
    obtain ⟨U', t', a', c, m', e, c0, v, r⟩ := nx f f1 f0 f3
    have a1 : ¬ a' < a₀ := mn _ m'
    obtain rfl : a' = a₀ := by omega
    have c1 : ‖c‖ = 1 := by rw [PadicInt.norm_eq_zpow_neg_valuation c0, show c.valuation = 0 by omega]; simp
    obtain ⟨o', tU', -⟩ := hS U' t' _ m'
    have le : U' ≤ U := fun z h => ((e z).1 h).1
    refine mi ⟨(U', t'), m'⟩ ((classUpToUnit_subset_of_le o' le tU' c1 r).trans k) (lt_of_le_not_ge (Subgroup.map_mono le) fun ge => f0 (funext fun z => ?_))
    by_cases zU : z ∈ U
    · obtain ⟨w, w1, w2⟩ := ge ⟨z, zU, rfl⟩
      have := f1.2.2 w (le w1) _ (mul_mem (inv_mem (le w1)) zU)
      rwa [mul_inv_cancel_left, ((e w).1 w1).2, f2 _ (QuotientGroup.eq.1 w2), add_zero] at this
    · exact f1.2.1 z zU
  choose F h1 h2 using st
  obtain ⟨O, hO⟩ := (classUpToUnit_cnt pp sf).exists_eq_range ⟨⊤, isOpen_univ, fun _ _ _ _ => trivial⟩
  let s : ℕ → T := fun n => Nat.rec ⟨(U₀, t₀), m₀⟩ (fun n z => F (O n) z) n
  have cl := fun n => isClosed_classUpToUnit (p := p) (hS _ _ _ (s n).2).1 (s n).1.2
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => dsK p (s n).1.1 (s n).1.2) (fun n => h1 (O n) (s n))
    (fun n => ⟨_, 1, norm_one, (hS _ _ _ (s n).2).2.1, fun _ _ => (one_mul _).symm⟩) (cl 0).isCompact cl
  refine ⟨x, ?_, fun N n cr m => ?_⟩
  · rintro rfl
    obtain ⟨u, u1, -, u2⟩ := Set.mem_iInter.1 hx 0
    obtain ⟨l, l1, l2⟩ := (hS _ _ _ (s 0).2).2.2.1
    have := u2 l l1
    rw [show l 1 = 0 by simpa using additive_on_subgroup_map_pow₄ l1 (one_mem _) 0] at this
    exact mul_ne_zero (norm_pos_iff.1 (by rw [u1]; exact one_pos)) l2 this.symm
  · obtain ⟨j, rfl⟩ := hO.le cr
    exact h2 (O j) (s j) cr x (Set.mem_iInter.1 hx (j + 1)) n m
end ProPGrothendieck.VirtuallySolubleAction
