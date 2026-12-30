import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Representatives

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {G E ι : Type} [Group G] [Ring E] [MulSemiringAction G E] {H N K : Subgroup G} {x : E}
theorem trc_eq_finsum_representatives {r : ι → G} (h : IsCosetRepresentativeSystem₂ H N r) (hx : ∀ s ∈ H ⊓ N, s • x = x) : trc H N x = ∑ᶠ i, r i • x := by
  let f : ι → H ⧸ N.subgroupOf H := fun i => (⟨r i, h.1 i⟩ : H)
  have hf : Function.Bijective f := ⟨fun i j e => (h.2 _ (h.1 j)).unique (y₁ := i) (quotient_subgroupOf_eq_iff_inv_mul_mem.1 e :) (by simp), fun q => by
    obtain ⟨i, hi, -⟩ := h.2 _ q.out.2
    exact ⟨i, ((quotient_subgroupOf_eq_iff_inv_mul_mem (a := ⟨r i, h.1 i⟩)).2 hi).trans (QuotientGroup.out_eq' q)⟩⟩
  refine (finsum_eq_of_bijective f hf fun i => ?_).symm
  have m : (r i)⁻¹ * ((f i).out : G) ∈ N := (quotient_subgroupOf_eq_iff_inv_mul_mem (a := ⟨r i, h.1 i⟩)).1 (QuotientGroup.out_eq' (f i)).symm
  conv_lhs => rw [← hx _ ⟨H.mul_mem (H.inv_mem (h.1 i)) (f i).out.2, m⟩]
  rw [← mul_smul, mul_inv_cancel_left]
theorem ap_le (le : H ≤ K) (h : ∀ s ∈ K, ∃ u ∈ H, u⁻¹ * s ∈ N) (hx : ∀ s ∈ K ⊓ N, s • x = x) : T1 H N x ↔ T1 K N x := by
  have r : IsCosetRepresentativeSystem₂ K N fun q : H ⧸ N.subgroupOf H => (q.out : G) := ⟨fun q => le q.out.2, fun s hs => by
    obtain ⟨u, hu, m⟩ := h s hs
    exact (existsUnique_congr fun q => by rw [← mul_mem_cancel_right m]; simp [mul_assoc]).1 ((isCosetRepresentativeSystem_out H N).2 u hu)⟩
  have e := trc_eq_finsum_representatives r hx
  exact ⟨fun t => ⟨hx, e.trans t.2⟩, fun t => ⟨fun s hs => hx s ⟨le hs.1, hs.2⟩, e.symm.trans t.2⟩⟩
theorem ap_conj {g : G} (a : ∀ s, g * s * g⁻¹ ∈ H ↔ s ∈ K) (b : ∀ s, g * s * g⁻¹ ∈ N ↔ s ∈ N) (t : T1 H N x) : T1 K N (g⁻¹ • x) := by
  have r : IsCosetRepresentativeSystem₂ K N fun q : H ⧸ N.subgroupOf H => g⁻¹ * (q.out : G) * g := ⟨fun q => (a _).1 (by simp [mul_assoc]), fun s hs => by
    refine (existsUnique_congr fun i => ?_).1 ((isCosetRepresentativeSystem_out H N).2 _ ((a s).2 hs))
    rw [← b (_ * s)]; simp [mul_assoc]⟩
  have hx : ∀ s ∈ K ⊓ N, s • g⁻¹ • x = g⁻¹ • x := fun s hs => by
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]; exact t.1 _ ⟨(a s).2 hs.1, (b s).2 hs.2⟩
  refine ⟨hx, (trc_eq_finsum_representatives r hx).trans ?_⟩
  have := (DistribMulAction.toAddEquiv E g⁻¹).map_finsum fun q : H ⧸ N.subgroupOf H => (q.out : G) • x
  rw [t.2] at this
  simpa [mul_smul] using this.symm
end
section
variable {F E : Type} [Field F] [Field E] [Algebra F E]
theorem ap_open [IsGalois F E] (U : Set (E ≃ₐ[F] E)) {S : Set E} (hS : S.Finite) : IsOpen {s : E ≃ₐ[F] E | ∃ u ∈ U, ∀ x ∈ S, s x = u x} := by
  have : {s : E ≃ₐ[F] E | ∃ u ∈ U, ∀ x ∈ S, s x = u x} = ⋃ u ∈ U, (fun s => u⁻¹ * s) ⁻¹' {s : E ≃ₐ[F] E | ∀ x ∈ S, s x = x} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop, AlgEquiv.mul_apply]
    exact exists_congr fun u => and_congr_right fun _ => forall₂_congr fun x _ => (u.symm_apply_eq).symm
  rw [this]
  exact isOpen_biUnion fun u _ => (isOpen_setOf_fixes_of_finite hS).preimage (continuous_const_mul _)
theorem ap_closed [IsGalois F E] (R : E → E → Prop) : IsClosed {s : E ≃ₐ[F] E | ∀ x, R x (s x)} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun x => ⟨?_⟩
  convert ap_open {u : E ≃ₐ[F] E | ¬ R x (u x)} (Set.finite_singleton x) using 1
  exact Set.ext fun s => ⟨fun h => ⟨s, h, fun _ _ => rfl⟩, fun ⟨u, h, e⟩ k => h (e x rfl ▸ k)⟩
theorem exists_index_algEquiv_agree_on_finite [IsGalois F E] (R : ℕ → E → E → Prop) (hR : Antitone R) {S : Set E} (hS : S.Finite) :
    ∃ j, ∀ s : E ≃ₐ[F] E, (∀ x, R j x (s x)) → ∃ u : E ≃ₐ[F] E, (∀ i x, R i x (u x)) ∧ ∀ x ∈ S, s x = u x := by
  obtain ⟨j, hj⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((ap_open {u : E ≃ₐ[F] E | ∀ i x, R i x (u x)} hS).isClosed_compl.isCompact)
    (fun j => {s : E ≃ₐ[F] E | ∀ x, R j x (s x)}) (fun j => ap_closed _) (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro s ⟨h1, h2⟩
      exact h1 ⟨s, Set.mem_iInter.1 h2, fun _ _ => rfl⟩)
    (directed_of_isDirected_le fun i j hij s hs x => hR hij _ _ (hs x))
  exact ⟨j, fun s hs => by_contra fun h => (Set.eq_empty_iff_forall_notMem.1 hj) s ⟨h, hs⟩⟩
def ap_In (w : Valuation E NNReal) : Subgroup (E ≃ₐ[F] E) where
  carrier := {s | ∀ x, w x ≤ 1 → w (s x - x) < 1}
  one_mem' x _ := by simp
  mul_mem' {s t} hs ht x hx := by
    have h : w (t x) ≤ 1 := by simpa using w.map_add_le (ht x hx).le hx
    simpa using w.map_add_lt (hs _ h) (ht x hx)
  inv_mem' {s} hs x hx := by
    obtain ⟨y, rfl⟩ := s.surjective x
    have h : w y ≤ 1 := not_lt.1 fun h => by
      have h1 : w y⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
      have h2 : w (s y⁻¹) < 1 := by simpa only [sub_add_cancel] using w.map_add_lt (hs _ h1.le) h1
      have h0 : y ≠ 0 := by rintro rfl; simp at h
      rw [map_inv₀, map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using h0)] at h2
      exact h2.not_ge hx
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, Valuation.map_sub_swap]
    exact hs y h
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
def ap_G (j : ℕ) : Subgroup X.Au := X.PointwiseFixingSubgroup {X.c (X.ζ (c.a + j)), c.τ j}
theorem ap_z (m k : ℕ) : X.ζ (m + k) ^ p ^ k = X.ζ m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, (X.ep _).2, ih]
variable {c}
theorem ap_fix {j m : ℕ} (h : m ≤ j) {s : X.Au} (hs : s ∈ ap_G c j) : s (c.τ m) = c.τ m ∧ s (X.c (X.ζ m)) = X.c (X.ζ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  constructor
  · rw [← tau_add_pow_prime_pow c m k, map_pow, mem_pointwiseFixer_iff.1 hs _ (.inr rfl)]
  · rw [← ap_z m (c.a + k), map_pow, map_pow, add_left_comm, mem_pointwiseFixer_iff.1 hs _ (.inl rfl)]
theorem ap_G_le (j : ℕ) : ap_G c j ≤ c.G := fun _ h => mem_Fx_singleton_iff.2 (ap_fix j.zero_le h).1
theorem ap_H_le (j : ℕ) : c.H ≤ ap_G c j := pointwiseFixer_antitone (by rintro _ (rfl | rfl); exacts [.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩])
theorem ap_inv {s u : X.Au} {S : Set X.Ω} (h : ∀ x ∈ S, s x = u x) : u⁻¹ * s ∈ X.PointwiseFixingSubgroup S := mem_pointwiseFixer_iff.2 fun x hx => u.symm_apply_eq.2 (h x hx)
theorem ap_pi (cy : CyclotomicTowerNorms) (hp : p ≠ 2) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) : ∀ᶠ j in atTop, r ≤ ‖X.ζ (c.a + j) - 1‖ := by
  have pp : p.Prime := Fact.out
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).eventually (gt_mem_nhds (inv_pos.2 (Nat.cast_pos.2 pp.pos)))).mono fun j hj => not_lt.1 fun h => hj.not_ge ?_
  have a1 := c.pos
  rw [← (cy p X hp (c.a + j) (by omega)).1]
  refine (pow_le_pow_left₀ (norm_nonneg _) h.le _).trans (pow_le_pow_of_le_one h0 hr.le ?_)
  have := Nat.lt_pow_self (n := c.a + j - 1) pp.one_lt
  have := pp.two_le
  exact (show j ≤ _ by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2)
include ev hp
theorem ap_cpt (R : X.Ω → X.Ω → Prop) {S : Set X.Ω} (hS : S.Finite) :
    ∀ᶠ j in atTop, ∀ s ∈ ap_G c j, (∀ x, R x (s x)) → ∃ u ∈ c.H, (∀ x, R x (u x)) ∧ ∀ x ∈ S, s x = u x := by
  have := isGalois_intermediateField_of_mem ev hp c.tr (mem_adjoin_simple_self ℚ_[p] _)
  obtain ⟨j, hj⟩ := exists_index_algEquiv_agree_on_finite (F := ℚ_[p]⟮c.τ 0⟯) (fun j x y => R x y ∧ ∀ m ≤ j, x = c.τ m ∨ x = X.c (X.ζ m) → y = x)
    (fun i j hij x y h => ⟨h.1, fun m hm => h.2 m (hm.trans hij)⟩) hS
  refine eventually_atTop.2 ⟨j, fun k hk s hs hR => ?_⟩
  have h0 : s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮c.τ 0⟯ := by rw [Fx_adjoin_eq]; exact ap_G_le k hs
  obtain ⟨u, h1, h2⟩ := hj ((galEquivFixingSubgroup _).symm ⟨s, h0⟩) fun x => ⟨hR x, by
    rintro m hm (rfl | rfl); exacts [(ap_fix (hm.trans hk) hs).1, (ap_fix (hm.trans hk) hs).2]⟩
  refine ⟨(galEquivFixingSubgroup _ u).1, mem_pointwiseFixer_iff.2 ?_, fun x => (h1 0 x).1, h2⟩
  rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
  exacts [(h1 m _).2 m le_rfl (.inl rfl), (h1 m _).2 m le_rfl (.inr rfl)]
theorem ap_unr {S : Set X.Ω} (hS : c.IsFiniteStableSet S) (ab : c.IsUnramifiedOverTower S) : ∀ᶠ j in atTop, ∀ V ∈ c.Y, ∀ s ∈ ap_G c j ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, s • V = V → s ∈ X.PointwiseFixingSubgroup S := by
  have k : ∀ᶠ j in atTop, ∀ V ∈ c.Y, V ∈ X.PP (c.τ 0) {0} → ∀ s ∈ ap_G c j ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, s • V = V → s ∈ X.PointwiseFixingSubgroup S := by
    by_cases h : ∃ W ∈ c.Y, W ∈ X.PP (c.τ 0) {0}
    · obtain ⟨W, hW, hW0⟩ := h
      refine (ap_cpt (c := c) ev hp (fun x y => (y ∈ W ↔ x ∈ W) ∧ (x ∈ X.ConstantField₃ → y = x)) hS.1).mono fun j hj V _ hV0 s hs e => ?_
      obtain ⟨g, hg, rfl⟩ := (((ev p X hp).2 _ c.tr).2.1 0).2 V hV0 W hW0
      have hg' : g ∈ c.G := mem_Fx_singleton_iff.2 (mem_Fx_insert_iff.1 hg).1
      have h1 := Fx_Cs_normal.conj_mem s hs.2 g
      have h2 : (g * s * g⁻¹) • g • V = g • V := by rw [mul_smul, inv_smul_smul, mul_smul, e]
      obtain ⟨u, hu, h3, h4⟩ := hj (g * s * g⁻¹) (mem_pointwiseFixer_iff.2 (by
        rintro _ (rfl | rfl)
        · exact mem_Fx_Cs_iff.1 h1 _
        · obtain ⟨i, -, e⟩ := exists_apply_tau_eq_zeta_pow_mul c (inv_mem hg') j
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, map_mul s, map_pow, mem_Fx_Cs_iff.1 hs.2, (ap_fix le_rfl hs.1).1, ← e]
          simp)) fun x => ⟨by conv_lhs => rw [← h2, bas_smul_mem], mem_pointwiseFixer_iff.1 h1 x⟩
      have h5 := ab _ hW u (hg_iff.2 ⟨hu, mem_pointwiseFixer_iff.2 fun x => (h3 x).2⟩) (by
        ext x
        obtain ⟨y, rfl⟩ := u.surjective x
        rw [bas_smul_mem, (h3 y).1])
      exact (st_conj hS hg' s).1 (mem_pointwiseFixer_iff.2 fun x hx => (h4 x hx).trans (mem_pointwiseFixer_iff.1 h5 x hx))
    · exact .of_forall fun _ V a b => (h ⟨V, a, b⟩).elim
  refine k.mono fun j hj V hV s hs e => ?_
  by_cases h : X.ev V (c.τ 0) = 0
  · exact hj V hV ⟨hV.1, hV.2.1, h⟩ s hs e
  · exact ab V hV s ((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).2 ⟨fun m => tau_mem_unramified ev hp m V ⟨hV.1, hV.2.1, hV.2.2, h⟩ s
      (mem_Fx_insert_iff.2 ⟨(ap_fix j.zero_le hs.1).1, hs.2⟩) e, hs.2⟩) e
theorem ap_end (gm : MaximumPrinciple₂) (gb : TowerGroupStatement) {S : Set X.Ω} (hS : c.IsFiniteStableSet S) {M : NNReal} (hM : 1 < M) :
    ∀ᶠ j in atTop, ∀ w, c.LiesOverEnd w → ∃ x, T1 (ap_G c j ⊓ ap_In w) (X.PointwiseFixingSubgroup S) x ∧ w x ≤ M := by
  have k : ∀ b : NNReal, ∀ᶠ j in atTop, ∀ w, c.LiesOverEnd w → w (c.τ 0) = b → ∃ x, T1 (ap_G c j ⊓ ap_In w) (X.PointwiseFixingSubgroup S) x ∧ w x ≤ M := fun b => by
    by_cases h : ∃ v, c.LiesOverEnd v ∧ v (c.τ 0) = b
    · obtain ⟨v, hv, hb⟩ := h
      obtain ⟨x, t, hx⟩ := gb p X hp c v hv (c.H ⊓ ap_In v) S M (fun _ => Iff.rfl) hS hM
      refine (ap_cpt (c := c) ev hp (fun x y => v x ≤ 1 → v (y - x) < 1) (hS.1.insert x)).mono fun j hj w hw e => ?_
      have t' : T1 (ap_G c j ⊓ ap_In v) (X.PointwiseFixingSubgroup S) x := (ap_le (inf_le_inf_right _ (ap_H_le j)) (fun s hs => by
        obtain ⟨u, a1, a2, a3⟩ := hj s hs.1 hs.2
        exact ⟨u, ⟨a1, a2⟩, ap_inv fun y hy => a3 y (.inr hy)⟩) fun s hs => by
        obtain ⟨u, a1, a2, a3⟩ := hj s hs.1.1 hs.1.2
        exact (a3 x (.inl rfl)).trans (t.1 u ⟨⟨a1, a2⟩, mem_pointwiseFixer_iff.2 fun y hy => (a3 y (.inr hy)).symm.trans (mem_pointwiseFixer_iff.1 hs.2 y hy)⟩)).1 t
      obtain ⟨g, hg, hw⟩ := (gm p X hp c).2.2 v w hv hw (hb.trans e.symm)
      have g1 := ap_H_le j (tower_Hg_le_H c hg)
      refine ⟨g⁻¹ • x, ap_conj (fun s => and_congr ?_ ?_) (st_conj hS (ap_G_le j g1)) t', by simpa [hw] using hx⟩
      · exact (mul_mem_cancel_right (inv_mem g1)).trans (mul_mem_cancel_left g1)
      · exact g.surjective.forall.trans (forall_congr' fun y => by simp [hw])
    · exact .of_forall fun _ V a b => (h ⟨V, a, b⟩).elim
  filter_upwards [k ‖(1 : Qb p)‖₊, k ‖c.ϖ‖₊] with j h1 h2 w hw
  obtain ⟨b, -, rfl | rfl, e⟩ := hw.2
  exacts [h1 w hw (by simpa using e 0), h2 w hw (by simpa using e 0)]
end
theorem tameCover_ap0 : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → MaximumPrinciple₂ → TowerGroupStatement → APa → ChartAlmostPurity := fun ev cy ku gm gb ap p _ X hp c S M hS ab hM => by
  lift M to NNReal using zero_le_one.trans hM.le
  obtain ⟨N, h1, h2⟩ := exists_between (show 1 < M from hM)
  have M0 : (0 : ℝ) < M := zero_lt_one.trans hM
  obtain ⟨j, ⟨a1, a2⟩, a3, a4⟩ := (((ap_unr ev hp hS ab).and (ap_end ev hp gm gb hS h1)).and
    ((ap_pi (c := c) cy hp (r := N / M) (by positivity) ((div_lt_one M0).2 h2)).and (ap_cpt (c := c) ev hp (fun _ _ => True) hS.1))).exists
  obtain ⟨c', e1, e2, e3, -, -, e4⟩ := (ku p X hp c).2.2.2 j
  have e0 : c'.τ 0 = c.τ j := by simpa using e1 0
  have eB : c'.Bd = c.Bd := by ext; simp only [AnnulusChart.Bd, e3]
  obtain ⟨n, a, b, x, t, r1, r2, r3⟩ := ap p X hp c' S M (ap_G c j) (by rw [e0, e2]; rfl)
    ⟨hS.1, fun s hs => hS.2 s (mem_Fx_singleton_iff.2 (by rw [← tau_pow_prime_pow_eq_tau_zero c j, map_pow, ← e0, mem_Fx_singleton_iff.1 hs]))⟩ (e3 ▸ a1) fun w hw I hI => by
      obtain rfl : I = ap_G c j ⊓ ap_In w := Subgroup.ext hI
      obtain ⟨x, t, hx⟩ := a2 w (e4 ▸ hw)
      exact ⟨x, t, hx.trans (by rw [e2]; exact (div_le_iff₀' M0).1 a3)⟩
  rw [eB] at r1 r2
  exact ⟨n, a, b, x, (ap_le (ap_H_le j) (fun s hs => (a4 s hs fun _ => trivial).imp fun u h => ⟨h.1, ap_inv h.2.2⟩) t.1).2 t, r1,
    fun i => ⟨(r2 i).1, (r2 i).2.1, fun s hs => (r2 i).2.2 s ⟨ap_H_le j hs.1, hs.2⟩⟩, fun s hs => r3 s (ap_H_le j hs)⟩
end ProPGrothendieck.SenTheoryCharts
