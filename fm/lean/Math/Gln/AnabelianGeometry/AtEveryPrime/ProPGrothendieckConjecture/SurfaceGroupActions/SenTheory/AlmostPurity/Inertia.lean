import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Inertia
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
variable {c}

theorem eventually_le_norm_zeta_sub_one_atEveryPrime (cy : CyclotomicTowerNormsAtEveryPrime) (hp : 2 ≤ p) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) : ∀ᶠ j in atTop, r ≤ ‖X.ζ (c.a + j) - 1‖ := by
  have pp : p.Prime := Fact.out
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).eventually (gt_mem_nhds (inv_pos.2 (Nat.cast_pos.2 pp.pos)))).mono fun j hj => not_lt.1 fun h => hj.not_ge ?_
  have a1 := c.pos
  rw [← (cy p X hp (c.a + j) (by omega)).1]
  refine (pow_le_pow_left₀ (norm_nonneg _) h.le _).trans (pow_le_pow_of_le_one h0 hr.le ?_)
  have := Nat.lt_pow_self (n := c.a + j - 1) pp.one_lt
  have := pp.two_le
  exact (show j ≤ _ by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
variable (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p)
include ev hp

theorem ap_cpt_atEveryPrime (R : X.Ω → X.Ω → Prop) {S : Set X.Ω} (hS : S.Finite) :
    ∀ᶠ j in atTop, ∀ s ∈ ap_G c j, (∀ x, R x (s x)) → ∃ u ∈ c.H, (∀ x, R x (u x)) ∧ ∀ x ∈ S, s x = u x := by
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp c.tr (mem_adjoin_simple_self ℚ_[p] _)
  obtain ⟨j, hj⟩ := exists_index_algEquiv_agree_on_finite (F := ℚ_[p]⟮c.τ 0⟯) (fun j x y => R x y ∧ ∀ m ≤ j, x = c.τ m ∨ x = X.c (X.ζ m) → y = x)
    (fun i j hij x y h => ⟨h.1, fun m hm => h.2 m (hm.trans hij)⟩) hS
  refine eventually_atTop.2 ⟨j, fun k hk s hs hR => ?_⟩
  have h0 : s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮c.τ 0⟯ := by rw [Fx_adjoin_eq]; exact ap_G_le k hs
  obtain ⟨u, h1, h2⟩ := hj ((galEquivFixingSubgroup _).symm ⟨s, h0⟩) fun x => ⟨hR x, by
    rintro m hm (rfl | rfl); exacts [(ap_fix (hm.trans hk) hs).1, (ap_fix (hm.trans hk) hs).2]⟩
  refine ⟨(galEquivFixingSubgroup _ u).1, mem_pointwiseFixer_iff.2 ?_, fun x => (h1 0 x).1, h2⟩
  rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
  exacts [(h1 m _).2 m le_rfl (.inl rfl), (h1 m _).2 m le_rfl (.inr rfl)]

theorem ap_unr_atEveryPrime {S : Set X.Ω} (hS : c.IsFiniteStableSet S) (ab : c.IsUnramifiedOverTower S) : ∀ᶠ j in atTop, ∀ V ∈ c.Y, ∀ s ∈ ap_G c j ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, s • V = V → s ∈ X.PointwiseFixingSubgroup S := by
  have k : ∀ᶠ j in atTop, ∀ V ∈ c.Y, V ∈ X.PP (c.τ 0) {0} → ∀ s ∈ ap_G c j ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, s • V = V → s ∈ X.PointwiseFixingSubgroup S := by
    by_cases h : ∃ W ∈ c.Y, W ∈ X.PP (c.τ 0) {0}
    · obtain ⟨W, hW, hW0⟩ := h
      refine (ap_cpt_atEveryPrime (c := c) ev hp (fun x y => (y ∈ W ↔ x ∈ W) ∧ (x ∈ X.ConstantField₃ → y = x)) hS.1).mono fun j hj V _ hV0 s hs e => ?_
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
  · exact ab V hV s ((mem_Hg_iff_fixes_tau_and_mem_Fx_Cs c).2 ⟨fun m => tau_mem_unramified_atEveryPrime ev hp m V ⟨hV.1, hV.2.1, hV.2.2, h⟩ s
      (mem_Fx_insert_iff.2 ⟨(ap_fix j.zero_le hs.1).1, hs.2⟩) e, hs.2⟩) e

theorem ap_end_atEveryPrime (gm : MaximumPrinciple₂AtEveryPrime) (gb : TowerGroupStatementAtEveryPrime) {S : Set X.Ω} (hS : c.IsFiniteStableSet S) {M : NNReal} (hM : 1 < M) :
    ∀ᶠ j in atTop, ∀ w, c.LiesOverEnd w → ∃ x, T1 (ap_G c j ⊓ ap_In w) (X.PointwiseFixingSubgroup S) x ∧ w x ≤ M := by
  have k : ∀ b : NNReal, ∀ᶠ j in atTop, ∀ w, c.LiesOverEnd w → w (c.τ 0) = b → ∃ x, T1 (ap_G c j ⊓ ap_In w) (X.PointwiseFixingSubgroup S) x ∧ w x ≤ M := fun b => by
    by_cases h : ∃ v, c.LiesOverEnd v ∧ v (c.τ 0) = b
    · obtain ⟨v, hv, hb⟩ := h
      obtain ⟨x, t, hx⟩ := gb p X hp c v hv (c.H ⊓ ap_In v) S M (fun _ => Iff.rfl) hS hM
      refine (ap_cpt_atEveryPrime (c := c) ev hp (fun x y => v x ≤ 1 → v (y - x) < 1) (hS.1.insert x)).mono fun j hj w hw e => ?_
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

theorem tameCover_ap0_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CyclotomicTowerNormsAtEveryPrime → KummerTowerGroupAtEveryPrime → MaximumPrinciple₂AtEveryPrime → TowerGroupStatementAtEveryPrime → APaAtEveryPrime → ChartAlmostPurityAtEveryPrime := fun ev cy ku gm gb ap p _ X hp c S M hS ab hM => by
  lift M to NNReal using zero_le_one.trans hM.le
  obtain ⟨N, h1, h2⟩ := exists_between (show 1 < M from hM)
  have M0 : (0 : ℝ) < M := zero_lt_one.trans hM
  obtain ⟨j, ⟨a1, a2⟩, a3, a4⟩ := (((ap_unr_atEveryPrime ev hp hS ab).and (ap_end_atEveryPrime ev hp gm gb hS h1)).and
    ((eventually_le_norm_zeta_sub_one_atEveryPrime (c := c) cy hp (r := N / M) (by positivity) ((div_lt_one M0).2 h2)).and (ap_cpt_atEveryPrime (c := c) ev hp (fun _ _ => True) hS.1))).exists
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
