import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm.CentralSeriesTerminates

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
open scoped commutatorElement IsMulCommutative
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_det_pow {Z : Type} [Group Z] (c : Z) (hc : c ^ p = 1) (u v : ZMod p) :
    c ^ (u + v).val = c ^ u.val * c ^ v.val := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hc]

def a3_det_E {Z κ : Type} [CommGroup Z] (S : Finset κ) (c : κ → Z) (e : κ → ZMod p) : Z :=
  ∏ k ∈ S, c k ^ (e k).val

theorem a3_det_E_add {Z κ : Type} [CommGroup Z] (S : Finset κ) (c : κ → Z) (hc : ∀ k, c k ^ p = 1)
    (e e' : κ → ZMod p) : a3_det_E p S c (e + e') = a3_det_E p S c e * a3_det_E p S c e' := by
  unfold a3_det_E
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => a3_det_pow p _ (hc k) _ _

theorem a3_det_E_zero {Z κ : Type} [CommGroup Z] (S : Finset κ) (c : κ → Z) :
    a3_det_E p S c 0 = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp [a3_det_E]

theorem a3_det_E_neg {Z κ : Type} [CommGroup Z] (S : Finset κ) (c : κ → Z) (hc : ∀ k, c k ^ p = 1)
    (e : κ → ZMod p) : a3_det_E p S c (-e) = (a3_det_E p S c e)⁻¹ := by
  have h := a3_det_E_add p S c hc e (-e)
  rw [add_neg_cancel, a3_det_E_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem a3_det_comm_pow {Q : Type} [Group Q] (a b : Q) (h : Commute ⁅a, b⁆ a) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ⁅a ^ n * a, b⁆ = a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹ * ⁅a ^ n, b⁆ := by
      simp only [commutatorElement_def]
      group
    have e2 : a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹ = ⁅a, b⁆ := by
      rw [← (h.pow_right n).eq, mul_inv_cancel_right]
    rw [pow_succ, e1, e2, ih, pow_succ']

theorem a3_det_gen {G : Type} [Group G] {ι : Type} (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (W : Subgroup G) [W.Normal]
    (h : ∀ s t, ⁅x s, x t⁆ ∈ W) (a b : G) : ⁅a, b⁆ ∈ W := by
  let φ : G →* G ⧸ W := QuotientGroup.mk' W
  have h0 : ∀ s t, Commute (φ (x s)) (φ (x t)) := by
    intro s t
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (h s t)
  have h1 : ∀ t, ∀ a : G, Commute (φ a) (φ (x t)) := by
    intro t a
    have ha : a ∈ Subgroup.closure (Set.range x) := by rw [hx]; exact Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact h0 s t
    | one => rw [map_one]; exact Commute.one_left _
    | mul y y' _ _ hy hy' => rw [map_mul]; exact hy.mul_left hy'
    | inv y _ hy => rw [map_inv]; exact hy.inv_left
  have h2 : ∀ a b : G, Commute (φ a) (φ b) := by
    intro a b
    have hb : b ∈ Subgroup.closure (Set.range x) := by rw [hx]; exact Subgroup.mem_top b
    induction hb using Subgroup.closure_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact h1 s a
    | one => rw [map_one]; exact Commute.one_right _
    | mul y y' _ _ hy hy' => rw [map_mul]; exact hy.mul_right hy'
    | inv y _ hy => rw [map_inv]; exact hy.inv_right
  have h3 := h2 a b
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at h3
  exact (QuotientGroup.eq_one_iff _).1 h3

theorem a3_det {G : Type} [Group G] [Finite G] {ι : Type} [Fintype ι] [LinearOrder ι] (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤)
    (l : ι → G → ZMod p) (hl : ∀ i a b, l i (a * b) = l i a + l i b)
    (hlx : ∀ i j, l i (x j) = if i = j then 1 else 0)
    (T : ι → ι → G → ZMod p) (hT : ∀ i j a b, T i j (a * b) = T i j a + T i j b + l i a * l j b)
    (z : G) (hz : z ∈ commutator G) (hTz : ∀ i j, T i j z = 0) :
    z ∈ ⁅lam p G 1, (⊤ : Subgroup G)⁆ := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hn1 : (lam p G 1).Normal := lowerPCentralSeries_normal p G 1
  generalize hN : ⁅lam p G 1, (⊤ : Subgroup G)⁆ = N
  have hNn : N.Normal := by rw [← hN]; exact Subgroup.commutator_normal _ _
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective N
  have descentField1 : ∀ a ∈ lam p G 1, π a ∈ Subgroup.center (G ⧸ N) := by
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := hπs q
    have h : ⁅a, g⁆ ∈ N := by
      rw [← hN]; exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top g)
    have h2 : π ⁅a, g⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2.symm
  have hcomm : ∀ a b : G, ⁅a, b⁆ ∈ lam p G 1 := fun a b =>
    commutator_le_lowerPCentralSeries_succ p G 0 (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have hpow : ∀ a : G, a ^ p ∈ lam p G 1 := fun a => pow_mem_lowerPCentralSeries_succ p G 0 (Subgroup.mem_top a)
  let c : ι × ι → Subgroup.center (G ⧸ N) := fun k => ⟨π ⁅x k.1, x k.2⁆, descentField1 _ (hcomm _ _)⟩
  have hc : ∀ k, c k ^ p = 1 := by
    intro k
    apply Subtype.ext
    show (π ⁅x k.1, x k.2⁆) ^ p = 1
    have hk : Commute ⁅π (x k.1), π (x k.2)⁆ (π (x k.1)) := by
      rw [← map_commutatorElement]
      exact ((Subgroup.mem_center_iff.1 (descentField1 _ (hcomm _ _))) _).symm
    rw [map_commutatorElement, ← a3_det_comm_pow _ _ hk p, ← map_pow,
      commutatorElement_eq_one_iff_mul_comm]
    exact ((Subgroup.mem_center_iff.1 (descentField1 _ (hpow _))) _).symm
  have hl1 : ∀ i, l i 1 = 0 := by
    intro i
    have h := hl i 1 1
    rw [mul_one] at h
    linear_combination -h
  have hlinv : ∀ i a, l i a⁻¹ = - l i a := by
    intro i a
    have h := hl i a a⁻¹
    rw [mul_inv_cancel, hl1] at h
    linear_combination -h
  have hlc : ∀ i (a b : G), l i ⁅a, b⁆ = 0 := by
    intro i a b
    rw [commutatorElement_def, hl, hl, hl, hlinv, hlinv]
    ring
  have hT1 : ∀ i j, T i j 1 = 0 := by
    intro i j
    have h := hT i j 1 1
    rw [mul_one, hl1, hl1] at h
    linear_combination -h
  have hTc : ∀ i j (a b : G), T i j ⁅a, b⁆ = l i a * l j b - l i b * l j a := by
    intro i j a b
    have h1 := hT i j ⁅a, b⁆ (b * a)
    have e : ⁅a, b⁆ * (b * a) = a * b := by
      simp only [commutatorElement_def]
      group
    rw [e, hlc, hT i j a b, hT i j b a] at h1
    linear_combination -h1
  let S : Finset (ι × ι) := Finset.univ.filter fun k => k.1 < k.2
  let τ : G → ι × ι → ZMod p := fun z k => T k.1 k.2 z
  let W : Subgroup G :=
    { carrier := {z | (∀ i, l i z = 0) ∧ π z = ((a3_det_E p S c (τ z) : Subgroup.center (G ⧸ N)) : G ⧸ N)}
      mul_mem' := by
        rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        refine ⟨fun i => by rw [hl, ha1, hb1, add_zero], ?_⟩
        have e : τ (a * b) = τ a + τ b := by
          funext k
          show T k.1 k.2 (a * b) = T k.1 k.2 a + T k.1 k.2 b
          rw [hT, ha1]
          ring
        rw [e, a3_det_E_add p S c hc, map_mul, ha2, hb2, Subgroup.coe_mul]
      one_mem' := by
        refine ⟨hl1, ?_⟩
        have e : τ 1 = 0 := by
          funext k
          exact hT1 _ _
        rw [e, a3_det_E_zero, map_one, Subgroup.coe_one]
      inv_mem' := by
        rintro a ⟨ha1, ha2⟩
        refine ⟨fun i => by rw [hlinv, ha1, neg_zero], ?_⟩
        have e : τ a⁻¹ = - τ a := by
          funext k
          show T k.1 k.2 a⁻¹ = - T k.1 k.2 a
          have h := hT k.1 k.2 a a⁻¹
          rw [mul_inv_cancel, hT1, ha1] at h
          linear_combination -h
        rw [e, a3_det_E_neg p S c hc, map_inv, ha2, Subgroup.coe_inv] }
  have hWmem : ∀ z, z ∈ W ↔ (∀ i, l i z = 0) ∧
      π z = ((a3_det_E p S c (τ z) : Subgroup.center (G ⧸ N)) : G ⧸ N) := fun z => Iff.rfl
  have hWn : W.Normal := by
    constructor
    intro z hz g
    rw [hWmem] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    have hlz : ∀ i, l i (g * z * g⁻¹) = 0 := by
      intro i
      rw [hl, hl, hlinv, h1]
      ring
    refine ⟨hlz, ?_⟩
    have e : τ (g * z * g⁻¹) = τ z := by
      funext k
      show T k.1 k.2 (g * z * g⁻¹) = T k.1 k.2 z
      have a1 := hT k.1 k.2 (g * z * g⁻¹) g
      have a2 := hT k.1 k.2 g z
      rw [inv_mul_cancel_right, hlz] at a1
      rw [h1] at a2
      linear_combination a2 - a1
    rw [e, map_mul, map_mul, map_inv, h2,
      Subgroup.mem_center_iff.1 (a3_det_E p S c (τ z)).2 (π g), mul_inv_cancel_right]
  have hlt : ∀ s t, s < t → ⁅x s, x t⁆ ∈ W := by
    intro s t hst
    rw [hWmem]
    refine ⟨fun i => hlc _ _ _, ?_⟩
    have e : a3_det_E p S c (τ ⁅x s, x t⁆) = c (s, t) := by
      unfold a3_det_E
      rw [Finset.prod_eq_single (s, t)]
      · have : τ ⁅x s, x t⁆ (s, t) = 1 := by
          show T s t ⁅x s, x t⁆ = 1
          rw [hTc, hlx, hlx, hlx, hlx]
          simp [hst.ne, hst.ne']
        rw [this, ZMod.val_one, pow_one]
      · rintro ⟨s', t'⟩ hb hne
        have hb' : s' < t' := (Finset.mem_filter.1 hb).2
        have : τ ⁅x s, x t⁆ (s', t') = 0 := by
          show T s' t' ⁅x s, x t⁆ = 0
          rw [hTc, hlx, hlx, hlx, hlx]
          by_cases h1 : s' = s
          · subst h1
            have h2 : t' ≠ t := fun h => hne (by rw [h])
            simp [h2, hst.ne]
          · by_cases h3 : s' = t
            · subst h3
              have h4 : t' ≠ s := fun h => by
                subst h
                exact absurd hst (not_lt.2 hb'.le)
              simp [h1, h4]
            · simp [h1, h3]
        rw [this, ZMod.val_zero, pow_zero]
      · intro h
        exact absurd (show (s, t) ∈ S from Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩) h
    rw [e]
  have hall : ∀ s t, ⁅x s, x t⁆ ∈ W := by
    intro s t
    rcases lt_trichotomy s t with h | h | h
    · exact hlt s t h
    · rw [h, commutatorElement_self]; exact W.one_mem
    · rw [← commutatorElement_inv]; exact W.inv_mem (hlt t s h)
  have hzW : z ∈ W := by
    rw [commutator_def] at hz
    exact (Subgroup.commutator_le.2 fun a _ b _ => a3_det_gen x hx W hall a b) hz
  have e : τ z = 0 := by
    funext k
    exact hTz _ _
  have h5 := ((hWmem z).1 hzW).2
  rw [e, a3_det_E_zero, Subgroup.coe_one] at h5
  exact (QuotientGroup.eq_one_iff _).1 h5

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
