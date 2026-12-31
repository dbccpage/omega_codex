import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LinearSystemDegree
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters (fxI additiveOn_pow additiveOn_pow_index_mul)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {T : BranchedGaloisCover (Qb p) G}
  {δ : Subgroup G → (G → ℂ_[p]) → T.KK} {V : Subgroup G}

theorem weightOne_add_mul {w w' : G → ℂ_[p]} (h : HasWeightOneOn p T V w) (h' : HasWeightOneOn p T V w') (s : Qb p) :
    HasWeightOneOn p T V fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v := by
  classical
  obtain ⟨a1, a2, B, a3⟩ := h
  obtain ⟨b1, b2, B', b3⟩ := h'
  refine ⟨a1.add (continuousOn_const.mul b1), fun v hv v' hv' => ?_, insert (algebraMap _ _ s) (B ∪ B'), fun σ τ κ ho v hv => ?_⟩
  · simp only [a2 v hv v' hv', b2 v hv v' hv']; ring
  · have e : σ s = s := (algebraMap (Qb p) T.KK).injective ((ho.1 s).symm.trans (ho.2.2 _ (by simp)))
    simp only [a3 σ τ κ ⟨ho.1, ho.2.1, fun z hz => ho.2.2 z (by simp [hz])⟩ v hv,
      b3 σ τ κ ⟨ho.1, ho.2.1, fun z hz => ho.2.2 z (by simp [hz])⟩ v hv]
    rw [show ∀ a b : ℂ_[p], σ • (a + b) = σ • a + σ • b from smul_add σ, CrossedProductTowers.OM.absGalois_smul_mul, ← CrossedProductTowers.OM.algebraMap_galois_apply_eq_smul, e]
    ring

theorem weightOne_sum_and_form_sum (hδ : Del p T δ) (hV : IsOpen (V : Set G)) {n : ℕ} {u : Fin n → G → ℂ_[p]} (hu : ∀ i, HasWeightOneOn p T V (u i))
    (c : Fin n → Qb p) (S : Finset (Fin n)) : HasWeightOneOn p T V (fun v => ∑ i ∈ S, algebraMap (Qb p) ℂ_[p] (c i) * u i v) ∧
      δ V (fun v => ∑ i ∈ S, algebraMap (Qb p) ℂ_[p] (c i) * u i v) = ∑ i ∈ S, c i • δ V (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : HasWeightOneOn p T V fun _ => 0 := ⟨continuousOn_const, by simp, ∅, fun σ _ _ _ _ _ => by
      rw [show σ • (0 : ℂ_[p]) = 0 from smul_zero σ, mul_zero]⟩
    simpa using ⟨h0, ((hδ V hV).1 _ h0).2.1.2 fun _ _ => rfl⟩
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj, add_comm _ (Finset.sum S _)]
    exact ⟨weightOne_add_mul ih.1 (hu j) _, by rw [((hδ V hV).1 _ ih.1).2.2.1 _ _ (hu j), ih.2]⟩

theorem exists_weightOne_linearIndependent_forms (hδ : Del p T δ) (hV : IsOpen (V : Set G)) {n : ℕ} (h : Dim p T V n) :
    ∃ u : Fin n → G → ℂ_[p], (∀ i, HasWeightOneOn p T V (u i)) ∧ LinearIndependent (Qb p) fun i => δ V (u i) := by
  obtain ⟨u, h1, h2⟩ := h
  refine ⟨u, h1, Fintype.linearIndependent_iff.2 fun c hc => congrFun (h2 c ?_)⟩
  obtain ⟨a, b⟩ := weightOne_sum_and_form_sum hδ hV h1 c Finset.univ
  exact ((hδ V hV).1 _ a).2.1.1 (b.trans hc)

variable (δ V) in
def levelForms : Set T.KK := {z | ∃ w, HasWeightOneOn p T V w ∧ z = δ V w}

theorem action_mem_levelForms_of_conj_mem (hδ : Del p T δ) (hV : IsOpen (V : Set G)) {N : Subgroup G} (hN : IsOpen (N : Set G)) {d : G}
    (h : ∀ v ∈ N, d⁻¹ * v * d ∈ V) {z : T.KK} (hz : z ∈ levelForms δ V) : T.af d z ∈ levelForms δ N := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨a, b⟩ := ((hδ V hV).1 _ hw).2.2.2 N d hN h
  exact ⟨_, a, b.symm⟩

theorem levelForms_antitone (hδ : Del p T δ) (hV : IsOpen (V : Set G)) {N : Subgroup G} (hN : IsOpen (N : Set G)) (h : N ≤ V) :
    levelForms δ V ⊆ levelForms δ N := fun z hz => by
  simpa using action_mem_levelForms_of_conj_mem hδ hV hN (d := 1) (fun v hv => by simpa using h hv) hz

theorem ratioField_levelForms_le_fixedField (hδ : Del p T δ) (hV : IsOpen (V : Set G)) : ratioField (Qb p) (levelForms δ V) ≤ fx (Qb p) T.af V := by
  refine adjoin_le_iff.2 ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
  exact div_mem ((hδ V hV).1 _ hw).1 ((hδ V hV).1 _ hw').1

theorem action_mem_ratioField_levelForms_of_normal (hδ : Del p T δ) (hV : IsOpen (V : Set G)) (hN : V.Normal) (d : G) :
    ∀ z ∈ ratioField (Qb p) (levelForms δ V), T.af d z ∈ ratioField (Qb p) (levelForms δ V) := by
  let S : IntermediateField (Qb p) T.KK := ((ratioField (Qb p) (levelForms δ V)).toSubfield.comap (T.af d).toRingHom).toIntermediateField
    fun s => by
      show T.af d _ ∈ ratioField (Qb p) (levelForms δ V)
      rw [T.lin.1]
      exact IntermediateField.algebraMap_mem _ _
  have hS : ratioField (Qb p) (levelForms δ V) ≤ S := by
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    show T.af d (a / b) ∈ ratioField (Qb p) (levelForms δ V)
    have e : ∀ v ∈ V, d⁻¹ * v * d ∈ V := fun v hv => hN.conj_mem' v hv d
    exact subset_adjoin _ _ ⟨_, action_mem_levelForms_of_conj_mem hδ hV hV e ha, _, action_mem_levelForms_of_conj_mem hδ hV hV e hb, map_div₀ _ _ _⟩
  exact fun z hz => hS hz

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem dim_zpowers_sup_of_fixes_forms (hδ : Del p T δ) (hV : IsOpen (V : Set G)) (hN : V.Normal) {d : G} (hd : ∀ z ∈ levelForms δ V, T.af d z = z)
    {n : ℕ} (h : Dim p T V n) : Dim p T (Subgroup.zpowers d ⊔ V) n := by
  obtain ⟨u, h1, h2⟩ := h
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hn : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  refine ⟨fun i y => u i (y ^ V.index), fun i => ?_, fun c hc => h2 c fun v hv => mul_left_cancel₀ hn ?_⟩
  · have hI : d ∈ fxI V hN (u i) := fun v hv => by
      obtain ⟨-, -, a1, a2⟩ := (hδ V hV).1 _ (h1 i)
      obtain ⟨a3, a4⟩ := a2 V d hV fun v hv => hN.conj_mem' v hv d
      have a5 := ((hδ V hV).1 _ (weightOne_add_mul (h1 i) a3 (-1))).2.1.1 (by
        rw [a1 _ _ a3, a4, hd _ ⟨_, h1 i, rfl⟩]; simp) v hv
      simp only [map_neg, map_one] at a5
      linear_combination -a5
    obtain ⟨b1, b2, B, b3⟩ := h1 i
    refine ⟨b1.comp (continuous_pow V.index).continuousOn fun y _ => V.pow_index_mem y,
      fun y hy y' hy' => additiveOn_pow_index_mul hN b2 hI hy hy', B, fun σ τ κ ho y _ => ?_⟩
    show u i (κ y ^ V.index) = _
    rw [← map_pow, b3 σ τ κ ho _ (V.pow_index_mem y)]
  · rw [mul_zero, ← hc v (Subgroup.mem_sup_right hv), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [additiveOn_pow (h1 i).2.1 hv]
    ring

theorem eq_one_of_mul_eq_odd_prime_pow_of_bounds {q e i s k w : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h : e * i = q ^ k) (h9 : 9 ≤ e * i) (hs : 1 ≤ s)
    (h1 : e * i * s + 1 ≤ 2 * w) (h3 : w ≤ i * s + 1) : e = 1 := by
  have a2 : e ≠ 2 := fun a => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
    (Nat.prime_two.dvd_of_dvd_pow (Dvd.intro i (by rw [← h, a]) : 2 ∣ q ^ k))).symm
  have a0 : e ≠ 0 := fun a => by simp [a] at h9
  by_contra a1
  have a3 : 3 * (i * s) ≤ e * i * s := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have a4 : e * i * 1 ≤ e * i * s := Nat.mul_le_mul_left _ hs
  omega

omit [T2Space G] in
theorem exists_open_nine_le_index {w : G → ℂ_[p]} (hw : HasWeightOneOn p T V w) {v : G} (hv : v ∈ V) (h0 : w v ≠ 0) :
    ∃ N : Subgroup G, IsOpen (N : Set G) ∧ ∀ U ≤ N, IsOpen (U : Set G) → U.Normal → 9 ≤ U.index := by
  have h1 : v ^ (8).factorial ≠ 1 := fun e => by
    have a := additiveOn_pow hw.2.1 hv (8).factorial
    rw [e, ClosedSurfaceTowers.RatioFieldCharacters.additiveOn_one hw.2.1] at a
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 8)) h0 a.symm
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := v ^ (8).factorial)) h1.symm
  refine ⟨N.toSubgroup, N.isOpen', fun U hU ho hn => by_contra fun a => hN (hU ?_) rfl⟩
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U ho
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := U))) (show U.index ≤ 8 by omega)
  rw [hc, pow_mul]
  exact U.pow_mem (U.pow_index_mem v) c

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem branchedGaloisCover_trdeg_eq_one (T : BranchedGaloisCover (Qb p) G) : Algebra.trdeg (Qb p) T.KK = 1 := by
  obtain ⟨n, i1, i2, i3, -⟩ := T.curveCondition
  have := tower_isGalois_fixedField_top T
  rw [← trdeg_add_eq (Qb p) (fx (Qb p) T.af ⊤) (A := T.KK), SmoothCurveNoNode.TowerAssembly₂.trdeg_eq_one_of_isAlgebraic_ratFunc, trdeg_eq_zero, add_zero]

theorem ratioFields_form_family {r : ℕ} (hK : FreeTowerWeightOneDimension p G r) (hD : DeterminantWeightExists p G r) (hQ : CliffordRefinedBound (Qb p)) (hF : Fr p G r) (hS : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p)) (hδ : Del p T δ)
    (R : Subgroup G → ℕ → Prop) (h : HoldsForCofinalOpenNormal fun V => ∃ w, (rk V r ≤ 2 * w ∧ R V w) ∧ Dim p T V w) :
    Fam T (fun V n => ∃ w, R V w ∧ (rk V r < 2 * w → 2 * n ≤ rk V r + 1) ∧ n < rk V r) fun V => ratioField (Qb p) (levelForms δ V.toSubgroup) := by
  have hA := ga_holds₂ (Qb p) G T
  refine ⟨fun N V hle => adjoin.mono _ _ _ ?_, fun V d z hz => ⟨action_mem_ratioField_levelForms_of_normal hδ V.isOpen' V.isNormal' d z hz,
    fun hd => (hA.1 _ z).1 (ratioField_levelForms_le_fixedField hδ V.isOpen' hz) d hd⟩, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, levelForms_antitone hδ V.isOpen' N.isOpen' hle ha, b, levelForms_antitone hδ V.isOpen' N.isOpen' hle hb, rfl⟩
  obtain ⟨V0, -, o0, n0, w0, ⟨a0, -⟩, d0⟩ := h ⊤ isOpen_univ
  obtain ⟨u0, b0, c0⟩ := exists_weightOne_linearIndependent_forms hδ o0 d0
  have i0 : Fin w0 := ⟨0, by unfold rk at a0; omega⟩
  have g0 : δ V0 (u0 i0) ≠ 0 := c0.ne_zero i0
  obtain ⟨v, hv, h0⟩ : ∃ v ∈ V0, u0 i0 v ≠ 0 := by
    simpa using mt ((hδ V0 o0).1 _ (b0 i0)).2.1.2 g0
  obtain ⟨N1, o1, h1⟩ := exists_open_nine_le_index (b0 i0) hv h0
  refine ⟨⟨⟨V0, o0⟩, n0⟩, fun N => ?_⟩
  obtain ⟨V, hle, o, n, w, ⟨a, hR⟩, dm⟩ := h (N.toSubgroup ⊓ (V0 ⊓ N1)) (N.isOpen'.inter (o0.inter o1))
  have h9 := h1 V (fun x hx => (hle hx).2.2) o n
  have hr : 1 ≤ r - 1 := by have := hF.2.2.1; omega
  have h5 : 5 ≤ w := by
    have : 9 * 1 ≤ V.index * (r - 1) := Nat.mul_le_mul h9 hr
    unfold rk at a; omega
  refine ⟨⟨⟨V, o⟩, n⟩, fun x hx => (hle hx).1, fun d hd hz => ?_, ?_⟩
  · have e0 : T.af d (δ V0 (u0 i0)) = δ V0 (u0 i0) := (hA.1 _ _).1 ((hδ V0 o0).1 _ (b0 i0)).1 d hd
    have e1 := dim_zpowers_sup_of_fixes_forms hδ o n (d := d) (fun z hz' => by
      have := hz _ (subset_adjoin _ _ ⟨z, hz', _, levelForms_antitone hδ o0 o (fun x hx => (hle hx).2.1) ⟨_, b0 i0, rfl⟩, rfl⟩)
      rwa [map_div₀, e0, div_left_inj' g0] at this) dm
    have hW : V ≤ Subgroup.zpowers d ⊔ V := le_sup_right
    obtain ⟨m, m1, m2, -⟩ := hD hF T _ hS (Subgroup.isOpen_mono hW o)
    have e2 := Subgroup.relIndex_mul_index hW
    obtain ⟨k, hk⟩ := hF.2.1 V o n
    have e3 := eq_one_of_mul_eq_odd_prime_pow_of_bounds Fact.out hF.1 (e2.trans hk) (e2 ▸ h9) hr (e2 ▸ a) (((m2 w).1 e1).trans m1)
    exact Subgroup.relIndex_eq_one.1 e3 (Subgroup.mem_sup_left (Subgroup.mem_zpowers d))
  · obtain ⟨m, m1, m2, -⟩ := hD hF T V hS o
    obtain ⟨l, g, Ω, _, _, _, _, θ, Y, k1, k2, k3, k4, k5⟩ := hK hF T δ V hS hδ o ((m2 1).2 (by have := (m2 w).1 dm; omega))
    obtain ⟨u, b, c⟩ := exists_weightOne_linearIndependent_forms hδ o dm
    obtain ⟨n1, hn1⟩ := (hA.2.1 V o).1
    obtain ⟨n2, x1, x2, x3⟩ := exists_genus_ratioField_bounds hQ (branchedGaloisCover_trdeg_eq_one T) _ hn1 _ (ratioField_levelForms_le_fixedField hδ o) _ θ _ Y k3 h5 c (fun i => ⟨_, b i, rfl⟩)
      (fun j => ⟨_, k1 j, rfl⟩) (fun _ ⟨y, hy, e⟩ => e ▸ k2 y hy) k4 k5
    exact ⟨n2, ⟨w, hR, x2, x3 a⟩, x1⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem levelFamily_mono_bound {b b' : Subgroup G → ℕ → Prop} {Y} (h : Fam T b Y) (hb : ∀ V n, b V n → b' V n) : Fam T b' Y := by
  obtain ⟨h1, h2, V0, h3⟩ := h
  refine ⟨h1, h2, V0, fun N => ?_⟩
  obtain ⟨V, a1, a2, n, a3, a4⟩ := h3 N
  exact ⟨V, a1, a2, n, hb _ _ a3, a4⟩

theorem allFreeTowerLevelFamilyExists_of_weightOneForms (hL : allWeightOneForms) (hK : allExactCocycle) (hD : allDeterminantCharacter) (hQ : allBeyondCliffordBound) : allFreeTowerLevelFamilyExists := by
  intro p _ G _ _ _ _ _ _ r hF T hS
  obtain ⟨δ, hδ⟩ := hL p G r hF T hS
  have H := ratioFields_form_family (hK p G r) (hD p G r) (hQ _) hF hS hδ
  refine ⟨fun h => ⟨_, levelFamily_mono_bound (H (fun V w => rk V r < 2 * w) fun N o => ?_) fun V n ⟨w, a, b, _⟩ => b a⟩,
    fun h => ⟨_, levelFamily_mono_bound (H (fun _ _ => True) fun N o => ?_) fun V n ⟨w, _, _, c⟩ => c⟩⟩
  · obtain ⟨V, a1, a2, a3, w, a4, a5⟩ := h N o
    exact ⟨V, a1, a2, a3, w, ⟨a4.le, a4⟩, a5⟩
  · obtain ⟨V, a1, a2, a3, w, a4, a5⟩ := h N o
    exact ⟨V, a1, a2, a3, w, ⟨a4, trivial⟩, a5⟩

example (r : ℕ) : (∀ (T : BranchedGaloisCover (Qb p) G) (ε : Bool), T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (fun _ _ => True) → Fr p G r →
    (∀ N : OpenSubgroup G, ∃ (w : ℕ) (V : OpenNormalSubgroup G), Dim p T V.toSubgroup w ∧ V.toSubgroup ≤ N.toSubgroup ∧
      V.toSubgroup.index * (r - 1) + 1 + ε.toNat ≤ 2 * w) →
    ∃ (V0 : OpenNormalSubgroup G) (Y : OpenNormalSubgroup G → IntermediateField (Qb p) T.KK), (∀ V N, N ≤ V → Y V ≤ Y N) ∧
      (∀ V d z, z ∈ Y V → T.af d z ∈ Y V) ∧ (∀ V z, z ∈ Y V → ∀ d ∈ V, T.af d z = z) ∧ ∀ N, ∃ V n, V ≤ N ∧ IsFunctionFieldOfGenus (Qb p) (Y V) n ∧
        (∀ d ∈ V0, d ∉ V → ∃ z ∈ Y V, T.af d z ≠ z) ∧
        if ε then 2 * n ≤ V.toSubgroup.index * (r - 1) + 2 else n ≤ V.toSubgroup.index * (r - 1)) ↔ FreeTowerLevelFamilyExists p G r := by
  constructor
  · intro H hF T hS
    constructor <;> intro h
    on_goal 1 => have H1 := H T true hS hF fun N => ?_
    on_goal 3 => have H1 := H T false hS hF fun N => ?_
    any_goals
      obtain ⟨V0, Y, a1, a2, a3, a4⟩ := H1
      refine ⟨Y, fun N V e => a1 V N e, fun V d z hz => ⟨a2 V d z hz, a3 V z hz d⟩, V0, fun N => ?_⟩
      obtain ⟨V, n, b1, b2, b3, b4⟩ := a4 N
      refine ⟨V, b1, fun d hd hz => by_contra fun e => ?_, n, by simp at b4; unfold rk; omega, b2⟩
      obtain ⟨z, c1, c2⟩ := b3 d hd e
      exact c2 (hz z c1)
    all_goals
      obtain ⟨V, a1, a2, a3, w, a4, a5⟩ := h _ N.isOpen'
      exact ⟨w, ⟨⟨V, a2⟩, a3⟩, a5, a1, a4⟩
  · intro H T ε hS hF h
    cases ε
    on_goal 1 => have H1 := (H hF T hS).2 fun N o => ?_
    on_goal 3 => have H1 := (H hF T hS).1 fun N o => ?_
    any_goals
      obtain ⟨Y, a1, a2, V0, a4⟩ := H1
      refine ⟨V0, Y, fun V N e => a1 e, fun V d z hz => (a2 V d z hz).1, fun V z hz d => (a2 V d z hz).2, fun N => ?_⟩
      obtain ⟨V, b1, b2, n, b3, b4⟩ := a4 N
      refine ⟨V, n, b1, b4, fun d hd e => by simpa using mt (b2 d hd) e, by simp only [rk] at b3; simp; omega⟩
    all_goals
      obtain ⟨w, V, a1, a2, a3⟩ := h ⟨N, o⟩
      exact ⟨_, a2, V.isOpen', V.isNormal', w, a3, a1⟩
end ProPGrothendieck.FreeGroupTowers
