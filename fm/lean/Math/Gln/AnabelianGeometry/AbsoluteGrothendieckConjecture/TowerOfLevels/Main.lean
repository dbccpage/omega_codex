import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement

namespace AbsoluteGrothendieck.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eventually_fromT_ancestorZero {X : Ctx p} {A : Arith X} (hG : G0 X) (hyy : LimitPointProperties p) (htow : TowerProperty p) (hcusp : CuspCondition p)
    (hqw : TowerStabiliserGroup p) (ht2 : TowerFieldIsUnionOfCurveFields p) (Φ : Fam A) (a : Φ.J 0)
    (hF : ∀ y, Φ.Chain a y → Free Φ y)
    (hP : ∀ (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F),
      Φ.IsGeneratedByLevelFunctions₂ T f → Φ.MapsGeneratorsToChain₆ a T f τ → Φ.IsLiftSection T τ q → PP Φ a T f τ q)
    (hR : ∀ (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.IsGeneratedByLevelFunctions₂ T f → Φ.MapsGeneratorsToChain₆ a T f τ →
      (∀ τ' q, Φ.MapsGeneratorsToChain₆ a T f τ' → Φ.IsLiftSection T τ' q → PP Φ a T f τ' q) → StabilisersInCuspGroups₃ T → FinitelyRamified₂ T)
    (y : ∀ l, Φ.J l → Φ.C 0) (hy : Φ.Chain a y) :
    ∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₆ m x (y m) → TowerFormsPoints.IsTowerFormAtPoint A (Φ.z 0) (Φ.x0 (Φ.ancestorZero m x)) := by
  obtain ⟨T, f, τ, hT, hτ, hf⟩ := htow X A hG Φ a y hy (hF y hy)
  obtain ⟨-, ⟨q, hq⟩, hW, -⟩ := hqw X A hG Φ a T f τ hT hτ
  have hc : StabilisersInCuspGroups₃ T := hcusp X A hG.2.2 T
  have hr : FinitelyRamified₂ T := hR T f τ hT hτ (fun τ' q' h1 h2 => hP T f τ' q' hT h1 h2) hc
  have hpp := hP T f τ q hT hτ hq
  let T' : Pre A := { toPre0 := T, ram := hr, cusp := hc }
  have htw : T'.Tower := ht2 X A hG Φ a T' f τ q hT hτ hq hpp
  obtain ⟨m1, hm1⟩ := hpp.1
  refine ⟨m1, fun m hm x hx => ⟨T', htw, τ, q, ⟨hτ.1, hτ.2.1, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hT.2.2.2.1
    have h1 := ((hyy X A hG Φ a 0).2 _ (hτ.2.2 0).1).2.2.2.2.2.1 j
    change isAlgebraicOverSubfield _ (τ T.x)
    rw [hj]
    exact h1
  · obtain ⟨W, h1, ⟨S, h2, h3⟩, -⟩ := hW q hq 0
    refine ⟨S, h2, fun σ hσ => ?_⟩
    have h4 := (h1 σ).1 (h3 σ hσ)
    exact ⟨⟨h4.1.1, h4.2⟩, h4.1.2⟩
  · refine hm1 m hm x ?_
    have : (fun j => τ (f m j)) = y m := funext (hf m)
    rw [this]
    exact hx

theorem top_at_smul {X : Ctx p} {M : Mod X} (z : Pt M) (x c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC) :
    z.HasBlockPointAt x (c • y) ↔ z.HasBlockPointAt x y := by
  refine and_congr_right fun _ => forall_congr' fun k => ⟨fun ⟨la, h⟩ => ⟨la * c, fun j => ?_⟩,
    fun ⟨la, h⟩ => ⟨la * c⁻¹, fun j => ?_⟩⟩
  · rw [h j, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · rw [h j, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem vis_smul₂ {X : Ctx p} {M : Mod X} (z : Pt M) (c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC)
    (h : z.IsVisible₂ y) : z.IsVisible₂ (c • y) := by
  obtain ⟨h1, XX, h2, h3⟩ := h
  refine ⟨smul_ne_zero hc h1, XX, h2, ?_⟩
  have : z.etaAt XX (c • y) = z.etaAt XX y := by
    funext i k
    classical
    unfold Pt.etaAt
    exact Finset.sum_congr (Finset.filter_congr fun x _ => top_at_smul z x c hc y) fun _ _ => rfl
  rwa [this]

theorem top_eqv_symm {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a b, β (a + b) = β a + β b) {x x' : CC} (e : Eqv β x x') : Eqv β x' x := by
  obtain ⟨a, rfl⟩ := e
  have h0 : β 0 = 0 := by simpa using hβ 0 0
  refine ⟨-a, ?_⟩
  rw [add_assoc, ← hβ, add_neg_cancel, h0, add_zero]

theorem top_eqv_trans {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a b, β (a + b) = β a + β b) {x x' x'' : CC} (e : Eqv β x x') (e' : Eqv β x' x'') : Eqv β x x'' := by
  obtain ⟨a, rfl⟩ := e
  obtain ⟨b, rfl⟩ := e'
  exact ⟨a + b, by rw [hβ, add_assoc]⟩

theorem top_beta_add {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

open Classical in
theorem top_of (hI : In p) (hdec : WeightZeroOneDecomposition p) (hsc : StableStepChainsExist p) (hfam : ApproximantFamilyExists p) (hb0 : AncestorLimitsBaseLevel p)
    (hyy : LimitPointProperties p) (htt : VisibleClassSumOnChains p) (hfree : FreenessStatement p) (htow : TowerProperty p) (hcusp : CuspCondition p)
    (hqw : TowerStabiliserGroup p) (hp : ClassPeriodProperty p) (hram : RamificationLocusFinite p) (ht2 : TowerFieldIsUnionOfCurveFields p) : TowerFormsPoints.VisibleFormCombinationOfTowerForms p := by
  intro X A hg hn hns
  have hG : G0 X := ⟨hg, hn, hns⟩
  obtain ⟨κ1, h1⟩ := hfree X A hG
  obtain ⟨κ2, h2⟩ := hp X A hG
  obtain ⟨κ3, h3⟩ := hram X A hG
  obtain ⟨S, hS⟩ := hsc X A (by omega) fun M0 z0 M => max (κ1 M0 z0 M) (max (κ2 M0 z0 M) (κ3 M0 z0 M))
  obtain ⟨Φ, rfl⟩ := (hfam X A).1 S
  have b1 : Φ.Big κ1 := fun l => (le_max_left _ _).trans (hS l)
  have b2 : Φ.Big κ2 := fun l => ((le_max_left _ _).trans (le_max_right _ _)).trans (hS l)
  have b3 : Φ.Big κ3 := fun l => ((le_max_right _ _).trans (le_max_right _ _)).trans (hS l)
  refine ⟨Φ.M 0, Φ.z 0, Φ.full 0, Φ.lev0, Φ.alg 0, fun XX hXX y hy => ?_⟩
  obtain ⟨hA, -, -, hinj, hreps, -, h0⟩ := hb0 X A Φ
  have hcl := hI.cl X (Φ.M 0) (Φ.z 0)
  obtain ⟨-, -, -, -, -, -, hx1, -, hx2⟩ := hcl
  have hβ := top_beta_add (Φ.z 0)
  have hat : ∀ x x' y', Eqv (Φ.z 0).β x x' → ((Φ.z 0).HasBlockPointAt x' y' ↔ (Φ.z 0).HasBlockPointAt x y') := fun x x' y' e => by
    simp only [Pt.HasBlockPointAt, Pt.E, ((hx1 x).2.2.2.1 x' e).2]
  have hex : ∀ x, (Φ.z 0).Cl x → ∃ u : Φ.I 0, Eqv (Φ.z 0).β (Φ.x0 u) x := fun x hx => by
    obtain ⟨x1, h, e⟩ := hreps.2.2 x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨u, e⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hy.1
  have ha : y a ≠ 0 := ha
  have hy0 : ((y a)⁻¹ • y) ≠ 0 := smul_ne_zero (inv_ne_zero ha) hy.1
  have hiff : ∀ u : Φ.I 0, Φ.PointTendsTo₆ 0 u ((y a)⁻¹ • y) ↔ (Φ.z 0).HasBlockPointAt (Φ.x0 u) y := fun u =>
    ((h0 u).2.2.1 _ hy0).trans (top_at_smul _ _ _ (inv_ne_zero ha) y)
  have hn1 : ((y a)⁻¹ • y) (Φ.ι0 0 a) = 1 := inv_mul_cancel₀ ha
  have hmem : (y a)⁻¹ • y ∈ Φ.VisibleLimitPoints₄ a 0 := by
    refine ⟨hn1, ?_⟩
    obtain ⟨-, XX', hr, hne⟩ := id hy
    have : ∃ x ∈ XX', (Φ.z 0).HasBlockPointAt x y := by
      by_contra hc
      push Not at hc
      apply hne
      funext i k
      simp only [Pt.etaAt, Finset.filter_false_of_mem hc, Finset.sum_empty, Pi.zero_apply]
    obtain ⟨x, hx, hxy⟩ := this
    obtain ⟨u, e⟩ := hex x (hr.1 x hx)
    have hu : (Φ.z 0).HasBlockPointAt (Φ.x0 u) y := (hat _ _ _ e).1 hxy
    refine ⟨u, ((h0 u).2.2.2 a).2 ?_, (hiff u).2 hu⟩
    have hne' : Φ.EtaCoordsLevelZero u a a ≠ 0 := ((hA 0 u).2.2.1 a _ ((hiff u).2 hu) hn1).1
    obtain ⟨la, hla⟩ := hu.2 a
    have hl : la ≠ 0 := by
      rintro rfl
      exact hne' (by simpa [Fam.EtaCoordsLevelZero] using hla a)
    have : (fun j => Φ.EtaCoordsLevelZero u j a) = la • y := funext fun j => hla j
    rw [this]
    exact vis_smul₂ _ _ hl _ hy
  obtain ⟨N, w, hN, hw, hsum⟩ := htt X A hG Φ a _ hmem (fun u => TowerFormsPoints.IsTowerFormAtPoint A (Φ.z 0) (Φ.x0 u)) fun c hc _ =>
    eventually_fromT_ancestorZero hG hyy htow hcusp hqw ht2 Φ a (h1 Φ b1 a) (h2 Φ b2 a) (h3 Φ b3 a) c hc
  obtain ⟨u0⟩ : Nonempty (Φ.I 0) := by
    obtain ⟨-, u, -⟩ := hmem
    exact ⟨u⟩
  let σ : Φ.C 0 → Φ.I 0 := fun x => if h : (Φ.z 0).Cl x then (hex x h).choose else u0
  have hσ : ∀ x ∈ XX, Eqv (Φ.z 0).β (Φ.x0 (σ x)) x := fun x hx => by
    simp only [σ, dif_pos (hXX.1 x hx)]
    exact (hex x (hXX.1 x hx)).choose_spec
  have hbij : ∀ {β : Type} [AddCommMonoid β] (g : Φ.I 0 → β), ∑ x ∈ XX, g (σ x) = ∑ u, g u := by
    intro β _ g
    refine Finset.sum_bij (fun x _ => σ x) (fun _ _ => Finset.mem_univ _) (fun x hx x' hx' e => ?_)
      (fun u _ => ?_) fun _ _ => rfl
    · refine hXX.2.1 x hx x' hx' (top_eqv_trans hβ (top_eqv_symm hβ (hσ x hx)) ?_)
      have e : σ x = σ x' := e
      rw [e]
      exact hσ x' hx'
    · have hu := Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ u)
      obtain ⟨x, hx, e⟩ := hXX.2.2 _ (hreps.1 _ hu)
      exact ⟨x, hx, hinj (hreps.2.1 _ (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ _)) _ hu
        (top_eqv_trans hβ (hσ x hx) e))⟩
  have heta : ∀ x ∈ XX, (Φ.z 0).eta x = (Φ.z 0).eta (Φ.x0 (σ x)) := fun x hx => ((hx1 _).2.2.2.1 x (hσ x hx)).2
  have hm : ∀ x ∈ XX, (Φ.z 0).m x = Φ.m 0 (σ x) := fun x hx =>
    ((hx1 _).2.2.2.1 x (hσ x hx)).1.trans (h0 _).1.symm
  refine ⟨N, fun x => w (σ x), hN, fun x hx hwx => ?_, fun i k => ?_⟩
  · obtain ⟨e1, T, e2, io, q, e3, e4⟩ := hw _ hwx
    exact ⟨(hat _ _ _ (hσ x hx)).2 ((hiff _).1 e1), T, e2, io, q, e3, (heta x hx).trans e4⟩
  · obtain ⟨L, hL⟩ := (hdec.1 X (Φ.M 0) (Φ.z 0) (Φ.full 0)).2.2
    have hE : ∀ u : Φ.I 0, (Φ.z 0).eta (Φ.x0 u) i k = ∑ j, (Φ.z 0).G.io (L i j) * Φ.EtaCoordsLevelZero u j k := fun u =>
      hL _ (Φ.z 0).G (fun i => (Φ.z 0).eta (Φ.x0 u) i k) (fun c hc => (hx2 _ (hreps.1 _
        (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ u)))).2.2.1 c hc k) i
    have e1 : (Φ.z 0).etaAt XX y i k = ∑ u ∈ Finset.univ.filter (fun u => Φ.PointTendsTo₆ 0 u ((y a)⁻¹ • y)),
        (Φ.m 0 u : Φ.C 0) * (Φ.z 0).eta (Φ.x0 u) i k := by
      rw [Pt.etaAt, Finset.sum_filter, Finset.sum_filter, ← hbij]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hm x hx, heta x hx]
      exact if_congr ((hat _ _ _ (hσ x hx)).trans (hiff _).symm) rfl rfl
    have e2 : ∑ x ∈ XX, ((w (σ x) : ℕ) : Φ.C 0) * (Φ.z 0).eta x i k =
        ∑ u, (w u : Φ.C 0) * (Φ.z 0).eta (Φ.x0 u) i k := by
      rw [← hbij]
      exact Finset.sum_congr rfl fun x hx => by rw [heta x hx]
    rw [e1, e2]
    simp only [hE, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg ((Φ.z 0).G.io (L i j) * ·) (hsum j k)
    simp only [Finset.mul_sum] at this
    convert this using 2 <;> ring

end
end AbsoluteGrothendieck.W77
