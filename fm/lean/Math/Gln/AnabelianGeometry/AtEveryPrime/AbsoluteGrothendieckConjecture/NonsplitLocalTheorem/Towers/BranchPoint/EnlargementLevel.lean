import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.EnlargementLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.EnlargementRamification


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
  AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_isConjugateTower_tower₃_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) (g : X.F) :
    ∃ (T' : PreAtEveryPrime A) (φ : T.KK ≃+* T'.KK), IsConjugateTower₃AtEveryPrime T T' g φ ∧ T'.Tower := by
  obtain ⟨T', φ, a1, a2, a3, a4, a5, a6, -⟩ := h.h.conj X A T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl g)
  refine ⟨T', φ, ⟨a1, a2, a3, a4, fun V V' w w' hV hw => a5 V V' w w' hV fun v v' e => ?_⟩, a6 hT⟩
  have e1 : v' = g * v * g⁻¹ := CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl_injective (by rw [e, map_mul, map_mul, map_inv])
  rw [e1, (hw v).2]
  refine ⟨(hw v).1, ?_⟩
  have e2 : chi p (1 : padicAbsGaloisGroup p) = 1 := by simp [chi]
  change _ = chi p (1 : padicAbsGaloisGroup p) * (1 : padicAbsGaloisGroup p) • w v
  rw [e2, one_mul]
  exact (one_smul (padicAbsGaloisGroup p) (w v)).symm

theorem lead_conjugateTower_of_commute₂_atEveryPrime {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₃AtEveryPrime T T' f φ)
    {O : Place (Qb p) T.KK} {O' : Place (Qb p) T'.KK}
    (hO : ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b)
    {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) {y : X.F} (hy : f * y * f⁻¹ = y)
    (hl : LeadAtEveryPrime T.toPre0AtEveryPrime O (conjComapSubgroupAtEveryPrime f W) y) : LeadAtEveryPrime T'.toPre0AtEveryPrime O' W y := by
  intro w1 a1 w2 a2 γ1 γ2 a3 a4 a5 a6
  have t := fun u : X.F → ℂ_[p] => hc.2.2.2.2 (conjComapSubgroupAtEveryPrime f W) W (fun v => u (f * v * f⁻¹)) u (isOpen_conjugateSubgroup_atEveryPrime f hW)
    fun v => ⟨(mem_conjugateSubgroup_iff_atEveryPrime f W v).symm, rfl⟩
  have b1 := (t w1).2.2 (φ.symm γ1)
  have b2 := (t w2).2.2 (φ.symm γ2)
  rw [RingEquiv.apply_symm_apply] at b1 b2
  have k := hl _ ((t w1).2.1.mp a1) _ ((t w2).2.1.mp a2) _ _ (b1.mp a3) (b2.mp a4)
    (by simp only [hy]; exact a5) (by simp only [hy]; exact a6)
  have k2 := (hO (φ.symm γ1) (φ.symm γ2)).mpr k
  rwa [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at k2

theorem isCuspidalPlace_conjugateTower_of_mem_atEveryPrime {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₃AtEveryPrime T T' f φ)
    {O : Place (Qb p) T.KK} {O' : Place (Qb p) T'.KK}
    (hO : ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b)
    {I : Subgroup X.F} (hI : ∀ a ∈ I, ∀ b ∈ I, a * b = b * a) (hf : f ∈ I)
    (hcp : IsCuspidalPlace₂AtEveryPrime T.toPre0AtEveryPrime O I) : IsCuspidalPlace₂AtEveryPrime T'.toPre0AtEveryPrime O' I := by
  intro W hW y hy
  have e : f * y * f⁻¹ = y := by rw [hI f hf y hy.1, mul_inv_cancel_right]
  refine lead_conjugateTower_of_commute₂_atEveryPrime hc hO hW e (hcp _ (isOpen_conjugateSubgroup_atEveryPrime f hW) y ⟨hy.1, ?_⟩)
  show y ∈ conjComapSubgroupAtEveryPrime f W
  rw [mem_conjugateSubgroup_iff_atEveryPrime, e]; exact hy.2

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.En

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
  AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem conjAction_inl_apply_atEveryPrime (a v : X.F) : crossedConjAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl a : GroupCrossedProductAtEveryPrime A) v = a * v * a⁻¹ := by
  apply e3_inl_inj_atEveryPrime (A := A)
  rw [inl_crossedConj_atEveryPrime]; simp

theorem galoisPart_inl_eq_one_atEveryPrime (a : X.F) : crossedGaloisElemAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl a : GroupCrossedProductAtEveryPrime A) = 1 := by
  simp [crossedGaloisElemAtEveryPrime]

theorem towerAction_inl_inv_of_formRatio_eq_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) {T T' : PreAtEveryPrime A} {f : X.F} {φ : T.KK ≃+* T'.KK} (hc : IsConjugateTower₃AtEveryPrime T T' f φ)
    (θ : T.KK →+* T'.KK) (hθs : ∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s)
    (hθ : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₄AtEveryPrime A V, ∀ u' ∈ WeightOneHoms₄AtEveryPrime A V,
      θ (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = characterFormRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u') :
    e3_Good_atEveryPrime T.toPre0AtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f⁻¹) (φ.symm.toRingHom.comp θ) := by
  have key : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ u ∈ WeightOneHoms₄AtEveryPrime A V,
      characterForm₂AtEveryPrime T'.toPre0AtEveryPrime V u = φ (characterForm₂AtEveryPrime T.toPre0AtEveryPrime (crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f⁻¹ : GroupCrossedProductAtEveryPrime A) V)
        (e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f⁻¹ : GroupCrossedProductAtEveryPrime A) u)) := by
    intro V hV u hu
    obtain ⟨hV0, hw0⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime H.conj T (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f⁻¹ : GroupCrossedProductAtEveryPrime A) hV hu
    have hcond : ∀ v, (f * v * f⁻¹ ∈ V ↔ v ∈ crossedConjSubgroupAtEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f⁻¹ : GroupCrossedProductAtEveryPrime A) V) ∧
        u (f * v * f⁻¹) = e3_tr_atEveryPrime (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl f⁻¹ : GroupCrossedProductAtEveryPrime A) u v := fun v => by
      rw [mem_crossedConjSubgroup_atEveryPrime, e3_tr_atEveryPrime, ← map_inv, inv_inv, conjAction_inl_apply_atEveryPrime, galoisPart_inl_eq_one_atEveryPrime]
      simp [chi]
      exact (one_smul (padicAbsGaloisGroup p) _).symm
    have t := hc.2.2.2.2 _ V _ u hV0 hcond
    exact characterForm_eq_atEveryPrime H.gal H.om T' hV hu ((t.2.2 _).2 (characterForm_spec_atEveryPrime H.gal H.om T hV0 hw0))
  refine ⟨fun s => ?_, fun V hV u hu u' hu' => ?_⟩
  · simp only [RingHom.comp_apply, hθs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, galoisPart_inl_eq_one_atEveryPrime]
    exact (hc.1 s).symm
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hθ V hV u hu u' hu', characterFormRatio₂AtEveryPrime, key V hV u hu, key V hV u' hu', ← map_div₀, RingEquiv.symm_apply_apply]
    rfl

theorem points_agree_on_curve_of_forms_proportional_atEveryPrime (H : enlargementHypotheses₂AtEveryPrime X A) {T T' : PreAtEveryPrime A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    (θ : T.KK →+* T'.KK) (hθs : ∀ s : Qb p, θ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK s)
    (hθ : ∀ u ∈ WeightOneHoms₄AtEveryPrime A V, ∀ u' ∈ WeightOneHoms₄AtEveryPrime A V, θ (characterFormRatio₂AtEveryPrime T.toPre0AtEveryPrime V u u') = characterFormRatio₂AtEveryPrime T'.toPre0AtEveryPrime V u u')
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime G io)
    (hio' : IsEmbeddingOverAlgClosure₄AtEveryPrime T'.toPre0AtEveryPrime G io') (α β : G.CC) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpr : ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHoms₄AtEveryPrime A V → T.IsDifferentialFormOf₂ V w g → T'.IsDifferentialFormOf₂ V w g' →
      io g * α = io' g' * β) : ∀ a ∈ T.KY V, io a = io' (θ a) := by
  have key : ∀ w ∈ WeightOneHoms₄AtEveryPrime A V, io (characterForm₂AtEveryPrime T.toPre0AtEveryPrime V w) = io' (characterForm₂AtEveryPrime T'.toPre0AtEveryPrime V w) * (β / α) := fun w hw => by
    rw [← mul_div_assoc, eq_div_iff hα]
    exact hpr w _ _ hw (characterForm_spec_atEveryPrime H.gal H.om T hV hw) (characterForm_spec_atEveryPrime H.gal H.om T' hV hw)
  let S : IntermediateField (Qb p) T.KK :=
    (RingHom.eqLocusField io (io'.comp θ)).toIntermediateField fun s => by
      show io _ = io' (θ _)
      rw [hθs, hio s, hio' s]
  have hS : T.KY V ≤ S := by
    rw [imageCurveField_eq_adjoin_atEveryPrime H.gal H.om T hV]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨w, hw, w', hw', rfl⟩
    show io _ = io' (θ _)
    rw [hθ w hw w' hw', characterFormRatio₂AtEveryPrime, characterFormRatio₂AtEveryPrime, map_div₀, map_div₀, key w hw, key w' hw',
      mul_div_mul_right _ _ (div_ne_zero hβ hα)]
  intro a ha
  exact hS ha

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.En

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.E3 AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
  AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_points_forms_proportional_at_level_atEveryPrime (h : InAtEveryPrime p) (hnc : CuspidalPlaceLimitOfZerosAtEveryPrime p) {c0 c : Fin X.n} {t : X.F} (hn : 2 ≤ X.n)
    (hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hI : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)) (T T' : PreAtEveryPrime A)
    (hT : T.Tower) (hT' : T'.Tower) (O : Place (Qb p) T.KK) (O' : Place (Qb p) T'.KK)
    (hcp : IsCuspidalPlace₂AtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹))) (hcp' : IsCuspidalPlace₂AtEveryPrime T'.toPre0AtEveryPrime O' (Cyc (t * X.x c * t⁻¹)))
    (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ M : ModAtEveryPrime X, M.V ≤ W ∧ ∃ (n : ℕ) (G : GaussField₂ p n) (io : ℕ → (T.KK →+* G.CC)) (io' : ℕ → (T'.KK →+* G.CC)),
      TendsToPlace (hyperfilter ℕ) (fun k => io k) O ∧ TendsToPlace (hyperfilter ℕ) (fun k => io' k) O' ∧
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime G (io k) ∧ IsEmbeddingOverAlgClosure₄AtEveryPrime T'.toPre0AtEveryPrime G (io' k) ∧
        ∃ α β : G.CC, α ≠ 0 ∧ β ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHoms₄AtEveryPrime A M.V →
          T.IsDifferentialFormOf₂ M.V w g → T'.IsDifferentialFormOf₂ M.V w g' → io k g * α = io' k g' * β := by
  obtain ⟨V0, hV0, h2⟩ := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.exists_two_forms_of_small_level_atEveryPrime h.h.gal h.h.om T hT
  obtain ⟨V1, hV1, h2'⟩ := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.exists_two_forms_of_small_level_atEveryPrime h.h.gal h.h.om T' hT'
  have hN : IsOpen ((W ⊓ V0 ⊓ V1 : Subgroup X.F) : Set X.F) := (hW.inter hV0).inter hV1
  obtain ⟨M, n, G, E, hfull, hMN, key⟩ := hnc X A c0 c t _ hn hat hI hN
  have l0 : W ⊓ V0 ⊓ V1 ≤ V0 := le_trans inf_le_left inf_le_right
  obtain ⟨io, q, hev, hto⟩ := key T (h2 _ hN l0) O hcp
  obtain ⟨io', q', hev', hto'⟩ := key T' (h2' _ hN inf_le_right) O' hcp'
  have hMV : IsOpen (M.V : Set X.F) := M.ex.1
  have hTwoM : TwoAtEveryPrime T.toPre0AtEveryPrime M.V := h2 M.V hMV (hMN.trans l0)
  refine ⟨M, hMN.trans (le_trans inf_le_left inf_le_left), n, G, io, io', hto, hto', ?_⟩
  filter_upwards [hev, hev'] with k a b
  obtain ⟨α, β, hα, hpr⟩ := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.exists_common_factors_of_same_class_atEveryPrime h.h h.span h.finL M hfull G T T' (io k) (io' k) (q k) (q' k) a.1 b.1
    (a.2.trans b.2.symm)
  refine ⟨a.1.1, b.1.1, α, β, hα, fun hβ => ?_, hpr⟩
  obtain ⟨g1, ⟨w1, hw1, ho1⟩, g2, _, hli⟩ := hTwoM
  have hg1 : g1 ≠ 0 := by simpa using hli.ne_zero 0
  obtain ⟨g1', hg1'⟩ := exists_Om_atEveryPrime h.h.gal h.h.om T' hMV hw1
  have k1 := hpr w1 g1 g1' hw1 ho1 hg1'
  rw [hβ, mul_zero] at k1
  exact hg1 ((map_eq_zero (io k)).mp ((mul_eq_zero.mp k1).resolve_right hα))

theorem cuspidalPlaceFixedByCuspGroup_of_limitOfZeros₃_atEveryPrime (h : InAtEveryPrime p) (hnc : CuspidalPlaceLimitOfZerosAtEveryPrime p) : CuspidalPlaceFixedByCuspGroupAtEveryPrime p := by
  intro X A c0 c t T O hn hat hcc hT hMx hcp i hi
  have H : enlargementHypotheses₂AtEveryPrime X A := ⟨h.h.gal, h.h.om, h.h.conj, h.h.pnt, h.h.gi, h.h.cuspCondition₂⟩
  have hI : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) := fun e => hcc ((h.h.cuspCondition₂ X A ⊤ isOpen_univ).1 c c0 t 1 _
    (conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c)) (self_cyc _) (by simpa [← e] using self_cyc _)).1
  have hab : ∀ a ∈ Cyc (t * X.x c * t⁻¹), ∀ b ∈ Cyc (t * X.x c * t⁻¹), a * b = b * a :=
    fun a ha b hb => e3_cyc_comm_atEveryPrime ha hb
  obtain ⟨T', φ, hc, hT'⟩ := exists_isConjugateTower_tower₃_atEveryPrime h T hT i⁻¹
  obtain ⟨O', -, o2, o3⟩ := AbsoluteGrothendieck.CrossedProductExtension.W82.G3.exists_place_valuation_map_lt_iff φ hc.1 O
  have hcp' := isCuspidalPlace_conjugateTower_of_mem_atEveryPrime hc o3 hab (inv_mem hi) hcp
  have hlev := fun W hW => exists_points_forms_proportional_at_level_atEveryPrime h hnc hn hat hI T T' hT hT' O O' hcp hcp' W hW
  have hs : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameImageCurve T'.toPre0AtEveryPrime W := by
    intro N hN
    obtain ⟨M, hle, n, G, io, io', -, -, hev⟩ := hlev N hN
    obtain ⟨k, a1, a2, α, β, hα, hβ, hpr⟩ := hev.exists
    exact ⟨M.V, M.ex.1, hle, AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.same_curve_of_proportional_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime M.V G (io k) (io' k) a1 a2 α β hα hβ hpr⟩
  obtain ⟨θ, hθs, hθ⟩ := e3_theta_atEveryPrime h.h.gal h.h.om T T' hT hs
  have hgood := towerAction_inl_inv_of_formRatio_eq_atEveryPrime H hc θ hθs hθ
  rw [inv_inv] at hgood
  have hD : i ∈ T.D := hMx i trivial _ ((good_iff_towerAction_atEveryPrime H T _ _).2 hgood)
  have hE : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl i ∈ T.E := hD
  have hψ := towerAction_unique_atEveryPrime H T hT hgood (towerAction_act_atEveryPrime H T hT ⟨_, hE⟩)
  have ha : ∀ z, T.a i z = φ.symm (θ z) := fun z => by
    have := congrArg (fun ψ : T.KK →+* T.KK => ψ z) hψ
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
    rw [this, Pre0AtEveryPrime.a, dif_pos hE]
  have hval : ∀ z, (O.1.valuation z < 1 ↔ O.1.valuation (T.a i z) < 1) := by
    intro z
    obtain ⟨W, hW, hz⟩ := hT z
    obtain ⟨M, hle, n, G, io, io', hto, hto', hev⟩ := hlev W hW
    have hzM : z ∈ T.KY M.V := AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8.formPullback_antitone_atEveryPrime h.h.gal h.h.om T hW M.ex.1 hle hz
    have heq : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), io k z = io' k (θ z) := by
      filter_upwards [hev] with k hk
      obtain ⟨a1, a2, α, β, hα, hβ, hpr⟩ := hk
      exact points_agree_on_curve_of_forms_proportional_atEveryPrime H M.ex.1 θ hθs (hθ M.V M.ex.1) G (io k) (io' k) a1 a2 α β hα hβ hpr z hzM
    rw [hto z, ← o2 (T.a i z), ha z, RingEquiv.apply_symm_apply, hto' (θ z)]
    exact ⟨fun t1 => t1.congr' (heq.mono fun k hk => by simp only [hk]),
      fun t1 => t1.congr' (heq.mono fun k hk => by simp only [hk])⟩
  refine ⟨hD, fun z => ?_⟩
  have hinv : T.a i z⁻¹ = (T.a i z)⁻¹ := by rw [ha, ha, map_inv₀, map_inv₀]
  have h0 : T.a i z = 0 ↔ z = 0 := by rw [ha, map_eq_zero, map_eq_zero]
  rw [mem_iff_eq_zero_or_not_valuation_inv_lt_one, mem_iff_eq_zero_or_not_valuation_inv_lt_one, h0, ← hinv, ← hval]

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.En

end
