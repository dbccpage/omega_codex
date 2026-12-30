import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Level
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ActionOnPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.TwoIndependentForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateCuspidalPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateTowersAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspidalPlacesStatement


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_level_forms_proportional_atEveryPrime (h : InAtEveryPrime p) (hnc : CuspidalPlaceLimitOfZerosAtEveryPrime p) {c0 c : Fin X.n} {t : X.F} (hn : 2 ≤ X.n)
    (hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hI : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)) (T T' : PreAtEveryPrime A)
    (hT : T.Tower) (hT' : T'.Tower) (O : Place (Qb p) T.KK) (O' : Place (Qb p) T'.KK)
    (hcp : IsCuspidalPlaceAtAllLevelsAtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹))) (hcp' : IsCuspidalPlaceAtAllLevelsAtEveryPrime T'.toPre0AtEveryPrime O' (Cyc (t * X.x c * t⁻¹)))
    (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ M : ModAtEveryPrime X, M.V ≤ W ∧ ∃ (n : ℕ) (G : GaussField₂ p n) (io : ℕ → (T.KK →+* G.CC)) (io' : ℕ → (T'.KK →+* G.CC)),
      TendsToPlace (hyperfilter ℕ) (fun k => io k) O ∧ TendsToPlace (hyperfilter ℕ) (fun k => io' k) O' ∧
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime G (io k) ∧ IsEmbeddingOverAlgClosure₃AtEveryPrime T'.toPre0AtEveryPrime G (io' k) ∧
        ∃ α β : G.CC, α ≠ 0 ∧ β ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHomomorphismsAtEveryPrime A M.V →
          T.IsFormOfHomomorphism M.V w g → T'.IsFormOfHomomorphism M.V w g' → io k g * α = io' k g' * β := by
  obtain ⟨V0, hV0, h2⟩ := AbsoluteGrothendieck.TowerFormsPoints.S8.exists_two_independent_forms_small_levels_atEveryPrime h.h.gal h.h.om T hT
  obtain ⟨V1, hV1, h2'⟩ := AbsoluteGrothendieck.TowerFormsPoints.S8.exists_two_independent_forms_small_levels_atEveryPrime h.h.gal h.h.om T' hT'
  have hN : IsOpen ((W ⊓ V0 ⊓ V1 : Subgroup X.F) : Set X.F) := (hW.inter hV0).inter hV1
  obtain ⟨M, n, G, E, hfull, hMN, key⟩ := hnc X A c0 c t _ hn hat hI hN
  have l0 : W ⊓ V0 ⊓ V1 ≤ V0 := le_trans inf_le_left inf_le_right
  obtain ⟨io, q, hev, hto⟩ := key T (h2 _ hN l0) O hcp
  obtain ⟨io', q', hev', hto'⟩ := key T' (h2' _ hN inf_le_right) O' hcp'
  have hMV : IsOpen (M.V : Set X.F) := M.ex.1
  have hTwoM : TwoAtEveryPrime T.toPre0AtEveryPrime M.V := h2 M.V hMV (hMN.trans l0)
  refine ⟨M, hMN.trans (le_trans inf_le_left inf_le_left), n, G, io, io', hto, hto', ?_⟩
  filter_upwards [hev, hev'] with k a b
  obtain ⟨α, β, hα, hpr⟩ := AbsoluteGrothendieck.TowerFormsPoints.S8.exists_factors_of_same_class_atEveryPrime h.h h.span h.finL M hfull G T T' (io k) (io' k) (q k) (q' k) a.1 b.1
    (a.2.trans b.2.symm)
  refine ⟨a.1.1, b.1.1, α, β, hα, fun hβ => ?_, hpr⟩
  obtain ⟨g1, ⟨w1, hw1, ho1⟩, g2, _, hli⟩ := hTwoM
  have hg1 : g1 ≠ 0 := by simpa using hli.ne_zero 0
  obtain ⟨g1', hg1'⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T' hMV hw1
  have k1 := hpr w1 g1 g1' hw1 ho1 hg1'
  rw [hβ, mul_zero] at k1
  exact hg1 ((map_eq_zero (io k)).mp ((mul_eq_zero.mp k1).resolve_right hα))

theorem cuspidalPlaceFixedByCuspGroup_of_limitOfZeros₂_atEveryPrime (h : InAtEveryPrime p) (hnc : CuspidalPlaceLimitOfZerosAtEveryPrime p) : CuspidalPlaceFixedByCuspGroupAtEveryPrime p := by
  intro X A c0 c t T O hn hat hcc hT hMx hcp i hi
  have H : towerEnlargementHypothesesAtEveryPrime X A := ⟨h.h.gal, h.h.om, h.h.conj, h.h.pnt, h.h.gi, h.h.cuspCondition₂⟩
  have hI : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) := fun e => hcc ((h.h.cuspCondition₂ X A ⊤ isOpen_univ).1 c c0 t 1 _
    (conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c)) (self_cyc _) (by simpa [← e] using self_cyc _)).1
  have hab : ∀ a ∈ Cyc (t * X.x c * t⁻¹), ∀ b ∈ Cyc (t * X.x c * t⁻¹), a * b = b * a :=
    fun a ha b hb => e3_cyc_comm_atEveryPrime ha hb
  obtain ⟨T', φ, hc, hT'⟩ := exists_isConjugateTower_tower₂_atEveryPrime h T hT i⁻¹
  obtain ⟨O', -, o2, o3⟩ := AbsoluteGrothendieck.W82.G3.exists_place_valuation_map_lt_iff φ hc.1 O
  have hcp' := isCuspidalPlaceAtAllLevels_conjugateTower_atEveryPrime hc o3 hab (inv_mem hi) hcp
  have hlev := fun W hW => exists_level_forms_proportional_atEveryPrime h hnc hn hat hI T T' hT hT' O O' hcp hcp' W hW
  have hs : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) →
      ∃ W : Subgroup X.F, IsOpen (W : Set X.F) ∧ W ≤ N ∧ T.SameQuotientCurve T'.toPre0AtEveryPrime W := by
    intro N hN
    obtain ⟨M, hle, n, G, io, io', -, -, hev⟩ := hlev N hN
    obtain ⟨k, a1, a2, α, β, hα, hβ, hpr⟩ := hev.exists
    exact ⟨M.V, M.ex.1, hle, AbsoluteGrothendieck.TowerFormsPoints.S8.same_curve_of_proportional_atEveryPrime T.toPre0AtEveryPrime T'.toPre0AtEveryPrime M.V G (io k) (io' k) a1 a2 α β hα hβ hpr⟩
  obtain ⟨θ, hθs, hθ⟩ := e3_theta_atEveryPrime h.h.gal h.h.om T T' hT hs
  have hgood := good_inl_inv_of_conjugateTower_atEveryPrime H hc θ hθs hθ
  rw [inv_inv] at hgood
  have hD : i ∈ T.D := hMx i trivial _ ((branchPoint_good_iff_good₂_atEveryPrime H T _ _).2 hgood)
  have hE : SemidirectProduct.inl i ∈ T.E := hD
  have hψ := good_towerEndomorphism_unique_atEveryPrime H T hT hgood (good_tower_act_atEveryPrime H T hT ⟨_, hE⟩)
  have ha : ∀ z, T.a i z = φ.symm (θ z) := fun z => by
    have := congrArg (fun ψ : T.KK →+* T.KK => ψ z) hψ
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
    rw [this, Pre0AtEveryPrime.a, dif_pos hE]
  have hval : ∀ z, (O.1.valuation z < 1 ↔ O.1.valuation (T.a i z) < 1) := by
    intro z
    obtain ⟨W, hW, hz⟩ := hT z
    obtain ⟨M, hle, n, G, io, io', hto, hto', hev⟩ := hlev W hW
    have hzM : z ∈ T.CoverFunctionField M.V := AbsoluteGrothendieck.TowerFormsPoints.S8.curveFunctionField_le_of_le_atEveryPrime h.h.gal h.h.om T hW M.ex.1 hle hz
    have heq : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), io k z = io' k (θ z) := by
      filter_upwards [hev] with k hk
      obtain ⟨a1, a2, α, β, hα, hβ, hpr⟩ := hk
      exact embeddings_agree_on_curveField_atEveryPrime H M.ex.1 θ hθs (hθ M.V M.ex.1) G (io k) (io' k) a1 a2 α β hα hβ hpr z hzM
    rw [hto z, ← o2 (T.a i z), ha z, RingEquiv.apply_symm_apply, hto' (θ z)]
    exact ⟨fun t1 => t1.congr' (heq.mono fun k hk => by simp only [hk]),
      fun t1 => t1.congr' (heq.mono fun k hk => by simp only [hk])⟩
  refine ⟨hD, fun z => ?_⟩
  have hinv : T.a i z⁻¹ = (T.a i z)⁻¹ := by rw [ha, ha, map_inv₀, map_inv₀]
  have h0 : T.a i z = 0 ↔ z = 0 := by rw [ha, map_eq_zero, map_eq_zero]
  rw [mem_iff_eq_zero_or_not_valuation_inv_lt_one, mem_iff_eq_zero_or_not_valuation_inv_lt_one, h0, ← hinv, ← hval]

end

end AbsoluteGrothendieck.W82.En
