import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.BranchPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.TwoIndependentForms


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_branch_place_over_cusp_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A)
    (hl : ∀ (V : Subgroup X.F) (la : ℤ_[p]), IsOpen (V : Set X.F) → T.Lam V la → la ≠ 0) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (c : Fin X.n) (t : X.F) : ∃ (O : Place (Qb p) T.KK) (ν v : X.F), v ∈ V ∧ ν ≠ 1 ∧
      T.MapsPlaceTo₃ ν O O ∧ ν ∈ Cyc (v * (t * X.x c * t⁻¹) * v⁻¹) := by
  obtain ⟨h1, ⟨la, h2, -⟩, -⟩ := h.lam X A T V hV
  obtain ⟨B, hh, h3⟩ := h1 c t
  have h4 := h2 c t B hh h3
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h5 : V.relIndex (Cyc (t * X.x c * t⁻¹)) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨O, hO⟩ : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h6 => by
    rw [h6, Finset.sum_empty] at h4
    exact mul_ne_zero (Nat.cast_ne_zero.mpr h5) (hl V la hV h2) h4.symm
  obtain ⟨ν, v, hv, a1, a2, a3⟩ := h3.1 O hO
  exact ⟨O, ν, v, hv, a2, ((a1.1 ν).mp (self_cyc ν)).2, (CU.padicPowers_proof_atEveryPrime X _ ν).1.mpr ⟨_, a3⟩⟩

theorem cuspGroupUniquePlace_of_multiplier_ne_zero_atEveryPrime (h : InAtEveryPrime p) (hK : KeyBranchClassStatementAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hfl : FiniteSetInFiniteExtension p) (c0 : Fin X.n) (hn : 2 ≤ X.n)
    (hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0))
    (hcore : ∀ T : PreAtEveryPrime A, T.Tower → ∀ (O : Place (Qb p) T.KK) (c : Fin X.n) (t d : X.F), d ≠ 1 → T.MapsPlaceTo₃ d O O →
      d ∈ Cyc (t * X.x c * t⁻¹) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
      ∃ V la, IsOpen ((V : Subgroup X.F) : Set X.F) ∧ T.Lam V la ∧ la ≠ 0) : BranchedTowerGroupIsOpenAtEveryPrime A ∧ BranchedTowersHaveSameCurvesAtEveryPrime A ∧ CuspGroupUniquePlaceAtEveryPrime A := by
  have hall := lam_all_atEveryPrime h c0 hn hcore
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin X.n, c1 ≠ c0 := by
    haveI : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne c0
  refine ⟨fun T a b => (hall T a b).1, fun T T' a b a' b' N hN => ?_, fun T a b c t => ?_⟩
  · obtain ⟨V0, h0, h1⟩ := S8.exists_two_independent_forms_small_levels_atEveryPrime h.gal h.om T a
    obtain ⟨V0', h0', h1'⟩ := S8.exists_two_independent_forms_small_levels_atEveryPrime h.gal h.om T' a'
    have hN' : IsOpen ((N ⊓ (V0 ⊓ V0') : Subgroup X.F) : Set X.F) := hN.inter (h0.inter h0')
    obtain ⟨M, n, G, E, hf, hle, hk⟩ := hK X A c0 c0 (X.x c1) _ hn hat
      (cyc_conj_ne_of_notMem_atEveryPrime h (by simpa using cuspElement_pow_notMem_cyc_of_ne_atEveryPrime h A hc1 one_pos)) hN'
    obtain ⟨O, ν, v, d1, d2, d3, d4⟩ := exists_branch_place_over_cusp_atEveryPrime h T (hall T a b).2 M.ex.1 c0 (X.x c1)
    obtain ⟨O', ν', v', e1, e2, e3, e4⟩ := exists_branch_place_over_cusp_atEveryPrime h T' (hall T' a' b').2 M.ex.1 c0 (X.x c1)
    obtain ⟨io, q, f1, -⟩ := hk T (h1 _ hN' (inf_le_right.trans inf_le_left)) O v ν d1 d2 d3 d4
    obtain ⟨io', q', f1', -⟩ := hk T' (h1' _ hN' (inf_le_right.trans inf_le_right)) O' v' ν' e1 e2 e3 e4
    obtain ⟨i, g1, g2⟩ := (f1.and f1').exists
    obtain ⟨α, β, hα, hαβ⟩ := S8.exists_factors_of_same_class_atEveryPrime h hsp hfl M hf G T T' _ _ _ _ g1.1 g2.1 (g1.2.trans g2.2.symm)
    refine ⟨M.V, M.ex.1, hle.trans inf_le_left, S8.same_curve_of_proportional_atEveryPrime _ _ _ G _ _ g1.1.1 g2.1.1 α β hα (fun hβ => ?_) hαβ⟩
    obtain ⟨g, ⟨w, hw, hg⟩, g', -, hi⟩ := h1 M.V M.ex.1 (hle.trans (inf_le_right.trans inf_le_left))
    obtain ⟨g'', hg''⟩ := exists_characterDifferential_atEveryPrime h.gal h.om T' M.ex.1 hw
    have h2 := hαβ w g g'' hw hg hg''
    rw [hβ, mul_zero] at h2
    exact hi.ne_zero 0 ((map_eq_zero _).mp ((mul_eq_zero.mp h2).resolve_right hα))
  obtain ⟨hD, hl⟩ := hall T a b
  obtain ⟨V0, h0, h1⟩ := S8.exists_two_independent_forms_small_levels_atEveryPrime h.gal h.om T a
  have huniq : ∀ (c : Fin X.n) (t : X.F), Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∀ (O O' : Place (Qb p) T.KK)
      (d d' : X.F), d ∈ Cyc (t * X.x c * t⁻¹) → d ≠ 1 → T.MapsPlaceTo₃ d O O → d' ∈ Cyc (t * X.x c * t⁻¹) → d' ≠ 1 →
      T.MapsPlaceTo₃ d' O' O' → O = O' := fun c t hne O O' d d' a1 a2 a3 b1 b2 b3 => by
    refine Subtype.ext (ValuationSubring.ext _ _ fun z => mem_iff_map_mem_of_valuation_inv_lt_one_iff O.1 O'.1 (RingHom.id _) z ?_)
    obtain ⟨V1, c1, c2⟩ := a z⁻¹
    have hN' : IsOpen ((V1 ⊓ V0 : Subgroup X.F) : Set X.F) := c1.inter h0
    obtain ⟨M, n, G, E, hf, hle, hk⟩ := hK X A c0 c t _ hn hat hne hN'
    obtain ⟨io, q, f1, f2⟩ := hk T (h1 _ hN' inf_le_right) O 1 d M.V.one_mem a2 a3 (by simpa using a1)
    obtain ⟨io', q', f1', f2'⟩ := hk T (h1 _ hN' inf_le_right) O' 1 d' M.V.one_mem b2 b3 (by simpa using b1)
    rw [f2, RingHom.id_apply, f2']
    refine tendsto_congr' ((f1.and f1').mono fun i hi => congrArg norm ?_)
    exact embeddings_agree_of_form_eq_atEveryPrime h hsp hfl T hf G hi.1.1 hi.2.1 (hi.1.2.trans hi.2.2.symm) _
      (S8.curveFunctionField_le_of_le_atEveryPrime h.gal h.om T c1 M.ex.1 (hle.trans inf_le_left) c2)
  have hmove : ∀ {f d : X.F} {O O2 : Place (Qb p) T.KK}, T.MapsPlaceTo₃ f O O2 → T.MapsPlaceTo₃ d O O → T.MapsPlaceTo₃ (f * d * f⁻¹) O2 O2 :=
    fun a1 a2 => by
      have := movesPlace_mul₂_atEveryPrime _ (movesPlace_mul₂_atEveryPrime _ (movesPlace_inv₂_atEveryPrime _ a1) a2) a1
      rwa [← mul_assoc] at this
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨O, ν, v, d1, d2, d3, d4⟩ := exists_branch_place_over_cusp_atEveryPrime h T hl hD c t
    obtain ⟨O2, h2⟩ := exists_movesPlace_to_atEveryPrime T.toPre0AtEveryPrime d1 O
    refine ⟨O2, v⁻¹ * ν * v⁻¹⁻¹, ?_, conj_ne_one_of_ne_one_atEveryPrime d2, hmove (movesPlace_inv₂_atEveryPrime _ h2) d3⟩
    rw [inv_inv]
    exact (cyc_conj_iff v).mp d4
  · rintro O O' ⟨d, a1, a2, a3⟩ ⟨d', b1, b2, b3⟩
    by_cases hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)
    · exact huniq c t hne O O' d d' a1 a2 a3 b1 b2 b3
    rw [not_not.mp hne] at a1 b1
    obtain ⟨k, hk, hf⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hD (X.x c1)
    obtain ⟨O2, h2⟩ := exists_movesPlace_to_atEveryPrime T.toPre0AtEveryPrime (T.D.inv_mem hf) O
    obtain ⟨O2', h2'⟩ := exists_movesPlace_to_atEveryPrime T.toPre0AtEveryPrime (T.D.inv_mem hf) O'
    have h3 := movesPlace_inv₂_atEveryPrime _ h2
    have h3' := movesPlace_inv₂_atEveryPrime _ h2'
    rw [inv_inv] at h3 h3'
    have h4 := huniq c0 _ (cyc_conj_ne_of_notMem_atEveryPrime h (cuspElement_pow_notMem_cyc_of_ne_atEveryPrime h A hc1 hk)) O2 O2' _ _ (conj_mem_cyc_conj_of_mem₄ _ a1) (conj_ne_one_of_ne_one_atEveryPrime a2)
      (hmove h3 a3) (conj_mem_cyc_conj_of_mem₄ _ b1) (conj_ne_one_of_ne_one_atEveryPrime b2) (hmove h3' b3)
    exact Subtype.ext (ValuationSubring.ext _ _ fun z => by rw [h3.2, h3'.2, h4])

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
