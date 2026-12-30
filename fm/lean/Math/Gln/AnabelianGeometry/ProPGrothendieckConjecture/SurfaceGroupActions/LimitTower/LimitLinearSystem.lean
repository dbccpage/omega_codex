import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelFormDegrees
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.SequenceClasses

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open scoped IntermediateField Matrix

theorem adjoin_range_ratios_eq_ratioField {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q) {h : ℕ} (ω : Fin h → T.KK) :
    adjoin k (Set.range fun e : Fin h × Fin h => ω e.1 * (ω e.2)⁻¹) = rt T ω :=
  congrArg (adjoin k) (Set.ext fun _ => ⟨fun ⟨e, he⟩ => ⟨e.1, e.2, he ▸ (div_eq_mul_inv _ _).symm⟩, fun ⟨i, j, e⟩ => ⟨(i, j), e ▸ (div_eq_mul_inv _ _).symm⟩⟩)

theorem allUltraproductTowerFirst_of_tower_properties : allTowerSecondProperty → allTowerFirstProperty₂ → allUltraproductTowerFirst := by
  intro hK _ p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ g a b U μ T T' B ν G _ _ r h R ω t ρ F ρ' F' D hS hs hμ H hr hh hU hA
  let N : OpenSubgroup Q := ⟨r.ker, hr⟩
  have K0 := fun l => hK k Q _ (T l).af ⊤ _ (T l).lin (T l).curveCondition.choose_spec
  have KN := fun l => hK k Q _ (T l).af N _ (T l).lin ((towerGaloisCorrespondence_holds k Q (T l)).2.1 _ hr).1.choose_spec
  have hc : ∀ c : ℕ → k, IsClassOfSeq ν (fun l => algebraMap k _ (c l)) (algebraMap K _ (μ c)) := fun c =>
    ⟨(H.mem _).2 ⟨⊤, 0, .of_forall fun l => ⟨IntermediateField.algebraMap_mem _ _, (((K0 l).2.1 _ (IntermediateField.algebraMap_mem _ _)).1.2 ⟨_, rfl⟩).le⟩⟩, H.cst _ c fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, ∀ᶠ l in U, ∀ i, ω l i ∈ fx k (T l).af N ∧ dN k (T l).af N (ω l i) ≤ E :=
    ⟨2 * (r.ker.index * (g - 1) + 1) + 2 * (r.ker.index * D), hA.mono fun l hl i => by
      obtain ⟨h1, h2⟩ := linearSystem_mem_level_and_degree_le (T l) r (ω l) hr hl.2.2.2.1 (mem_lev (T l) hl.1 hS.2.2.1 _ hr) i
      refine ⟨h1, h2.elim (fun e => (((KN l).2.1 _ h1).1.2 e).le.trans (Nat.zero_le _)) fun e => e.trans ?_⟩
      have := (((K0 l).2.1 _ hl.2.2.2.1.1).2 N le_top).2.trans (Nat.mul_le_mul_left _ hl.2.2.2.2.1)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _⟩
  have hB : ∀ i, (ω · i) ∈ B := fun i => (H.mem _).2 ⟨N, E, hE.mono fun l hl => hl i⟩
  obtain ⟨ω', hω⟩ : ∃ ω' : Fin h → T'.KK, ∀ i, IsClassOfSeq ν (ω · i) (ω' i) := ⟨_, fun i => ⟨hB i, rfl⟩⟩
  let i0 : Fin h := ⟨0, by omega⟩
  let i1 : Fin h := ⟨1, by omega⟩
  have hx := isClassOfSeq_mul (hω i0) (isClassOfSeq_inv H (hω i1))
  have hn : ∀ᶠ l in U, ∀ c, algebraMap k _ c ≠ ω l i0 * (ω l i1)⁻¹ := hA.mono fun l hl c e => by
    have h1 := hl.2.1.1
    have h2 : ω l i0 = c • ω l i1 := by rw [Algebra.smul_def, e, inv_mul_cancel_right₀ (h1.ne_zero i1)]
    have := h1.eq_of_smul_apply_eq_smul_apply 1 c i0 i1 one_ne_zero (by rw [one_smul, h2])
    simp [i0, i1] at this
  have hd : ∀ u v : Fin h → ℕ → k, (fun i => μ (u i)) ⬝ᵥ (fun i => μ (v i)) = 0 ↔ ∀ᶠ l in U, (u · l) ⬝ᵥ (v · l) = 0 := fun u v => by
    rw [← hμ, show (fun l => (u · l) ⬝ᵥ (v · l)) = ∑ i, u i * v i from funext fun l => by simp [dotProduct]]
    simp [dotProduct]
  refine ⟨ω', ⟨Fintype.linearIndependent_iff.2 fun c e i => ?_, fun q i => ?_, fun u v => ?_⟩, ?_⟩
  · choose c' hc' using fun i => hs (c i)
    obtain rfl : c = fun i => μ (c' i) := funext fun i => (hc' i).symm
    exact (hμ _).2 ((hA.and ((isClassOfSeq_eq_iff_eventually_eq H (isClassOfSeq_sum_smul hc c' hω) isClassOfSeq_zero).1 e)).mono fun l hl => Fintype.linearIndependent_iff.1 hl.1.2.1.1 _ hl.2 i)
  · simp only [hU.1]
    exact af_eq_of_isClassOfSeq H (hω i) (isClassOfSeq_sum_smul hc _ hω) q (hA.mono fun l hl => (hl.2.1.2.1 q i).symm)
  · choose u' hu' using fun i => hs (u i)
    choose v' hv' using fun i => hs (v i)
    obtain rfl : u = fun i => μ (u' i) := funext fun i => (hu' i).symm
    obtain rfl : v = fun i => μ (v' i) := funext fun i => (hv' i).symm
    have e1 := eval_ultralimit_of_isHomogeneous hμ hU.2 (hA.mono fun l hl => hl.2.2.1) (Sum.elim u' v')
    rw [show (Sum.elim (fun i => μ (u' i)) fun i => μ (v' i)) = fun i => μ (Sum.elim u' v' i) from funext fun i => by cases i <;> rfl, e1, hμ]
    have e2 : ∀ l, (fun i => Sum.elim u' v' i l) = Sum.elim (u' · l) (v' · l) := fun l => funext fun i => by cases i <;> rfl
    simp only [e2]
    refine (eventually_congr (hA.mono fun l hl => hl.2.1.2.2 _ _)).trans ⟨fun e => ?_, fun ⟨P, y, h1, h2, h3⟩ => ?_⟩
    · have : ∀ l, Nonempty (Place k (T l).KK) := fun l => by
        obtain ⟨_, _, _, _, -⟩ := (T l).curveCondition
        obtain ⟨V⟩ := FunctionFieldAdelesRiemannRoch.exists_place (k := k) (F := fx k (T l).af ⊤)
        exact ⟨((exists_place_above_and_below_level (T l) ⊤ isOpen_univ).1 V).choose⟩
      obtain ⟨O, e⟩ := exists_choice_of_eventually_exists e
      obtain ⟨y, e⟩ := exists_choice_of_eventually_exists e
      obtain ⟨P, hP⟩ : ∃ P : Place K T'.KK, ∀ f, ν f ∈ P.1 ↔ ∀ᶠ l in U, f.1 l ∈ (O l).1 := by
        rcases U.em fun l => ω l i0 * (ω l i1)⁻¹ ∈ (O l).1 with e | e
        · obtain ⟨c, e⟩ := exists_choice_of_eventually_exists (e.mono fun l hl => (K0 l).2.2.2.1 (O l) _ hl)
          exact exists_place_of_place_seq H hc hs O (isClassOfSeq_inv H (isClassOfSeq_sub hx (hc c))) ((e.and hn).mono fun l hl =>
            ((valuation_lt_one_iff_eq_zero_or_inv_notMem₁₁ _ _).1 hl.1).resolve_left fun e => hl.2 _ (sub_eq_zero.1 e).symm)
        · exact exists_place_of_place_seq H hc hs O hx e
      exact ⟨P, _, (isClassOfSeq_linearSystem_image_iff H hc hμ hP hω fun i l => y l i).2 (e.mono fun l hl => hl.1), (hd _ _).2 (e.mono fun l hl => hl.2.1),
        (hd _ _).2 (e.mono fun l hl => hl.2.2)⟩
    · choose y' hy' using fun i => hs (y i)
      obtain rfl : y = fun i => μ (y' i) := funext fun i => (hy' i).symm
      obtain ⟨O, hO⟩ := H.plc P
      exact (((isClassOfSeq_linearSystem_image_iff H hc hμ hO hω y').1 h1).and (((hd _ _).1 h2).and ((hd _ _).1 h3))).mono fun l hl => ⟨_, _, hl⟩
  · have h1 : ∀ᶠ l in U, ∃ d : Fin (2 * E + 1), dN k (T l).af N (ω l i0 * (ω l i1)⁻¹) = d := hE.mono fun l hl => by
      have a1 := ((KN l).1 _ (hl i0).1 _ (inv_mem (hl i1).1)).2
      have a2 : k⟮(ω l i1)⁻¹⟯ = k⟮ω l i1⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ _)))
        (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _)))
      have a3 := (hl i0).2
      have a4 := (hl i1).2
      simp only [dN, a2] at a1 a3 a4 ⊢
      exact ⟨⟨_, a1.trans_lt (by omega)⟩, rfl⟩
    obtain ⟨d, h1⟩ := Ultrafilter.eventually_exists_iff.1 h1
    have h2 : ∀ᶠ l in U, ω l i0 * (ω l i1)⁻¹ ∈ fx k (T l).af N := hE.mono fun l hl => mul_mem (hl i0).1 (inv_mem (hl i1).1)
    have h3 : d.1 ≠ 0 := fun e => by
      obtain ⟨l, a1, a2, a3⟩ := (h1.and (h2.and hn)).exists
      obtain ⟨c, a4⟩ := ((KN l).2.1 _ a2).1.1 (a1.trans e)
      exact a3 c a4
    obtain ⟨c, h4⟩ := exists_choice_of_eventually_exists (α := fun _ => Fin h × Fin h → k)
      (p := fun l c => PowersIndependentOver k⟮ω l i0 * (ω l i1)⁻¹⟯ (∑ e, c e • (ω l e.1 * (ω l e.2)⁻¹)) d) ((h1.and (h2.and hA)).mono fun l hl => by
        rw [← hl.1]
        exact exists_combination_powersIndependentOver _ _ _ (adjoin_simple_le_iff.2 hl.2.1) ((adjoin_range_ratios_eq_ratioField _ _).trans hl.2.2.2.2.2.2.2) (hl.1.trans_ne h3))
    have h5 := powersIndependentOver_of_isClassOfSeq H hc hs hx (isClassOfSeq_sum_smul hc (fun e l => c l e) fun e => isClassOfSeq_mul (hω e.1) (isClassOfSeq_inv H (hω e.2))) h4
    have h6 := H.deg ⟨_, hx.1⟩ N d (h2.and h1)
    rw [hx.2] at h6
    have h7 : ∀ i, ω' i ∈ fx K T'.af r.ker := fun i => (tower_mem_fixedField_iff T' _ _).2 fun q hq =>
      af_eq_of_isClassOfSeq H (hω i) (hω i) q (hE.mono fun l hl => ((tower_mem_fixedField_iff _ _ _).1 (hl i).1 q hq).symm)
    rw [← adjoin_range_ratios_eq_ratioField]
    exact eq_of_powersIndependentOver_relfinrank _ _ _ (adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨(i0, i1), rfl⟩))
      (adjoin_le_iff.2 fun _ ⟨e, he⟩ => he ▸ mul_mem (h7 _) (inv_mem (h7 _)))
      (sum_mem fun e _ => smul_mem _ (subset_adjoin _ _ (Set.mem_range_self e))) h6 h3 h5
end ProPGrothendieck.SurfaceActionLimitTower.C
