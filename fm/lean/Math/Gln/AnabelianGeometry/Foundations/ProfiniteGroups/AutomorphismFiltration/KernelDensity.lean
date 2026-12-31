import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.KernelTopology
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.KernelAlgebra
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.AdicCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.LevelOneStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.HigherLevelStatement

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem isClosed_setOf_exists_conjugators {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] {I : Type} [Finite I]
    [CompactSpace D] {x : I → D} {r r' : H → D ≃ₜ* D} (hr : IsMarkedContinuousAction x r) (hr' : IsMarkedContinuousAction x r')
    (C : Set (I → D)) (hC : IsClosed C) :
    IsClosed {h' : H | ∃ f : I → D, (∀ i, zA r r' h' (x i) = f i * x i * (f i)⁻¹) ∧ f ∈ C} :=
  isClosed_setOf_exists_of_compactSpace (fun h' f => (∀ i, zA r r' h' (x i) = f i * x i * (f i)⁻¹) ∧ f ∈ C)
    (isClosed_conjugator_pairs hr hr' C hC)

def topOpenNormalSubgroup (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] :
    OpenNormalSubgroup D :=
  { toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => by trivial⟩ }

theorem discrepancyMemNextLevel_of_level_identities (hK1 : LevelOneCharacterIdentity) (hK2 : HigherLevelClassIdentity) : AuxiliaryKernelStatement := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch H _ _ _ _ r r' LD h0 q0 J ctx j hj hP h hh
  obtain ⟨hne, hD, hr, hr', hLD, -, hJ, hden⟩ := ctx
  have hAb2 : IsDualCharacterFamily₂ l x ch := hD.2.2.2.2.2.1
  have key : ∀ N : ℕ, ∀ y ∈ {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j},
      ‖Multiplicative.toAdd (ch i0 (r' y (x i0))) - 1‖ < (l : ℝ) ^ (-(N : ℤ) + 1) →
      ∃ (B P : D ≃ₜ* D) (Q : ℕ) (G : I → D) (c : D), ExistsConjugatorAtDepth x i0 j B ∧
        (∀ i, P (x i) = G i * x i ^ Q * (G i)⁻¹) ∧
        ExistsConjugatorAtDepth x i0 j (P.symm.trans (B.symm.trans P)) ∧ (l : ℤ) ^ N ∣ (Q : ℤ) - 1 ∧
        ∀ w, zA r r' y w = c * (B.trans (P.symm.trans (B.symm.trans P))) w * c⁻¹ := by
    rintro N y ⟨t, ht, k, -, j', hj', rfl⟩ hW
    obtain ⟨-, -, hb, hq⟩ := hLD t ht
    obtain ⟨hbk, hqk⟩ := intertwine_pow_and_conj_pow_pow hr hr' t.1 t.2.1 t.2.2 hb hq k
    obtain ⟨c, hc⟩ := comparisonAut_mul_inner_eq_conj hr hr' (t.1 ^ k) j' t.2.1 hbk (hJ j' hj')
    choose G hG using hqk
    refine ⟨t.2.1, r' (t.1 ^ k), t.2.2 ^ k, G, c, hP.2 t ht, hG, ?_, ?_, fun w => hc w⟩
    · exact autFiltration_of_conj_comp hne hD hj (zA r r' (t.1 ^ k * j')) t.2.1 _ c (hP.1 _) (hP.2 t ht)
        (fun w => hc w)
    · apply pow_dvd_sub_one_of_norm_lt
      obtain ⟨a', ha'⟩ := (hJ j' hj').2
      have e : r' (t.1 ^ k * j') (x i0) =
          (r' (t.1 ^ k) a' * G i0) * x i0 ^ (t.2.2 ^ k) * (r' (t.1 ^ k) a' * G i0)⁻¹ := by
        rw [hr'.1, ha', map_mul, map_mul, map_inv, hG]; group
      rw [e, toAdd_ch_conj_pow_eq_natCast hAb2] at hW
      exact hW
  obtain ⟨W, hWo, hhW, hWk⟩ : ∃ W : ℕ → Set H, (∀ N, IsOpen (W N)) ∧ (∀ N, h ∈ W N) ∧
      ∀ N y, y ∈ W N → ‖Multiplicative.toAdd (ch i0 (r' y (x i0))) - 1‖ < (l : ℝ) ^ (-(N : ℤ) + 1) := by
    refine ⟨fun N => {y : H | ‖Multiplicative.toAdd (ch i0 (r' y (x i0))) - 1‖ <
      (l : ℝ) ^ (-(N : ℤ) + 1)}, fun N => ?_, fun N => ?_, fun N y hy => hy⟩
    · have hc : Continuous fun y : H => Multiplicative.toAdd (ch i0 (r' y (x i0))) :=
        continuous_toAdd.comp ((hAb2.1 i0).comp
          (hr'.2.2.1.comp (continuous_id.prodMk continuous_const)))
      exact isOpen_lt (continuous_norm.comp (hc.sub continuous_const)) continuous_const
    · obtain ⟨f, hf, -⟩ := hh
      show ‖Multiplicative.toAdd (ch i0 (r' h (x i0))) - 1‖ < (l : ℝ) ^ (-(N : ℤ) + 1)
      have e : r' h (x i0) = f i0 * x i0 ^ 1 * (f i0)⁻¹ := by rw [pow_one]; exact hf i0
      rw [e, toAdd_ch_conj_pow_eq_natCast hAb2, Nat.cast_one, sub_self, norm_zero]
      exact zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  have hden' : ∀ N : ℕ, ∀ S : Set H, IsClosed S →
      (∀ y ∈ {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j}, y ∈ W N → y ∈ S) →
      h ∈ S := by
    intro N S hS hsub
    have h1 : h ∈ W N ∩ closure {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j} :=
      ⟨hhW N, by rw [hden]; trivial⟩
    exact closure_minimal (fun y hy => hsub y hy.2 hy.1) hS ((hWo N).inter_closure h1)
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · obtain rfl : j = 1 := by omega
    have hS : ∀ N : ℕ, ∃ f : I → D, (∀ i, zA r r' h (x i) = f i * x i * (f i)⁻¹) ∧
        f ∈ {f : I → D | ∀ i m m', m ≠ i → m' ≠ i →
          ‖Multiplicative.toAdd (ch i (f m * (f m')⁻¹))‖ ≤ (l : ℝ) ^ (-(N : ℤ))} := by
      intro N
      have hC : IsClosed {f : I → D | ∀ i m m', m ≠ i → m' ≠ i →
          ‖Multiplicative.toAdd (ch i (f m * (f m')⁻¹))‖ ≤ (l : ℝ) ^ (-(N : ℤ))} := by
        simp only [Set.setOf_forall]
        refine isClosed_iInter fun i => isClosed_iInter fun m => isClosed_iInter fun m' =>
          isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
        exact isClosed_le (continuous_norm.comp (continuous_toAdd.comp ((hAb2.1 i).comp
          ((continuous_apply m).mul (continuous_apply m').inv)))) continuous_const
      refine hden' N _ (isClosed_setOf_exists_conjugators hr hr' _ hC) ?_
      intro y hy hyW
      obtain ⟨B, P, Q, G, c, hB, hG, hE, hdvd, hc⟩ := key N y hy (hWk N y hyW)
      obtain ⟨fB, g, -, hg, hch⟩ := hK1 l D I x i0 ch hne hD B P Q G hB hG hE
      refine ⟨fun i => c * g i, fun i => ?_, fun i m m' hm hm' => ?_⟩
      · rw [hc, hg.1 i]; group
      · have e : ∀ z, ch i (c * z * c⁻¹) = ch i z := fun z => by
          rw [map_mul, map_mul, map_inv, mul_comm (ch i c), mul_assoc, mul_inv_cancel, mul_one]
        show ‖Multiplicative.toAdd (ch i (c * g m * (c * g m')⁻¹))‖ ≤ _
        rw [show c * g m * (c * g m')⁻¹ = c * (g m * (g m')⁻¹) * c⁻¹ by group, e,
          hch i m m' hm hm', norm_mul]
        calc _ ≤ (l : ℝ) ^ (-(N : ℤ)) * 1 :=
              mul_le_mul (norm_one_sub_le_of_pow_dvd hdvd) (PadicInt.norm_le_one _) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
    choose F hF using hS
    obtain ⟨hsep, -, -, hCe, -, -, -, -⟩ := hD
    have hz : ∀ i m m', m ≠ i → m' ≠ i → ch i (F 0 m) = ch i (F 0 m') := by
      intro i m m' hm hm'
      have h0 : Multiplicative.toAdd (ch i (F 0 m * (F 0 m')⁻¹)) = 0 := by
        apply padicInt_eq_zero_of_norm_le_zpow
        intro N
        have e : ch i (F 0 m * (F 0 m')⁻¹) = ch i (F N m * (F N m')⁻¹) := by
          rw [map_mul, map_mul, map_inv, map_inv, character_conjugator_unique hCe hAb2 (hF 0).1 (hF N).1 hm,
            character_conjugator_unique hCe hAb2 (hF 0).1 (hF N).1 hm']
        rw [e]
        exact (hF N).2 i m m' hm hm'
      have h1 := congrArg Multiplicative.ofAdd h0
      rw [ofAdd_toAdd, ofAdd_zero, map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    exact (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hAb2 hne hsep).2.1 (zA r r' h) (F 0)
      ⟨(hF 0).1, fun i => mem_closedLowerCentralSeries_one _⟩ hz
  · have hS : ∀ V : OpenNormalSubgroup D, ∃ f : I → D,
        (∀ i, zA r r' h (x i) = f i * x i * (f i)⁻¹) ∧
        f ∈ {f : I → D | ∀ i, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm D j ∧
          f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm D (j + 1) ⊔ (V : Subgroup D)} := by
      intro V
      obtain ⟨m, hm⟩ := hD.2.1 V
      have hVn : (ClosedLowerCentralTerm D (j + 1) ⊔ (V : Subgroup D)).Normal := by
        haveI := closedLowerCentralSeries_normal (G := D) (j + 1); infer_instance
      have hC : IsClosed {f : I → D | ∀ i, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm D j ∧
          f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm D (j + 1) ⊔ (V : Subgroup D)} := by
        simp only [Set.setOf_forall]
        refine isClosed_iInter fun i => ?_
        have hcont : Continuous fun f : I → D => f i * (f i0)⁻¹ :=
          (continuous_apply i).mul (continuous_apply i0).inv
        rw [Set.setOf_and]
        refine ((closedLowerCentralSeries_isClosed (G := D) j).preimage hcont).inter ?_
        exact (Subgroup.isClosed_of_isOpen _
          (Subgroup.isOpen_mono le_sup_right V.isOpen')).preimage hcont
      refine hden' m _ (isClosed_setOf_exists_conjugators hr hr' _ hC) ?_
      intro y hy hyW
      obtain ⟨B, P, Q, G, c, hB, hG, hE, hdvd, hc⟩ := key m y hy (hWk m y hyW)
      have hdv : ((l ^ m : ℕ) : ℤ) ∣ (Q : ℤ) ^ j - 1 := by
        push_cast
        exact dvd_trans hdvd (by simpa using sub_dvd_pow_sub_pow (Q : ℤ) 1 j)
      obtain ⟨g, hg, hgV⟩ := hK2 l D I x i0 ch hne hD j hj2 B P Q G hB hG hE (V : Subgroup D)
        inferInstance (l ^ m) (pow_card_quotient_mem _ _ hm) hdv
      refine ⟨fun i => c * g i, fun i => ?_, fun i => ⟨?_, ?_⟩⟩
      · rw [hc, hg.1 i]; group
      · show c * g i * (c * g i0)⁻¹ ∈ _
        rw [show c * g i * (c * g i0)⁻¹ = c * (g i * (g i0)⁻¹) * c⁻¹ by group]
        exact (closedLowerCentralSeries_normal (G := D) j).conj_mem _ (hg.2 i) c
      · show c * g i * (c * g i0)⁻¹ ∈ _
        rw [show c * g i * (c * g i0)⁻¹ = c * (g i * (g i0)⁻¹) * c⁻¹ by group]
        exact hVn.conj_mem _ (hgV i) c
    choose F hF using hS
    obtain ⟨hsep, -, hGen, hCe, -, -, -, hlp⟩ := hD
    have hAb : AbelianizationIndependence x := (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hAb2 hne hsep).1 hlp
    obtain ⟨hu, -⟩ := conjugatorClassMultiplicative_holds D I x i0 hGen hCe hAb hne
    have hCjF : ∀ V, ConjugatorsAgreeModCentralTerm x i0 j (zA r r' h) (F V) := fun V => ⟨(hF V).1, fun i => ((hF V).2 i).1⟩
    refine ⟨F (topOpenNormalSubgroup D), (hF (topOpenNormalSubgroup D)).1, fun i => mem_closed_subgroup_of_forall_mem_sup hsep _ (closedLowerCentralSeries_isClosed (G := D) (j + 1)) _
      fun V => ?_⟩
    rw [hu j hj2 _ _ _ (hCjF (topOpenNormalSubgroup D)) (hCjF V)]
    exact ((hF V).2 i).2

end AutFiltrationInduction
end G
end PadicSections
