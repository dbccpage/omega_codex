import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.PoleOrderBasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.FinitelyManyConstants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Residues
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.RiemannRochFiltration
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.FieldDescent

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.ConstantFieldDescentStatement PadicSections.G.LinearDisjointness₂ PadicSections.G.PoleOrderBasisStatement PadicSections.G.LinearDescent PadicSections.G.LinearCombinations
  PadicSections.G.FractionField₂ PadicSections.G.Residues₂ PadicSections.G.RiemannRochFiltration PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace

theorem dsc : PoleOrderBasisDescent := by
  intro hS p K k _ _ _ hp hc ha Fk _ _ F₀ g hff hgen hkf v
  have hK : IsAlgClosed k := ha.isAlgClosed
  obtain ⟨W, od, hW0, hinj, hex, hspan, ⟨S, hmul⟩, ⟨G, hgen'⟩, ⟨j₁, j₂, hcons⟩, hfrac⟩ :=
    hS k Fk g hK hff hgen v
  obtain ⟨⟨-, gens, hgens⟩, htop, -⟩ := hkf
  have hT2 : ∀ i : ℕ, ∃ T : Finset k, ∀ L : IntermediateField K k, (↑T : Set k) ⊆ L →
      W i ∈ fK L F₀ := fun i => fin_coeffs F₀ (by rw [htop]; exact Subfield.mem_top _)
  choose T2 hT2 using hT2
  have hT3 : ∀ s : Fk, ∃ T : Finset k, ∃ r r' : Fk, r' ≠ 0 ∧ s = r / r' ∧
      ∀ L : IntermediateField K k, (↑T : Set k) ⊆ L → r ∈ A L W ∧ r' ∈ A L W := by
    intro s
    obtain ⟨r, hr, r', hr', hr0, hs⟩ := hfrac s
    obtain ⟨T, hT⟩ := span_to_A (K := K) hr
    obtain ⟨T', hT'⟩ := span_to_A (K := K) hr'
    exact ⟨T ∪ T', r, r', hr0, hs, fun L hL =>
      ⟨hT L ((Finset.coe_subset.2 Finset.subset_union_left).trans hL),
        hT' L ((Finset.coe_subset.2 Finset.subset_union_right).trans hL)⟩⟩
  choose T3 r r' hr0 hsr hT3 using hT3
  let T : Finset k := S ∪ G.biUnion T2 ∪ gens.biUnion T3
  have : FiniteDimensional K (IntermediateField.adjoin K (↑T : Set k)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (ha.isAlgebraic.isAlgebraic x).isIntegral)
  obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base k Fk hff).2.1 v
  have hw : ∀ j, v.1.valuation (W j) = v.1.valuation π ^ (-(od j : ℤ)) := fun j =>
    (ordIs_iff hπ _ _).1 (ordIs_of_mem hK hff (hex j).1 (hex j).2)
  have hdinj : ∀ M : ℕ, Function.Injective (fun l : Fin M => -(od l : ℤ)) := fun M a b h =>
    Fin.ext (hinj (by simpa using h))
  refine ⟨IntermediateField.adjoin K (↑T : Set k), inferInstance, fun K'' hle _ => ?_⟩
  have hT : ∀ x ∈ T, x ∈ K'' := fun x hx =>
    hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 hx))
  have h1 : ∀ x ∈ S, x ∈ K'' := fun x hx =>
    hT x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have h2 : ∀ i ∈ G, (↑(T2 i) : Set k) ⊆ K'' := fun i hi x hx =>
    hT x (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, hx⟩)))
  have h3 : ∀ s ∈ gens, (↑(T3 s) : Set k) ⊆ K'' := fun s hs x hx =>
    hT x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, hs, hx⟩))
  have hm : ∀ i j, W i * W j ∈ A K'' W := by
    intro i j
    obtain ⟨M, c, hc, he⟩ := hmul i j
    rw [he]
    exact A_sum _ _ fun l _ => A_smul (h1 _ (hc l)) (A_W _)
  have hWf : ∀ j, W j ∈ fK K'' F₀ := hgen' (fK K'' F₀) (fun i hi => hT2 i K'' (h2 i hi))
  have hF0 : F₀ ≤ Q hW0 hm := by
    rw [← hgens]
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨_, A_const hW0 (IntermediateField.algebraMap_mem K'' c), 1, A_one hW0, one_ne_zero,
        by rw [div_one]; rfl⟩
    · intro s hs
      obtain ⟨ha1, ha2⟩ := hT3 s K'' (h3 s hs)
      exact ⟨r s, ha1, r' s, ha2, hr0 s, hsr s⟩
  have hfr : ∀ x ∈ fK K'' F₀, ∃ a ∈ A K'' W, ∃ b ∈ A K'' W, b ≠ 0 ∧ x = a / b :=
    fun x hx => fK_le_Q_of_le hW0 hm F₀ hF0 hx
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro n x c hx hc0 hsum
    choose a haA b hbA hb0 hxab using fun i => hfr (x i) (hx i)
    have hP0 : ∏ i, b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb0 i
    have hy : ∀ i, x i * ∏ j, b j ∈ A K'' W := by
      intro i
      have he : x i * ∏ j, b j = a i * ∏ j ∈ Finset.univ.erase i, b j := by
        rw [hxab i, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
        field_simp [hb0 i]
      rw [he]
      exact A_mul hm (haA i) (A_prod hW0 hm _ _ fun j _ => hbA j)
    choose M₀ hM₀ using fun i => A_at (hy i)
    have hY : ∀ i, ∃ Y : ℕ → k, (∀ l, Y l ∈ K'') ∧
        x i * ∏ j, b j = ∑ l ∈ Finset.range (Finset.univ.sup M₀), Y l • W l :=
      fun i => hM₀ i _ (Finset.le_sup (Finset.mem_univ i))
    choose Y hYL hYe using hY
    set M := Finset.univ.sup M₀
    have key : ∀ e : Fin n → k, (∑ i, e i • x i) * ∏ j, b j =
        ∑ l : Fin M, (∑ i, e i * Y i l) • W l := by
      intro e
      rw [Fin.sum_univ_eq_sum_range (fun l => (∑ i, e i * Y i l) • W l) M, Finset.sum_mul]
      simp_rw [smul_mul_assoc, hYe, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have li := linInd hπ (fun l : Fin M => W l) (fun l => -(od l : ℤ)) (hdinj M) (fun l => hw l)
    have hcoef : ∀ e : Fin n → k, ∑ i, e i • x i = 0 → ∀ l : Fin M, ∑ i, e i * Y i l = 0 :=
      fun e he => Fintype.linearIndependent_iff.1 li _ (by rw [← key e, he, zero_mul])
    obtain ⟨c', hc'L, hc'0, hc'⟩ := desc_lin K'' (fun i (l : Fin M) => Y i l)
      (fun i l => hYL i l) c hc0 (hcoef c hsum)
    refine ⟨c', hc'L, hc'0, ?_⟩
    have h4 := key c'
    rw [show (∑ l : Fin M, (∑ i, c' i * Y i l) • W l) = 0 from
      Finset.sum_eq_zero (fun l _ => by rw [hc' l, zero_smul])] at h4
    exact (mul_eq_zero.1 h4).resolve_right hP0
  · have hW2 : W j₂ ≠ 0 := fun h0 => (hex j₂).2 (h0 ▸ Submodule.zero_mem _)
    have hπ0 : v.1.valuation π ≠ 0 := by
      intro h0
      have h5 := hw j₂
      rw [h0, zero_zpow _ (by rw [hcons]; push_cast; omega)] at h5
      exact hW2 ((Valuation.zero_iff _).1 h5)
    have hu : v.1.valuation (W j₁ / W j₂) = v.1.valuation π := by
      rw [map_div₀, hw, hw, hcons, div_eq_iff (zpow_ne_zero _ hπ0), ← zpow_one_add₀ hπ0]
      congr 1
      push_cast
      ring
    exact ⟨W j₁ / W j₂, div_mem (hWf j₁) (hWf j₂),
      ⟨by rw [hu]; exact hπ.1, fun y hy => by rw [hu]; exact hπ.2 y hy⟩⟩
  · intro f hf hfv
    obtain ⟨a, haA, b, hbA, hb0, rfl⟩ := hfr f hf
    obtain ⟨Ma, hMa⟩ := A_at haA
    obtain ⟨Mb, hMb⟩ := A_at hbA
    obtain ⟨α, hαL, hαe⟩ := hMa (max Ma Mb) (le_max_left _ _)
    obtain ⟨β, hβL, hβe⟩ := hMb (max Ma Mb) (le_max_right _ _)
    have ea : a = ∑ l : Fin (max Ma Mb), α l • W l := by
      rw [hαe, Fin.sum_univ_eq_sum_range (fun l => α l • W l)]
    have eb : b = ∑ l : Fin (max Ma Mb), β l • W l := by
      rw [hβe, Fin.sum_univ_eq_sum_range (fun l => β l • W l)]
    rw [eb] at hb0
    rw [ea, eb] at hfv
    rw [ea, eb]
    exact resid K'' hπ (fun l : Fin (max Ma Mb) => W l) (fun l => -(od l : ℤ)) (hdinj _)
      (fun l => hw l) (fun l => α l) (fun l => β l) (fun l => hαL l) (fun l => hβL l) hb0 hfv
  · intro N
    apply le_antisymm
    · intro f hf
      refine Submodule.span_mono ?_ (hspan N f hf)
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨riemannRochSpace_smul_single_mono (by exact_mod_cast (show od j ≤ N from hj)) (hex j).1, hWf j⟩
    · exact Submodule.span_le.2 Set.inter_subset_left

end PadicSections.G.FieldDescent
