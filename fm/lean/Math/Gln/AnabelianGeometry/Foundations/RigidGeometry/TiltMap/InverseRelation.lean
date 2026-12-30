import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.LiftOnClasses
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Existence
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Compactness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section U0R
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
  {C : PolarGapLaurentChart D S K} {C' : PolarGapLaurentChart D S' K'} {s : S → S'} {ρ : ℝ}

theorem ultrametric_norm_sub_le_max₄ {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

theorem exists_approximateLift (hN : IsApproximateHom s ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ x', IsCoeffLift C C' s ρ x x' := by
  let f : LaurentCoefficientFamily r S' := fun j i => if ‖s (C.co x j i)‖ ≤ ρ then 0 else s (C.co x j i)
  have hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M := ⟨1, fun j i => by
    simp only [f]; split_ifs
    · simp
    · exact approximateHom_norm_le_one₂ hN hρ1.le ((boundedLaurent_norm_coeff_le C.toLr x j i).trans hx)⟩
  have ht : ∀ j, Tendsto (f j) atBot (nhds 0) := by
    intro j
    obtain ⟨a, ha⟩ := exists_norm_coeff_le_of_index_le C.toLr x j hρ0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot a] with i hi
    have : ‖s (C.co x j i)‖ ≤ ρ := approximateHom_norm_le hN (ha i hi) hρ1.le le_rfl
    simp [f, this]
  refine ⟨C'.toLr.of f, fun j i => ?_⟩
  rw [boundedLaurent_coeff_of₂ C'.toLr f hb ht]
  simp only [f]; split_ifs with h1
  · simpa using h1
  · simp [hρ0.le]

theorem approximateLift_mono {x : K} {x' : K'} {ρ' : ℝ} (h : IsCoeffLift C C' s ρ x x') (hρ : ρ ≤ ρ') :
    IsCoeffLift C C' s ρ' x x' := fun j i => (h j i).trans hρ

theorem classFiltration_mono₂ {K : Type} [NormedCommRing K] (C : Ce K) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : C.G ρ₁ ≤ C.G ρ₂ :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem classRelation_mono (hN1 : N1) {ρ' : ℝ} (hy' : IsCompatibleApproximateHom C C' s ρ') (hρ : ρ ≤ ρ') (hN : IsApproximateHom s ρ) (hρ0 : 0 < ρ)
    {g : C.toCe.Q} {g' : C'.toCe.Q} (hg : g ∈ C.toCe.G 1) (h : IsClassLift C C' s ρ g g') :
    IsClassLift C C' s ρ' g g' := by
  obtain ⟨u, hu, rfl⟩ := exists_oneUnit_class_eq hN1 C.toCe hg
  obtain ⟨u', hu'⟩ := exists_approximateLift (C := C) (C' := C') hN hρ0 (lt_of_le_of_lt hρ hy'.2.1) u (oneUnit_norm_le_one C.toCe hu)
  exact isClassLift_of_isCoeffLift hN1 hy' hu rfl (approximateLift_mono hu' hρ) (classFiltration_mono₂ C'.toCe hρ (h u u' hu rfl hu'))

theorem approximateLift_discPoint (hN : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) {δ : ℝ} (hδ : ρ ≤ δ) (j : Fin (r + 1)) {w : S} {W : S'} (hw : ‖w‖ ≤ 1)
    (hW : ‖W - s w‖ ≤ δ) : IsCoeffLift C C' s δ (C.pt j w) (C'.pt j W) := by
  have : IsUltrametricDist S' := C'.ul.1
  intro j' n
  rw [Q.boundedLaurent_coeff_pointFactor, Q.boundedLaurent_coeff_pointFactor]
  have h0 : ‖s 0‖ ≤ ρ := approximateHom_norm_zero_le hN hρ0
  by_cases hn : n = 0
  · subst hn
    have hne : ¬ (j' = j ∧ (0 : ℤ) = -1) := fun h => by omega
    simp only [if_neg hne, sub_zero]
    rw [norm_sub_rev]; exact hN.1.trans hδ
  · simp only [if_neg hn, zero_sub]
    by_cases hj : j' = j ∧ n = -1
    · simp only [if_pos hj]
      have e := (hN.2 w (-w) hw (by rwa [norm_neg])).2.1
      rw [add_neg_cancel] at e
      have e2 : ‖s w + s (-w)‖ ≤ ρ := by
        have : s w + s (-w) = s 0 - (s 0 - s w - s (-w)) := by ring
        rw [this]; exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le h0 e)
      have : -W - s (-w) = -(W - s w) - (s w + s (-w)) := by ring
      rw [this]
      exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le (by rw [norm_neg]; exact hW) (e2.trans hδ))
    · simp only [if_neg hj, neg_zero]
      rw [zero_sub, norm_neg]; exact h0.trans hδ

theorem classRelation_zero_of_mem_filtration (hN1 : N1) {δ : ℝ} (hy : IsCompatibleApproximateHom C C' s δ) {g : C.toCe.Q} (hg : g ∈ C.toCe.G δ) :
    IsClassLift C C' s δ g 0 := by
  have : IsUltrametricDist S' := C'.ul.1
  obtain ⟨z, -, hz1, hzδ, rfl⟩ := (((hN1 K C.toCe).2.2 δ hy.1.le).1 g).1 hg
  have hu : U1 (1 + z) := by show ‖1 + z - 1‖ < 1; rwa [add_sub_cancel_left]
  obtain ⟨u', hap, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s δ hy (1 + z) (oneUnit_norm_le_one C.toCe hu)
  have hap1 : IsCoeffLift C C' s δ 1 u' := fun j i => by
    have h1 : ‖C.co 1 j i‖ ≤ 1 := by
      rw [boundedLaurent_coeff_one₂]; split_ifs
      · exact C.ul.2.2
      · simp
    have hzc : ‖C.co z j i‖ ≤ δ := (boundedLaurent_norm_coeff_le C.toLr z j i).trans hzδ
    have e := approximateHom_norm_add_sub_le_max hy.2.2.1 h1 (hzc.trans hy.2.1.le)
    have hco : C.co (1 + z) j i = C.co 1 j i + C.co z j i := by rw [map_add]; rfl
    have : C'.co u' j i - s (C.co 1 j i) = (C'.co u' j i - s (C.co (1 + z) j i)) + (s (C.co 1 j i + C.co z j i) - s (C.co 1 j i)) := by
      rw [hco]; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hap j i) (e.trans (max_le hzc le_rfl)))
  have hle := norm_sub_one_le_of_isCoeffLift_one hy hap1
  have hU := oneUnit_of_isCoeffLift hy hu hap
  exact isClassLift_of_isCoeffLift hN1 hy hu rfl hap (by rw [sub_zero]; exact class_mem_of_norm_sub_one_le C'.toCe hU hle)

theorem classRelation_neg (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g : C.toCe.Q} {g' : C'.toCe.Q} (hg : g ∈ C.toCe.G 1)
    (h : IsClassLift C C' s ρ g g') : IsClassLift C C' s ρ (-g) (-g') := by
  obtain ⟨h', hr', -⟩ := exists_isClassLift hN1 hy (neg_mem hg)
  have hs := liftRelation_add hN1 hy hg (neg_mem hg) h hr'
  rw [add_neg_cancel] at hs
  have hf := sub_mem_of_isClassLift hN1 hy (zero_mem _) hs (isClassLift_zero hN1 hy)
  refine isClassLift_of_sub_mem hr' ?_
  rw [sub_neg_eq_add, add_comm]; simpa using hf

theorem approximateLift_symm_of_inverse {t : S' → S} (hs : IsApproximateHom s ρ) (ht : IsApproximateHom t ρ) (hts : ∀ x, t (s x) = x) (hρ1 : ρ ≤ 1) {δ : ℝ}
    (hδ : ρ ≤ δ) (hδ1 : δ ≤ 1) {u : K} {u' : K'} (hu : ‖u‖ ≤ 1) (h : IsCoeffLift C C' s δ u u') :
    IsCoeffLift C' C t δ u' u := by
  have : IsUltrametricDist S := C.ul.1
  intro j i
  set c := C.co u j i with hc
  set e := C'.co u' j i - s c with he
  have hcn : ‖c‖ ≤ 1 := (boundedLaurent_norm_coeff_le C.toLr u j i).trans hu
  have hsc : ‖s c‖ ≤ 1 := approximateHom_norm_le_one₂ hs hρ1 hcn
  have hen : ‖e‖ ≤ δ := h j i
  have e1 := (ht.2 (s c) e hsc (hen.trans hδ1)).2.1
  have e2 := (ht.2 e e (hen.trans hδ1) (hen.trans hδ1)).1
  have hco : C'.co u' j i = s c + e := by rw [he]; ring
  rw [hts] at e1
  rw [hco]
  have : c - t (s c + e) = -(t (s c + e) - c - t e) - t e := by ring
  rw [this]
  exact (ultrametric_norm_sub_le_max₄ _ _).trans (max_le (by rw [norm_neg]; exact e1.trans hδ) (e2.trans (max_le hen hδ)))

theorem classRelation_symm_of_inverse (hN1 : N1) {t : S' → S} {δ : ℝ} (hy : IsCompatibleApproximateHom C C' s δ) (hy' : IsCompatibleApproximateHom C' C t δ)
    (hs : IsApproximateHom s ρ) (ht : IsApproximateHom t ρ) (hts : ∀ x, t (s x) = x) (hρ1 : ρ ≤ 1) (hδ : ρ ≤ δ)
    {g : C.toCe.Q} {g' : C'.toCe.Q} (hg : g ∈ C.toCe.G 1) (h : IsClassLift C C' s δ g g') :
    IsClassLift C' C t δ g' g := by
  obtain ⟨u, hu, rfl⟩ := exists_oneUnit_class_eq hN1 C.toCe hg
  obtain ⟨u', hap, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s δ hy u (oneUnit_norm_le_one C.toCe hu)
  have hU' := oneUnit_of_isCoeffLift hy hu hap
  have hcl := h u u' hu rfl hap
  have hap' := approximateLift_symm_of_inverse hs ht hts hρ1 hδ hy.2.1.le (oneUnit_norm_le_one C.toCe hu) hap
  have r1 : IsClassLift C' C t δ (C'.toCe.cl u') (C.toCe.cl u) :=
    isClassLift_of_isCoeffLift hN1 hy' hU' rfl hap' (by rw [sub_self]; exact zero_mem _)
  have r2 := classRelation_zero_of_mem_filtration hN1 hy' hcl
  have hm1 : C'.toCe.cl u' - g' ∈ C'.toCe.G 1 := classFiltration_mono₂ C'.toCe hy.2.1.le hcl
  have r3 := classRelation_neg hN1 hy' hm1 r2
  have hu1 : C'.toCe.cl u' ∈ C'.toCe.G 1 := class_mem_of_norm_sub_one_le C'.toCe hU' (le_of_lt hU')
  have r4 := liftRelation_add hN1 hy' hu1 (neg_mem hm1) r1 r3
  rw [neg_zero, add_zero, show C'.toCe.cl u' + -(C'.toCe.cl u' - g') = g' by abel] at r4
  exact r4
end U0R
end PadicSections.G.LocalCurveModels
