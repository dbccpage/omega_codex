import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.ConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicResiduesDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionUniqueness

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

theorem sum_theta_mul_dx_ne_zero {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (f : Fin n → M) (θ : Fin n → Ω)
    (hθ : AlgebraicIndependent k θ) (hf : f ≠ 0) (φ : M →ₐ[k] Ω) (hφ : ∑ l, θ l * φ (f l) = 0) :
    ∑ l, θ l * φ (dx k M (f l)) ≠ 0 := by
  classical
  intro h2
  obtain ⟨j0, hj⟩ := Function.ne_iff.mp hf
  replace hj : f j0 ≠ 0 := hj
  have hj' : φ (f j0) ≠ 0 := (map_ne_zero φ).mpr hj
  let T : {l // l ≠ j0} → Ω := fun l => θ l
  have hmem : ∀ a, φ a ∈ IntermediateField.adjoin φ.fieldRange (Set.range T) := fun a =>
    (IntermediateField.adjoin φ.fieldRange (Set.range T)).algebraMap_mem ⟨φ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j0] at hφ h2
  have hK := algebraicIndependent_exchange_key φ.fieldRange (c := φ (algebraMap (RatFunc k) M RatFunc.X))
    (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩) (img_alg φ) T (θ j0) (by
      have h := hθ.comp _ (Equiv.optionSubtypeNe j0).injective
      convert h using 1
      funext o
      rcases o with _ | o <;> rfl) (by
      have h : θ j0 = - (∑ l : {l // l ≠ j0}, θ l * φ (f l)) / φ (f j0) := by
        rw [eq_div_iff hj']
        linear_combination hφ
      rw [h]
      exact div_mem (neg_mem (sum_mem fun l _ => mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (hmem _)))
        (hmem _))
  have h0 := Fintype.linearIndependent_iff.1 hK.linearIndependent
    (fun l => (⟨φ (f j0 * dx k M (f l) - dx k M (f j0) * f l), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩ : φ.fieldRange)) (by
      have h3 : ∑ l : {l // l ≠ j0}, φ (f j0 * dx k M (f l) - dx k M (f j0) * f l) * T l =
          φ (f j0) * ∑ l : {l // l ≠ j0}, θ l * φ (dx k M (f l)) -
            φ (dx k M (f j0)) * ∑ l : {l // l ≠ j0}, θ l * φ (f l) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, map_sub, map_mul, T]
        exact Finset.sum_congr rfl fun l _ => by ring
      refine Eq.trans h3 ?_
      linear_combination φ (f j0) * h2 - φ (dx k M (f j0)) * hφ)
  have h4 : ∀ l, ∃ c : k, f l = algebraMap k M c * f j0 ∧ (l = j0 → c = 1) := fun l => by
    by_cases hl : l = j0
    · exact ⟨1, by simp [hl], fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := exists_const_mul_of_wronskian_eq hj (sub_eq_zero.mp ((map_eq_zero φ).1 (congrArg Subtype.val (h0 ⟨l, hl⟩))))
      exact ⟨c, hc, fun h => (hl h).elim⟩
  choose c hc hc1 using h4
  rw [← Fintype.sum_eq_add_sum_subtype_ne (fun l => θ l * φ (f l)) j0] at hφ
  have h5 : (∑ l, c l • θ l) * φ (f j0) = 0 := by
    rw [← hφ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_rhs => rw [hc l, map_mul, φ.commutes]
    rw [Algebra.smul_def]
    ring
  have h6 := Fintype.linearIndependent_iff.1 hθ.linearIndependent c ((mul_eq_zero.mp h5).resolve_right hj') j0
  rw [hc1 j0 rfl] at h6
  exact one_ne_zero h6

theorem div_dx_mem_of_mem_WW_zero {g : M} (hg : g ∈ WW (0 : Dv k M)) (b : Place k M) {t : M} (ht : IsUnif b t) :
    g / dx k M t ∈ b.1 := by
  by_cases hz : g = 0
  · simp [hz]
  have hdx := dx_ne_zero_of_uniformiser b ht
  have o1 := ((w63_Ord k M).1 b t g ht hz).2
  have o2 := ((w63_Ord k M).1 b t _ ht (div_ne_zero hz hdx)).1
  rw [← b.1.valuation_le_one_iff, o2, ← o1]
  exact zpow_le_one₀ ((Valuation.pos_iff _).mpr ht.1) ht.2.1.le (hg.resolve_left hz b)

theorem valuation_eq_one_of_sub_const_lt_one (b : Place k M) {a : M} {c : k} (hc : c ≠ 0) (h : b.1.valuation (a - algebraMap k M c) < 1) :
    b.1.valuation a = 1 := by
  have h1 : b.1.valuation (algebraMap k M c) = 1 := by
    refine le_antisymm ((b.1.valuation_le_one_iff _).mpr (b.2.1 c)) ?_
    have h2 := (b.1.valuation_le_one_iff _).mpr (b.2.1 c⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    exact (inv_le_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hc))).mp h2
  rw [← sub_add_cancel a (algebraMap k M c), Valuation.map_add_eq_of_lt_right _ (h1.symm ▸ h), h1]

theorem valuation_le_one_of_sub_const_lt_one (b : Place k M) {a : M} {c : k} (h : b.1.valuation (a - algebraMap k M c) < 1) :
    b.1.valuation a ≤ 1 := by
  rw [← sub_add_cancel a (algebraMap k M c)]
  exact Valuation.map_add_le _ h.le ((b.1.valuation_le_one_iff _).mpr (b.2.1 c))

theorem residue_div_eq_at_unramified_place (b : Place k M) (hb : formOrder₂ b (1 : M) = 0) {g s : M} {c e : k} (hs : b.1.valuation s < 1)
    (he : e ≠ 0) (h1 : b.1.valuation (dx k M s - algebraMap k M e) < 1)
    (h2 : b.1.valuation (g - algebraMap k M c) < 1) : placeResidue b (g / s) = c / e := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  have hdx := dx_ne_zero_of_uniformiser b ht
  have hpos : 0 < b.1.valuation t := (Valuation.pos_iff _).mpr ht.1
  have o1 := ((w63_Ord k M).1 b t 1 ht one_ne_zero).2
  have o2 := ((w63_Ord k M).1 b t _ ht (div_ne_zero one_ne_zero hdx)).1
  rw [← o1, hb, zpow_zero, map_div₀, map_one, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hdx)] at o2
  have h3 := valuation_eq_one_of_sub_const_lt_one b he h1
  have h4 : s / t ∈ b.1 := by
    rw [← b.1.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ht.2.2 s hs) zero_le'
  have h5 := (b.1.valuation_le_one_iff _).mpr (dx_div_dx_mem_of_isUnif b t ht hdx _ h4)
  have h6 : dx k M s / dx k M t = s / t + t * (dx k M (s / t) / dx k M t) := by
    have h7 : dx k M s = dx k M (t * (s / t)) := by rw [mul_div_cancel₀ _ ht.1]
    rw [h7, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h8 : b.1.valuation (s / t) = 1 := by
    have h9 : b.1.valuation (t * (dx k M (s / t) / dx k M t)) < 1 := by
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' ht.2.1 h5
    have h10 : b.1.valuation (dx k M s / dx k M t) = 1 := by rw [map_div₀, h3, ← o2, div_one]
    rw [eq_sub_of_add_eq h6.symm, Valuation.map_sub_eq_of_lt_left _ (h10.symm ▸ h9), h10]
  rw [map_div₀, div_eq_one_iff_eq hpos.ne'] at h8
  have hs0 : s ≠ 0 := (Valuation.pos_iff _).mp (h8 ▸ hpos)
  have hd0 : dx k M s ≠ 0 := (Valuation.ne_zero_iff b.1.valuation).mp (h3 ▸ one_ne_zero)
  have h11 : g / s = g / dx k M s * dx k M s / s := by rw [div_mul_cancel₀ _ hd0]
  rw [h11]
  refine resF_mul_dlog_uniformiser b ⟨hs0, hs, fun a ha => h8 ▸ ht.2.2 a ha⟩ ?_
  have he' : algebraMap k M e ≠ 0 := (map_ne_zero _).mpr he
  have h12 : g / dx k M s - algebraMap k M (c / e) =
      ((g - algebraMap k M c) - algebraMap k M (c / e) * (dx k M s - algebraMap k M e)) / dx k M s := by
    rw [map_div₀]
    field_simp
    ring
  rw [h12, map_div₀, h3, div_one]
  refine Valuation.map_sub_lt _ h2 ?_
  rw [map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((b.1.valuation_le_one_iff _).mpr (b.2.1 _)) zero_le' h1
end

open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch in
theorem hyperplaneResidueSumZero_of_functionField (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] : HyperplaneResidueSumZero k M := by
  classical
  intro Ω _ _ _ _ n f θ hθ hf hw
  obtain ⟨M', _, _, _, _, _, ι, hι⟩ := FunctionFieldLemmas.constantClassDimensionBound_holds₃ k M Ω
  obtain ⟨hP1, hP2⟩ := w63_Pts k M Ω M' ι hι
  choose pl hpl hplu using hP1
  have hinj : Function.Injective pl := fun φ ψ h => (hP2 (pl φ)).2.1 φ ψ (hpl φ) (h ▸ hpl ψ)
  obtain ⟨j0, hj⟩ := Function.ne_iff.mp hf
  set s := ∑ l, algebraMap Ω M' (θ l) * ι (f l) with hs
  have hs0 : s ≠ 0 := fun h => hj (pt_indep hι n θ f hθ.linearIndependent h j0)
  have hz : ∀ φ ∈ HyperplanePointSet k f θ, (pl φ).1.valuation s < 1 := fun φ hφ => by
    have h := valuation_combination_sub_value_lt_one (hpl φ) θ f
    rwa [show ∑ j, θ j * φ (f j) = 0 from hφ, map_zero, sub_zero] at h
  have hfin : (HyperplanePointSet k f θ).Finite := by
    refine Set.Finite.of_finite_image (((w63_Ord Ω M').2.1 s).1.subset ?_) hinj.injOn
    rintro _ ⟨φ, hφ, rfl⟩ h
    obtain ⟨t, ht⟩ := exists_isUnif_thm (pl φ)
    have h1 := ((w63_Ord Ω M').1 _ t s ht hs0).1
    rw [show ord (pl φ) s = 0 from h, zpow_zero] at h1
    exact (hz φ hφ).ne h1
  refine ⟨hfin, fun φ hφ => sum_theta_mul_dx_ne_zero f θ hθ hf φ hφ, fun i j => ?_⟩
  have hres : ∀ φ ∈ HyperplanePointSet k f θ, φ (f i * f j) / ∑ l, θ l * φ (dx k M (f l)) = placeResidue (pl φ) (ι (f i * f j) / s) :=
    fun φ hφ => (residue_div_eq_at_unramified_place _ ((hP2 _).2.2 ((hP2 _).1.mpr ⟨φ, hpl φ⟩)) (hz φ hφ) (sum_theta_mul_dx_ne_zero f θ hθ hf φ hφ)
      (by rw [hs, dx_sum_constant_mul_constExt hι]; exact valuation_combination_sub_value_lt_one (hpl φ) θ _) (hpl φ _)).symm
  rw [finsum_mem_congr rfl hres, ← finsum_mem_image (f := fun V => placeResidue V (ι (f i * f j) / s)) hinj.injOn]
  refine Eq.trans (finsum_mem_inter_support_eq' (fun V : Place Ω M' => placeResidue V (ι (f i * f j) / s)) _ Set.univ
    fun V' hV => ⟨fun _ => trivial, fun _ => ?_⟩) ((finsum_mem_univ _).trans (finsum_placeResidue_eq_zero _))
  by_contra hn
  refine hV (dlog_resF_eq_zero_of_isRegularAt V' ?_)
  by_cases hov : ∀ V : Place k M, ¬ Over ι V' V
  · obtain ⟨φ, hφ⟩ := (hP2 V').1.mp hov
    have hne : ∑ l, θ l * φ (f l) ≠ 0 := fun h => hn ⟨φ, h, (hplu φ V' hφ).symm⟩
    obtain ⟨t, ht⟩ := exists_isUnif_thm V'
    have hdx := dx_ne_zero_of_uniformiser V' ht
    have o1 := ((w63_Ord Ω M').1 V' t 1 ht one_ne_zero).2
    have o2 := ((w63_Ord Ω M').1 V' t _ ht (div_ne_zero one_ne_zero hdx)).1
    rw [← o1, (hP2 V').2.2 hov, zpow_zero] at o2
    refine ⟨t, ht, hdx, ?_⟩
    rw [← V'.1.valuation_le_one_iff, div_eq_mul_one_div, map_mul, o2, mul_one, map_div₀,
      valuation_eq_one_of_sub_const_lt_one V' hne (valuation_combination_sub_value_lt_one hφ θ f), div_one]
    exact valuation_le_one_of_sub_const_lt_one V' (hφ _)
  · push Not at hov
    obtain ⟨V, hV'⟩ := hov
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    have ht' := isUnif_over_thm hι hV' ht
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => V.1.valuation (f l)) ⟨j0, Finset.mem_univ _⟩
    have hl0 : f l ≠ 0 := (Valuation.pos_iff _).mp (((Valuation.pos_iff _).mpr hj).trans_le (hl j0 (Finset.mem_univ _)))
    have h1 := valuation_sum_eq_of_linearIndependent hι hV' (fun g hg => exists_value_thm V hg) θ hθ.linearIndependent f l hl0
      fun j => hl j (Finset.mem_univ _)
    have hm : ∀ a ∈ V.1, V'.1.valuation (ι a) ≤ 1 := fun a ha => by
      rw [V'.1.valuation_le_one_iff]
      rw [← show V'.1.comap ι = V.1 from hV'] at ha
      exact ha
    refine ⟨ι t, ht', dx_ne_zero_of_uniformiser V' ht', ?_⟩
    have h2 : ι (f i * f j) / s / dx Ω M' (ι t) = ι (f i / f l) * ι (f j / dx k M t) * (ι (f l) / s) := by
      have : ι (f l) ≠ 0 := (map_ne_zero ι).mpr hl0
      rw [dx_constExt_comm hι, map_div₀, map_div₀, map_mul]
      field_simp
    rw [← V'.1.valuation_le_one_iff, h2, map_mul, map_mul, map_div₀ V'.1.valuation, h1,
      div_self ((Valuation.ne_zero_iff _).mpr ((map_ne_zero ι).mpr hl0)), mul_one]
    refine mul_le_one' (hm _ ?_) (hm _ (div_dx_mem_of_mem_WW_zero (hw j) V ht))
    rw [← V.1.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) zero_le'

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
