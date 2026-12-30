import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Derivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.RegularForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.ResidueSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.SpecialisationHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.Specialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.ClassPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.GroupedSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.SumVanishes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.HyperplaneSection

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem spec_algHom_apply {Ω K : Type} [Field Ω] [Algebra ℂ_[p] Ω] [Field K] [Algebra ℂ_[p] K] {m : ℕ}
    (R : IntermediateField ℂ_[p] Ω) (f : Fin m → R) (φ : R →ₐ[ℂ_[p]] K) :
    Spec p (fun l => (f l : Ω)) (fun l => φ (f l)) := by
  intro k F _ h0
  have e1 := MvPolynomial.comp_aeval_apply f R.val F
  have e2 : MvPolynomial.aeval f F = 0 := Subtype.ext (e1.trans h0)
  rw [← MvPolynomial.comp_aeval_apply f φ F, e2, map_zero]

variable {X : Ctx p} {A : Arith X} {M : Mod X}

theorem mem_FF_of_mem_constants_union_range_theta {n : ℕ} (G : GaussField₂ p n) : ∀ c ∈ (G.C' : Set G.CC) ∪ Set.range G.θ, c ∈ G.FF := fun c hc => by
  change c ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure hc)

open Classical in
theorem sum_over_curve_eq_zero (h : In p) (hsp : AlgebraicFormsSpan p) (hfl : FiniteSetInFiniteExtension p) (hnb : ∀ T : Pre A, T.Tower → ¬ T.Br)
    (hg : X.g = 0) (hn : 3 ≤ X.n) (hNS : NoStableNoncuspidalClass p X.ρ X.x) (z : Pt M) (hf : M.IsFull) (hl : z.Level) (hz : z.Alg A)
    {XX : Finset z.G.CC} (hXX : z.Reps XX) (hCh : ∀ y, z.IsVisible₂ y →
      ∃ (N : ℕ) (w : z.G.CC → ℕ), N ≠ 0 ∧ (∀ x ∈ XX, w x ≠ 0 → z.HasBlockPointAt x y ∧ IsTowerFormAtPoint A z x) ∧
        ∀ i k, (N : z.G.CC) * z.etaAt XX y i k = ∑ x ∈ XX, (w x : z.G.CC) * z.eta x i k)
    (r : z.G.CC → z.G.CC) (pt : z.G.CC → Fin (M.d + 1) → z.G.CC)
    (hpt : ∀ x ∈ XX, r x ≠ 0 ∧ pt x ≠ 0 ∧ (∀ j k, z.E x j k = r x * pt x j * pt x k) ∧ ∑ j, z.G.θ j * pt x j = 0)
    (j0 k0 : Fin (M.d + 1)) {x0 : z.G.CC} (hx0 : x0 ∈ XX)
    (hne : ∑ x ∈ XX.filter (ComponentSums.onSameLine pt x0), (z.m x : z.G.CC) * z.E x j0 k0 ≠ 0) :
    ∑ x ∈ XX.filter (fun x => ComponentSums.mutualRelation (Spec p) pt x x0), (z.m x : z.G.CC) * z.E x j0 k0 = 0 := by
  have hat : ∀ x ∈ XX, ∀ y, z.HasBlockPointAt x y ↔ ∃ c : z.G.CC, c ≠ 0 ∧ y = c • pt x := fun x hx y =>
    ComponentSums.at_iff_exists_smul z hl (hXX.1 x hx) (hpt x hx).1 (hpt x hx).2.1 (hpt x hx).2.2.1 y
  obtain ⟨a1, hy0, a2, -⟩ := hpt x0 hx0
  have hfil : XX.filter (fun x => z.HasBlockPointAt x (pt x0)) = XX.filter (ComponentSums.onSameLine pt x0) :=
    Finset.filter_congr fun x hx => (hat x hx _).trans ⟨fun h => ComponentSums.onSameLine_symm h, fun h => ComponentSums.onSameLine_symm h⟩
  have hEq : ∀ x, ComponentSums.mutualRelation (Spec p) pt x x0 ↔ Spec p (pt x) (pt x0) ∧ Spec p (pt x0) (pt x) := fun _ => Iff.rfl
  rw [← hfil, ← ComponentSums.frm_etaAt] at hne
  simp only [hEq]
  generalize pt x0 = y at hy0 a2 hne hfil
  clear hfil hEq
  have hvis : z.IsVisible₂ y := ⟨hy0, XX, hXX, fun h0 => hne (by simp [h0, GaussField₂.frm])⟩
  obtain ⟨htr, hspec, hab⟩ := ((h.ab X hg hn hNS M z hf).2 hl).2 y hvis
  obtain ⟨j1, i1, hu⟩ := ComponentSums.exists_ratio_notMem_constants_of_trdeg_eq_one z.G y htr
  let u : L0.Rat p y := ⟨_, ComponentSums.div_mem_ratioField y j1 i1⟩
  obtain ⟨_, _, _, hX⟩ := trdegOneIsFunctionField_holds ℂ_[p] z.G.CC (L0.Rat p y) (ComponentSums.ratioField_fg y) htr u (ComponentSums.transcendental_of_notMem_constants z.G _ u hu)
  obtain ⟨f, hfab⟩ := hab XX hXX u hu
  obtain ⟨l, hl0⟩ := Function.ne_iff.mp hy0
  replace hl0 : y l ≠ 0 := hl0
  have hyalg : ∀ j k, isAlgebraicOverSubfield z.G.FF (y j / y k) := fun j k => by
    obtain ⟨L, x1, F, hL, -, -, h1⟩ := ((h.cl X M z).2.2.2.2.2.2.2.2 x0 (hXX.1 x0 hx0)).2.2.2.2
    have hE : ∀ j, isAlgebraicOverSubfield z.G.FF (z.E x0 j l) := fun j => ComponentSums.isAlgebraicOverSubfield_of_genOver z.G hL (by
      unfold Pt.E GaussField₂.frm
      refine sum_mem fun i _ => mul_mem ?_ (h1 i l)
      rw [hL.2.2.2.2]
      exact Subfield.subset_closure (Or.inl (mem_FF_of_mem_constants_union_range_theta z.G _ (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))))
    have e : y j / y k = z.E x0 j l / z.E x0 k l := by
      rw [a2, a2, mul_div_mul_right _ _ hl0, mul_div_mul_left _ _ a1]
    rw [e]
    exact ComponentSums.isAlgebraicOverSubfield_div (hE j) (hE k)
  have hab0 := hfab (L0.Rat p y).val y hy0 (fun _ _ _ h => h) (by
    obtain ⟨-, -, -, h1⟩ := hpt x0 hx0
    obtain ⟨c, -, h2⟩ := (hat x0 hx0 y).mp ⟨hl x0 (hXX.1 x0 hx0), fun k => ⟨r x0 * y k, fun j => by rw [a2]; ring⟩⟩
    simp only [h2, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, h1, mul_zero])
  obtain ⟨N, w, b1, b2, b3⟩ := hCh y hvis
  have hww := cuspClass_derivation_ww h hsp hfl (fun M => uniqueValuationOverGauss_of_functionField _ M) hnb z hf hl hz hXX hyalg b1 b2 b3 u hX hu ⟨j1, i1, rfl⟩ f hab0
  have hC : ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (c : ℂ_[p]), φ (algebraMap ℂ_[p] _ c) ∈ z.G.C' := fun φ c =>
    (z.G.memIffMemRangeEmbedding _).mpr ⟨c, (φ.commutes c).symm⟩
  have hfin : ∀ φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC, isAlgebraicOverSubfield z.G.FF (φ u) → ∃ (L : Subfield z.G.CC) (x1 : z.G.CC)
      (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x1 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC),
      isLogDerivations (z.G.ext hL) D ∧ ∀ a, φ a ∈ L := fun φ hφ => by
    obtain ⟨S, c1, c2⟩ := exists_finset_algebraic_containing_image z.G (k := ℂ_[p]) (φ : L0.Rat p y →+* z.G.CC) (hC φ) (by rw [hX]; exact hφ)
    obtain ⟨L, x1, F, hL, D, d1, hD, d2, -⟩ := hfl _ z.G S c1
    exact ⟨L, x1, F, hL, D, hD, c2 L (d2 0).2.1 d1⟩
  obtain ⟨la, hla0, hla⟩ : ∃ la : z.G.CC, la ≠ 0 ∧ (fun j => (f j : z.G.CC)) = la • y := by
    obtain ⟨L, x1, F, hL, D, hD, hR⟩ := hfin (L0.Rat p y).val (hyalg j1 i1)
    obtain ⟨K, hK⟩ := ComponentSums.exists_sum_rankOne_eq_of_mem_line (XX.filter fun x => z.HasBlockPointAt x y) (fun x => z.m x * r x) pt y fun x hx => by
      obtain ⟨c, c1, c2⟩ := (hat x (Finset.mem_filter.mp hx).1 y).mp (Finset.mem_filter.mp hx).2
      exact ⟨c⁻¹, by rw [c2, smul_smul, inv_mul_cancel₀ c1, one_smul]⟩
    have h1 : ∀ j, z.G.frm (z.c j) (fun i => z.etaAt XX y i k0) = K * (y j * y k0) := fun j => by
      rw [ComponentSums.frm_etaAt, ← hK]
      exact Finset.sum_congr rfl fun x hx => by rw [(hpt x (Finset.mem_filter.mp hx).1).2.2.1]; ring
    have hθ : z.G.θ k0 ≠ 0 := fun h0 => by simpa [h0] using norm_theta_eq_one₂ z.G k0
    have h2 : ∀ j, K * (y j * y k0) * z.G.θ k0 = (f j : z.G.CC) * D k0 u := fun j => by
      rw [← h1]; exact hab0 L x1 F hL D hD hR j k0
    rw [h1] at hne
    have h3 : D k0 u ≠ 0 := right_ne_zero_of_mul (h2 j0 ▸ mul_ne_zero hne hθ)
    refine ⟨K * y k0 * z.G.θ k0 / D k0 u, div_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hne)
      (right_ne_zero_of_mul (right_ne_zero_of_mul hne))) hθ) h3, funext fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h3, ← h2]
    ring
  have hfj : ∀ j, (f j : z.G.CC) = la * y j := fun j => congrFun hla j
  have hfl0 : f l ≠ 0 := fun h0 => mul_ne_zero hla0 hl0 (by rw [← hfj, h0]; rfl)
  have hf0 : f ≠ 0 := fun h0 => hfl0 (congrFun h0 l)
  have hrat : ∀ (j k : Fin (M.d + 1)) (s : L0.Rat p y), (s : z.G.CC) = y j / y k → s = f j / f k := fun j k s hs =>
    Subtype.ext (by rw [hs, IntermediateField.coe_div, hfj, hfj, mul_div_mul_left _ _ hla0])
  have hφ0 : ∀ φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC, (fun j => φ (f j)) ≠ 0 := fun φ h0 =>
    (map_ne_zero φ).mpr hfl0 (congrFun h0 l)
  have hθi : AlgebraicIndependent ℂ_[p] z.G.θ := algebraicIndependent_theta_over_constants z.G fun s => (z.G.memIffMemRangeEmbedding _).mpr ⟨s, rfl⟩
  have hsum := ComponentSums.finsum_hyperplanePointSet_eq_zero ℂ_[p] (L0.Rat p y) (hyperplaneResidueSumZero_of_functionField _ _) (DerivationsRegularForms.chainOfLevels_of_functionField _ _) f z.G.θ hθi hf0 hww z.G.C'
    (fun φ j k => z.G.frm (z.c j) fun i => z.etaAt XX (fun j => φ (f j)) i k) (fun φ hφ => by
      obtain ⟨L, x1, F, hL, D, hD, hR⟩ := hfin φ (FunctionFieldLemmas.cnt_alg f z.G.θ hθi ⟨l, hfl0⟩ φ hφ z.G.FF
        (fun c => mem_FF_of_mem_constants_union_range_theta z.G _ (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩))) (fun j => mem_FF_of_mem_constants_union_range_theta z.G _ (Or.inr ⟨j, rfl⟩)) u)
      refine ⟨L, D, hC φ, hR, fun l => ?_, fun k => ⟨isDer_of_isLogDerivations z.G hL hD k, (hD k).2.2.2.2.1, fun j => ?_⟩⟩
      · rw [hL.2.2.2.2]
        exact Subfield.subset_closure (Or.inl (mem_FF_of_mem_constants_union_range_theta z.G _ (Or.inr ⟨l, rfl⟩)))
      · rw [hX]
        exact hfab φ _ (hφ0 φ) (fun j k s hs => by rw [hrat j k s hs, map_div₀]) hφ L x1 F hL D hD hR j k) j0 k0
  have hZ := (hyperplaneResidueSumZero_of_functionField ℂ_[p] (L0.Rat p y) z.G.CC _ f z.G.θ hθi hf0 hww).1
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ] at hsum
  simp only [ComponentSums.frm_etaAt, Finset.sum_filter] at hsum
  rw [Finset.sum_comm] at hsum
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) hsum
  obtain ⟨-, c1, -, c2⟩ := hpt x hx
  split_ifs with hs
  · obtain ⟨φ, hφ⟩ := exists_algHom_ratios_of_spec_of_spec z.G.CC _ y (pt x) hy0 c1 hs.2 hs.1
    have d1 : ∀ j, φ (f j) = φ (f l) / pt x l * pt x j := fun j => by
      have := hφ j l (f j / f l) (by rw [IntermediateField.coe_div, hfj, hfj, mul_div_mul_left _ _ hla0])
      rw [map_div₀, div_eq_iff ((map_ne_zero φ).mpr hfl0)] at this
      rw [this]
      ring
    have d2 : φ (f l) / pt x l ≠ 0 := left_ne_zero_of_mul (d1 l ▸ (map_ne_zero φ).mpr hfl0)
    have d3 : z.HasBlockPointAt x fun j => φ (f j) := (hat x hx _).mpr ⟨_, d2, funext d1⟩
    rw [Finset.sum_eq_single_of_mem φ (hZ.mem_toFinset.mpr (by
      change ∑ j, z.G.θ j * φ (f j) = 0
      rw [Finset.sum_congr rfl fun j _ => congrArg (z.G.θ j * ·) (d1 j)]
      simp only [mul_left_comm _ (φ (f l) / pt x l), ← Finset.mul_sum, c2, mul_zero])) fun ψ _ hψ => if_neg fun d4 => hψ ?_,
      if_pos d3]
    obtain ⟨c, e1, e2⟩ := (hat x hx _).mp d4
    suffices hs : ∀ j k (s : L0.Rat p y), (s : z.G.CC) = y j / y k → ψ s = φ s from
      IntermediateField.adjoin_algHom_ext ℂ_[p] fun a ⟨j, k, ha⟩ => hs j k _ ha
    intro j k s hs
    rw [hφ j k s hs, hrat j k s hs, map_div₀, congrFun e2 j, congrFun e2 k, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ e1]
  · symm
    apply Finset.sum_eq_zero
    intro φ hφ
    refine if_neg fun d4 => hs ?_
    obtain ⟨c, e1, e2⟩ := (hat x hx _).mp d4
    have d5 := spec_algHom_apply (L0.Rat p y) f φ
    rw [hla, ComponentSums.spec_smul_left_iff _ _ hla0] at d5
    have d6 := (hspec _ (hφ0 φ) d5 (hZ.mem_toFinset.mp hφ)).2
    rw [e2] at d5 d6
    exact ⟨(ComponentSums.spec_smul_left_iff _ _ e1).mp d6, (ComponentSums.spec_smul_right_iff _ _ e1).mp d5⟩

theorem genusZeroBranchedTowerExists_of_span (h : In p) (hsp : AlgebraicFormsSpan p) (hfl : FiniteSetInFiniteExtension p) (hC : VisibleFormCombinationOfTowerForms p) : GenusZeroTowerExists p := by
  intro X A hg hn hNS
  by_contra hcon
  obtain ⟨M, z, hf, hl, hz, hCh⟩ := hC X A hg hn hNS
  obtain ⟨XX, hXX⟩ := (h.cl X M z).2.2.2.1
  obtain ⟨j, k, hne⟩ := ((h.ab X hg hn hNS M z hf).1 XX hXX).1
  choose! r pt hpt using fun x (hx : x ∈ XX) => ComponentSums.class_matrix_eq_rankOne_on_hyperplane z h hf hl (hXX.1 x hx)
  exact hne (ComponentSums.sum_eq_zero_of_class_sums_eq_zero (Spec p) ComponentSums.spec_refl₂ (fun _ _ _ => ComponentSums.spec_trans₂)
    (fun y y' c hc => ⟨ComponentSums.spec_smul_right_iff y y' hc, ComponentSums.spec_smul_left_iff y y' hc⟩) pt _ XX fun x0 hx0 h0 =>
      sum_over_curve_eq_zero h hsp hfl (fun T a b => hcon ⟨T, a, b⟩) hg hn hNS z hf hl hz hXX (hCh XX hXX) r pt hpt j k hx0 h0)

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
