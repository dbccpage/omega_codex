import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Assembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.LevelGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.LeafPullback

namespace AbsoluteGrothendieck.ConstantClassPlane.Lg
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UniformSenBounds.Core AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem sub_mem_leafClassLattice_of_equiv_atEveryPrime {y y' : s.G.CC} (h : Eqv s.β (firstGaussVariable₂AtEveryPrime s * y) (firstGaussVariable₂AtEveryPrime s * y')) : y' - y ∈ leafClassLattice s.S := by
  obtain ⟨a, ha⟩ := h
  rw [beta_eq_scaledLatticeVector₂_atEveryPrime s 0, pow_zero, one_mul, ← mul_add] at ha
  refine ⟨scaledLatticeVector₄AtEveryPrime s 0 a, fun i => ?_, by rw [mul_left_cancel₀ (leafScale_ne_zero_atEveryPrime s) ha]; ring⟩
  simpa [scaledLatticeVector₄AtEveryPrime, toV] using PadicInt.norm_le_one (a (Fin.cast s.O.hh i))

open Classical in
theorem exists_class_representatives₂_atEveryPrime (XX : Finset s.G.CC) (hXX : ∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice s.S) (x : s.G.CC) :
    ∃ yy : s.G.CC → s.G.CC, (∀ x ∈ XX, yy x - x ∈ leafClassLattice s.S) ∧
      (∀ y ∈ XX.image (fun x' => firstGaussVariable₂AtEveryPrime s * yy x'), ∀ y' ∈ XX.image (fun x' => firstGaussVariable₂AtEveryPrime s * yy x'),
        Eqv s.β y y' → y = y') ∧ (∀ y ∈ XX.image (fun x' => firstGaussVariable₂AtEveryPrime s * yy x'), Eqv s.β x y → y = x) ∧
      ((∀ x' ∈ XX, firstGaussVariable₂AtEveryPrime s * yy x' ≠ x) ∨ ∃ x1 ∈ XX, ∀ x' ∈ XX, (firstGaussVariable₂AtEveryPrime s * yy x' = x ↔ x' = x1)) := by
  obtain ⟨x0, rfl⟩ : ∃ x0, x = firstGaussVariable₂AtEveryPrime s * x0 := ⟨(firstGaussVariable₂AtEveryPrime s)⁻¹ * x, by rw [mul_inv_cancel_left₀ (leafScale_ne_zero_atEveryPrime s)]⟩
  let yy : s.G.CC → s.G.CC := fun x' => if x0 - x' ∈ leafClassLattice s.S then x0 else x'
  have h1 : ∀ x, yy x - x ∈ leafClassLattice s.S := fun x => by
    simp only [yy]
    split_ifs with h
    · exact h
    · rw [sub_self]; exact zero_mem_leafClassLattice₂
  have h2 : ∀ a ∈ XX, ∀ b ∈ XX, yy a - yy b ∈ leafClassLattice s.S → a = b := fun a ha b hb h => by
    by_contra hab
    refine hXX a ha b hb hab ?_
    have := sub_mem_leafClassLattice₂ h (sub_mem_leafClassLattice₂ (h1 a) (h1 b))
    convert this using 1
    ring
  refine ⟨yy, fun x _ => h1 x, ?_, ?_, ?_⟩
  · intro y hy y' hy' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy'
    rw [h2 b hb a ha (sub_mem_leafClassLattice_of_equiv_atEveryPrime s h)]
  · intro y hy h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    have h3 : x0 - a ∈ leafClassLattice s.S := by
      have := sub_mem_leafClassLattice₂ (h1 a) (sub_mem_leafClassLattice_of_equiv_atEveryPrime s h)
      convert this using 1
      ring
    simp only [yy, if_pos h3]
  · by_cases h : ∃ x1 ∈ XX, firstGaussVariable₂AtEveryPrime s * yy x1 = firstGaussVariable₂AtEveryPrime s * x0
    · obtain ⟨x1, hx1, h⟩ := h
      refine Or.inr ⟨x1, hx1, fun a ha => ⟨fun h' => h2 a ha x1 hx1 ?_, fun h' => h' ▸ h⟩⟩
      rw [mul_left_cancel₀ (leafScale_ne_zero_atEveryPrime s) (h'.trans h.symm), sub_self]
      exact zero_mem_leafClassLattice₂
    · exact Or.inl fun a ha h' => h ⟨a, ha, h'⟩

open Classical in
def planeSplittingBoundAtEveryPrime (H : Subgroup s.Γ) (b : s.BaseProperties₂ H) {R : ℕ} (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries s.G.CC)) : Prop :=
    (∃ C : Matrix (Fin R) (Fin R) (IteratedPowerSeries s.G.CC), (1 - T) * T = (PowerSeries.X : IteratedPowerSeries s.G.CC) • C) ∧
    ∀ x : s.G.CC, ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset s.G.CC), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin R → IteratedPowerSeries s.G.CC) (xs : Fin N → s.G.CC),
      (∀ j, xs j ∈ XX ∧ (∀ r, (s.pb H b).A n ⊤ (w j r)) ∧ IsThetaEigenvector T (xs j) (w j)) ∧
      (∀ k : Fin R, ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H b).A n ⊤ (f j)) ∧ ∀ r, T r k = ∑ j, f j * w j r) ∧
      ∀ k : Fin R, ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H b).A n ⊤ (f j)) ∧
        (∀ r, (if r = k then (PowerSeries.X : IteratedPowerSeries s.G.CC) else 0) = ∑ j, f j * w j r) ∧
        ∀ r, (s.pb H b).sp n (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j * w j r) ≤ CE * (p : ℝ) ^ n

theorem planeSplittingBound_of_planeRestriction_eq_atEveryPrime (H : Subgroup s.Γ) (b : s.BaseProperties₂ H) {L : LeafData s.S} {Y : leafFunctionData s.S L} {C0 : ℝ}
    (hC0 : LeafDerivationBound s.S L Y C0) {D : senModuleData s.S L Y} {C C' : Matrix (Fin D.R) (Fin D.R) s.S.PS}
    {N : leafBundle s.S L Y} (hRe : leafBundleRealizesSenData D C C' N) (hL : leafBundleDecomposes N) {R : ℕ} (hR : D.R = R)
    (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries s.G.CC)) (hT : ∀ n, L.n0 ≤ n → ∀ i j,
      rhoAtEveryPrime s n (Y.jt n (D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j))) = T i j) : planeSplittingBoundAtEveryPrime s H b T := by
  subst hR
  obtain ⟨h1, h2, eqv, h3⟩ := hRe
  have hRe : realizesInCoordinates D C C' N eqv := ⟨h1, h2, h3⟩
  obtain ⟨XX, E, mx, hLC⟩ := (AbsoluteGrothendieck.SenOperatorRankOne.C.LC_iff p _ _ s.S L Y N).1 hL
  obtain ⟨Cb, n1, hCb⟩ := sen_projector_bound p _ _ s.S s.hN L Y D C C' N eqv hRe XX E mx hLC C0 hC0
  obtain ⟨n2, hn2⟩ := rho_norm_atEveryPrime s H b
  refine ⟨exists_one_sub_mul_eq_X_smul₂_atEveryPrime s le_rfl hRe (hT _ le_rfl), fun x => ?_⟩
  obtain ⟨yy, y1, y2, y3, y4⟩ := exists_class_representatives₂_atEveryPrime s XX hLC.1 x
  refine ⟨max Cb 0 * ‖s.S.vr‖, max L.n0 (max n1 n2), _, y2, y3, fun n hn => ?_⟩
  have hn0 : L.n0 ≤ n := le_of_max_le_left hn
  have := exists_level_eigenvector_generators_atEveryPrime s hn0 H b hRe (hT n hn0) XX E mx hLC yy y1 Cb (hCb n (le_of_max_le_left (le_of_max_le_right hn)))
    (fun u hu => (hn2 n (le_of_max_le_right (le_of_max_le_right hn)) u hu).2) x y4
  convert this

theorem planeSplittingProjectorBound_holds₂_atEveryPrime (p : ℕ) [Fact p.Prime] : PlaneSplittingProjectorBound₂AtEveryPrime p := by
  intro hLeaf X M z s H b hO
  let Fr : completeAlgClosedFieldWithAction p := ⟨s.G.CC, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    s.Γ, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨L, Y, C0, hC0⟩ := hLeaf Fr s.S s.hN s.hD
  obtain ⟨D, ⟨hR, H1, T0, n1, c', hS, -, -, hT⟩, C, C', N, hRe, hL⟩ :=
    (((AbsoluteGrothendieck.SenSplittingMarkedGroup.O.openGroupSplitting_of_smallTranslation_of_base_atEveryPrime AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationInvariance₂.small_translation_preserves_norm AbsoluteGrothendieck.SenSplittingMarkedGroup.Base.existsBaseOverOpenImage_holds_atEveryPrime p b.p3 M.d M.e s.act s.c s.up s.ht).2 Fr s.S s.O s.hN s.hD).2 L Y C0 hC0).2 M.R s.H0 s.U s.gal
  obtain rfl : T0 = M.T := AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariance.eq_uniq_atEveryPrime p b.p3 M.d M.e s.act s.c s.up s.ht M.R _ _ _ _ ⊤ s.U s.U _ _ _ _ _ _ hS s.sen
    isOpen_univ fun _ _ => rfl
  have h := planeSplittingBound_of_planeRestriction_eq_atEveryPrime s H b hC0 hRe hL hR s.T fun n hn i j => by
    rw [hT i j]
    exact planeRestriction_iwasawaPullbackCp_atEveryPrime s Y hn hO (matrix_entry_mem_tateAlgebraEqualRadius_atEveryPrime s Y n i j)
  unfold planeSplittingBoundAtEveryPrime at h
  convert h

end

end AbsoluteGrothendieck.ConstantClassPlane.Lg
