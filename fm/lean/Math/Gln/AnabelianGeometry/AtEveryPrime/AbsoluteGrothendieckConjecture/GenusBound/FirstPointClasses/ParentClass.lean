import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.ParentClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.UniqueClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.RatiosAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.RestrictedForms


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_lim_atEveryPrime (hG : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    {io : T.KK →+* z.G.CC} {v w m : X.F} (hm : m ∈ M.V) {i1 i2 : ℕ → (T.KK →+* z'.G.CC)}
    (h1 : ∀ a ∈ T.M M'.V, Tendsto (fun N => i1 N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T hE v a)))))
    (h2 : ∀ a ∈ T.M M'.V, Tendsto (fun N => i2 N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T hE w a)))))
    (he : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ T.M M'.V, i1 N a = i2 N (LN.lnAAtEveryPrime T hE m a)) :
    (w * m)⁻¹ * v ∈ M'.V := by
  refine CuspMultiplicityOne.mem_of_fixes_fixedField_atEveryPrime hG T hE M'.ex.1 fun a ha => ?_
  rw [LN.action_eq_lineAction_atEveryPrime T hE]
  have e1 := tendsto_nhds_unique (h1 a ha)
    ((h2 _ (action_mem_fixedField_of_step_atEveryPrime T hE s hm ha)).congr' (he.mono fun N hN => (hN a ha).symm))
  have e2 : LN.lnAAtEveryPrime T hE v a = LN.lnAAtEveryPrime T hE (w * m) a := by
    rw [LN.lineAction_mul_atEveryPrime]
    exact io.injective (s.φ.injective e1)
  rw [LN.lineAction_mul_atEveryPrime, e2, LN.line_action_inv_apply_apply_atEveryPrime]

theorem fs_Elim_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ0 C : ℝ} (h0 : 0 < μ0) (𝒰 : Ultrafilter ℕ)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), (s.scale N).Fine μ C) (x' : ℕ → z'.G.CC) (κ : z.G.CC)
    (hx : ∀ᶠ N in (𝒰 : Filter ℕ), (s.pt N).Cl (x' N) ∧ (s.scale N).Par (x' N) κ) (j k : Fin (M.d + 1)) :
    Tendsto (fun N => (s.pt N).E (x' N) (s.ι j) (s.ι k)) 𝒰 (𝓝 (s.φ (z.E κ j k))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hμ0 : 0 < min μ0 (ε / (2 * (‖z.c j‖ + 1))) := lt_min h0 (by positivity)
  have hlt : ‖z.c j‖ * min μ0 (ε / (2 * (‖z.c j‖ + 1))) < ε := by
    calc _ ≤ ‖z.c j‖ * (ε / (2 * (‖z.c j‖ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (z.c j)]
  filter_upwards [hF _ hμ0 (min_le_left _ _), hx] with N hf hN
  exact (dist_eq_norm _ _).trans_lt ((CuspMultiplicityOne.norm_block_sub_parent_le_atEveryPrime (s.scale N) hf hN.1 hN.2 j k).trans_lt hlt)

theorem fs_par_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hl : z.Level) {μ0 C : ℝ} (h0 : 0 < μ0)
    (𝒰 : Ultrafilter ℕ) (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), (s.scale N).Fine μ C)
    {x : z.G.CC} {y0 : Fin (M.d + 1) → z.G.CC} (hy0 : y0 ≠ 0)
    (hlone : ∀ κ, z.Cl κ → z.HasBlockPointAt κ y0 → Eqv z.β x κ) (y : ℕ → Fin (M'.d + 1) → z'.G.CC)
    (hy : ∀ j, Tendsto (fun N => y N (s.ι j)) 𝒰 (𝓝 (s.φ (y0 j)))) :
    ∀ᶠ N in (𝒰 : Filter ℕ), ∀ x'', (s.pt N).Cl x'' → (s.pt N).HasBlockPointAt x'' (y N) → (s.scale N).Par x'' x := by
  classical
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  obtain ⟨XX, hX⟩ := (hcl X M z).2.2.2.1
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ r ∈ XX, ∃ x'', (s.pt N).Cl x'' ∧ (s.pt N).HasBlockPointAt x'' (y N) ∧
      (s.scale N).Par x'' r ∧ ¬ (s.scale N).Par x'' x := by
    filter_upwards [hc, hF μ0 h0 le_rfl] with N hN hf
    push Not at hN
    obtain ⟨x'', hc1, hat, hnp⟩ := hN
    obtain ⟨κ, hnear, -⟩ := hf.2.2.2.1 x'' hc1
    obtain ⟨r, hr, hre⟩ := hX.2.2 κ hnear.1
    exact ⟨r, hr, x'', hc1, hat, ⟨κ, hnear, eqv_beta_symm₂_atEveryPrime z hre⟩, hnp⟩
  obtain ⟨r, hr, h2⟩ : ∃ r ∈ XX, ∀ᶠ N in (𝒰 : Filter ℕ), ∃ x'', (s.pt N).Cl x'' ∧ (s.pt N).HasBlockPointAt x'' (y N) ∧
      (s.scale N).Par x'' r ∧ ¬ (s.scale N).Par x'' x := by
    by_contra hne
    have h3 : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ r ∈ XX, ¬ ∃ x'', (s.pt N).Cl x'' ∧ (s.pt N).HasBlockPointAt x'' (y N) ∧
        (s.scale N).Par x'' r ∧ ¬ (s.scale N).Par x'' x :=
      (Filter.eventually_all_finset XX).mpr fun r hr => Ultrafilter.eventually_not.mpr fun h => hne ⟨r, hr, h⟩
    obtain ⟨N, ⟨r, hr, hex⟩, hN2⟩ := (h1.and h3).exists
    exact hN2 r hr hex
  obtain ⟨x'', hx''⟩ := Filter.Eventually.choice (β := z'.G.CC) h2
  have hE := fun j k => fs_Elim_atEveryPrime s h0 𝒰 hF x'' r (hx''.mono fun N hN => ⟨hN.1, hN.2.2.1⟩) j k
  obtain ⟨j0, hj0⟩ : ∃ j0, y0 j0 ≠ 0 := by simpa using Function.ne_iff.mp hy0
  have hmin : ∀ j j' k, z.E r j k * y0 j' = z.E r j' k * y0 j := by
    intro j j' k
    apply s.φ.injective
    rw [map_mul, map_mul]
    refine tendsto_nhds_unique ((hE j k).mul (hy j')) (((hE j' k).mul (hy j)).congr' (hx''.mono fun N hN => ?_))
    obtain ⟨la, hla⟩ := hN.2.1.2 (s.ι k)
    show _ * _ = _ * _
    rw [hla, hla]
    exact mul_right_comm _ _ _
  have hat : z.HasBlockPointAt r y0 := ⟨hl r (hX.1 r hr), fun k => ⟨z.E r j0 k / y0 j0, fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj0]
    exact hmin j j0 k⟩⟩
  have hxr := hlone r (hX.1 r hr) hat
  obtain ⟨N, hN⟩ := hx''.exists
  obtain ⟨κ0, hn, he⟩ := hN.2.2.1
  exact hN.2.2.2 ⟨κ0, hn, eqv_beta_trans₂_atEveryPrime z he (eqv_beta_symm₂_atEveryPrime z hxr)⟩

end

end AbsoluteGrothendieck.W83.FirstPointClasses
