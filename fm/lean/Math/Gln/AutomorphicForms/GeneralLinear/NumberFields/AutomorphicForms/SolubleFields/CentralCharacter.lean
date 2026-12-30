import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Span
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.Proofs₂.CuspidalSubspacesThirdPart hiding rightTranslate_mem_induced wf_tr main

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι] {μ : Measure ℂ}

theorem dense (A : UniformInfinitePlaces k ℂ ι) (hμ : IsSelfDualMeasure μ) (f : Form k) (D : G k f.n → ℂ) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (L : ι → List CharacterEntry) (hLI : IntegrableOnDetBands D) (hcs : IsClosedInvariantFormSpace f M 𝒰)
    (hmod : ∀ 𝒱, IsClosedInvariantFormSpace f M 𝒱 → 𝒱 ≠ ⊥ → HasPrincipalSeriesWhittakerModel μ A (-1) L 𝒱)
    (H : ∀ v ∈ 𝒰, v ≠ 0 → ∀ κ (F : ι → GL (Fin f.n) ℂ → ℂ), (∀ w, F w ∈ NormalisedPrincipalSeries (L w)) → WhittakerFactorsAtInfinity A (-1) v κ (fun w => Wf μ (-1) (L w) (F w)) → ∀ a b, bd (fun h => D h * v h) a b = 0) :
    ∀ v ∈ 𝒰, ∀ a b, bd (fun h => D h * v h) a b = 0 := by
  have hipT := s_ClassAdmissibility_St_ipT
  have : IsFiniteMeasure (mu0 k f.n) := isFiniteMeasure_of_bandVolumeFinite s_GodementJacquet_bandVolumeFinite f.pos
  obtain ⟨U0, hU0⟩ : ∃ U0 : Submodule ℂ (AdelicBoundedContinuous k f.n), U0 = 𝒰 ⊓ ⨅ p, (Lam D hLI p).ker := ⟨_, rfl⟩
  have m0 : ∀ v, v ∈ U0 ↔ v ∈ 𝒰 ∧ ∀ p, Lam D hLI p v = 0 := fun v => by rw [hU0]; exact mem_inf' _ _ v
  have le0 : U0 ≤ 𝒰 := fun v hv => ((m0 v).1 hv).1
  have st0 : ∀ v ∈ U0, ∀ x, RightTranslationOperator₂ (jE x) v ∈ U0 := fun v hv x => by
    refine (m0 _).2 ⟨(hcs.2 v (le0 hv)).2.2.2 x, fun p => ?_⟩
    obtain ⟨x', a, b⟩ := p
    have := ((m0 v).1 hv).2 (x' * x, a, b)
    rw [Lam_apply] at this ⊢
    rwa [rightTranslate_rightTranslate₁₃, ← map_mul]
  have cs0 : IsClosedInvariantFormSpace f M U0 := cs_sub hcs le0 (by rw [hU0]; exact closed_inf _ hcs.1 _) st0
  obtain ⟨U1, hU1⟩ : ∃ U1 : Submodule ℂ (AdelicBoundedContinuous k f.n), U1 = 𝒰 ⊓ ⨅ u : U0, (ipL (u : AdelicBoundedContinuous k f.n)).ker := ⟨_, rfl⟩
  have m1 : ∀ v, v ∈ U1 ↔ v ∈ 𝒰 ∧ ∀ u ∈ U0, ip (v : G k f.n → ℂ) u = 0 := fun v => by
    rw [hU1, mem_inf']
    simp only [innerProductL_apply, Subtype.forall]
  have le1 : U1 ≤ 𝒰 := fun v hv => ((m1 v).1 hv).1
  have st1 : ∀ v ∈ U1, ∀ x, RightTranslationOperator₂ (jE x) v ∈ U1 := fun v hv x => by
    refine (m1 _).2 ⟨(hcs.2 v (le1 hv)).2.2.2 x, fun u hu => ?_⟩
    rcases (hcs.2 v (le1 hv)).1 with rfl | cv
    · rw [map_zero, ← innerProductL_apply, map_zero]
    rcases (hcs.2 u (le0 hu)).1 with rfl | cu
    · simp [ip]
    have e := (hipT k f v u cv cu).2.1 (jE x)
    have e2 := ((m1 v).1 hv).2 _ (st0 u hu x⁻¹)
    rw [map_inv] at e2
    exact e.trans e2
  have cs1 : IsClosedInvariantFormSpace f M U1 := cs_sub hcs le1 (by rw [hU1]; exact closed_inf _ hcs.1 _) st1
  have bot1 : U1 = ⊥ := by
    by_contra hne
    obtain ⟨κ, ⟨y0, hy0, hκ⟩, hm⟩ := hmod U1 cs1 hne
    choose F hF hW using fun w => s_ArchimedeanParameters_St_nz2 ℂ μ hμ f.n (-1) (L w) (by norm_num)
    obtain ⟨v, hv, -, -, hMv⟩ := hm F hF
    rw [show (((-1 : ℤ) : ℤ) : ℂ) = -1 by norm_num] at hMv
    have v0 : v ≠ 0 := by
      rintro rfl
      have := hMv y0 1 hy0
      have z : co (((-1 : ℤ) : ℤ) : k) 0 ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = 0 := fourierCoeff_zero _ _
      rw [z] at this
      simp only [map_one, Pi.zero_apply] at this
      exact mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => hW w) this.symm
    have hv0 : v ∈ U0 := by
      refine (m0 v).2 ⟨le1 hv, fun ⟨x, a, b⟩ => ?_⟩
      rw [Lam_apply]
      refine H (RightTranslationOperator₂ (jE x) v) (le1 (st1 v hv x)) (fun e => v0 ?_) κ (fun w g => F w (g * A.gI w x))
        (fun w => GeneralLinearForms.Proofs₂.ZetaWhittakerNonvanishing.mul_right_mem_inducedSpace (hF w) _) ⟨⟨y0, hy0, hκ⟩, fun y x' hy => ?_⟩ a b
      · rw [← rightTranslate_one₁₇ v, ← inv_mul_cancel (jE x), ← rightTranslate_rightTranslate₁₃, e, map_zero]
      rw [co_tr, mul_assoc, ← map_mul, hMv y (x' * x) hy]
      congr 1
      refine Finset.prod_congr rfl fun w _ => ?_
      exact ((GeneralLinearForms.Proofs₂.ArchimedeanSphericalVectors.wf_tr μ (-1) (L w) (F w) (A.gI w x') (A.gI w x)).trans (by rw [map_mul])).symm
    have cv : InCuspidalClass f v := ((hcs.2 v (le1 hv)).1).resolve_left v0
    exact (hipT k f v v cv cv).2.2 (((m1 v).1 hv).2 v hv0)
  have heq : U0 = 𝒰 := closed_invariant_space_eq_of_orthogonal k f M 𝒰 U0 hcs cs0 le0 fun v hv h => by
    have : v ∈ U1 := (m1 v).2 ⟨hv, h⟩
    rw [bot1] at this
    exact (Submodule.mem_bot ℂ).1 this
  intro v hv a b
  rw [← heq] at hv
  have := ((m0 v).1 hv).2 (1, a, b)
  rwa [Lam_apply, map_one, rightTranslate_one₁₇] at this

omit [AdeleTopologyProperties k] in
theorem centralInvariant_of_class {f : Form k} {v : G k f.n → ℂ} (hz : IsPositiveScalarInvariant f.φ) (hv : InCuspidalClass f v) : IsPositiveScalarInvariant v := by
  obtain ⟨h, hS, -⟩ := hv
  obtain ⟨η, hη, descentField1, hch⟩ := (adelic_analysis_character_statement k).1 f
  obtain ⟨η', hη', hcen', hch'⟩ := (adelic_analysis_character_statement k).1 ⟨f.n, f.pos, v, h⟩
  have e : η = η' := GeneralLinearForms.Proofs₂.InnerProductTranslation.char_eq adelic_analysis_weak_approximation hη hη'
    (hS.mono fun u ⟨a, h1, h2⟩ => ⟨a.prod, (hch u a h1).2, (hch u a h1).1, (hch' u a h2).1⟩)
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 f.cusp.ne
  intro x g
  have h1 : η (zr k x) = 1 := mul_right_cancel₀ hg (by rw [← descentField1, hz, one_mul])
  exact (hcen' _ g).trans (by rw [← e, h1, one_mul])

end GeneralLinearForms.OneLevel.Span
