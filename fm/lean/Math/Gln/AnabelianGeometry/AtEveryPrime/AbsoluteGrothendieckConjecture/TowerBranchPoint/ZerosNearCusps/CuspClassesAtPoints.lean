import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.CuspClassesAtPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms


namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M1 M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} {z' : PtAtEveryPrime M'}
  {j : M1.B →ₗ[ℤ_[p]] M.B} {ι : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ : z.G.CC ≃+* z1.G.CC}

theorem sub_form_apply_eq_atEveryPrime (hs : SubAtEveryPrime z z1 j ι φ) (i : Fin (M.d + 1)) (v : X.F) (hv : v ∈ M1.V) : fmAtEveryPrime z1 (ι i) v = fmAtEveryPrime z i v := by
  simp only [fmAtEveryPrime]
  rw [hs.2.2.1, ← hs.2.1 v hv]

theorem sub_map_lin_atEveryPrime (hs : SubAtEveryPrime z z1 j ι φ) (a : Fin (M.d + 1) → ℂ_[p]) : φ (linAtEveryPrime z a) = linAtEveryPrime z1 (a ∘ ι.symm) := by
  rw [linAtEveryPrime, linAtEveryPrime, map_sum, ← ι.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by simp [hs.2.2.2.2.1, hs.2.2.2.2.2]

theorem sub_beta_eq_map_atEveryPrime (hs : SubAtEveryPrime z z1 j ι φ) (a : M1.B) : z1.β a = φ (z.β (j a)) := by
  rw [show z.β (j a) = linAtEveryPrime z fun i => form (z.c i) (j a) from rfl, sub_map_lin_atEveryPrime hs]
  exact Finset.sum_congr rfl fun i _ => by simp [← hs.2.2.1]

theorem ab_eq_zero_of_mem_cusp_group_atEveryPrime (h : InAtEveryPrime p) (hs : SubAtEveryPrime z z1 j ι φ) (hz : z.Alg A) {c : Fin X.n} {t y : X.F} {U : Subgroup X.F}
    (hY : IsCuspGeneratorAtLevelAtEveryPrime M c t y U) (y1 : X.F) (h1 : y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ M1.V) : M1.ab y1 = 0 := by
  obtain ⟨a, ha⟩ := exists_form_apply_eq_mul_of_mem_cyc_atEveryPrime (A := A) h M.ex.1 (y := y1) (hY.2.2.1 ▸ ⟨h1.1, hY.2.1 (hs.1 h1.2)⟩) hY.2.2.2.1 (hs.1 h1.2)
  refine Cm.cm_beta_inj_atEveryPrime h.h.cl z1 ?_
  rw [sub_beta_eq_map_atEveryPrime hs, ← hs.2.1 _ h1.2, map_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := ha _ ((h.span X A M z hz).1 i)
  simp only [hY.2.2.2.2] at this
  rw [this]
  simp [form]

theorem exists_cuspF_comp_symm₂_atEveryPrime (h : InAtEveryPrime p) (A : ArithAtEveryPrime X) (hs : SubAtEveryPrime z z1 j ι φ) {c : Fin X.n} {t y y1 : X.F} {U U1 : Subgroup X.F}
    (hY : IsCuspGeneratorAtLevelAtEveryPrime M c t y U) (hY1 : IsCuspGeneratorAtLevelAtEveryPrime M1 c t y1 U1) {α : Fin (M.d + 1) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
    (hα : CuspCocycleIsCoboundaryAtEveryPrime z y α H) : ∃ H', CuspCocycleIsCoboundaryAtEveryPrime z1 y1 (α ∘ ι.symm) H' := by
  obtain ⟨U2, hU2, -⟩ := (h.h.cl X M z).2.2.2.2.2.2.2.1
  refine ⟨H ⊓ U2, hα.1.inter hU2.1, fun σ hσ v hv h1 i => ?_⟩
  obtain ⟨i, rfl⟩ := ι.surjective i
  rw [Function.comp_apply, ι.symm_apply_apply]
  refine (sub_form_apply_eq_atEveryPrime hs i v hv).trans (hα.2 σ hσ.1 v (hs.1 hv) ?_ i)
  have hI : y1 ∈ Cyc (t * X.x c * t⁻¹) := (hY1.2.2.1 ▸ self_cyc y1 : y1 ∈ Cyc (t * X.x c * t⁻¹) ⊓ U1).1
  have h2 : y1 ∈ Cyc y := hY.2.2.1 ▸ ⟨hI, hY.2.1 (hs.1 hY1.2.2.2.1)⟩
  let σ1 : A.G1 := ⟨_, (A.mem σ).mp σ.2⟩
  have hc : Continuous (X.ρ σ) := by
    rw [← A.res σ σ1 rfl]
    exact A.cont.comp (continuous_const.prodMk continuous_id)
  have h3 : v * X.ρ σ y1 * v⁻¹ ∈ Cyc (v * X.ρ σ y * v⁻¹) :=
    conj_mem_cyc_conj_of_mem₄ v (map_mem_cyc_map₂ (X.ρ σ).toMonoidHom hc h2)
  have h4 : v * X.ρ σ y1 * v⁻¹ ∈ Cyc (t * X.x c * t⁻¹) :=
    (hY1.2.2.1 ▸ h1 : _ ∈ Cyc (t * X.x c * t⁻¹) ⊓ U1).1
  have h5 := (h.cen X c t _ h4 (conj_ne_one_of_ne_one_atEveryPrime ((map_ne_one_iff _ (X.ρ σ).injective).mpr (Cm.cm_y_ne_atEveryPrime h hY1).1))).2.1 _ h3
  rw [hY.2.2.1]
  exact ⟨h5 (self_cyc _), hY.2.1 (M.V.mul_mem (M.V.mul_mem (hs.1 hv) ((hU2.2.2.1 σ hσ.2 y).mpr hY.2.2.2.1))
    (M.V.inv_mem (hs.1 hv)))⟩

theorem exists_cusp_classes_tendsto₂_atEveryPrime (h : InAtEveryPrime p) (hei : VanishingCuspClassAtEveryPrime p) (hn : 2 ≤ X.n) (s : StepAtEveryPrime z1 z') (hk : s.k = 0) (hz1 : z1.Alg A)
    (hz' : z'.Alg A) {c : Fin X.n} {t y1 : X.F} (hY1 : IsCuspGeneratorAtLevelAtEveryPrime M1 c t y1 M1.V) (hY' : IsCuspGeneratorAtLevelAtEveryPrime M' c t y1 M1.V)
    {α : Fin (M1.d + 1) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)} (hα : CuspCocycleIsCoboundaryAtEveryPrime z1 y1 α H) :
    ∃ x : ℕ → z'.G.CC, (∀ N, (s.pt N).Cl (x N) ∧ (s.pt N).eta (x N) = 0) ∧ Tendsto x atTop (𝓝 (s.φ (linAtEveryPrime z1 α))) := by
  classical
  obtain ⟨a, H', ha⟩ := (hei X A M' z' c t y1 _ hn hz' hY').1
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  have h1 : a ∘ s.ι = α := ((hei X A M1 z1 c t y1 _ hn hz1 hY1).2 α H hα).1 _ H' ⟨ha.1, fun σ hσ v hv h2 i => by
    rw [s.hπ v (hV ▸ hv), ← s.hc]
    exact ha.2 σ hσ v (hV ▸ hv) h2 _⟩
  refine ⟨fun N => linAtEveryPrime (s.pt N) fun l => (p : ℂ_[p]) ^ Cm.cm_ex (Set.range s.ι) N l * a l, fun N =>
    ⟨((hei X A M' (s.pt N) c t y1 _ hn (alg_scale_atEveryPrime z' _ N hz') hY').2 _ H' ⟨ha.1, fun σ hσ v hv h2 l => ?_⟩).2.1,
      Cm.cm_eta_lin_atEveryPrime h _ _⟩, ?_⟩
  · have h3 : ∀ (u : padicAbsGaloisGroup p) (k : ℕ) (b : ℂ_[p]), u • ((p : ℂ_[p]) ^ k * b) = (p : ℂ_[p]) ^ k * u • b :=
      fun u k b => by
        change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] u _ = _
        rw [map_mul, map_pow, map_natCast]
        rfl
    rw [Cm.cm_scale_c_atEveryPrime, W77.form_smul, ha.2 σ hσ v hv h2 l, h3]
    ring
  · have h2 : s.φ (linAtEveryPrime z1 α) = ∑ l, z'.G.θ l * z'.G.io (if l ∈ Set.range s.ι then a l else 0) := by
      rw [linAtEveryPrime, map_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map s.ι)) fun l _ hl => by
        rw [if_neg (by simpa using hl), map_zero, mul_zero], Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, if_pos ⟨i, rfl⟩, ← h1]; rfl
    rw [h2]
    refine tendsto_finsetSum _ fun l _ => Tendsto.const_mul _ (((continuous_gaussField_io z'.G).tendsto _).comp ?_)
    unfold Cm.cm_ex
    by_cases hl : l ∈ Set.range s.ι
    · simp [hl]
    · simp only [if_neg hl]
      have h3 : ‖(p : ℂ_[p])‖ < 1 := by
        rw [← z'.G.io_norm, map_natCast, z'.G.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h3).mul_const (a l)

end

end AbsoluteGrothendieck.W82.G3
