import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.CuspClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.ImageDerivation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ne_one_of_cyc_eq_cusp_inf_open₂_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {c : Fin X.n} {t y : X.F} {U : Subgroup X.F} (hU : IsOpen (U : Set X.F))
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) : y ≠ 1 := fun h1 => by
  have hx : t * X.x c * t⁻¹ ≠ 1 := fun h2 => (CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c).1 (by
    have : X.x c = t⁻¹ * (t * X.x c * t⁻¹) * t := by group
    rw [this, h2]
    group)
  obtain ⟨k, k0, hk⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hU (t * X.x c * t⁻¹)
  have h3 : (t * X.x c * t⁻¹) ^ k ∈ Cyc y := hy ▸ ⟨pow_mem (self_cyc _) k, hk⟩
  have h4 : Cyc (1 : X.F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  exact (h.cen X c t _ (self_cyc _) hx).1 k k0 (h4 (h1 ▸ h3))

theorem eq_zero_of_fixed_by_cyclotomic_twist_via_tate_atEveryPrime (h : InAtEveryPrime p) (hp : 2 ≤ p) {n : ℕ} (G : GaussField₂ p n) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (a : ℂ_[p])
    (ha : ∀ u ∈ H, chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a = a) : a = 0 := by
  refine G.io.injective ((h.tw hp _ G H _ 1 hH fun σ u hu => ?_).trans (map_zero _).symm)
  have h1 : ∀ i, G.io (chi p (u i)) * σ i (G.io a) = G.io a := fun i => by
    rw [(hu i).2.2.1, ← map_mul, ha _ (hu i).1]
  exact ⟨0, 1, by decide, by rw [h1, h1]⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem vanishingCuspClass_of_in₃_atEveryPrime (h : InAtEveryPrime p) : VanishingCuspClassAtEveryPrime p := by
  classical
  intro X A M z c t y U hn hz ⟨hU, hVU, hy, hyV, hy0⟩
  have hp := ctx_two_le_prime_atEveryPrime X
  have hV := M.ex.1
  obtain ⟨act, cc, up, U1, hP, hF, hB, hcz, hG⟩ := (((h.h.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨e, H, hec, he1, hH, hHle, hex, huq, hal⟩ := exists_cocycle_of_form_vanishing_atEveryPrime h.h X c t y U M.V act.G hy hU hVU hyV hV
    act.G_open hP.1 hP.2.1
  have hwa : ∀ j, ∀ v ∈ M.V, ∀ w ∈ M.V, form (z.c j) (M.ab (v * w)) = form (z.c j) (M.ab v) + form (z.c j) (M.ab w) :=
    fun j v hv w hw => by rw [CU.ab_mul₃_atEveryPrime M hv hw, form_apply_add]
  have hf0 : ∀ j, form (z.c j) (0 : M.B) = 0 := fun j => by simp [form]
  have hch : ∀ σ : padicInertiaSubgroup p, ∃ g, ∀ hσ : σ ∈ H, g ∈ M.V ∧ X.ρ ⟨σ, hP.1 (hHle hσ)⟩ y =
      g * e (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ := fun σ => by
    by_cases hσ : σ ∈ H
    · obtain ⟨g, a1⟩ := hex ⟨σ, hP.1 (hHle hσ)⟩ hσ
      exact ⟨g, fun _ => a1⟩
    · exact ⟨1, fun a1 => (hσ a1).elim⟩
  choose g hg using hch
  have hkey : ∀ α H', CuspCocycleIsCoboundaryAtEveryPrime z y α H' → ∀ σ ∈ H ⊓ H', ∀ j,
      form (z.c j) (M.ab (g σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • α j - α j := fun α H' hc σ hσ j => by
    obtain ⟨b1, b2⟩ := hg σ hσ.1
    have b3 := hc.2 ⟨σ, _⟩ hσ.2 _ (M.V.inv_mem b1) (by
      rw [b2]
      simpa [mul_assoc] using he1 ▸ CuspGroups₂.padicInt_hom_mem_cyc p e hec _) j
    rw [ab_inv₂_atEveryPrime M b1, form_apply_neg] at b3
    linear_combination -b3
  refine ⟨?_, fun α H' hc => ⟨fun α' H'' hc' => funext fun j => ?_, ?_⟩⟩
  · choose a ha using fun j => hal (fun v => form (z.c j) (M.ab v))
      ((continuous_form₂ _).comp_continuousOn (ab_mul_and_continuousOn_atEveryPrime M).2) (hwa j) (by rw [hy0, hf0])
      fun σ hσ v hv => hG.2.2.2 σ hσ v hv j
    refine ⟨a, H, hH, fun σ hσ v hv h1 j => ?_⟩
    obtain ⟨s, b1, b2⟩ := hex σ hσ
    have b4 := (ab_cyc_atEveryPrime M hyV hy0 (huq σ s v hσ b1 hv b2 h1)).2
    have b5 := hwa j v hv s b1
    have b6 := ha j σ hσ s b1 b2
    rw [b4, hf0] at b5
    linear_combination -b5 - b6
  · refine sub_eq_zero.mp (eq_zero_of_fixed_by_cyclotomic_twist_via_tate_atEveryPrime h hp z.G (H ⊓ H' ⊓ H'') ((hH.inter hc.1).inter hc'.1) _ fun u hu => ?_)
    rw [absGalois_smul_sub]
    linear_combination hkey α H' hc u hu.1 j - hkey α' H'' hc' u ⟨hu.1.1, hu.2⟩ j
  have hβ : beta p z.G.io z.G.θ cc = z.β := funext fun a => by simp only [PtAtEveryPrime.β, beta, hcz]
  have hE := h.eig hp _ _ _ act cc up U1 M.T hB (H ⊓ H') (M.D y) 1 (fun σ => M.ab (g σ)) α (hH.inter hc.1)
    (fun σ hσ => by
      have h1 := hF.2.2.2.2 ⟨σ, hP.1 (hHle hσ.1)⟩ (hHle hσ.1) _ hyV
      have h2 := CU.foxDerivative_conj_padicPow hV hP.2.2.1 hF.1 hF.2.2.2.1 e hec (he1 ▸ hyV) (he1 ▸ hy0) (inertiaCyclotomicCharVal p σ) (hg σ hσ.1).1
      rw [(hg σ hσ.1).2, h2, he1] at h1
      rw [pow_one]
      exact h1.symm)
    (fun σ hσ j => by rw [hcz]; exact hkey α H' hc σ hσ j) z.G.CC z.G.io z.G.θ
  rw [hβ, Nat.cast_one] at hE
  obtain ⟨-, -, hlin, -, -, hdd, hK, -⟩ := h.h.cl X M z
  have hw : (fun r => onZ z.G.io z.β (M.D y r)) ∈ z.K (linAtEveryPrime z α) := ((hK _).2.1 _).mpr
    ⟨⟨fun r => W72.Fox.hol_restriction_integral_series_atEveryPrime p h.h.fn z hlin _, hE⟩, by
      rw [hdd y hyV, hy0, show z.β 0 = 0 by simp [PtAtEveryPrime.β, form], expSeries_zero₅, sub_self]⟩
  have hval : ∀ l : X.F → ℤ_[p], IsHom p M.V l →
      ∑ r, W72.ev0 (fun r => onZ z.G.io z.β (M.D y r)) r * z.G.zp (l (M.b r)) = z.G.zp (l y) := fun l hl => by
    rw [← sum_constantCoeff_foxDerivative_mul_atEveryPrime M hyV l hl, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, W72.ev0, W71.Ch.onZ_const]
    rfl
  refine ⟨?_, _, hw, hval⟩
  have := (hK (linAtEveryPrime z α)).1
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hw⟩, fun h0 => ?_⟩
  have h1 : (fun r => onZ z.G.io z.β (M.D y r)) = 0 := congrArg Subtype.val h0
  obtain ⟨M1, hM1, hf1⟩ := (h.h.ex.2.2.2 X).1 M.V hV
  refine ne_one_of_cyc_eq_cusp_inf_open₂_atEveryPrime h hU hy (h.perf X A M1 hn hf1 y (hM1 ▸ hyV)
    ⟨c, t, (hy ▸ self_cyc y : y ∈ Cyc (t * X.x c * t⁻¹) ⊓ U).1⟩ (funext fun i => W80.I.gaussField_zp_injective z.G ?_))
  have h2 := hval (fun v => M1.ab v i) (by rw [← hM1]; exact CU.isHom_ab_apply₅_atEveryPrime M1 i)
  rw [h1] at h2
  rw [← h2]
  simp [W72.ev0]

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constant_class_multiplicity_ne_one_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hf : M.IsFull) (hP : M.Perfect) (x : z.G.CC)
    (hx : z.m x = 1) (h0 : z.eta x = 0) : False := by
  obtain ⟨d⟩ := ConstantClassPlane.Dual.nonempty_markedGeneratorSystem_atEveryPrime M hP
  obtain ⟨-, -, -, pr, -, hpr⟩ := h.dual X M z d.g d.n d.α d.β d.y d.s _ d.mark d.cusp hP d.hs fun _ => rfl
  obtain ⟨h1, -, h2⟩ := hpr x
  have h3 := (h.ce X M z x hf hP (hx ▸ one_pos : 0 < z.m x) h0).1
  have := ((h.h.cl X M z).2.2.2.2.2.2.1 x).1
  have hle : z.KY x ≤ z.K x := Submodule.span_le.mpr fun w hw => hw.1
  have heq : z.KY x = z.K x := Submodule.eq_of_le_of_finrank_le hle (by
    change z.m x ≤ _
    omega)
  have hb : z.K x = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw =>
    h1 w hw fun w' hw' => h2 w (heq ▸ hw) w' (heq ▸ hw')
  rw [PtAtEveryPrime.m, hb, finrank_bot] at hx
  exact zero_ne_one hx

theorem levelGenusAndPoints_of_in₃_atEveryPrime (h : InAtEveryPrime p) : LevelStatementAtEveryPrime p := by
  classical
  intro X A c t y U M M' z z' s hn hB hk hf
  obtain ⟨⟨μ0, hμ0, hsep⟩, ⟨C, hC⟩, -⟩ := h.h.step X M M' z z' s
  obtain ⟨XX, hXX⟩ := (h.h.cl X M z).2.2.2.1
  have hcl := fun x x' => ((h.h.cl X M z).2.2.2.2.2.2.1 x).2.2.2.1 x'
  have h1 : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x ∈ XX, z.eta x ≠ 0 → μ < ‖z.eta x‖ := by
    refine (Filter.eventually_all_finset XX).mpr fun x _ => ?_
    by_cases h0 : z.eta x = 0
    · exact Eventually.of_forall fun _ h1 => (h1 h0).elim
    · exact (gt_mem_nhds (norm_pos_iff.mpr h0)).mono fun _ h1 _ => h1
  obtain ⟨μ, ⟨h2, h3⟩, h4⟩ := (((h1.and (gt_mem_nhds hμ0)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  filter_upwards [hC μ h4 fun κ κ' a b d => hsep κ κ' a b (d.trans h3.le)] with N hF x' hx' h0
  obtain ⟨XX', hXX'⟩ := (h.h.cl X M' (s.pt N)).2.2.2.1
  obtain ⟨x0, hx0, he⟩ := hXX'.2.2 x' hx'
  have hc0 := hXX'.1 x0 hx0
  rw [(((h.h.cl X M' (s.pt N)).2.2.2.2.2.2.1 x0).2.2.2.1 x' he).2] at h0
  obtain ⟨-, -, -, hnear, hsum, hpar⟩ := hF
  obtain ⟨κ, hκ, -⟩ := hnear x0 hc0
  have hb0 : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
  by_cases hη : z.eta κ = 0
  · obtain ⟨f, -, α, H, -, h5, h6⟩ := hB.2.2.2.2.2 κ hκ.1 hη
    have h7 := (hsum XX' hXX' κ hκ.1).1
    rw [(hcl _ _ h6).1, h5] at h7
    have h8 := Finset.single_le_sum (f := (s.pt N).m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hx0, κ, 0, hκ, by rw [smul_zero, hb0, add_zero]⟩ :
        x0 ∈ XX'.filter fun x' => (s.scale N).Clu x' κ)
    exact constant_class_multiplicity_ne_one_atEveryPrime h (s.pt N) hf (h.perf X A M' hn hf) x0 (le_antisymm (h8.trans_eq h7) hc0) h0
  · obtain ⟨x1, hx1, he1⟩ := hXX.2.2 κ hκ.1
    have h5 := h2 x1 hx1 ((hcl _ _ he1).2 ▸ hη)
    rw [← (hcl _ _ he1).2] at h5
    refine absurd h5 (not_lt.mpr ((pi_norm_le_iff_of_nonneg (le_of_lt h4)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (le_of_lt h4)).mpr fun j => ?_))
    have h6 := (hpar x0 κ hc0 ⟨κ, hκ, 0, by rw [hb0, add_zero]⟩).1 i j
    rw [h0] at h6
    simpa [StepAtEveryPrime.πC, StepAtEveryPrime.φ_norm] using h6

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open scoped IntermediateField

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem map_mem_subfield_of_nonconstant_mem_atEveryPrime (h : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {Ω : Type} [Field Ω]
    (φ : T.KK →+* Ω) (S : Subfield Ω) (hS : ∀ s, IsIntegral S s → s ∈ S)
    (hk : ∀ c, φ (algebraMap (Qb p) T.KK c) ∈ S) {u : T.KK} (hu : u ∈ T.M V)
    (hc : ∀ c, u ≠ algebraMap (Qb p) T.KK c) (hus : φ u ∈ S) (a : T.KK) : φ a ∈ S := by
  obtain ⟨h1, h2, -⟩ := h.h.gal X A T V hV
  have ht : Transcendental (Qb p) (⟨u, hu⟩ : T.M V) := fun ha => by
    obtain ⟨c, h3⟩ := FunctionFieldAdelesRiemannRoch.const_of_algebraic ha
    exact hc c (congrArg Subtype.val h3)
  have h3 := (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds₂ _ ht).1
  have h4 : (Qb p)⟮(⟨u, hu⟩ : T.M V)⟯ ≤ (S.comap (φ.comp (algebraMap (T.M V) T.KK))).toIntermediateField hk :=
    IntermediateField.adjoin_simple_le_iff.mpr hus
  refine map_mem_of_isIntegral_of_integrallyClosed (E := T.M V) φ S hS (fun e => ?_) (Algebra.IsIntegral.isIntegral a)
  exact map_mem_of_isIntegral_of_integrallyClosed (E := (Qb p)⟮(⟨u, hu⟩ : T.M V)⟯) (φ.comp (algebraMap (T.M V) T.KK)) S hS (fun e => h4 e.2)
    (Algebra.IsIntegral.isIntegral e)

theorem exists_isPt_along_common_subfield₃_atEveryPrime (h : InAtEveryPrime p) (T T' : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {n0 n : ℕ} (G0 : GaussField₂ p n0)
    (G : GaussField₂ p n) (j : T.KK →+* G0.CC) (j' : T'.KK →+* G0.CC) (hj : IsEmbeddingOverAlgClosure₄AtEveryPrime T G0 j) (hj' : IsEmbeddingOverAlgClosure₄AtEveryPrime T' G0 j')
    {u : T.KK} {u' : T'.KK} (hu : u ∈ T.M V) (hu' : u' ∈ T'.M V) (hc : ∀ c, u ≠ algebraMap (Qb p) T.KK c)
    (he : j u = j' u') {τ : T.KK →+* G.CC} {q : G.De → X.F} (hτ : IsPtAtEveryPrime T V G τ q) :
    ∃ (io : T'.KK →+* G.CC) (q' : G.De → X.F), IsPtAtEveryPrime T' V G io q' ∧ ∀ a a', j a = j' a' → io a' = τ a := by
  have hc' : ∀ c, u' ≠ algebraMap (Qb p) T'.KK c := fun c h1 => hc c (j.injective (by rw [he, h1, hj, hj']))
  let K : Subfield T'.KK := j.fieldRange.comap j'
  let e := RingEquiv.ofBijective j.rangeRestrictField j.rangeRestrictField_bijective
  let ψ : K →+* G.CC := τ.comp ((e.symm : j.fieldRange →+* T.KK).comp
    ((j'.comp K.subtype).codRestrict j.fieldRange fun a => a.2))
  let : Algebra K G.CC := ψ.toAlgebra
  have hK : ∀ c, algebraMap (Qb p) T'.KK c ∈ K := fun c => ⟨algebraMap (Qb p) T.KK c, by rw [hj, hj']⟩
  have : Algebra.IsAlgebraic K T'.KK := ⟨fun a => mem_algebraicClosure_iff.mp (map_mem_subfield_of_nonconstant_mem_atEveryPrime h T' hV (RingHom.id _) _
    (algebraicClosure_closed_and_mem_iff K).1 (fun c => (algebraicClosure K T'.KK).algebraMap_mem ⟨_, hK c⟩) hu' hc'
    ((algebraicClosure K T'.KK).algebraMap_mem ⟨_, u, he⟩) a)⟩
  let i : T'.KK →ₐ[K] G.CC := IsAlgClosed.lift
  have hi : ∀ a a', j a = j' a' → (i : T'.KK →+* G.CC) a' = τ a := fun a a' h1 =>
    (i.commutes ⟨a', a, h1⟩).trans (congrArg τ (e.symm_apply_eq.mpr (Subtype.ext h1.symm)))
  have hO : IsEmbeddingOverAlgClosure₄AtEveryPrime T' G i := fun s => (hi _ _ ((hj s).trans (hj' s).symm)).trans (hτ.1 s)
  have hC : ∀ s, G.io (algebraMap (Qb p) ℂ_[p] s) ∈ G.C' := fun s => (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hx : ∀ T : Pre0AtEveryPrime A, T.x ∈ T.M V := fun T => (T.M V).algebraMap_mem _
  have tr : ∀ S : Subfield G.CC, (∀ s, IsIntegral S s → s ∈ S) → G.C' ≤ S →
      ((i : T'.KK →+* G.CC) T'.x ∈ S ↔ τ T.x ∈ S) := fun S h1 h2 =>
    have k1 : ∀ c, τ (algebraMap (Qb p) T.KK c) ∈ S := fun c => h2 (hτ.1 c ▸ hC c)
    have k2 : ∀ c, (i : T'.KK →+* G.CC) (algebraMap (Qb p) T'.KK c) ∈ S := fun c => h2 (hO c ▸ hC c)
    ⟨fun h3 => map_mem_subfield_of_nonconstant_mem_atEveryPrime h T hV τ S h1 k1 hu hc
        (hi _ _ he ▸ map_mem_subfield_of_nonconstant_mem_atEveryPrime h T' hV i S h1 k2 (hx T') (tower_x_ne_algebraMap₂_atEveryPrime T') h3 u') _,
      fun h3 => map_mem_subfield_of_nonconstant_mem_atEveryPrime h T' hV i S h1 k2 hu' hc'
        (by rw [hi _ _ he]; exact map_mem_subfield_of_nonconstant_mem_atEveryPrime h T hV τ S h1 k1 (hx T) (tower_x_ne_algebraMap₂_atEveryPrime T) h3 u) _⟩
  have h1 : isAlgebraicOverSubfield G.FF ((i : T'.KK →+* G.CC) T'.x) := ((algebraicClosure_closed_and_mem_iff G.FF).2 _).mp ((tr _ (algebraicClosure_closed_and_mem_iff G.FF).1 fun c hc =>
    (algebraicClosure G.FF G.CC).algebraMap_mem ⟨c, by
      change c ∈ (G.FF : Set G.CC)
      rw [G.FF_eq]
      exact subset_closure (Subfield.subset_closure (Or.inl hc))⟩).mpr (((algebraicClosure_closed_and_mem_iff G.FF).2 _).mpr hτ.2.2.1))
  obtain ⟨q', hq'⟩ := (h.h.gal X A T' V hV).2.2.2.2.2.2.2 n G i hO h1
  refine ⟨i, q', ⟨hO, fun h2 => hτ.2.1 ((tr G.C' (fun s hs => ?_) le_rfl).mp h2), h1, hq'⟩, hi⟩
  have := G.C'_alg
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one G.C' s
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hs))
  exact hc ▸ c.2

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem depthZeroStepCuspValues_of_in₃_atEveryPrime (h : InAtEveryPrime p) : DepthZeroStepCuspValuesAtEveryPrime p := by
  intro X A M z hn hz
  have hex := h.h.ex.2.2.2 X
  obtain ⟨M0, hM0, hf0⟩ := hex.1 M.V M.ex.1
  obtain ⟨-, -, act, cc, up, U0, hP, -, hB⟩ := M0.ex
  obtain ⟨D, T, hM⟩ := hex.2.1 M.V M0.d M0.e M.R M.b act M0.ab cc up M.ex.1 M.ex.2.1 (hM0 ▸ hP) hB.1
  let M' : ModAtEveryPrime X := ⟨M.V, M0.d, M0.e, M.R, M.b, M0.ab, D, T, hM⟩
  have hf : M'.IsFull := show Full p X.ρ M.V M0.ab from hM0 ▸ hf0
  obtain ⟨π, hπ⟩ := (hex.2.2 M).2.2.2.1 M' le_rfl hf
  obtain ⟨z0, U, hU, hz0⟩ := (hex.2.2 M').2.2.1 A hf
  obtain ⟨z', s, hk, hs, hz'⟩ := (h.step0 X M M' z π rfl hπ).2 A hz ⟨U, hU, fun u hu v hv h0 =>
    eq_zero_of_forms_eq_zero₃_atEveryPrime h.h z0 _ fun j => by
      rw [(hz0 u hu v hv).2 j, h0, show form (z0.c j) (0 : M'.B) = 0 by simp [form],
        show (u : padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] u), mul_zero]⟩
  refine ⟨M', z', s, hk, hf, hz', fun c t y U1 α H hc hF ε hε => ?_⟩
  obtain ⟨-, hcl, w, hw, hval⟩ := (vanishingCuspClass_of_in₃_atEveryPrime h X A M z c t y U1 hn hz hc).2 α H hF
  have hsur : Function.Surjective π := fun a => by
    obtain ⟨v, hv, rfl⟩ := CU.exists_mem_ab_eq₅_atEveryPrime M a
    exact ⟨_, (hπ v hv).symm⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (((h.h.cl X M z).2.2.2.2.2.2.1 _).2.1 w).mp hw
  have hsame := h.same X M M0.d M0.e M0.ab D T π z hM hπ
  refine (h.r4 X M M' z z' s _ w hcl (Submodule.subset_span ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩) ε hε).mono
    fun N ⟨v, hv, hv2⟩ => ⟨v, hv, fun i => ?_⟩
  · rw [hs]
    exact hol_comp_surjective z.β π hsur (h1 i)
  · rw [hs]
    exact (congrArg (fun T1 => ThetaConnection T1 w i) hsame).trans (h2 i)
  · rw [hs, ← h3]
    exact Finset.sum_congr rfl fun r _ => congrArg (fun a => w r * (es (z.β a) - 1)) (hπ _ (M.b r).2).symm
  · have h4 : ∀ a, s.φ (z.G.zp a) = z'.G.zp a := fun a => s.mapCompEmbedding _
    have h5 := congrArg s.φ (hval _ (CU.isHom_ab_apply₅_atEveryPrime M' i))
    simp only [map_sum, map_mul, h4] at h5
    rw [← h5, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun r _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul (hv2 r) ((z'.G.io_norm _).trans_le (norm_zc_le_one₂ (M'.ab (M'.b r) i)))
      (norm_nonneg _) hε.le |>.trans_eq (mul_one ε))
    rw [← norm_mul, sub_mul]
    rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_class_isPt_eta_eq_neg₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hf : M.IsFull) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime M.V) :
    ∃ (x : z.G.CC) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy fun δ => M.ab (q δ) := by
  have hV := M.ex.1
  let := gaussFieldAlgebraOverPadicAlgCl z.G
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V hV).2.1
  have hw := (h.span X A M z hz).1
  choose g' hg' using fun l => exists_Om_atEveryPrime h.h.gal h.h.om T hV (hw l)
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g' l, mem_M_of_Om₂_atEveryPrime h.h.gal h.h.om T hV (hw l) (hg' l)⟩
  let W := Submodule.span (Qb p) (Set.range g0)
  have : FiniteDimensional (Qb p) W := FiniteDimensional.span_of_finite _ (Set.finite_range g0)
  have hmem : ∀ a ∈ T.Frm M.V, ∃ b : W, ((b : T.M M.V) : T.KK) = a := fun a ha => by
    obtain ⟨c, rfl⟩ := exists_form_eq_sum_of_OmZ_atEveryPrime h.h h.span T z hf hz hg' ha
    refine ⟨⟨∑ j, c j • g0 j, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩, ?_⟩
    rw [IntermediateField.coe_sum]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  obtain ⟨a1, h3, a2, h4, hli⟩ := h2
  obtain ⟨b1, rfl⟩ := hmem a1 h3
  obtain ⟨b2, rfl⟩ := hmem a2 h4
  have hrk : 2 ≤ Module.finrank (Qb p) W := by
    have h5 : LinearIndependent (Qb p) ![b1, b2] := LinearIndependent.pair_iff.mpr fun s t h6 =>
      LinearIndependent.pair_iff.mp hli s t (congrArg (fun b : W => ((b : T.M M.V) : T.KK)) h6)
    simpa using h5.fintype_card_le_finrank
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank (Qb p) W = r + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  let b := Module.finBasisOfFinrankEq (Qb p) W hr
  have hfi : LinearIndependent (Qb p) (W.subtype ∘ b) := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  obtain ⟨-, hcard, -⟩ := (h.ff (T.M M.V)).2.1 z.G.CC _ _ g0 z.G.θ _ (algebraicIndependent_theta_over_algClosure z.G) hfi r.succ_pos (by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top])
  have h5 := (FunctionFieldAdelesRiemannRoch.le_sysDeg_and_rational_of_eq _ hfi (by omega)).1
  obtain ⟨φ, hφ⟩ := Set.nonempty_of_ncard_ne_zero (s := HyperplanePointSet (Qb p) g0 z.G.θ) (by omega)
  have hne : g' ≠ 0 := fun h0 => by
    have h6 : W = ⊥ := Submodule.span_eq_bot.mpr fun a ⟨l, hl⟩ => hl ▸ Subtype.ext (congrFun h0 l)
    rw [h6, finrank_bot] at hrk
    omega
  obtain ⟨B, U1, -, hB⟩ := h.gens X A T.toPre0AtEveryPrime M.V ∅ hV (by simp)
  obtain ⟨U2, hU2, -⟩ := (h.h.cl X M z).2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter hU2.1
  let : Algebra (T.M M.V) z.G.CC := (φ : T.M M.V →+* z.G.CC).toAlgebra
  let j : T.KK →ₐ[T.M M.V] z.G.CC := IsAlgClosed.lift
  have hj : ∀ a : T.M M.V, (j : T.KK →+* z.G.CC) a = φ a := fun a => j.commutes a
  obtain ⟨x, q, a1, a2, a3, -⟩ := h.c3 X A T M z g' B _ j hz hg' hne (gens_mono_subgroup_atEveryPrime _ hB hUo inf_le_left)
    (grp_of_le_of_isOpen_atEveryPrime z hU2 hUo inf_le_right) (fun s => (hj (algebraMap (Qb p) (T.M M.V) s)).trans (φ.commutes s))
    (Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (z.G.θ l * ·) (hj (g0 l))) hφ)
  exact ⟨x, j, q, a1, a2, a3⟩

theorem chain_rule_at_points_of_two_towers_atEveryPrime (h : InAtEveryPrime p) (T T' : Pre0AtEveryPrime A) {V : Subgroup X.F} {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC}
    {io' : T'.KK →+* G.CC} {q q' : G.De → X.F} (hP : IsPtAtEveryPrime T V G io q) (hP' : IsPtAtEveryPrime T' V G io' q')
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (Dx' : Derivation (Qb p) T'.KK T'.KK) (hDx' : Dx' T'.x = 1)
    {u : T.KK} {u' : T'.KK} (he : io u = io' u') :
    ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC), io T.x ∈ L ∧ io' T'.x ∈ L ∧ isLogDerivations (G.ext hL) D ∧ (∃ k, D k (io T.x) ≠ 0) ∧
      ∀ k, io (Dx u) * D k (io T.x) = io' (Dx' u') * D k (io' T'.x) := by
  classical
  obtain ⟨L, x0, F, hL, D, hsub, hD, -⟩ := h.finL n G {io T.x, io' T'.x} (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hP.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hP'.2.2.1)
  have hx : io T.x ∈ L := hsub _ (Finset.mem_insert_self _ _)
  have hx' : io' T'.x ∈ L := hsub _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨L', x1, F', hL', D', hLL', hsub', hD', -⟩ :=
    (((h.h.pnt X A T).2 n G io hP.1 hP.2.1).2 L x0 F hL D hx hD).2.1 {u}
  have huL : io u ∈ L' := hsub' u (Finset.mem_singleton_self u)
  have c1 := ((h.h.pnt X A T).2 n G io hP.1 hP.2.1).2 L' x1 F' hL' D' (hLL' hx) hD'
  have c2 := ((h.h.pnt X A T').2 n G io' hP'.1 hP'.2.1).2 L' x1 F' hL' D' (hLL' hx') hD'
  exact ⟨L', x1, F', hL', D', hLL' hx, hLL' hx', hD', c1.1, fun k => by
    rw [← c1.2.2.2 Dx hDx u huL k, ← c2.2.2.2 Dx' hDx' u' (he ▸ huL) k, he]⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Eg

end
