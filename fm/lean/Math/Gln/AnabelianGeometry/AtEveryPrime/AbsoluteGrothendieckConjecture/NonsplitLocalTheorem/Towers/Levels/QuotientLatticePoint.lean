import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.QuotientLatticePoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.AlgebraicForms

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W80.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology AbsoluteGrothendieck.CrossedProductExtension.W72 AbsoluteGrothendieck.CrossedProductExtension.W72.Sex AbsoluteGrothendieck.CrossedProductExtension.W72.Th AbsoluteGrothendieck.CrossedProductExtension.W72.Eta AbsoluteGrothendieck.CrossedProductExtension.W72.Step
  AbsoluteGrothendieck.CrossedProductExtension.W72.Fox

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem exists_point_isAlgebraicFormOnOpen₃_atEveryPrime (hEx : GaussPointExistence₃AtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) {U : Subgroup (padicAbsGaloisGroup p)}
    (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (hK : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V, M.ab v = 0 → M.ab (A.ρ1 u v) = 0) :
    ∃ z1 : PtAtEveryPrime M, ∀ l, isAlgebraicFormOnOpenAtEveryPrime A M ⊤ (z1.c l) := by
  obtain ⟨MA, hV, hF⟩ := (hEx.2.2.2 X).1 M.V M.ex.1
  obtain ⟨-, ⟨z0⟩, -, hπ, hsp⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨π, hπ⟩ := hπ MA hV.le hF
  obtain ⟨-, -, hz, -, hspA⟩ := (hEx.2.2.2 X).2.2 MA
  obtain ⟨zA, UA, hUA, hA⟩ := hz A hF
  have hon := lattice_map_surjective_of_level_eq_atEveryPrime hV hπ
  have hform : ∀ (t : Fin (MA.d + 1) → ℂ_[p]) a, form (∑ j, t j • zA.c j) a = ∑ j, t j * form (zA.c j) a :=
    fun t a => by simp only [form_sum_left₂, form_smul_left₂]
  let T : Submodule ℂ_[p] (Fin (MA.d + 1) → ℂ_[p]) :=
    { carrier := {t | ∀ v ∈ MA.V, M.ab v = 0 → ∑ j, t j * form (zA.c j) (MA.ab v) = 0}
      add_mem' := fun {a b} ha hb v hv h0 => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha v hv h0, hb v hv h0, add_zero]
      zero_mem' := fun v _ _ => by simp
      smul_mem' := fun c a ha v hv h0 => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha v hv h0, mul_zero] }
  obtain ⟨r, b, hb, hbT, hbf⟩ := commutingProductMultilinear_fix (U ⊓ UA ⊓ A.G1) T (by
    intro g hg t ht v hv h0
    obtain ⟨⟨g1, g2⟩, g3⟩ := (U ⊓ UA ⊓ A.G1).inv_mem hg
    have e1 := ht _ (hA ⟨g⁻¹, g3⟩ g2 v hv).1 (hK ⟨g⁻¹, g3⟩ g1 v (hV ▸ hv) h0)
    simp only [(hA ⟨g⁻¹, g3⟩ g2 v hv).2] at e1
    have e2 : chi p g⁻¹ * ∑ j, t j * g⁻¹ • form (zA.c j) (MA.ab v) = 0 := by
      rw [← e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 := (mul_eq_zero.mp e2).resolve_left ((padicCyclotomicChar g⁻¹).isUnit.map (GaussFieldAbelConverse.zc p)).ne_zero
    have e4 := galois_smul_sum_mul₂ g t fun j => g⁻¹ • form (zA.c j) (MA.ab v)
    rw [e3] at e4
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (e4.symm.trans (smul_zero g))
    exact congrArg (fun x => g • t j * x) (smul_inv_smul g _).symm)
  have hbm : ∀ k, b k ∈ T := fun k => hbT ▸ Submodule.subset_span ⟨k, rfl⟩
  choose c hc using fun k => exists_formPullback_eq_of_ker π hon (∑ j, b k j • zA.c j) (fun a ha => by
    obtain ⟨v, hv, rfl⟩ := (isHom_and_surjective_abelianisation_atEveryPrime MA).2 a
    rw [hform]
    exact hbm k v hv ((hπ v hv).trans ha))
  have hPr : ∀ k, isAlgebraicFormOnOpenAtEveryPrime A M ⊤ (c k) := fun k => by
    refine ⟨U ⊓ UA, hU.inter hUA, le_top, fun u hu v hv => ?_⟩
    have hv' : v ∈ MA.V := hV ▸ hv
    rw [hπ _ (hA u hu.2 v hv').1, hπ v hv', ← formPullback_form, ← formPullback_form, hc, hform, hform, galois_smul_sum_mul₂,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hA u hu.2 v hv').2]
    have e : (u : padicAbsGaloisGroup p) • b k j = b k j := hbf u ⟨hu, u.2⟩ k j
    rw [e]
    ring
  have hL : ∀ k, formPullbackLin π (c k) = Fintype.linearCombination ℂ_[p] zA.c (b k) := fun k => hc k
  have hli : LinearIndependent ℂ_[p] c := by
    refine LinearIndependent.of_comp (formPullbackLin π) ?_
    rw [show (formPullbackLin π) ∘ c = Fintype.linearCombination ℂ_[p] zA.c ∘ b from funext hL]
    exact hb.map' _ (LinearMap.ker_eq_bot.mpr zA.c_ind.fintypeLinearCombination_injective)
  have hspan : Submodule.span ℂ_[p] (Set.range c) = Submodule.span ℂ_[p] (Set.range z0.c) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      exact (hsp z0).1 _ (weight_one_of_isAlgebraicFormOnOpen₇_atEveryPrime _ (hPr k))
    · rintro _ ⟨l, rfl⟩
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
        ((hspA zA).1 _ (formPullback_weight_one_atEveryPrime hV.le hπ (z0.c_wt l)))
      have h1 : t ∈ T := fun v hv h0 => by
        rw [← hform, ht, formPullback_form, ← hπ v hv, h0]
        simp [form]
      rw [← hbT] at h1
      obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h1
      refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨s, formPullbackLin_injective_of_surjective π hon ?_⟩
      rw [map_sum]
      simp only [map_smul, hL]
      refine Eq.trans ?_ ht
      refine Eq.trans ?_ (Fintype.linearCombination_apply ℂ_[p] zA.c t)
      rw [← hs, map_sum]
      simp only [map_smul]
  have hr : r = M.d + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, finrank_span_eq_card z0.c_ind] at h1
    simpa using h1.symm
  subst hr
  exact ⟨⟨c, fun l => weight_one_of_isAlgebraicFormOnOpen₇_atEveryPrime _ (hPr l), hli, z0.G⟩, hPr⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W80.Mult

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W80.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology AbsoluteGrothendieck.CrossedProductExtension.W72 AbsoluteGrothendieck.CrossedProductExtension.W72.Sex AbsoluteGrothendieck.CrossedProductExtension.W72.Th AbsoluteGrothendieck.CrossedProductExtension.W72.Eta AbsoluteGrothendieck.CrossedProductExtension.W72.Step
  AbsoluteGrothendieck.CrossedProductExtension.W72.Fox

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p}

theorem mpr_mod_atEveryPrime (hEx : GaussPointExistence₃AtEveryPrime p) (M MA M1 : ModAtEveryPrime X) {k : ℕ} (hV : MA.IsModPowerKernel k M1.V) (hle : M1.V ≤ M.V)
    (h2 : ∀ v ∈ M1.V, ∃ a, (p : ℤ_[p]) ^ k • a = M.ab v) (h1 : ∀ a, ∃ v ∈ M1.V, M.ab v = (p : ℤ_[p]) ^ k • a) :
    ∃ ab0 D T, (∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab0 v = M.ab v) ∧ IsModAtEveryPrime X M1.V M.d M.e M1.R M1.b ab0 D T := by
  choose! ab0 h0 using h2
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  obtain ⟨-, -, actA, cA, upA, UA, hPA, -, hBA⟩ := MA.ex
  obtain ⟨D, T, hM⟩ := (hEx.2.2.2 X).2.1 M1.V M.d M.e M1.R M1.b (mpr_res act actA.G actA.G_open) ab0 c up M1.ex.1
    M1.ex.2.1 (mpr_div_atEveryPrime (mpr_pres_atEveryPrime hP _ _) hle (fun σ hσ => mpr_keeps_atEveryPrime hV hPA hBA.1.1 σ hσ.2) h0 h1)
    (mpr_HT hB.1 _ _)
  exact ⟨ab0, D, T, h0, hM⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W80.Mult

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W80.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology AbsoluteGrothendieck.CrossedProductExtension.W72 AbsoluteGrothendieck.CrossedProductExtension.W72.Sex AbsoluteGrothendieck.CrossedProductExtension.W72.Th AbsoluteGrothendieck.CrossedProductExtension.W72.Eta AbsoluteGrothendieck.CrossedProductExtension.W72.Step
  AbsoluteGrothendieck.CrossedProductExtension.W72.Fox

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_step_depth_zero_formPullback_atEveryPrime (hEx : GaussPointExistence₃AtEveryPrime p) (hE : EmbeddingStatement p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M')
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M'.V = M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) :
    ∃ (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'), s.k = 0 ∧ s.π = π ∧
      ∀ l, (∃ j, z'.c l = formPullback π (z.c j)) ∨ ∃ i, z'.c l = z1.c i := by
  have hVk : M.IsModPowerKernel 0 M'.V := fun v => by simp [hV]
  obtain ⟨c, ι, h1, h2, h3⟩ := commutingProductMultilinear_ext _ (linearIndependent_formPullback₄_atEveryPrime hVk hπ z) z1.c z1.c_ind fun j =>
    (((hEx.2.2.2 X).2.2 M').2.2.2.2 z1).1 _ (formPullback_weight_one_atEveryPrime hV.le hπ (z.c_wt j))
  obtain ⟨φ, a1, a2, a3⟩ := exists_gaussField_isometric_embedding hE z.G z1.G ι
  have hw : ∀ l, M'.FormHasWeight 1 (c l) := fun l => by
    rcases h3 l with ⟨j, e⟩ | ⟨i, e⟩
    · rw [e]; exact formPullback_weight_one_atEveryPrime hV.le hπ (z.c_wt j)
    · rw [e]; exact z1.c_wt i
  exact ⟨⟨c, hw, h2, z1.G⟩, ⟨0, hVk, π, hπ, ι, fun j a => by
    show form (c (ι j)) a = _
    rw [h1, formPullback_form], φ, a1, a2, a3⟩, rfl, rfl, h3⟩

theorem step0_main_atEveryPrime (p : ℕ) [Fact p.Prime] : BStep0AtEveryPrime p := by
  intro hEx hE X M M' z π hV hπ
  refine ⟨?_, fun A hz ⟨U, hU, hK⟩ => ?_⟩
  · obtain ⟨z1⟩ := ((hEx.2.2.2 X).2.2 M').2.1
    obtain ⟨z', s, h1, h2, -⟩ := exists_step_depth_zero_formPullback_atEveryPrime hEx hE z z1 π hV hπ
    exact ⟨z', s, h1, h2⟩
  obtain ⟨z1, hz1⟩ := exists_point_isAlgebraicFormOnOpen₃_atEveryPrime hEx A M' hU hK
  obtain ⟨z', s, h1, h2, h3⟩ := exists_step_depth_zero_formPullback_atEveryPrime hEx hE z z1 π hV hπ
  obtain ⟨U1, hU1, hA⟩ := id hz
  have hm : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V :=
    fun u hu v hv => hV ▸ (hA u hu v (hV ▸ hv)).1
  have hVk : M.IsModPowerKernel 0 M'.V := fun v => by simp [hV]
  obtain ⟨U2, a1, a2, a3⟩ := exists_common_open_subgroup_form_equivariant₂_atEveryPrime (A := A) hU1 z'.c fun l => by
    rcases h3 l with ⟨j, e⟩ | ⟨i, e⟩
    · rw [e]; exact isAlgebraicFormOnOpen_formPullback_coord_atEveryPrime A hVk hπ z hz hU1 hm j
    · obtain ⟨W, b1, -, b2⟩ := hz1 i
      rw [e]
      exact ⟨W ⊓ U1, b1.inter hU1, inf_le_right, fun u hu => b2 u hu.1⟩
  exact ⟨z', s, h1, h2, U2, a1, fun u hu v hv => ⟨hm u (a2 hu) v hv, a3 u hu v hv⟩⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W80.Mult

end
