import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.DepthZeroSteps.BasisCompletion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicStableLattices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters

namespace AbsoluteGrothendieck.W80.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Sex AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step
  AbsoluteGrothendieck.W72.Fox
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_formPullback_eq_of_ker {h1 h2 : ℕ} (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) (hq : Function.Surjective q)
    (c : Fin h1 → ℂ_[p]) (hc : ∀ a, q a = 0 → form c a = 0) : ∃ c' : Fin h2 → ℂ_[p], formPullback q c' = c := by
  choose t ht using fun i : Fin h2 => hq (Pi.single i 1)
  refine ⟨fun i => form c (t i), form_ext₂ _ _ fun a => ?_⟩
  have e1 : q (a - ∑ i, q a i • t i) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul, ht]
    funext j
    simp [Pi.single_apply]
  have e2 := hc _ e1
  rw [et_form_sub, form_sum_right, sub_eq_zero] at e2
  rw [formPullback_form, e2]
  simp only [form_smul_right₂]
  rfl

theorem formPullbackLin_injective_of_surjective {h1 h2 : ℕ} (q : (Fin h1 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h2 → ℤ_[p])) (hq : Function.Surjective q) :
    Function.Injective (formPullbackLin q) := fun c c' h => form_ext₂ _ _ fun b => by
  obtain ⟨a, rfl⟩ := hq b
  rw [← formPullback_form, ← formPullback_form]
  exact congrArg (fun t => form t a) h

theorem galois_smul_sum_mul₂ (g : padicAbsGaloisGroup p) {n : ℕ} (s t : Fin n → ℂ_[p]) :
    g • ∑ j, s j * t j = ∑ j, g • s j * g • t j :=
  (map_sum (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] g) _ _).trans
    (Finset.sum_congr rfl fun j _ => smul_mul' g (s j) (t j))

variable {X : Ctx p} {M M' : Mod X}

theorem formPullback_weight_one {π : M'.B →ₗ[ℤ_[p]] M.B} (hle : M'.V ≤ M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    {c : Fin M.h → ℂ_[p]} (hc : M.FormHasWeight 1 c) : M'.FormHasWeight 1 (formPullback π c) := by
  have e : (fun v : M'.V => form (formPullback π c) (M'.ab v)) = fun v : M'.V => form c (M.ab v) :=
    funext fun v => by rw [formPullback_form, hπ v v.2]
  unfold Mod.FormHasWeight
  rw [e]
  exact th_res hle (φ := fun v : M.V => form c (M.ab v)) hc

theorem lattice_map_surjective_of_level_eq {π : M'.B →ₗ[ℤ_[p]] M.B} (hV : M'.V = M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) :
    Function.Surjective π := fun b => by
  obtain ⟨v, hv, rfl⟩ := (isHom_and_surjective_abelianisation M).2 b
  exact ⟨_, (hπ v (hV ▸ hv)).symm⟩

theorem exists_point_isAlgebraicFormOnOpen₂ (hEx : GenusZeroDataExist p) (A : Arith X) (M : Mod X) {U : Subgroup (padicAbsGaloisGroup p)}
    (hU : IsOpen (U : Set (padicAbsGaloisGroup p)))
    (hK : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V, M.ab v = 0 → M.ab (A.ρ1 u v) = 0) :
    ∃ z1 : Pt M, ∀ l, isAlgebraicFormOnOpen A M ⊤ (z1.c l) := by
  obtain ⟨MA, hV, hF⟩ := (hEx.2.2.2 X).1 M.V M.ex.1
  obtain ⟨-, ⟨z0⟩, -, hπ, hsp⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨π, hπ⟩ := hπ MA hV.le hF
  obtain ⟨-, -, hz, -, hspA⟩ := (hEx.2.2.2 X).2.2 MA
  obtain ⟨zA, UA, hUA, hA⟩ := hz A hF
  have hon := lattice_map_surjective_of_level_eq hV hπ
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
    obtain ⟨v, hv, rfl⟩ := (isHom_and_surjective_abelianisation MA).2 a
    rw [hform]
    exact hbm k v hv ((hπ v hv).trans ha))
  have hPr : ∀ k, isAlgebraicFormOnOpen A M ⊤ (c k) := fun k => by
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
      exact (hsp z0).1 _ (weight_one_of_isAlgebraicFormOnOpen₆ _ (hPr k))
    · rintro _ ⟨l, rfl⟩
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
        ((hspA zA).1 _ (formPullback_weight_one hV.le hπ (z0.c_wt l)))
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
  exact ⟨⟨c, fun l => weight_one_of_isAlgebraicFormOnOpen₆ _ (hPr l), hli, z0.G⟩, hPr⟩

end
end AbsoluteGrothendieck.W80.Mult
