import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.GradedMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.LatticeForms

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res ConvergesOnOpenPolydisc₂)
noncomputable section

theorem exists_linearIndependent_extension_embedding {K W : Type} [Field K] [AddCommGroup W] [Module K W] {m k : ℕ} (c1 : Fin m → W) (u : Fin k → W)
    (h1 : LinearIndependent K c1) (hu : LinearIndependent K u) (hs : ∀ j, u j ∈ Submodule.span K (Set.range c1)) :
    ∃ (c : Fin m → W) (ι : Fin k ↪ Fin m), (∀ j, c (ι j) = u j) ∧ LinearIndependent K c ∧
      ∀ l, c l ∈ Set.range u ∪ Set.range c1 := by
  classical
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_linearIndepOn_id_extension hu.linearIndepOn_id
    (Set.subset_union_left (t := Set.range c1))
  have hf : b.Finite := ((Set.finite_range u).union (Set.finite_range c1)).subset b1
  have := hf.fintype
  have e : Submodule.span K b = Submodule.span K (Set.range c1) :=
    le_antisymm (Submodule.span_le.2 fun x hx => (b1 hx).elim (fun ⟨j, e⟩ => e ▸ hs j) fun h => Submodule.subset_span h)
      (Submodule.span_le.2 fun x hx => b3 (Or.inr hx))
  have hc : Fintype.card b = m := by
    have a1 := finrank_span_eq_card (R := K) (b := (Subtype.val : b → W)) b4
    rw [Subtype.range_coe, e, finrank_span_eq_card h1, Fintype.card_fin] at a1
    exact a1.symm
  let q := Fintype.equivFinOfCardEq hc
  refine ⟨fun l => (q.symm l : W), ⟨fun j => q ⟨u j, b2 ⟨j, rfl⟩⟩, fun j j' h =>
    hu.injective (congrArg Subtype.val (q.injective h))⟩, fun j => ?_,
    LinearIndependent.comp (v := (Subtype.val : b → W)) b4 _ q.symm.injective, fun l => b1 (q.symm l).2⟩
  exact congrArg Subtype.val (q.symm_apply_apply _)

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X}

theorem linearIndependent_formPullback {k : ℕ} {π : M'.B →ₗ[ℤ_[p]] M.B} (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (z : Pt M) : LinearIndependent ℂ_[p] fun j => formPullback π (z.c j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∑ j, g j • z.c j = 0 := by
    apply form_ext₂
    intro b
    rw [form_zero_left₂]
    obtain ⟨-, -, act0, -, -, -, hP0, -⟩ := M.ex
    obtain ⟨v, hv, rfl⟩ := hP0.2.2.2.1 b
    have hw : v ^ (p ^ k) ∈ M'.V := by
      rw [hVk]
      refine ⟨M.V.pow_mem hv _, fun i => ?_⟩
      rw [eucl_ab_pow M hv, Pi.smul_apply, smul_eq_mul]
      push_cast
      exact dvd_mul_right _ _
    have e1 : form (∑ j, g j • z.c j) (π (M'.ab (v ^ (p ^ k)))) = 0 := by
      have : formPullback π (∑ j, g j • z.c j) = ∑ j, g j • formPullback π (z.c j) := by
        change (formPullbackLin π) _ = ∑ j, g j • (formPullbackLin π) (z.c j)
        rw [map_sum]
        simp only [map_smul]
      rw [← formPullback_form, this, hg, form_zero_left₂]
    rw [← hπ _ hw, eucl_ab_pow M hv, form_smul_right₂] at e1
    have hne : GaussFieldAbelConverse.zc p ((p ^ k : ℕ) : ℤ_[p]) ≠ 0 := by
      rw [map_natCast]
      exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
    exact (mul_eq_zero.mp e1).resolve_left hne
  exact Fintype.linearIndependent_iff.mp z.c_ind g hc

theorem restrict_mem_Hw {V V' : Subgroup X.F} (hle : V' ≤ V) {n : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p X.ρ V n) :
    (fun v : V' => φ ⟨v, hle v.2⟩) ∈ HomsOfWeight₂ p X.ρ V' n := by
  obtain ⟨H, a1, a2, a3, a4⟩ := h
  have hc : Continuous fun v : V' => (⟨v, hle v.2⟩ : V) := continuous_subtype_val.subtype_mk _
  exact ⟨H, a1, a2, ⟨a3.1.comp hc,
    fun u v => a3.2 ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun σ hσ u h => a4 σ hσ ⟨u, hle u.2⟩ (hle h)⟩

theorem wt_one_formPullback {π : M'.B →ₗ[ℤ_[p]] M.B} (hle : M'.V ≤ M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (z : Pt M) (j : Fin (M.d + 1)) : M'.MarkedFormHasWeight₂ 1 (formPullback π (z.c j)) := by
  have he : (fun v : M'.V => form (formPullback π (z.c j)) (M'.ab v)) =
      fun v : M'.V => form (z.c j) (M.ab v) := funext fun v => by rw [formPullback_form, hπ v v.2]
  unfold Mod.MarkedFormHasWeight₂
  rw [he]
  exact restrict_mem_Hw hle (φ := fun v : M.V => form (z.c j) (M.ab v)) (z.c_wt j)

theorem exists_step_of_isModPowerKernel (hEx : MarkedGroupDataExist₂ p) {k : ℕ} {π : M'.B →ₗ[ℤ_[p]] M.B} (hVk : M.IsModPowerKernel k M'.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (z : Pt M) :
    ∃ (z' : Pt M') (s : Step z z'), s.k = k ∧ s.π = π := by
  have hle : M'.V ≤ M.V := fun v hv => ((hVk v).1 hv).1
  obtain ⟨-, ⟨z1⟩, -, -, hs⟩ := (hEx.2.2.2 X).2.2 M'
  have hw := wt_one_formPullback hle hπ z
  obtain ⟨c, ι, c1, c2, c3⟩ := exists_linearIndependent_extension_embedding z1.c _ z1.c_ind (linearIndependent_formPullback hVk hπ z) fun j => (hs z1).1 _ (hw j)
  obtain ⟨φ, f1, f2, f3⟩ := W72.U.exists_gaussField_embedding_of_injection (gaussFieldIsometricEmbeddings_holds₂ p) z.G z1.G ι
  have c4 : ∀ l, M'.MarkedFormHasWeight₂ 1 (c l) := fun l => by
    rcases c3 l with ⟨j, e⟩ | ⟨j, e⟩
    · rw [← e]; exact hw j
    · rw [← e]; exact z1.c_wt j
  have c5 : ∀ j a, form (c (ι j)) a = form (z.c j) (π a) := fun j a => by rw [c1, formPullback_form]
  let z' : Pt M' := ⟨c, c4, c2, z1.G⟩
  let s : Step z z' :=
    { k := k, hV := hVk, π := π, hπ := hπ, ι := ι, hc := c5, φ := φ, φ_norm := f1, mapCompEmbedding := f2, φ_θ := f3 }
  exact ⟨z', s, rfl, rfl⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
