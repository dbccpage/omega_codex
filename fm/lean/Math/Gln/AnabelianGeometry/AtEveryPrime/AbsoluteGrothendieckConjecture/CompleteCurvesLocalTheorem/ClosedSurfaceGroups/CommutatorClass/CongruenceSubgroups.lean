import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.CommutatorClass.CongruenceSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72 AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem isHom_ab_component_atEveryPrime (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  exact hP.2.2.1 i

theorem exists_mem_ab_eq_of_lattice_atEveryPrime (a : M.B) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨-, -, act, -, -, U, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  exact hP.2.2.2.1 a

theorem ab_mul_eq_add₄_atEveryPrime {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w :=
  abelianCoords_mul (isHom_ab_component_atEveryPrime M) hv hw

theorem ab_inv_eq_neg₃_atEveryPrime {v : X.F} (hv : v ∈ M.V) : M.ab v⁻¹ = -M.ab v := by
  have := ab_mul_eq_add₄_atEveryPrime M hv (M.V.inv_mem hv)
  rw [mul_inv_cancel, abelianCoords_one (isHom_ab_component_atEveryPrime M)] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem commutator_mem_and_ab_eq_zero₄_atEveryPrime {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    a * b * a⁻¹ * b⁻¹ ∈ M.V ∧ M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  have h1 := M.V.mul_mem ha hb
  have h2 := M.V.mul_mem h1 (M.V.inv_mem ha)
  refine ⟨M.V.mul_mem h2 (M.V.inv_mem hb), ?_⟩
  rw [ab_mul_eq_add₄_atEveryPrime M h2 (M.V.inv_mem hb), ab_mul_eq_add₄_atEveryPrime M h1 (M.V.inv_mem ha), ab_mul_eq_add₄_atEveryPrime M ha hb, ab_inv_eq_neg₃_atEveryPrime M ha, ab_inv_eq_neg₃_atEveryPrime M hb]
  abel

def abCongruenceSubgroupAtEveryPrime (k : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i}
  one_mem' := ⟨M.V.one_mem, fun i => by rw [abelianCoords_one (isHom_ab_component_atEveryPrime M)]; simp⟩
  mul_mem' := fun {a b} ha hb => ⟨M.V.mul_mem ha.1 hb.1, fun i => by
    rw [ab_mul_eq_add₄_atEveryPrime M ha.1 hb.1]; exact dvd_add (ha.2 i) (hb.2 i)⟩
  inv_mem' := fun {a} ha => ⟨M.V.inv_mem ha.1, fun i => by
    rw [ab_inv_eq_neg₃_atEveryPrime M ha.1]; exact (ha.2 i).neg_right⟩

theorem continuous_ab_subtype_atEveryPrime : Continuous fun v : M.V => M.ab v :=
  continuous_pi fun i => (isHom_ab_component_atEveryPrime M i).1.domRestrict

theorem isOpen_of_isModPowerKernel₃_atEveryPrime {k : ℕ} {W : Subgroup X.F} (hW : M.IsModPowerKernel k W) : IsOpen (W : Set X.F) := by
  have h1 : IsOpen {v : M.V | ∀ i, PadicInt.toZModPow k (M.ab v i) = 0} := by
    have := (isLocallyConstant_pi_fin fun i => (isLocallyConstant_toZModPow₃ (p := p) k).comp_continuous
      ((continuous_apply i).comp (continuous_ab_subtype_atEveryPrime M))).isOpen_fiber 0
    convert this using 1
    ext v; simp [funext_iff]
  convert (isOpen_moduleSubgroup_atEveryPrime M).isOpenMap_subtype_val _ h1 using 1
  ext v
  have e : ∀ a : ℤ_[p], PadicInt.toZModPow k a = 0 ↔ (p : ℤ_[p]) ^ k ∣ a := fun a => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simp only [SetLike.mem_coe, hW v, Set.mem_image, e]
  exact ⟨fun h => ⟨⟨v, h.1⟩, h.2, rfl⟩, fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩⟩

theorem mem_and_ab_eq_of_tendsto_atEveryPrime {f : Filter ℕ} [f.NeBot] {g : ℕ → X.F} {G : X.F} {l : M.B} (hg : Tendsto g f (𝓝 G))
    (h1 : ∀ n, g n ∈ M.V) (h2 : ∀ j, ∀ᶠ n in f, Cong j (M.ab (g n)) l) : G ∈ M.V ∧ M.ab G = l := by
  have hG : G ∈ M.V := (Subgroup.isClosed_of_isOpen _ (isOpen_moduleSubgroup_atEveryPrime M)).mem_of_tendsto hg (Eventually.of_forall h1)
  refine ⟨hG, funext fun i => ?_⟩
  have h3 : Tendsto (fun n => (⟨g n, h1 n⟩ : M.V)) f (𝓝 ⟨G, hG⟩) := tendsto_subtype_rng.mpr hg
  have h4 := ((((continuous_apply i).comp (continuous_ab_subtype_atEveryPrime M)).sub (continuous_const (y := l i))).norm.tendsto _).comp h3
  refine PadicInt.ext_of_toZModPow.mp fun j => ?_
  rw [toZModPow_eq_iff_pow_dvd_sub₂, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  refine le_of_tendsto h4 ((h2 j).mono fun n hn => ?_)
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr (hn i))

theorem restrict_mem_weightSpace_atEveryPrime {V V' : Subgroup X.F} (hle : V' ≤ V) {n : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p X.ρ V n) :
    (fun v : V' => φ ⟨v, hle v.2⟩) ∈ HomsOfWeight₂ p X.ρ V' n := by
  obtain ⟨H, a1, a2, a3, a4⟩ := h
  have hc : Continuous fun v : V' => (⟨v, hle v.2⟩ : V) := continuous_subtype_val.subtype_mk _
  exact ⟨H, a1, a2, ⟨a3.1.comp hc,
    fun u v => a3.2 ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun σ hσ u h => a4 σ hσ ⟨u, hle u.2⟩ (hle h)⟩

theorem exists_closed_surface_presentation_atEveryPrime (hcu : ClosedSurfaceClasses.L0.CuspStatementAtEveryPrime p) : ∃ (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → M.V), ProPSurfaceGroupDuality.Pres p s := by
  obtain ⟨⟨g, n, α, β, y, h1, h2⟩, h⟩ := hcu X M
  exact ⟨g, _, pres_of_surfSys₂ (h g n α β y h1 h2).2.2.2.1⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
