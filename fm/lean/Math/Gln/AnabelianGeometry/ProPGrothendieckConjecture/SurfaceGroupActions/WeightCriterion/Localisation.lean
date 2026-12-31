import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem kappa_j_eq_mulAut_conj {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (q : Y.Q) : Z.κ (Z.j q) = MulAut.conj q := by
  ext u
  apply Z.con.2.1
  rw [(Z.inn _ _).1]; simp
theorem mem_de_iff_smul_eq {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z) (V : W.X.ValuationRings) (e : Z.E) : e ∈ W.De V ↔ W.π e • V = V := Iff.rfl
theorem isLocallyConstant_pi_apply {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z) (z : W.X.Ω) : IsLocallyConstant fun e => W.π e z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun a => e⁻¹ * a) ⁻¹' {e | W.π e z = z}, (W.con z).preimage (by fun_prop), by simp, fun a ha => ?_⟩
  have : W.π e (W.π (e⁻¹ * a) z) = W.π e z := congrArg _ ha
  rwa [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at this
theorem decompositionLocalConj_of_ev : PlaceValuesAndConjugacy → DecompositionLocalConj := by
  intro ev p _ Y Z W V hV
  have pl := ((W.plc V).1.1 hV).1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun e => ?_⟩
  · have : (W.De V : Set Z.E) = ⋂ z, (fun e => W.π e z) ⁻¹' {y | y ∈ V ↔ z ∈ V} := by
      ext e
      simp only [SetLike.mem_coe, mem_de_iff_smul_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h z
        conv_lhs => rw [← h]
        exact bas_smul_mem
      · intro h
        ext y
        obtain ⟨z, rfl⟩ := (W.π e).surjective y
        rw [bas_smul_mem, h]
    rw [this]
    exact isClosed_iInter fun z => ⟨isLocallyConstant_pi_apply W z _ᶜ⟩
  · intro e he
    rw [← W.rng.2.1] at he
    rw [mem_de_iff_smul_eq, MonoidHom.mem_ker.1 he, one_smul]
  · obtain ⟨U, hU⟩ := ((ev p W.X Y.odd).1 V pl).2.2.2 W.S W.fin.1
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun σ hσ => ?_) U.isOpen
    obtain ⟨s, hs, h1, h2⟩ := hU σ hσ
    rw [← W.rng.1] at hs
    obtain ⟨e, rfl⟩ := hs
    exact ⟨e, h1, by rw [W.rng.2.2]; exact h2⟩
  · intro e he h1
    have h2 : W.π e ∈ W.X.PointwiseFixingSubgroup (W.S ∪ W.X.ConstantField₃) := by
      rw [Fx_union_eq_inf]
      refine ⟨W.rng.1 ▸ ⟨e, rfl⟩, res_eq_one_iff_mem_Fx_Cs.1 ?_⟩
      rw [W.rng.2.2] at h1; exact h1
    obtain ⟨e', h3, h4⟩ := W.unr V hV _ h2 he
    have h5 : e * e'⁻¹ ∈ W.π.ker := by simp [MonoidHom.mem_ker, h3]
    rw [W.rng.2.1] at h5
    obtain ⟨q, hq⟩ := h5
    refine ⟨q, ?_⟩
    rw [← kappa_j_eq_mulAut_conj Z, hq]; simp [h4]
  · ext a
    rw [Subgroup.mem_map_equiv, mem_de_iff_smul_eq, mem_de_iff_smul_eq]
    simp only [MulAut.conj_symm_apply, map_mul, map_inv, mul_smul, inv_smul_eq_iff]
end ProPGrothendieck.SurfaceActionWeightCriterion
