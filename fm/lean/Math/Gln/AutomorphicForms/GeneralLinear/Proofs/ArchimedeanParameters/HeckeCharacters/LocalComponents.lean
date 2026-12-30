import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.HeckeCharacters.DeterminantAtPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanDeterminantCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.CharacterExtension₂ (ui)

section
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι]

theorem infinite_proj_infinite_embedding (x : EE k) : pinf (infiniteInclusion x) = x := by
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x

theorem infinite_component_det_place_embedding (A : UniformInfinitePlaces k ℂ ι) (i j : ι) (t : GL (Fin 1) ℂ) :
    A.E (pinf ((GeneralLinearGroup.det (jA A i t : G k 1) : (Ad k)ˣ) : Ad k)) j = 1 + Pi.single (M := fun _ => ℂ) i ((dt t : ℂˣ).val - 1) j := by
  rw [det_place_embedding_complex, map_add, map_one, infinite_proj_infinite_embedding, map_add, map_one]
  have : A.E (A.s i ((dt t : ℂˣ).val - 1)) = Pi.single i ((dt t : ℂˣ).val - 1) := A.E.apply_symm_apply _
  rw [this]; rfl

theorem finite_component_det_place_embedding (A : UniformInfinitePlaces k ℂ ι) (i : ι) (t : GL (Fin 1) ℂ) (v : Pl k) :
    pv v ((GeneralLinearGroup.det (jA A i t : G k 1) : (Ad k)ˣ) : Ad k) = 1 := by
  rw [det_place_embedding_complex, map_add, map_one]
  have : pv v (infiniteInclusion (A.s i ((dt t : ℂˣ).val - 1))) = 0 := rfl
  rw [this, add_zero]

theorem om_det_jA_eq_ch (A : UniformInfinitePlaces k ℂ ι) (l : ι → ℤ) (i : ι) (t : GL (Fin 1) ℂ) :
    om A l (ui (GeneralLinearGroup.det (jA A i t : G k 1))) = ArchimedeanWhittaker.ch ((l i, 0) : CharacterEntry) (dt t) := by
  rw [om_eq_prod_character, Finset.prod_eq_single i]
  · congr 1
    apply Units.ext
    rw [val_place_projection]
    show A.E (pinf _) i = _
    rw [infinite_component_det_place_embedding]; simp
  · intro j _ hj
    have : pr A j (ui (GeneralLinearGroup.det (jA A i t : G k 1))) = 1 := by
      apply Units.ext
      rw [val_place_projection]
      show A.E (pinf _) j = _
      rw [infinite_component_det_place_embedding, Pi.single_eq_of_ne hj]; simp
    rw [this, ch0_one]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem ev_of {P : Pl k → Prop} (S : Finset (Pl k)) (h : ∀ v ∉ S, P v) : ∀ᶠ v in cofinite, P v := by
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hn
  exact hv (h v hn)
end

theorem main : RankOneArchimedeanLists → WhittakerExponentBound.CMFieldQuadraticOverTotallyReal → ConverseTheoremPreliminaries.St_unit → ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.UnitaryCharacterExtension₂ → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → ExistsCMCharacterOfWeights := by
  intro hil hcK hun hB hX hchf K _ _ _ _ _ A' μ' l hμ'
  obtain ⟨k, _, _, _, _, h2⟩ := hcK K
  obtain ⟨T, hT⟩ := hun k K h2
  obtain ⟨χ, κ, hIC, hAt, hκ⟩ := GeneralLinearForms.Proofs₂.CharacterExtension.ext_char hB hX T (om A' l) (norm_om_eq_one A' l) (continuous_om₃ A' l) (by
    intro y hy1 hy2
    obtain ⟨y0, hy0⟩ := hT y hy1 hy2
    rw [om_eq_prod_character]
    refine Finset.prod_eq_one fun i _ => ?_
    let φ : K →+* ℂ := ((Pi.evalRingHom (fun _ : InfinitePlace K => ℂ) i).comp A'.E.toRingHom).comp (mixedEmbedding K)
    refine ch0_sq _ _ (φ (algebraMap k K y0)) ?_ ?_
    · have := IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k K))
      exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 this) y0
    · show φ (y : K) = _
      rw [hy0, map_pow])
  let f : Form K := ⟨1, one_pos, fun g => χ (GeneralLinearGroup.det g), (hchf K χ hIC).1⟩
  have hS : ∀ v ∉ T, Sat v f.φ {κ v} := fun v hv => (hchf K χ hIC).2 v _ (hκ v hv).1
  refine ⟨f, rfl, ev_of T fun v hv => ⟨_, hS v hv⟩, ev_of T fun v hv => ⟨_, hS v hv, fun z hz => by
    rw [Multiset.mem_singleton.1 hz]; exact (hκ v hv).2⟩, ?_⟩
  refine hil K ℂ (InfinitePlace K) A' μ' f (fun w => (l w, 0)) hμ' rfl fun i t g => ?_
  show χ (GeneralLinearGroup.det (g * jA A' i t)) = _ * χ (GeneralLinearGroup.det g)
  rw [map_mul, map_mul, hAt _ (finite_component_det_place_embedding A' i t), om_det_jA_eq_ch, mul_comm]

end GeneralLinearForms.Proofs₂.ArchimedeanDeterminantCharacter
