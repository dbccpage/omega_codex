import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ProfiniteExtensionGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
theorem goodReduction_QE_holds : GroupOfModelExists := by
  intro p _ X Q _ _ _ _ _ _ T t B ht hB hl
  have := isAlgebraic_adjoin_simple_of_transcendental ht
  have : IsAlgClosure ℚ_[p]⟮t⟯ X.Ω := ⟨inferInstance, this⟩
  let F := adjoin ℚ_[p]⟮t⟯ (B : Set T.KK)
  have aM : ∀ z ∈ fx X.Ω T.af ⊤, z ∈ algebraicClosure F T.KK := fun z hz => by
    rw [← hB] at hz
    induction hz using adjoin_induction with
    | mem x h => exact (algebraicClosure F T.KK).algebraMap_mem ⟨x, subset_adjoin _ _ h⟩
    | algebraMap x => exact mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) x).algebraMap.tower_top F)
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  have : Algebra.IsAlgebraic F T.KK := by
    have := tower_isGalois_fixedField_top T
    exact isAlgebraic_of_mem_algebraicClosure (fx X.Ω T.af ⊤) fun z => aM z z.2
  obtain ⟨E, _, _, _, _, _, _, Φ, hi, ho, hΦ⟩ := exists_profinite_galoisGroup_ringAut F T.KK
  have hm : ∀ τ : RingAut T.KK, (∃ e, Φ e = τ) ↔ (∀ c : ℚ_[p]⟮t⟯, τ (algebraMap X.Ω _ c) = algebraMap X.Ω _ c) ∧ ∀ z ∈ B, τ z = z := fun τ => by
    rw [hΦ]
    refine ⟨fun h => ⟨fun c => h (algebraMap _ F c), fun z hz => h ⟨z, subset_adjoin _ _ hz⟩⟩, fun h ⟨c, hc⟩ => ?_⟩
    show τ c = c
    induction hc using adjoin_induction with
    | mem x k => exact h.2 x k
    | algebraMap x => exact h.1 x
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  have h1 := fun e => (hm (Φ e)).1 ⟨e, rfl⟩
  have ai := (algebraMap X.Ω T.KK).injective
  have : ∀ e, ∃ s : X.Au, ∀ c, Φ e (algebraMap X.Ω _ c) = algebraMap X.Ω _ (s c) := fun e =>
    ⟨((AlgEquiv.ofRingEquiv (R := ℚ_[p]⟮t⟯) (f := Φ e) (h1 e).1).restrictNormal X.Ω).restrictScalars _, fun c =>
      (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (R := ℚ_[p]⟮t⟯) (f := Φ e) (h1 e).1) X.Ω c).symm⟩
  choose π0 hπ using this
  let π : E →* X.Au := MonoidHom.mk' π0 fun a b => AlgEquiv.ext fun c => ai (by rw [AlgEquiv.mul_apply, ← hπ, ← hπ, ← hπ, map_mul, RingAut.mul_apply])
  have kM : ∀ e, ∀ z ∈ fx X.Ω T.af ⊤, Φ e z ∈ fx X.Ω T.af ⊤ := fun e z hz => by
    rw [← hB] at hz ⊢
    induction hz using adjoin_induction with
    | mem x h => rw [(h1 e).2 x h]; exact subset_adjoin _ _ h
    | algebraMap x => rw [hπ]; exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | inv _ _ a => rw [map_inv₀]; exact inv_mem a
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  choose κ0 hκ using fun e => exists_mulAut_of_preserves_fixedField T.inj T.lin.2 (Φ e) fun z => by
    rw [← tower_mem_fixedField_top_iff, ← tower_mem_fixedField_top_iff]
    exact ⟨fun h => by simpa [← RingAut.mul_apply, ← map_mul] using kM e⁻¹ _ h, kM e z⟩
  have hκ' : ∀ e d, T.af (κ0 e d) = Φ e * T.af d * (Φ e)⁻¹ := fun e d => by
    rw [eq_mul_inv_iff_mul_eq]; exact RingEquiv.ext fun z => (hκ e d z).symm
  let κ : E →* MulAut Q := MonoidHom.mk' κ0 fun a b => MulEquiv.ext fun d => T.inj (by
    rw [MulAut.mul_apply, hκ', hκ', hκ', map_mul]; group)
  choose j0 hj using fun q => (hm (T.af q)).2 ⟨fun c => T.lin.1 q _, fun z hz => (tower_mem_fixedField_top_iff T z).1 (hB ▸ subset_adjoin _ _ hz) q⟩
  let j : Q →* E := MonoidHom.mk' j0 fun a b => hi (by rw [map_mul, hj, hj, hj, map_mul])
  have πj : ∀ q, π (j q) = 1 := fun q => AlgEquiv.ext fun c => ai ((hπ _ c).symm.trans (by rw [show Φ (j q) = _ from hj q]; exact T.lin.1 q c))
  refine ⟨E, _, _, ‹_›, ‹_›, ‹_›, j, κ, π, continuous_of_isLocallyConstant_action hi ho j0 fun z => by simpa only [hj] using isLocallyConstant_orbit_map₂ T.lin.2 z, fun a b h => T.inj (by rw [← hj, ← hj]; exact congrArg Φ h), fun e q => hi (by
      rw [map_mul, map_mul, map_inv]
      show Φ (j0 (κ0 e q)) = Φ e * Φ (j0 q) * _
      rw [hj, hj, hκ']), fun z => show IsOpen {e | π0 e z = z} by simpa only [hπ, ai.eq_iff] using ho (algebraMap _ _ z), le_antisymm (fun e he => ?_) ?_, le_antisymm ?_ fun s hs => ?_, fun e => ⟨_, hπ e, hκ e, (h1 e).2⟩⟩
  · obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (Φ e) fun z hz => by
      rw [← tower_mem_fixedField_iff, ← hB] at hz
      induction hz using adjoin_induction with
      | mem x k => exact (h1 e).2 x k
      | algebraMap x => rw [hπ, show π0 e = 1 from he]; rfl
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b]
    exact ⟨d, hi ((hj d).trans hd)⟩
  · rintro _ ⟨q, rfl⟩
    exact πj q
  · rintro _ ⟨e, rfl⟩
    refine mem_Fx_iff_forall_apply_eq.2 fun x hx => ai ?_
    rw [show x = t from hx]
    exact (hπ e t).symm.trans ((h1 e).1 ⟨t, mem_adjoin_simple_self _ _⟩)
  · obtain ⟨τ, -, h2, -, h3⟩ := hl s hs
    obtain ⟨e, rfl⟩ := (hm τ).2 ⟨fun ⟨c, hc⟩ => by
      rw [h2]
      congr 1
      show s c = c
      induction hc using adjoin_induction with
      | mem x k => exact mem_Fx_iff_forall_apply_eq.1 hs x k
      | algebraMap x => exact s.commutes x
      | add _ _ _ _ a b => rw [map_add, a, b]
      | inv _ _ a => rw [map_inv₀, a]
      | mul _ _ _ _ a b => rw [map_mul, a, b], h3⟩
    exact ⟨e, AlgEquiv.ext fun c => ai ((hπ e c).symm.trans (h2 c))⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
