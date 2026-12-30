import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Unramified
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem towerGroupStatement_of_geometricTowerGroupStatement_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → GeometricTowerGroupStatementAtEveryPrime → CyclotomicTowerTraceAlmostSurjectiveAtEveryPrime → TowerGroupStatementAtEveryPrime := by
  intro ev _ ga gba p _ X hp c w hw I S M hI hS hM
  have hIG : I ≤ c.G := fun s hs => tower_H_le_G c ((hI s).1 hs).1
  have hm : 1 < NNReal.sqrt M := by rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hM
  obtain ⟨x, hx, wx⟩ := ga p X hp c w hw (I ⊓ X.res.ker) S _ (fun s => by
    rw [Subgroup.mem_inf, hI, MonoidHom.mem_ker, res_eq_one_iff_mem_Fx_Cs, Hg_eq_H_inf_Fx_Cs, Subgroup.mem_inf, and_right_comm]) hS hm
  have hf := hS.1.insert x
  have := finiteIndex_Fx_subgroupOf_atEveryPrime ev hp c.tr hIG hf
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp c.tr (mem_adjoin_simple_self ℚ_[p] (c.τ 0))
  let P : X.Ω → X.Ω → Prop := fun a b => (a ∈ Set.range c.τ ∪ Set.range (X.c ∘ X.ζ) → b = a) ∧ (w a ≤ 1 → w (b - a) < 1)
  have hP : ∀ s, s ∈ I ↔ ∀ a, P a (s a) := fun s => by rw [hI, AnnulusChart.H, mem_pointwiseFixer_iff, ← forall_and]
  obtain ⟨T, hT⟩ := exists_finset_fixing_algEquiv_approx (F := ℚ_[p]⟮c.τ 0⟯) P X.c hf
  obtain ⟨y, hy, ny⟩ := gba p hp (I.map X.res) ((I ⊓ X.PointwiseFixingSubgroup (insert x S)).map X.res)
    ⟨fixingSubgroup _ (T : Set (Qb p)), by convert isOpen_setOf_fixes_of_finite (F := ℚ_[p]) T.finite_toSet using 1; exact Set.ext fun s => _root_.mem_fixingSubgroup_iff _⟩ (NNReal.sqrt M) (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨mem_padicInertiaSubgroup_of_norm_sub_lt_one fun a ha => ?_, ((mem_H_iff_fixes_tau_and_chi_eq_one c).1 ((hI s).1 hs).1).2⟩
      have := ((hI s).1 hs).2 (X.c a) (by rw [hw.1]; exact ha)
      rwa [← c_res_apply, ← map_sub, hw.1] at this) (by
      rintro _ ⟨⟨s, hs, rfl⟩, h⟩
      obtain ⟨s', e⟩ := (galEquivFixingSubgroup ℚ_[p]⟮c.τ 0⟯).surjective ⟨s, by rw [Fx_adjoin_eq]; exact hIG hs⟩
      have e' : ∀ a, s' a = s a := fun a => by rw [← galEquivFixingSubgroup_apply, e]
      obtain ⟨u, hu, h'⟩ := hT s' (by simpa only [e'] using (hP s).1 hs) fun a ha => by
        rw [e', ← c_res_apply]; exact congrArg _ ((_root_.mem_fixingSubgroup_iff _).1 h a ha)
      refine ⟨(galEquivFixingSubgroup _ u).1⁻¹ * s, ⟨I.mul_mem (I.inv_mem ((hP _).2 hu.1)) hs, mem_pointwiseFixer_iff.2 fun a ha => ?_⟩, ?_⟩
      · rw [AlgEquiv.mul_apply, ← e', h' a ha, ← galEquivFixingSubgroup_apply _ u, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      · rw [map_mul, map_inv, res_eq_one_iff_mem_Fx_Cs.2 (mem_Fx_Cs_iff.2 hu.2), inv_one, one_mul]) hm
  have h := traceOne_map_mul X.res X.c X.c.injective c_res_apply (N := X.PointwiseFixingSubgroup (insert x S)) (fun s => mem_Fx_insert_iff.trans and_comm) hx hy
  refine ⟨_, traceOne_relativeGroupTrace (inf_le_right.trans (pointwiseFixer_antitone (Set.subset_insert x S))) h, relativeGroupTrace_induction (fun z => w z ≤ M) (by simp) (fun a b => w.map_add_le) fun s hs => ?_⟩
  refine (valuation_apply_le_of_finite_inertia_orbit w I (fun s hs => ((hI s).1 hs).2) _ ((finite_orbit_Fx_singleton_atEveryPrime ev hp c.tr _).subset fun g ⟨s, hs, e⟩ => ⟨s, hIG hs, e⟩) s hs.1).trans ?_
  rw [map_mul, hw.1, ← NNReal.mul_self_sqrt M]
  exact mul_le_mul' ny wx

end ProPGrothendieck.SenTheoryCharts
