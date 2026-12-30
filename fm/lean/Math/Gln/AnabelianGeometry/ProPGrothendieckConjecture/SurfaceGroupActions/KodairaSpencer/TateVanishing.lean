import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem eq_zero_of_smul_eq_cyclotomicChar_mul_via_tate (hp : p ≠ 2) (U : OpenSubgroup (padicAbsGaloisGroup p)) (c : ℂ_[p]) (h : ∀ σ ∈ U, σ • c = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) * c) : c = 0 := by
  by_contra n
  obtain ⟨G, o, -, k⟩ := CharacterOnH2FromWeights.inertiaStableLineFixed_holds p hp (U.toSubgroup.comap (padicInertiaSubgroup p).subtype) (fun σ => (padicCyclotomicChar σ.1 : ℤ_[p]ˣ)) c (U.isOpen.preimage continuous_subtype_val) n fun σ m => h σ m
  obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 o
  have h1 : t ∈ nhds (1 : padicAbsGaloisGroup p) := ot.mem_nhds (show (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' t from e ▸ G.one_mem)
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h1
  obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 E.fixingSubgroup E.fixingSubgroup_isOpen
  obtain ⟨σ, m, f, ne⟩ := (ine_holds_inertia (p := p)).2 c
  have h2 : (⟨σ, m⟩ : padicInertiaSubgroup p) ∈ (G : Set (padicInertiaSubgroup p)) := e ▸ hE (hc σ f)
  exact ne (Units.ext (k _ h2))
section
variable {X : ClosedCurveField p} {S : Set X.Ω} {l : X.Au → ℤ_[p]} (h : IsContinuousCharacterFixing X S l)
include h
theorem additive_hom_apply_one : l 1 = 0 := by simpa using h.2.1 1 (one_mem _) 1 (one_mem _)
theorem map_inv_eq_neg_of_mem_fx {s : X.Au} (a : s ∈ X.PointwiseFixingSubgroup S) : l s⁻¹ = -l s := by
  have := h.2.1 _ (inv_mem a) _ a
  rw [inv_mul_cancel, additive_hom_apply_one h] at this
  linear_combination -this
theorem map_conj_eq_of_mem_fx {s g : X.Au} (a : s ∈ X.PointwiseFixingSubgroup S) (b : g ∈ X.PointwiseFixingSubgroup S) : l (s⁻¹ * g * s) = l g := by
  rw [h.2.1 _ (mul_mem (inv_mem a) b) _ a, h.2.1 _ (inv_mem a) _ b, map_inv_eq_neg_of_mem_fx h a]; ring
theorem ch_mono_of_finite {T : Set X.Ω} (f : T.Finite) (le : S ⊆ T) : IsContinuousCharacterFixing X T l := ⟨f, fun s a s' b => h.2.1 s (Fx_le_Fx_of_subset le a) s' (Fx_le_Fx_of_subset le b), h.2.2⟩
end
theorem kodairaSpencer_Z0 : W0 → FieldNaturality → Z0 := by
  intro w hf p _ X hp S l t B J ch rc V hV
  obtain ⟨U, hU⟩ := ((w.ev p X hp).1 V hV.1).2.2.2 (insert t S) (ch.1.insert t)
  refine eq_zero_of_smul_eq_cyclotomicChar_mul_via_tate hp U _ fun σ m => ?_
  obtain ⟨s, s1, s2, rfl⟩ := hU σ m
  obtain ⟨s0, s1⟩ := mem_Fx_insert_iff.1 s1
  have k := (hf p X hp t B J 2 _ rc V hV).2.1 s
  rw [s0, s2, th_congr_germ (σ := fun s => !![1, zC p (l s); 0, 1]) ⟨S, ch.1, fun g hg => by
    beta_reduce
    rw [map_conj_eq_of_mem_fx ch s1 (Fx_le_Fx_of_subset Set.subset_union_left hg)]
    ext i j
    fin_cases i <;> fin_cases j
    · exact smul_one (X.res s : padicAbsGaloisGroup p)
    · exact galois_smul_zC _ _
    · exact smul_zero (X.res s : padicAbsGaloisGroup p)
    · exact smul_one (X.res s : padicAbsGaloisGroup p)⟩] at k
  exact (congrFun (congrFun k 0) 1).symm
end ProPGrothendieck.SurfaceActionWeightCriterion
