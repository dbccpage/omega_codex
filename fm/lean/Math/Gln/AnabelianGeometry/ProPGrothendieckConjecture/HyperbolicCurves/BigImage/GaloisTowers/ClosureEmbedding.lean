import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GaloisExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FixedTower

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem algebraicClosure_tower_embeds_padicAlgCl (gtp : GT') {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] (h : IsGaloisTowerOverSubPadic p n K) : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) := by
  obtain ⟨-, -, k, _, _, _, s⟩ := gtp p n K K h
  obtain ⟨ι⟩ := (auxiliaryStatement_holds₃ p k k ⟨k, _, _, inferInstance, s⟩).1
  have := Algebra.IsAlgebraic.trans k K (AlgebraicClosure K)
  exact ⟨ι.comp (IsAlgClosed.lift : AlgebraicClosure K →ₐ[k] AlgebraicClosure k).toRingHom⟩
theorem towerCoveringProperty_all (gtp : ProPGrothendieck.HyperbolicCurves.GT') : ∀ n, ProPGrothendieck.HyperbolicCurves.TowerCoveringProperty n := by
  intro _ p _ P K Ω _ _ _ _ _ L _ C p2 pP hK f d c na M h D g hD _
  have ι := algebraicClosure_tower_embeds_padicAlgCl gtp hK
  have ubp := fixed_tower_holds
  obtain ⟨S, hS⟩ := id g
  have al : ∀ s : Ω ≃ₐ[L] Ω, (∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ M, u x = x) → s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype) → ∀ u ∈ ProPGrothendieck.Ge L, s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype :=
    fun s H => commutator_mem_map_of_open_commutator_mem ubp p2 ι f d c na pP S.finite_toSet s fun u hu hx => H u hu (hS ▸ hs_fix u hx)
  have n1 := Ge_normal₃ L
  refine ⟨exists_commutator_notMem_extension ubp p2 ι f d c na h g hD, fun iu U => ?_, fun s H => ⟨fun u => ?_, mem_map_unramifiedKernel_of_commutator_mem ubp p2 ι f d c na pP S.finite_toSet s fun u hu _ => al s H u hu⟩⟩
  · classical
    obtain ⟨B, hB⟩ := hs_fin U.mem_nhds_one
    obtain ⟨s, hs, H⟩ := iu ⟨_root_.fixingSubgroup _ ((B ∪ S : Finset Ω) : Set Ω), by
      convert isOpen_fixing_finset (L := L) (B ∪ S) using 1
      exact Set.ext fun _ => mem_fixingSubgroup_iff _⟩
    replace hs : ∀ x ∈ B ∪ S, s x = x := (_root_.mem_fixingSubgroup_iff _).1 hs
    have hM : ∀ z ∈ M, s z = z := hS ▸ hs_fix s fun x hx => hs x (Finset.mem_union_right _ hx)
    refine ⟨hsU s hM, hB _ fun x hx => hs x (Finset.mem_union_left _ hx), fun t ht => ?_⟩
    by_contra! ab
    obtain ⟨u, hu, n⟩ := H (hsC (M1 := L) 1 h t) ((hs_mem _).2 ((hs_mem t).1 ht))
    refine n (al _ (fun v hv hx => ?_) u hu)
    obtain ⟨w, hw, e⟩ := ab (hsU v hx) ((hs_mem _).2 ((hs_mem v).1 hv))
    have e2 := congrArg (hsC (M1 := L) 1 h) e
    simp only [map_mul, map_inv] at e2
    rw [show hsC (M1 := L) 1 h (hsU s hM) = s from rfl, show hsC (M1 := L) 1 h (hsU v hx) = v from rfl] at e2
    rw [← e2]
    exact ⟨⟨_, (hs_mem _).2 ((hs_mem w.1).1 w.2)⟩, mem_unramifiedKernel_of_extension f d c h g hD w _ (fun _ => rfl) hw, rfl⟩
  · have n2 := (kl_main p P K Ω L L le_rfl C _ f f d c rfl).2.1
    have m := al s H u.1 u.2
    have m' := n2.conj_mem' _ (inv_mem m) s
    rw [show s⁻¹ * (s * u.1 * s⁻¹ * u.1⁻¹)⁻¹ * s = s⁻¹ * u.1 * s * u.1⁻¹ by group] at m'
    exact ⟨⟨_, n1.conj_mem _ u.2 s⟩, ⟨_, n1.conj_mem' _ u.2 s⟩, fun x => ⟨congrArg (fun y => s (u.1 y)) (s.symm_apply_apply x), (s.apply_symm_apply _).symm⟩,
      (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 m, (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 m'⟩
end ProPGrothendieck.HyperbolicCurves
