import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsOpenOuterEquivariant PreservesCuspClasses)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {G1 G1' : Subgroup (padicAbsGaloisGroup p)} {ρ : G1 →* MulAut F} {ρ' : G1' →* MulAut F'}
  {σ : padicAbsGaloisGroup p} {φ : F ≃* F'}

theorem isOpen_comap_conj_padicAbsGaloisGroup₂ (σ : padicAbsGaloisGroup p) {U : Subgroup (padicAbsGaloisGroup p)} (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) :
    IsOpen (U.comap (MulAut.conj σ⁻¹).toMonoidHom : Set (padicAbsGaloisGroup p)) :=
  hU.preimage (f := fun τ : padicAbsGaloisGroup p => σ⁻¹ * τ * σ⁻¹⁻¹) ((continuous_const.mul continuous_id).mul continuous_const)

theorem germMorphism_symm (h : IsOpenOuterEquivariant p σ ρ ρ' φ) : IsOpenOuterEquivariant p σ⁻¹ ρ' ρ φ.symm := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨_, isOpen_comap_conj_padicAbsGaloisGroup₂ σ hU, fun τ' τ h1 h2 => ?_⟩
  obtain ⟨u, hu⟩ := h τ τ' (h2 ▸ h1) (by rw [h2]; group)
  refine ⟨φ.symm u⁻¹, fun y => φ.injective ?_⟩
  rw [map_mul, map_mul, map_inv φ, hu]
  simp [mul_assoc]

theorem mem_procyclic_iff_map_equiv (hφ : Continuous φ) (a d : F) : d ∈ Cyc a ↔ φ d ∈ Cyc (φ a) :=
  ⟨grp_map_mem (φ : F →* F') hφ, fun h => by
    simpa using grp_map_mem (φ.symm : F' →* F) (MarkedGraphOfGroups.as_symm_cont φ hφ) h⟩

theorem exists_cusp_conj_of_stable_procyclic (hφ : Continuous φ) (h : IsOpenOuterEquivariant p σ ρ ρ' φ) {n' : ℕ} {x' : Fin n' → F'} (hN : L0.NoStableNoncuspidalProcyclic p ρ' x')
    {a : F} (ha : MaxCyc a) {G3 : Subgroup (padicAbsGaloisGroup p)} (ho : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (hle : G3 ≤ G1)
    (hk : ∀ τ : G1, (τ : padicAbsGaloisGroup p) ∈ G3 → ConjCyc a (ρ τ a)) :
    ∃ (c' : Fin n') (t : F'), Cyc (φ a) = Cyc (t * x' c' * t⁻¹) := by
  obtain ⟨U, hU, h⟩ := h
  have hm := MarkedGraphOfGroups.as_max φ hφ ha
  have : φ a ∈ Cusp x' := by
    by_contra hc
    refine hN _ hm hc ⟨_, isOpen_comap_conj_padicAbsGaloisGroup₂ σ (U := U ⊓ G3) (hU.inter ho), fun τ' h1 => ?_⟩
    have h2 : σ⁻¹ * τ' * σ⁻¹⁻¹ ∈ U ⊓ G3 := h1
    obtain ⟨u, hu⟩ := h ⟨_, hle h2.2⟩ τ' h2.1 (by dsimp only; group)
    obtain ⟨t, ht⟩ := hk ⟨_, hle h2.2⟩ h2.2
    refine ⟨u⁻¹ * φ t, ?_⟩
    have e : Cyc (φ (ρ ⟨_, hle h2.2⟩ a)) = Cyc (φ (t * a * t⁻¹)) := by
      ext d
      obtain ⟨d, rfl⟩ := φ.surjective d
      rw [← mem_procyclic_iff_map_equiv hφ, ← mem_procyclic_iff_map_equiv hφ, ht]
    have e2 := cyc_conj_eq_cyc_conj u⁻¹ e
    rw [hu] at e2
    simpa [mul_assoc] using e2
  obtain ⟨c', t, ht⟩ := this
  exact ⟨c', t, le_antisymm (grp_le_of_mem ht) (hm.2 _ (grp_le_of_mem ht))⟩

theorem cusp_count_le_of_cusp_groups_conj (hp : p ≠ 2) (hP : ProP p F) {g n n' : ℕ} {α β : Fin g → F} {x y : Fin n → F}
    (hM : MarkSys p α β y) (hc : ∀ c : Fin n, IsConj (x c) (y c)) (hφ : Continuous φ) {x' : Fin n' → F'}
    (h : ∀ c : Fin n, ∃ (c' : Fin n') (t : F'), Cyc (φ (x c)) = Cyc (t * x' c' * t⁻¹)) : n ≤ n' := by
  choose f t h using h
  choose s hs using fun c => isConj_iff.1 (hc c)
  have : Function.Injective f := fun c1 c2 e => by
    have k : ∀ c : Fin n, φ.symm (x' (f c)) ∈
        Cyc ((φ.symm (t c)⁻¹ * (s c)⁻¹) * y c * (φ.symm (t c)⁻¹ * (s c)⁻¹)⁻¹) := fun c => by
      have k1 := cyc_conj_eq_cyc_conj (t c)⁻¹ (h c)
      have k2 := grp_self (x' (f c))
      rw [mem_procyclic_iff_map_equiv hφ, ← hs c]
      simp only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one] at k1
      rw [← k1] at k2
      simpa [mul_assoc] using k2
    have k0 : φ.symm (x' (f c1)) ≠ 1 := fun e1 => by
      have e2 : x' (f c1) = 1 := by simpa using congrArg φ e1
      have hm := MarkedGraphOfGroups.as_max φ hφ (maxCyc_conj_of_maxCyc (s c1)⁻¹ (grp_cusp_max p hp hP hM c1))
      have e3 : (s c1)⁻¹ * y c1 * (s c1)⁻¹⁻¹ = x c1 := by rw [← hs]; group
      rw [e3] at hm
      exact (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (h c1).symm hm).1 (by rw [e2]; group)
    exact (CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM c1 c2 _ _ _ k0 (k c1) (e ▸ k c2)).1
  simpa using Fintype.card_le_of_injective f this

theorem keepsCuspClasses_of_both_directions (hφ : Continuous φ) {n n' : ℕ} {x : Fin n → F} {x' : Fin n' → F'}
    (h : ∀ c : Fin n, ∃ (c' : Fin n') (t : F'), Cyc (φ (x c)) = Cyc (t * x' c' * t⁻¹))
    (h' : ∀ c' : Fin n', ∃ (c : Fin n) (t : F), Cyc (φ.symm (x' c')) = Cyc (t * x c * t⁻¹)) : PreservesCuspClasses x x' φ := by
  refine ⟨fun c => ?_, fun c' => ?_⟩
  · obtain ⟨c', t, ht⟩ := h c
    exact ⟨c', t, fun y => by rw [mem_procyclic_iff_map_equiv hφ, ht]⟩
  · obtain ⟨c, t, ht⟩ := h' c'
    refine ⟨c, (φ t)⁻¹, fun y => ?_⟩
    have k := cyc_conj_eq_cyc_conj t⁻¹ ht
    rw [show t⁻¹ * (t * x c * t⁻¹) * t⁻¹⁻¹ = x c by group] at k
    rw [← k, mem_procyclic_iff_map_equiv hφ]
    simp

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
