import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

def ComplementInclusion {A B : Set ℂ} (h : B ⊆ A) : C(Lf A, Lf B) :=
  ⟨fun z => ⟨z.1, fun hb => z.2 (h hb)⟩, continuous_subtype_val.subtype_mk _⟩

theorem fillingImplication_holds : fillingImplication := by
  intro hFi hOn S S' i hS' hi x y
  have hsub : S ⊆ S' := fun s hs => by
    by_contra h
    exact (i ⟨s, h⟩).2 (by rw [hi]; exact hs)
  have : Finite S' := hS'.to_subtype
  let a : PlaneConfiguration S' := ⟨Subtype.val, Subtype.val_injective⟩
  let j : S ↪ S' := ⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩
  have r1 : Set.range a.1 ⊆ S' := by rintro _ ⟨k, rfl⟩; exact k.2
  have r2 : S' ⊆ Set.range a.1 := fun s hs => ⟨⟨s, hs⟩, rfl⟩
  have r3 : Set.range (forgetConfiguration j a).1 ⊆ S := by rintro _ ⟨k, rfl⟩; exact k.2
  have r4 : S ⊆ Set.range (forgetConfiguration j a).1 := fun s hs => ⟨⟨s, hs⟩, rfl⟩
  let eA : C(Lf S', PuncturedLine a) := ComplementInclusion r1
  let eAi : C(PuncturedLine a, Lf S') := ComplementInclusion r2
  let eB : C(Lf S, PuncturedLine (forgetConfiguration j a)) := ComplementInclusion r3
  let eBi : C(PuncturedLine (forgetConfiguration j a), Lf S) := ComplementInclusion r4
  have h1 : eAi.comp eA = ContinuousMap.id _ := by ext z; rfl
  have h2 : eA.comp eAi = ContinuousMap.id _ := by ext z; rfl
  have h3 : eBi.comp eB = ContinuousMap.id _ := by ext z; rfl
  have h3' : eB.comp eBi = ContinuousMap.id _ := by ext z; rfl
  have h4 : i = eBi.comp ((fill j a).comp eA) := by ext z; exact hi z
  have hgi : ∀ p, profinitePathMap i p = profinitePathMap eBi (profinitePathMap (fill j a) (profinitePathMap eA p)) := fun p => by
    rw [h4, profinitePathMap_comp, profinitePathMap_comp]
  refine ⟨fun q hq => ?_, fun Γ _ _ _ _ ρ hρ g hg h hh hgh => ?_⟩
  · have hx : eB (i x) = fill j a (eA x) := Subtype.ext (hi x)
    have hy : eB (i y) = fill j a (eA y) := Subtype.ext (hi y)
    have hq' := P.map eB hq
    rw [hx, hy] at hq'
    obtain ⟨g', hg', e⟩ := (hFi (↥S') (↥S) j a (eA x) (eA y)).1 hq'
    refine ⟨profinitePathMap eAi g', P.map eAi hg', ?_⟩
    rw [hgi, gmap_gmap_of_comp_eq_id eA eAi h2, e, gmap_gmap_of_comp_eq_id eBi eB h3]
  · have hk : h⁻¹ * g ∈ P x x := P.mul (P.inv hh) hg
    have hk1 : profinitePathMap i (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, hgh, inv_mul_cancel]
    have hk' : profinitePathMap eA (h⁻¹ * g) ∈ ProfiniteFundamentalGroup (eA x) := mem_Pi.2 (P.map eA hk)
    have hk'1 : profinitePathMap (fill j a) (profinitePathMap eA (h⁻¹ * g)) = 1 := by
      have h5 := congrArg (profinitePathMap eB) (hgi (h⁻¹ * g))
      rw [hk1, map_one, gmap_gmap_of_comp_eq_id eB eBi h3'] at h5
      exact h5.symm
    have hcl := ((hFi (↥S') (↥S) j a (eA x) (eA x)).2 _ hk').1 hk'1
    let ρ' : G (PuncturedLine a) →* Γ := ρ.toMonoidHom.comp (profinitePathMap eAi).toMonoidHom
    have hρ' : ∀ c, ρ' c = ρ (profinitePathMap eAi c) := fun c => rfl
    have hK : IsClosed (ρ'.ker : Set (G (PuncturedLine a))) :=
      isClosed_singleton.preimage (ρ.continuous.comp (profinitePathMap eAi).continuous)
    have hgen : Subgroup.closure {c | ∃ k, k ∉ Set.range j ∧ IsCuspLoop a k (eA x) c} ≤ ρ'.ker := by
      rw [Subgroup.closure_le]
      rintro c ⟨k, hkj, hc⟩
      have hkS : k.1 ∉ S := fun hs => hkj ⟨⟨k.1, hs⟩, rfl⟩
      obtain ⟨z, γ, hC, hγ⟩ := hρ k.1 k.2 hkS
      have := pathConnectedSpace_Ln a
      let t0 : Path (eA z) (eA x) := PathConnectedSpace.somePath _ _
      let γ' : Path (eA z) (eA z) := γ.map eA.continuous
      have hC0 : IsCuspLoop a k (eA x) (cls t0 * cls γ' * (cls t0)⁻¹) :=
        ⟨eA z, γ', fun l hl => hC.2.1 l.1 l.2 (fun e => hl (Subtype.ext e)), fun s => hC.2.2 s,
          cls t0, cls_mem _, rfl⟩
      obtain ⟨g0, -, hg0⟩ := ((hOn (↥S')).2 a (eA x)).1 k
      obtain ⟨c1, -, e1⟩ := (hg0 _).1 hC0
      obtain ⟨c2, -, e2⟩ := (hg0 c).1 hc
      have hγ' : ρ' (cls γ') = 1 := by
        rw [hρ', ← gmap_cls_eq_cls_map, gmap_gmap_of_comp_eq_id eAi eA h1, hγ]
      have e3 := congrArg ρ' e1
      rw [map_mul, map_mul, map_inv, hγ', mul_one, mul_inv_cancel, map_mul, map_mul, map_inv]
        at e3
      have hg01 : ρ' g0 = 1 := by
        have e4 := congrArg (fun w => (ρ' c1)⁻¹ * w * ρ' c1) e3
        simpa [mul_assoc] using e4.symm
      change ρ' c = 1
      rw [e2, map_mul, map_mul, hg01, mul_one, map_inv, mul_inv_cancel]
    have hmem := Subgroup.topologicalClosure_minimal _ hgen hK hcl
    rw [MonoidHom.mem_ker, hρ', gmap_gmap_of_comp_eq_id eAi eA h1, map_mul, map_inv] at hmem
    exact (inv_mul_eq_one.1 hmem).symm

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
