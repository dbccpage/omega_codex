import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.EqualIntermediateFields
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.EqualFieldsGaloisGroups

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConstantsMarking

open B HR TwistedConstantsFunctionField
open EqualIntermediateFieldCast (tc fieldCast_algebraMap)
open EqualFieldGaloisCast (dc)
open scoped Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem stab_iff {T1 T2 : IntermediateField L A} (h : T1 = T2) (W2 : ValuationSubring T2) (τ : T1 ≃ₐ[L] T1) :
    (∀ a, τ a ∈ W2.comap (tc h).toRingHom ↔ a ∈ W2.comap (tc h).toRingHom) ↔
      ∀ b, dc h τ b ∈ W2 ↔ b ∈ W2 := by
  subst h; exact Iff.rfl

variable {n l : ℕ} (σ : k ≃+* k) (S0 : Fin n → HPlace k L)
  (hT : @twT k L A _ _ (twA σ) _ _ l (Set.range fun i => twistedConstantsPlace σ (S0 i)) = twT k L A l (Set.range S0))

theorem comap_towerPlace_ne_top (W0 : towerPlace k L A l (Set.range S0)) : W0.1.comap (tc hT).toRingHom ≠ ⊤ := by
  intro htop
  apply W0.2.1
  rw [eq_top_iff]
  intro a _
  have h1 : (tc hT).symm a ∈ W0.1.comap (tc hT).toRingHom := htop ▸ ValuationSubring.mem_top _
  rw [ValuationSubring.mem_comap] at h1
  simpa using h1

theorem twisted_const_mem_comap_towerPlace (W0 : towerPlace k L A l (Set.range S0)) (c : k) :
    algebraMap L _ (@algebraMap k L _ _ (twA σ) c) ∈ W0.1.comap (tc hT).toRingHom := by
  rw [ValuationSubring.mem_comap]
  exact W0.2.2 (σ c)

def plW (W0 : towerPlace k L A l (Set.range S0)) : @towerPlace k L A _ _ (twA σ) _ _ l (Set.range fun i => twistedConstantsPlace σ (S0 i)) :=
  ⟨W0.1.comap (tc hT).toRingHom, comap_towerPlace_ne_top σ S0 hT W0, twisted_const_mem_comap_towerPlace σ S0 hT W0⟩

theorem twistedTowerPlace_val (W0 : towerPlace k L A l (Set.range S0)) : (plW σ S0 hT W0).1 = W0.1.comap (tc hT).toRingHom := rfl

theorem tc_comp_algebraMap : (tc hT).toRingHom.comp (algebraMap L _) = algebraMap L _ :=
  RingHom.ext fun x => fieldCast_algebraMap hT x

theorem twistedTowerPlace_liesOver (W0 : towerPlace k L A l (Set.range S0)) (i : Fin n)
    (hov : twOverSet k L {S0 i} _ W0.1) :
    @twOverSet k L _ _ (twA σ) {twistedConstantsPlace σ (S0 i)} _ _ _ (plW σ S0 hT W0).1 := by
  rw [show ({twistedConstantsPlace σ (S0 i)} : Set (@HPlace k L _ _ (twA σ))) = twistedConstantsPlace σ '' {S0 i} from
    (Set.image_singleton).symm, overSet_iff]
  obtain ⟨V, hV, hW⟩ := hov
  refine ⟨V, hV, ?_⟩
  rw [← hW, twistedTowerPlace_val, ValuationSubring.comap_comap, tc_comp_algebraMap]

theorem map_stabiliser_twistedTowerPlace (W0 : towerPlace k L A l (Set.range S0)) :
    (@twStab k L A _ _ (twA σ) _ _ l _ (plW σ S0 hT W0)).map (dc hT).toMulEquiv.toMonoidHom = twStab W0 := by
  ext τ'
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (stab_iff hT W0.1 τ).1 hτ
  · intro h
    refine ⟨(dc hT).symm τ', (stab_iff hT W0.1 _).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact h),
      ContinuousMulEquiv.apply_symm_apply _ _⟩

theorem mark_tw {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E}
    (c : Fin n → F) (al0 : towerGaloisGroup₂ k L A l (Set.range S0) ≃ₜ* F) (ce : F ≃ₜ* F) (hM : IsInertiaMarking F c l S0 al0)
    (hce : ∀ i (f0 : F), ∃ f : F, (MulAut.conj f0 • (Subgroup.zpowers (c i)).topologicalClosure).map
      ce.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure) :
    @IsInertiaMarking k L A _ _ (twA σ) _ _ E _ _ _ n F c l (fun i => twistedConstantsPlace σ (S0 i)) ((dc hT).trans (al0.trans ce)) := by
  intro i
  obtain ⟨W0, hov, f0, hst⟩ := hM i
  obtain ⟨f, hf⟩ := hce i f0
  refine ⟨plW σ S0 hT W0, twistedTowerPlace_liesOver σ S0 hT W0 i hov, f, ?_⟩
  rw [show ((dc hT).trans (al0.trans ce)).toMulEquiv.toMonoidHom = ce.toMulEquiv.toMonoidHom.comp
      (al0.toMulEquiv.toMonoidHom.comp (dc hT).toMulEquiv.toMonoidHom) from MonoidHom.ext fun _ => rfl,
    ← Subgroup.map_map, ← Subgroup.map_map, map_stabiliser_twistedTowerPlace, hst, hf]

end TwistedConstantsMarking
end G
end PadicSections
