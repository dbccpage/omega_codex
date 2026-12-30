import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.PrincipalSeriesCompactInduction
open CategoryTheory ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {K R : Type} [Field K] [NumberField K] [CommRing R]

instance subsingleton_GA0 : Subsingleton (GA K 0) :=
  ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩

theorem const_mem_compactInduction_rank_zero (r : R) :
    (fun _ : GA K 0 => r) ∈ (indSub {b : GA K 0 × (⊤ : Subgroup (GA K 0)) × R | (part (∅ : Set (Pl K))) b.1 = ↑b.2.1 ∧ b.2.2 = 1}
      (Rep.trivial R (⊤ : Subgroup (GA K 0)) R)) := by
  refine ⟨fun b hb g => ?_, Filter.Eventually.of_forall fun _ _ => rfl, ⟨{1}, isCompact_singleton, fun g hg => ?_⟩⟩
  · rw [hb.2, one_smul]; rfl
  · exact absurd (Subsingleton.elim _ _) (hg (1, 1, 1) ⟨Subsingleton.elim _ _, rfl⟩)

def cindRankZeroEquiv : ((compactInductionFunctor R (∅ : Set (Pl K)) (⊤ : Subgroup (GA K 0))).obj (Rep.trivial R _ R)) ≃ₗ[R] R where
  toFun w := w.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨fun _ => r, const_mem_compactInduction_rank_zero r⟩
  left_inv w := Subtype.ext (funext fun _ => congrArg w.1 (Subsingleton.elim _ _))
  right_inv _ := rfl

def cindRankZeroIso : (compactInductionFunctor R (∅ : Set (Pl K)) (⊤ : Subgroup (GA K 0))).obj (Rep.trivial R _ R) ≅ Rep.trivial R (GA K 0) R :=
  Rep.mkIso (.mk cindRankZeroEquiv fun _ => LinearMap.ext fun w => congrArg w.1 (Subsingleton.elim _ _))

variable {p N : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]

theorem ps_iso_aux (X : Side p K) (T : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) (h : ∀ v : Pl K, (fun _ : Pl K => 0) v + 0 ≤ N) :
    Nonempty (ps X T δ ≅ (par X T δ (⟨∅, fun _ => 0, h⟩ : Blk N 0 K)).obj
      ((compactInductionFunctor R (∅ : Set (Pl K)) (⊤ : Subgroup (GA K 0))).obj (Rep.trivial R (⊤ : Subgroup (GA K 0)) R))) :=
  ⟨Rep.mkIso (.mk (Par.psEquiv X T δ) fun _ => rfl) ≪≫ (par X T δ (Par.noBlk N K)).mapIso cindRankZeroIso.symm⟩

end ArtinAllFieldsProofs.PrincipalSeriesCompactInduction
