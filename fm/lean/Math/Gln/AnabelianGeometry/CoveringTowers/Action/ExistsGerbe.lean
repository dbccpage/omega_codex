import Gln.AnabelianGeometry.CoveringTowers.Action.Normalized

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

def Normalization.gerbe {V : Family p X.group} {R : ∀ U : Cover X, Realization (V.interpolant U.subgroup)}
    (N : Normalization R) (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V) : Gerbe X where
  complex U := (R U).complex
  IsMap U U₀ e φ := IsAdmissible R U U₀ e φ ∧ N.HasMass e φ 1
  carries hφ := hφ.1.carries
  transition hφ := hφ.1.transition
  exists_isMap := N.exists_hasMass_one h hk hV
  isMap_id hx := ⟨(isIntertwiner_id R h hV hx).isAdmissible_self h hk hV, N.hasMass_id (Cover.le_kernel _ hx)⟩
  comp hφ' hφ := ⟨hφ'.1.comp hφ.1, by simpa only [mul_one] using hφ'.2.comp hφ.2⟩
  smul a ha hφ := ⟨hφ.1.smul (isUnit_of_mass ha), by simpa only [ha, mul_one] using hφ.2.smul a⟩
  exists_smul hφ hφ' :=
    (hφ.1.proportional h hk hV hφ'.1).imp fun _ ha => ⟨hφ.2.augmentation_eq_one hφ'.2 ha.2, ha.2⟩
  isClosed := N.isClosed_hasMass_one h hk hV

theorem exists_gerbe (h : Standing ρ X) (hk : 2 ≤ k) {V : Family p X.group} (hV : IsIntegralFamily ρ X V) :
    ∃ 𝒢 : Gerbe X, ∀ U : Cover X, ∃ (C : Subgroup X.group)
      (r : C →* Module.End (Iwasawa p (Layer U.subgroup)) (𝒢.complex U).module),
      IsClosed (C : Set X.group) ∧ (C : Set X.group) ∈ large p X.group ∧
        (∀ v, Continuous fun n => r n v) ∧
        ∀ n : C, 𝒢.IsMap U U n (r n) ∧ HasTrace (r n) (V.interpolant U.subgroup n) := by
  have R (U : Cover X) := ((realizationStep h hk V hV).1 U).some
  obtain ⟨N⟩ := nonempty_normalization R h hk hV
  refine ⟨N.gerbe h hk hV, fun U => ?_⟩
  obtain ⟨C, -, hclosed, hlarge, hC⟩ := Large.exists_subgroup
    (Filter.inter_mem (R U).mem_large ((N.eventually_hasMass U).and (layerCentralizer_mem_large h U)))
  have hle : C ≤ (R U).domain := fun _ hn => (hC hn).1
  refine ⟨C, (R U).rep.comp (Subgroup.inclusion hle), hclosed, hlarge,
    fun v => ((R U).continuous v).comp (continuous_inclusion hle), fun n => ?_⟩
  obtain ⟨hn, hmass, hcentral⟩ := hC n.2
  rw [operator_of_mem _ hn] at hmass
  exact ⟨⟨(isIntertwiner_rep R ⟨n, hn⟩ hcentral).isAdmissible_self h hk hV, hmass⟩, (R U).hasTrace ⟨n, hn⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Action
