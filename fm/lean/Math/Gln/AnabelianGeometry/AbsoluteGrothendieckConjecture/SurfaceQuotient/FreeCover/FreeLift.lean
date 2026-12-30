import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem universalProperty_one_of_freeSys {Φ : Type} [Group Φ] [TopologicalSpace Φ] {n : ℕ} (xb : Fin n → (⊤ : Subgroup Φ))
    (hF : FreeSys p (⊤ : Subgroup Φ) n xb) :
    oneRelatorUniversal p Φ (fun i : Fin n => (xb i : Φ)) (1 : FreeGroup (Fin n)) := by
  intro P _ _ hPg z _
  obtain ⟨t, ⟨htl, hte⟩, huniq⟩ := hF P hPg z
  let ι0 : Φ →* (⊤ : Subgroup Φ) :=
    { toFun := fun v => ⟨v, Subgroup.mem_top v⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨t.comp ι0, ⟨htl.comp_continuous (continuous_id.subtype_mk _), fun k => ?_⟩, ?_⟩
  · exact hte k
  · rintro T ⟨hTl, hTe⟩
    have h := huniq (T.comp (⊤ : Subgroup Φ).subtype)
      ⟨hTl.comp_continuous continuous_subtype_val, fun j => hTe j⟩
    ext v
    rw [← h]
    rfl

theorem exists_continuous_hom_lift_of_freeSystem {Φ : Type} [Group Φ] [TopologicalSpace Φ] {n : ℕ} (xb : Fin n → (⊤ : Subgroup Φ))
    (hF : FreeSys p (⊤ : Subgroup Φ) n xb)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (z : Fin n → P) :
    ∃ t : Φ →* P, Continuous t ∧ ∀ i : Fin n, t (xb i) = z i :=
  dbl_lim p (fun i : Fin n => (xb i : Φ)) 1 (universalProperty_one_of_freeSys p xb hF) P hP z (map_one _)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
