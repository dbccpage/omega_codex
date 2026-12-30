import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem be_map_zero₂ (S : W4Base p Cp G) : S.be 0 = 0 := by
  simp [W4Base.be]

theorem be_map_sub₂ (S : W4Base p Cp G) (a b : padicRationalSpace p S.h) :
    S.be (a - b) = S.be a - S.be b := by
  simp only [W4Base.be, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem chiTwistedAction_be (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) :
    chiTwistedAction S σ (S.be a) = S.be (S.act σ a) := by
  simp only [chiTwistedAction, W4Base.be, Finset.smul_sum, Finset.mul_sum, smul_mul', S.c_equiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.H'_fix σ _ (S.pointCoordMem j)]
  ring

theorem lat0_compact (S : W4Base p Cp G) :
    IsCompact (S.lat 0 : Set (padicRationalSpace p S.h)) := by
  have h : (S.lat 0 : Set (padicRationalSpace p S.h)) =
      Set.univ.pi (fun _ => Metric.closedBall (0 : ℚ_[p]) 1) := by
    ext a
    show (∀ i, ‖a i‖ ≤ (p : ℝ) ^ 0) ↔ _
    simp [Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem continuous_be₂ (S : W4Base p Cp G) : Continuous S.be := by
  unfold W4Base.be
  exact continuous_finsetSum _ fun j _ => (S.c_cont j).mul continuous_const

theorem zero_mem_leafClassLattice (S : W4Base p Cp G) : (0 : Cp) ∈ leafClassLattice S :=
  ⟨0, zero_mem _, be_map_zero₂ S⟩

theorem sub_mem_leafClassLattice (S : W4Base p Cp G) :
    ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a - b, sub_mem ha hb, be_map_sub₂ S a b⟩

theorem chiTwistedAction_mem_leafClassLattice (S : W4Base p Cp G) :
    ∀ σ : G, ∀ a ∈ leafClassLattice S, chiTwistedAction S σ a ∈ leafClassLattice S := by
  rintro σ _ ⟨a, ha, rfl⟩
  have ha' : ∀ i, ‖a i‖ ≤ (p : ℝ) ^ 0 := ha
  refine ⟨S.act σ a, ?_, (chiTwistedAction_be S σ a).symm⟩
  show ∀ i, ‖S.act σ a i‖ ≤ (p : ℝ) ^ 0
  intro i
  rw [pow_zero]
  exact S.act_lat σ a (fun k => by simpa using ha' k) i

theorem isClosed_leafClassLattice₂ (S : W4Base p Cp G) : IsClosed (leafClassLattice S) :=
  ((lat0_compact S).image (continuous_be₂ S)).isClosed

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
