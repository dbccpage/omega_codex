import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F]

theorem dif_subtype_val {A : Type} [AddCommGroup A] (V : Subgroup F) :
    ∀ (l : List V) (k : F → A), dif l (fun z : V => k z) = dif (l.map Subtype.val) k
  | [], k => by simp [dif]
  | v :: l, k => by
    have e := dif_subtype_val V l (fun z => k (v * z) - k z)
    simp only [dif, List.map_cons, Subgroup.coe_mul]
    exact e

theorem exists_list_map_val_eq (V : Subgroup F) : ∀ (l : List F), (∀ v ∈ l, v ∈ V) →
    ∃ l' : List V, l'.map Subtype.val = l
  | [], _ => ⟨[], rfl⟩
  | v :: l, h => by
    obtain ⟨l', hl'⟩ := exists_list_map_val_eq V l fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨⟨v, h v (by simp)⟩ :: l', by simp [hl']⟩

theorem dif_norm : ∀ (l : List F) (h : F → ℂ_[p]) (C : ℝ), (∀ z, ‖h z‖ ≤ C) → ‖dif l h‖ ≤ C
  | [], h, C, hC => hC 1
  | v :: l, h, C, hC => dif_norm l _ C fun z => by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hC _) (by rw [norm_neg]; exact hC _))

theorem dif_magnusCoeff_mul_eq_zero_of_length_lt {R : ℕ} {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]}
    [TopologicalSpace F] (hμ : IsMagnusSeries₂ p b μ) (l : List F) (w : List (Fin R)) (y : F)
    (h : w.length < l.length) : dif l (fun z => padicIntToComplexPadic p (μ (z * y) w)) = 0 := by
  have e1 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.denseSubmonoid_low p hμ l w y h
  have e2 := AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_map (AddMonoidHom.mk' (padicIntToComplexPadic p) fun x y => by
    simp only [padicIntToComplexPadic, map_add]) l (fun z => μ (z * y) w)
  simp only [AddMonoidHom.mk'_apply] at e2
  rw [e2, e1]; simp [padicIntToComplexPadic]

end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
