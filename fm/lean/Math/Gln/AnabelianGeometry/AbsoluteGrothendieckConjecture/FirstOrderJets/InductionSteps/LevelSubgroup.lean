import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.DivisibilitySubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.CoordinateSpan
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F]

def st_M (V : Subgroup F) (k : ℕ) : Subgroup F where
  carrier := {v | v ∈ V ∧ MemKerAbelianisationModPow p V k v}
  one_mem' := ⟨V.one_mem, fun l hl _ => by rw [isHom_map_one₃ p hl]; exact dvd_zero _⟩
  mul_mem' := fun {x y} hx hy => ⟨V.mul_mem hx.1 hy.1, fun l hl hk => by
    rw [hl.2 x hx.1 y hy.1]; exact dvd_add (hx.2 l hl hk) (hy.2 l hl hk)⟩
  inv_mem' := fun {x} hx => ⟨V.inv_mem hx.1, fun l hl hk => by
    rw [isHom_map_inv₄ p hl x hx.1]; exact dvd_neg.2 (hx.2 l hl hk)⟩

theorem st_M_le (V : Subgroup F) (k : ℕ) : st_M p V k ≤ V := fun _ h => h.1

theorem st_M_ge (V : Subgroup F) (k : ℕ) : nrm_N p V k ≤ st_M p V k :=
  fun _ h => ⟨h.1, fun l hl _ => h.2 l hl⟩

theorem st_M_N (V : Subgroup F) (hV : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) (k : ℕ) :
    (ClosedNormalSubgroupData.N : Subgroup F) ≤ st_M p V k := fun r hr => ⟨hV hr, fun l _ hk => by
  have h : l r = 0 := hk ⟨r, hV hr⟩ hr
  rw [h]; exact dvd_zero _⟩

theorem st_M_normal [IsTopologicalGroup F] (V : Subgroup F) (hV : V.Normal) (k : ℕ) :
    (st_M p V k).Normal := by
  refine ⟨fun n hn g => ⟨hV.conj_mem n hn.1 g, fun l hl hk => ?_⟩⟩
  have hl' : IsHom p V (fun x => l (g * x * g⁻¹)) := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · exact hl.1.comp (by fun_prop : Continuous fun x : F => g * x * g⁻¹).continuousOn
        (fun x hx => hV.conj_mem x hx g)
    · have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      show l _ = l _ + l _
      rw [e]; exact hl.2 _ (hV.conj_mem x hx g) _ (hV.conj_mem y hy g)
  exact hn.2 _ hl' fun r hr => hk ⟨_, hV.conj_mem _ r.2 g⟩ (ClosedNormalSubgroupData.nrm.conj_mem _ hr g)

theorem st_M_comm (V : Subgroup F) (k : ℕ) : ∀ u ∈ V, ∀ v ∈ V, u * v * u⁻¹ * v⁻¹ ∈ st_M p V k := by
  intro u hu v hv
  refine ⟨V.mul_mem (V.mul_mem (V.mul_mem hu hv) (V.inv_mem hu)) (V.inv_mem hv), fun l hl _ => ?_⟩
  rw [hl.2 _ (V.mul_mem (V.mul_mem hu hv) (V.inv_mem hu)) _ (V.inv_mem hv),
    hl.2 _ (V.mul_mem hu hv) _ (V.inv_mem hu), hl.2 _ hu _ hv, isHom_map_inv₄ p hl u hu, isHom_map_inv₄ p hl v hv]
  have : l u + l v + -l u + -l v = 0 := by ring
  rw [this]; exact dvd_zero _

theorem st_M_pow (V : Subgroup F) (k : ℕ) : ∀ v ∈ V, v ^ p ^ k ∈ st_M p V k := by
  intro v hv
  refine ⟨V.pow_mem hv _, fun l hl _ => ?_⟩
  have hn : ∀ n : ℕ, l (v ^ n) = n * l v := by
    intro n
    induction n with
    | zero => simp [isHom_map_one₃ p hl]
    | succ n ih => rw [pow_succ, hl.2 _ (V.pow_mem hv n) _ hv, ih]; push_cast; ring
  rw [hn, Nat.cast_pow]
  exact dvd_mul_right _ _

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
