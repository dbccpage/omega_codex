import Gln.GaussianModel.AllRanks.Growth.CrossingCount
import Gln.GaussianModel.AllRanks.Growth.PolynomialGrowth
import Gln.GaussianModel.AllRanks.Growth.CoordinateInvariantsVote
import Gln.GaussianModel.AllRanks.Heights.FarHeight.SmallDirections
import Gln.GaussianModel.AllRanks.ShtukaField.ReflectionExchange
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.GenericCrossings

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Growth

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {A : (Sht (matrices L) n).Sub Unit}

variable (L) in
theorem Growth.torsionFree_const : TorsionFree (Const L) := fun a x ne h => by
  let f : Mat Unit Unit := intMat fun _ _ => a
  have app {M : Type} [AddCommGroup M] (x : Unit → M) : f.app x = a • x := by ext; simp [f]
  have unit := (Int.cast_ne_zero (α := ℚ) |>.2 ne).isUnit.map ((Subring.subtype _).comp ((matrices L).rat.scalars Adic.Admissible.const))
  rw [map_intCast, ← zsmul_one] at unit
  have z : (Lin.Sub.ker f : (Const L).Sub Unit) = ⊥ := (Integers.constants L).incl.isometry.injective <| by
    simpa using le_bot_iff.1 fun x (m : x ∈ (Lin.Sub.ker f : L.Sub Unit)) => Lin.Sub.mem_bot.2 ((Lin.Map.isUnit_iff.1 unit).1 
      (show a • x = a • 0 by simpa [app, -zsmul_eq_mul] using m))
  exact Lin.Sub.mem_bot.1 (z.le (by simp [app, h]))

theorem Sht.vote_short_of_eq_coordInvariant {Ω : Lin} [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding (Const L) Ω} {T} (h : IsGeneric (matrices L) j T) {e : FarFormula L n Unit} {u S R} (b : IsUniformDisjointLabel u S R)
    (r : On S e.rel) (lip : ∀ s, (e.label s).1.Lipschitz) (eq : h.emb A = e.formulaMixtureVote u S j T) : Short A :=
  ⟨.mixtureRuleVote e (torsionFree_const L) b r, fun x m => by obtain ⟨s, rfl⟩ := (by simpa using m : ∃ s, (e.kind (e.frame s), e.label s) = x); exact lip s, fun _ _ _ _ _ h' => by
    rw [← h.sameCounts_emb h' A (h.sameCounts h'), eq, Formula.vote_emb_mixture b r]; rfl⟩

variable [NeZero n]

theorem Mirror.swapsLegs (μ : Mirror (matrices L) n) : SwapsLegs μ.emb := ⟨μ.map_const, fun ξ X => μ.map_flow X ξ, μ.map_leg₁⟩

variable (L n) in
theorem Growth.exists_isSmall : ∃ H : FarHeight (matrices L) n, IsSmall H :=
  let ⟨H, _, h, _⟩ := exists_small (matrices L) n; ⟨H, ⟨fun k => (h k).trans (h 0).symm⟩⟩

namespace Sht

def FiniteOnLegs (A : (Sht (matrices L) n).Sub Unit) : Prop := ∀ (H : FarHeight (matrices L) n) (μ : Mirror (matrices L) n), Bdl (H.emb A) ∧ Bdl (H.emb (μ A))

def growthExp (n : ℕ) [HasField n] : ℝ := 758 * (5 + (countExp n + (2 * (frank n - 1) : ℕ)))

theorem grows (s : Short A) (b : FiniteOnLegs A) (ne : A ≠ ⊤) : (scaling _ n).Grows (growthExp n) (sys ⊤ A) := by
  obtain ⟨⟨Y, lip, gives⟩, ⟨H, _⟩, ⟨μ⟩⟩ := And.intro s (And.intro (exists_isSmall L n) (inferInstance : Nonempty (Mirror (matrices L) n)))
  exact (gives.isCounted lip ne).grows H gives ne μ.swapsLegs (b H μ).1 (b H μ).2

theorem dimLe_of_dense (h : Dense {A : (Sht (matrices L) n).Sub Unit | Short A ∧ FiniteOnLegs A}) : (scaling (matrices L) n).DimLe (2 * frank n) := by
  obtain ⟨⟨H, _⟩, ⟨μ⟩⟩ := And.intro (exists_isSmall L n) (inferInstance : Nonempty (Mirror (matrices L) n))
  refine Count.Scaling.dimLe_of_dense (rich_shtuka_constants _ n) (by positivity) h fun A ⟨⟨Y, lip, gives⟩, b⟩ ne q q1 => ?_
  convert (gives.isCounted lip ne).dimOver H gives ne μ.swapsLegs (b H μ).1 (b H μ).2 q1 using 1
  rw [Nat.cast_mul, Nat.cast_pred (fieldRank_pos n)]; ring

end Sht

end Grand
