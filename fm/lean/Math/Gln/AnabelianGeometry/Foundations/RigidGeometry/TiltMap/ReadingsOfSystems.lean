import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TiltSum
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section U0J
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem mem_divisionSystems_of_smul_succ {N : Type} [AddCommGroup N] (x : ℕ → N) (h : ∀ n, l • x (n + 1) = x n) : x ∈ CompatibleDivisionSequences l N := by
  simp only [CompatibleDivisionSequences, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero]
  funext n
  simpa [LinearMap.funLeft_apply] using h n

def PushedSystemSequence (U : TiltedModelCover X Y) (i : Fin M.n) (u : PtL a (M.Fb i)) (z : S.Z) : ℕ → Pt (algebraMap κ B a) :=
  fun n => pu _ (U.up i u) (U.mu z n i)

theorem pushedSystemSequence_mem_systems (U : TiltedModelCover X Y) (i : Fin M.n) (u : PtL a (M.Fb i)) (z : S.Z) : PushedSystemSequence U i u z ∈ CompatibleDivisionSequences l _ := by
  refine mem_divisionSystems_of_smul_succ _ fun n => ?_
  have h := smul_succ_eq_of_mem_system (U.ψ z).1 (U.ψ z).2 n
  simp only [PushedSystemSequence, TiltedModelCover.mu]
  rw [← map_nsmul, ← Pi.smul_apply, ← map_nsmul, h]

theorem pushedSystemSequence_add (U : TiltedModelCover X Y) (i : Fin M.n) (u : PtL a (M.Fb i)) (z z' : S.Z) :
    PushedSystemSequence U i u (z + z') = PushedSystemSequence U i u z + PushedSystemSequence U i u z' := by
  funext n
  simp only [PushedSystemSequence, TiltedModelCover.mu, Pi.add_apply, map_add]
  rw [show ((U.ψ z + U.ψ z' : U.C.toCe.Z l)).1 n = (U.ψ z).1 n + (U.ψ z').1 n from rfl, map_add, Pi.add_apply, map_add]

theorem pushforward_mem_nearOriginSubgroup_one (hN1 : N1) (hW1 : W1) (hE2 : E2) (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    (hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    (hEbC : ∀ δ < (1 : ℝ), ∀ (p p' : Pt (algebraMap κ B a)) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup (algebraMap κ B a) δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ)) (g : U.C.toCe.G 1) :
    pu _ (U.up i u) (U.m g i) ∈ NearOriginSubgroup (algebraMap κ B a) 1 := by
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  have hsp := G1_span hW1 hN1 hB U.C g
  induction hsp using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, w, hw, hgw⟩ := hg
    have e : g = ⟨U.C.toCe.cl (U.C.pt j w), hgw ▸ g.2⟩ := Subtype.ext hgw
    rw [e, pushforward_generator_eq_ite hE2 U hx hy hco hreg j hw]
    split_ifs with hj
    · exact nearOriginSubgroup_mono₃ _ hw.le (tiltDiscPoint_sub_mem_nearOriginSubgroup U hx hy hco hj (hreg j hj) hEbC hw)
    · exact zero_mem _
  | zero => simp only [map_zero, Pi.zero_apply]; exact zero_mem _
  | add g g' _ _ h1 h2 => simp only [map_add, Pi.add_apply]; exact add_mem h1 h2
  | neg g _ h => simp only [map_neg, Pi.neg_apply]; exact neg_mem h

theorem exists_systemHom_eq_pushforward (hN1 : N1) (hW1 : W1) (hE2 : E2) (U : TiltedModelCover X Y) {i : Fin M.n} {u : PtL a (M.Fb i)} {c' : Pt a} {x y : F}
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (hco : HasAffineCoordinates₂ (u + ct a c') (M.red i x) (M.red i y))
    (hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0)
    (hEbC : ∀ δ < (1 : ℝ), ∀ (p p' : Pt (algebraMap κ B a)) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup (algebraMap κ B a) δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ)) :
    ∃ J : S.Z →+ E.toSv.Z, ∀ z n, Y.β (J z) n = pu _ (U.up i u) (U.mu z n i) := by
  have hr : ∀ z, ∃ w, Y.β w = PushedSystemSequence U i u z := fun z => by
    have := (Y.be.2.1 (PushedSystemSequence U i u z)).2 ⟨pushedSystemSequence_mem_systems U i u z, fun n => pushforward_mem_nearOriginSubgroup_one hN1 hW1 hE2 U hx hy hco hreg hEbC _⟩
    exact this
  choose J hJ using hr
  have hadd : ∀ z z', J (z + z') = J z + J z' := fun z z' => Y.be.1 (by rw [map_add, hJ, hJ, hJ, pushedSystemSequence_add])
  refine ⟨⟨⟨J, ?_⟩, hadd⟩, fun z n => ?_⟩
  · apply Y.be.1; rw [hJ, map_zero]; funext n
    simp only [PushedSystemSequence, TiltedModelCover.mu, Pi.zero_apply]
    rw [show (U.ψ 0) = 0 from map_zero _]
    rw [show ((0 : U.C.toCe.Z l)).1 n = 0 from rfl, map_zero, Pi.zero_apply, map_zero]
  · show Y.β (J z) n = _
    rw [hJ]; rfl
end U0J
end PadicSections.G.LocalCurveModels
