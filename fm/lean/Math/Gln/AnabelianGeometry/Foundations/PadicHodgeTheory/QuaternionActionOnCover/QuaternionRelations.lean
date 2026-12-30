import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.NormAndUnits
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section T
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type} [NormedCommRing R]
    [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    {E : El P b a ε} (Y : TiltedEllipticCover E B)

def IntertwinesOnPoints (φ : Module.End ℚ_[l] E.toSv.Z) (φ' : AddMonoid.End (Pt (algebraMap κ B a))) : Prop :=
  ∀ z n, Y.β (φ z) n = φ' (Y.β z n)

variable {Y}

theorem intertwinesOnPoints_one : IntertwinesOnPoints Y 1 1 := fun z n => rfl

theorem intertwinesOnPoints_generator (s : Fin 2) : IntertwinesOnPoints Y (Y.I s) (Y.I' s) := fun z n => Y.tt.2.2 s z n

theorem intertwinesOnPoints_add {φ ψ φ' ψ'} (h1 : IntertwinesOnPoints Y φ φ') (h2 : IntertwinesOnPoints Y ψ ψ') :
    IntertwinesOnPoints Y (φ + ψ) (φ' + ψ') := fun z n => by
  simp only [LinearMap.add_apply, map_add, Pi.add_apply, h1 z n, h2 z n]; rfl

theorem intertwinesOnPoints_mul {φ ψ φ' ψ'} (h1 : IntertwinesOnPoints Y φ φ') (h2 : IntertwinesOnPoints Y ψ ψ') :
    IntertwinesOnPoints Y (φ * ψ) (φ' * ψ') := fun z n => by
  show Y.β (φ (ψ z)) n = φ' (ψ' (Y.β z n))
  rw [h1, h2]

theorem intertwinesOnPoints_zsmul {φ φ'} (h : IntertwinesOnPoints Y φ φ') (d : ℤ) : IntertwinesOnPoints Y (d • φ) (d • φ') := fun z n => by
  show Y.β (d • φ z) n = d • φ' (Y.β z n)
  rw [map_zsmul, Pi.smul_apply, h]

theorem eq_zero_of_intertwinesOnPoints_zero {φ φ'} (h : IntertwinesOnPoints Y φ φ') (h0 : φ' = 0) : φ = 0 := by
  refine LinearMap.ext fun z => ?_
  apply Y.be.1
  funext n
  rw [h z n, h0]; simp

theorem intertwinesOnPoints_left_unique {φ ψ φ'} (h1 : IntertwinesOnPoints Y φ φ') (h2 : IntertwinesOnPoints Y ψ φ') : φ = ψ := by
  refine LinearMap.ext fun z => ?_
  apply Y.be.1
  funext n
  rw [h1 z n, h2 z n]

theorem intertwinesOnPoints_combination (d : Fin 4 → ℤ) :
    IntertwinesOnPoints Y (d 0 • 1 + d 1 • Y.I 0 + d 2 • Y.I 1 + d 3 • (Y.I 0 * Y.I 1))
      (d 0 • 1 + d 1 • Y.I' 0 + d 2 • Y.I' 1 + d 3 • (Y.I' 0 * Y.I' 1)) :=
  intertwinesOnPoints_add (intertwinesOnPoints_add (intertwinesOnPoints_add (intertwinesOnPoints_zsmul intertwinesOnPoints_one _)
    (intertwinesOnPoints_zsmul (intertwinesOnPoints_generator 0) _)) (intertwinesOnPoints_zsmul (intertwinesOnPoints_generator 1) _))
    (intertwinesOnPoints_zsmul (intertwinesOnPoints_mul (intertwinesOnPoints_generator 0) (intertwinesOnPoints_generator 1)) _)

theorem intertwinesOnPoints_intCast (d : ℤ) : IntertwinesOnPoints Y (d : Module.End ℚ_[l] E.toSv.Z) (d : AddMonoid.End (Pt (algebraMap κ B a))) := by
  have h := intertwinesOnPoints_zsmul (Y := Y) intertwinesOnPoints_one d
  simpa [zsmul_eq_mul] using h

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem quaternion_relations_on_cover : ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ Y.I 0 * Y.I 0 = (m : Module.End ℚ_[l] E.toSv.Z) ∧
    Y.I 1 * Y.I 1 = (n : Module.End ℚ_[l] E.toSv.Z) ∧ Y.I 0 * Y.I 1 = -(Y.I 1 * Y.I 0) ∧
    Y.I' 0 * Y.I' 0 = (m : AddMonoid.End (Pt (algebraMap κ B a))) ∧
    Y.I' 1 * Y.I' 1 = (n : AddMonoid.End (Pt (algebraMap κ B a))) ∧ Y.I' 0 * Y.I' 1 = -(Y.I' 1 * Y.I' 0) := by
  obtain ⟨-, -, hanti, ⟨m, n, hm, hn, hII, hJJ⟩, -⟩ := Y.tt.2.1
  refine ⟨m, n, hm, hn, ?_, ?_, ?_, hII, hJJ, hanti⟩
  · exact intertwinesOnPoints_left_unique (intertwinesOnPoints_mul (intertwinesOnPoints_generator 0) (intertwinesOnPoints_generator 0)) (hII ▸ intertwinesOnPoints_intCast m)
  · exact intertwinesOnPoints_left_unique (intertwinesOnPoints_mul (intertwinesOnPoints_generator 1) (intertwinesOnPoints_generator 1)) (hJJ ▸ intertwinesOnPoints_intCast n)
  · have h1 := intertwinesOnPoints_mul (intertwinesOnPoints_generator (Y := Y) 0) (intertwinesOnPoints_generator 1)
    have h2 := intertwinesOnPoints_zsmul (intertwinesOnPoints_mul (intertwinesOnPoints_generator (Y := Y) 1) (intertwinesOnPoints_generator 0)) (-1)
    rw [neg_one_zsmul] at h2
    rw [hanti] at h1
    exact intertwinesOnPoints_left_unique h1 h2

end T
end PadicSections.G.LocalCurveModels
