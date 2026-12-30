import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicTowerDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

theorem det_cont {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (m : ℕ) :
    Continuous fun g : GL (Fin m) B => GeneralLinearGroup.det g := by
  have h1 : Continuous fun g : GL (Fin m) B => ((GeneralLinearGroup.det g : Bˣ) : B) := by
    simpa using (Units.continuous_val (M := Matrix (Fin m) (Fin m) B)).matrix_det
  have h2 : Continuous fun g : GL (Fin m) B => (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B) := by
    have : (fun g : GL (Fin m) B => (((GeneralLinearGroup.det g)⁻¹ : Bˣ) : B)) =
        fun g => ((g⁻¹ : GL (Fin m) B) : Matrix (Fin m) (Fin m) B).det := by
      funext g; rw [← map_inv]; simp
    rw [this]; exact (Units.continuous_coe_inv (M := Matrix (Fin m) (Fin m) B)).matrix_det
  exact Units.continuous_iff.mpr ⟨h1, h2⟩

theorem main : ReductionTheory.St_mat → TowerCharacterTwist := by
  intro hm k _ _ _ m A χ hA hχ
  have hd : ∀ g y : G k m, Uni y → χ (GeneralLinearGroup.det (y * g)) = χ (GeneralLinearGroup.det g) := by
    intro g y hy; rw [map_mul, ((hm (Ad k) m).z0 y).2.2.2.2.2.2 hy, one_mul]
  have hr : ∀ (γ : GL (Fin m) k) (g : G k m),
      χ (GeneralLinearGroup.det (rat γ * g)) = χ (GeneralLinearGroup.det g) := by
    intro γ g
    rw [map_mul, map_mul, rat, Matrix.GeneralLinearGroup.map_det]
    have := hχ.triv (GeneralLinearGroup.det γ)
    rw [show Units.map (algebraMap k (Ad k) : k →* Ad k) (GeneralLinearGroup.det γ) =
      Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) from rfl, this, one_mul]
  refine ⟨fun p hp => (hA.meas p hp).mul (hχ.cont.comp (det_cont m)).measurable, ?_, ?_, ?_⟩
  · intro p hp γ g hγ
    show A p (rat γ * g) * χ _ = A p g * χ _
    rw [hA.invq p hp γ g hγ, hr]
  · intro p hp y g hy
    show A p (y * g) * χ _ = A p g * χ _
    rw [hA.invariantZ p hp y g hy, hd g y hy.1]
  · intro p hp hp0 g hs
    have hs' : Summable fun ξ : NonzeroVector k p => ‖A (p - 1) (rat (up hp.le (rep ξ.1)) * g)‖ :=
      hs.congr fun ξ => by rw [norm_mul, hχ.abs, mul_one]
    have H := (hA.rel p hp hp0 g hs').mul_right (χ (GeneralLinearGroup.det g))
    have e1 : (fun x : Fin p → Ad k => A p (RankinSelbergDefinitions.col p x * g) * χ (GeneralLinearGroup.det (RankinSelbergDefinitions.col p x * g))) =
        fun x => A p (RankinSelbergDefinitions.col p x * g) * χ (GeneralLinearGroup.det g) :=
      funext fun x => by rw [hd g _ ((hm (Ad k) m).col p x x).1.1]
    have e2 : (fun ξ : NonzeroVector k p => A (p - 1) (rat (up hp.le (rep ξ.1)) * g) *
        χ (GeneralLinearGroup.det (rat (up hp.le (rep ξ.1)) * g))) =
        fun ξ => A (p - 1) (rat (up hp.le (rep ξ.1)) * g) * χ (GeneralLinearGroup.det g) :=
      funext fun ξ => by rw [hr]
    show HasSum (fun ξ : NonzeroVector k p => A (p - 1) (rat (up hp.le (rep ξ.1)) * g) *
        χ (GeneralLinearGroup.det (rat (up hp.le (rep ξ.1)) * g)))
      (avg fun x : Fin p → Ad k => A p (RankinSelbergDefinitions.col p x * g) * χ (GeneralLinearGroup.det (RankinSelbergDefinitions.col p x * g)))
    rw [e1, e2, avg, integral_mul_const]
    exact H

end GeneralLinearForms.Proofs₂.MirabolicTowerDeterminant
