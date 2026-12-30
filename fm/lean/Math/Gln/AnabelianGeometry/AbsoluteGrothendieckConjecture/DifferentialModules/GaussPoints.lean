import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

open Classical in
def termsFreeOfVariables (S : Fin (m + 1) → Prop) (f : PS m CC) : PS m CC :=
  fun I => if ∀ i, S i → I i = 0 then MvPowerSeries.coeff I f else 0

open Classical in
theorem coeff_termsFreeOfVariables (S : Fin (m + 1) → Prop) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (termsFreeOfVariables S f) = if ∀ i, S i → I i = 0 then MvPowerSeries.coeff I f else 0 := rfl

def kill (S : Fin (m + 1) → Prop) : PS m CC →+* PS m CC where
  toFun := termsFreeOfVariables S
  map_zero' := by ext I; simp [coeff_termsFreeOfVariables]
  map_add' f g := by
    ext I
    simp only [coeff_termsFreeOfVariables, map_add]
    split_ifs <;> simp
  map_one' := by
    classical
    ext I
    rw [coeff_termsFreeOfVariables]
    split_ifs with h
    · rfl
    · rw [MvPowerSeries.coeff_one, if_neg]
      rintro rfl
      exact h (by simp)
  map_mul' f g := by
    classical
    ext I
    rw [coeff_termsFreeOfVariables, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    simp only [coeff_termsFreeOfVariables]
    split_ifs with h
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have h0 : ∀ i, S i → x.1 i + x.2 i = 0 := fun i hi => by
        have := h i hi
        rwa [← hx', Finsupp.add_apply] at this
      rw [if_pos fun i hi => by have := h0 i hi; omega, if_pos fun i hi => by have := h0 i hi; omega]
    · refine (Finset.sum_eq_zero fun x hx => ?_).symm
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      split_ifs with h1 h2
      · exact absurd (fun i hi => by rw [← hx', Finsupp.add_apply, h1 i hi, h2 i hi]) h
      all_goals simp

open Classical in
theorem kill_coeff (S : Fin (m + 1) → Prop) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (kill S f) = if ∀ i, S i → I i = 0 then MvPowerSeries.coeff I f else 0 := rfl

def Cv (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (f : PS m CC) : Prop := MvPowerSeries.IsRestricted ρ (kill S f)
def Loc (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (y : LeafSeriesFractionField m CC) : Prop :=
  ∃ f g : PS m CC, Cv S ρ f ∧ Cv S ρ g ∧ kill S g ≠ 0 ∧ y * ik g = ik f

variable [IsUltrametricDist CC]

structure FaceGaussPointField (Ψ : Type) [NormedField Ψ] [NormedAlgebra CC Ψ] (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) where
  pos : ∀ i, 0 < ρ i
  L : Subring (LeafSeriesFractionField m CC)
  mem : ∀ y, y ∈ L ↔ Loc S ρ y
  ev : LeafSeriesFractionField m CC → Ψ
  ev_add : ∀ x ∈ L, ∀ y ∈ L, ev (x + y) = ev x + ev y
  ev_mul : ∀ x ∈ L, ∀ y ∈ L, ev (x * y) = ev x * ev y
  ev_C : ∀ c, ev (ik (MvPowerSeries.C c)) = algebraMap CC Ψ c
  ev_norm : ∀ f, Cv S ρ f → ‖ev (ik f)‖ = polyradiusGaussNorm ρ (kill S f)
  dense : ∀ (y : Ψ) (ε : ℝ), 0 < ε → ∃ x ∈ L, ‖y - ev x‖ < ε

def cT (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : K →+* T1 K :=
  RingHom.codRestrict (MvPowerSeries.C : K →+* MvPowerSeries (Fin 1) K) (tateAlgebraEqualRadius K 1 1)
    fun a => MvPowerSeries.isRestricted_C _ a
def z0 (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : T1 K →+* K :=
  (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 1) K →+* K).comp (tateAlgebraEqualRadius K 1 1).subtype
def nT {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] (t : T1 K) : ℝ :=
  polyradiusGaussNorm (fun _ => (1 : ℝ)) (t : MvPowerSeries (Fin 1) K)

def Over (i : Fin (m + 1)) (t : ℝ) (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (S' : Fin (m + 1) → Prop)
    (ρ' : Fin (m + 1) → ℝ) : Prop :=
  S i ∧ (∀ j, j ≠ i → (S' j ↔ S j)) ∧ (∀ j, ¬ S j → ρ' j = ρ j) ∧ (¬ S' i → ρ' i ≤ t)

section
variable {K Ψ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra CC K]
  [NormedField Ψ] [NormedAlgebra CC Ψ] {S S' : Fin (m + 1) → Prop} {ρ ρ' : Fin (m + 1) → ℝ}
def IsPhi (x : FaceGaussPointField (CC := CC) K S ρ) (x' : FaceGaussPointField (CC := CC) Ψ S' ρ') (i : Fin (m + 1)) (ϱ : CC) (φ : T1 K →+* Ψ) : Prop :=
  (∀ t, ‖φ t‖ ≤ nT t) ∧ (∀ f, Cv S ρ f → φ (cT K (x.ev (ik f))) = x'.ev (ik (kill S f))) ∧
  ∀ t : T1 K, (t : MvPowerSeries (Fin 1) K) = MvPowerSeries.X 0 → φ t = ϱ⁻¹ • x'.ev (ik (MvPowerSeries.X i))
end

variable (CC m)
def GaussPointsExist : Prop :=
  (∀ (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ), (∀ i, 0 < ρ i) →
    ∃ (Ψ : Type) (_ : NontriviallyNormedField Ψ) (_ : IsUltrametricDist Ψ) (_ : CompleteSpace Ψ)
      (_ : NormedAlgebra CC Ψ), Nonempty (FaceGaussPointField (CC := CC) Ψ S ρ)) ∧
  Nonempty (FaceGaussPointField (CC := CC) (m := m) CC (fun _ => True) fun _ => 1)

def TateAlgebraMapsExist : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra CC K] (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (x : FaceGaussPointField (CC := CC) K S ρ) (i : Fin (m + 1))
    (ϱ : CC), ϱ ≠ 0 →
    (∀ (Ψ : Type) [NontriviallyNormedField Ψ] [IsUltrametricDist Ψ] [CompleteSpace Ψ] [NormedAlgebra CC Ψ]
      (S' : Fin (m + 1) → Prop) (ρ' : Fin (m + 1) → ℝ) (x' : FaceGaussPointField (CC := CC) Ψ S' ρ'), Over i ‖ϱ‖ S ρ S' ρ' →
      (∃ φ, IsPhi x x' i ϱ φ) ∧ (∀ φ φ', IsPhi x x' i ϱ φ → IsPhi x x' i ϱ φ' → φ = φ') ∧
      ∀ φ, IsPhi x x' i ϱ φ → ¬ S' i → ρ' i = ‖ϱ‖ → (∀ t, ‖φ t‖ = nT t) ∧
        ∀ (z : Ψ) (ε : ℝ), 0 < ε → ∃ a b : T1 K,
          (∃ pa : MvPolynomial (Fin 1) K, (a : MvPowerSeries (Fin 1) K) = pa) ∧
          (∃ pb : MvPolynomial (Fin 1) K, (b : MvPowerSeries (Fin 1) K) = pb) ∧ b ≠ 0 ∧ ‖z - φ a / φ b‖ < ε) ∧
    (S i → IsPhi x x i ϱ (z0 K)) ∧
    (∀ f : PS m CC, S i → Cv (fun j => S j ∧ j ≠ i) (Function.update ρ i ‖ϱ‖) f → ∃ t : T1 K,
      ∀ (Ψ : Type) [NontriviallyNormedField Ψ] [IsUltrametricDist Ψ] [CompleteSpace Ψ] [NormedAlgebra CC Ψ]
        (S' : Fin (m + 1) → Prop) (ρ' : Fin (m + 1) → ℝ) (x' : FaceGaussPointField (CC := CC) Ψ S' ρ') (φ : T1 K →+* Ψ),
        Over i ‖ϱ‖ S ρ S' ρ' → IsPhi x x' i ϱ φ → Cv S' ρ' f ∧ φ t = x'.ev (ik f)) ∧
    ∀ t : T1 K, nT (t - cT K (z0 K t)) < ‖z0 K t‖ → IsUnit t

end
end AbsoluteGrothendieck.DifferentialModuleFamily
