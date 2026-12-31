import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.BoundedCuspidalFunctions
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace BorelJacquetFiniteDimension
def IsEndomorphismOn (Q : Submodule ℂ (G k n → ℂ)) (A : (G k n → ℂ) → G k n → ℂ) : Prop := ∃ T : Module.End ℂ Q, ∀ φ, (T φ).1 = A φ.1
variable {P Q : Submodule ℂ (G k n → ℂ)} {A B : (G k n → ℂ) → G k n → ℂ}
theorem IsEndomorphismOn.mem (h : IsEndomorphismOn P A) {φ} (m : φ ∈ P) : A φ ∈ P := let ⟨T, hT⟩ := h; hT ⟨φ, m⟩ ▸ (T _).2
theorem IsEndomorphismOn.res (h : IsEndomorphismOn P A) (l : Q ≤ P) (m : ∀ φ ∈ Q, A φ ∈ Q) : IsEndomorphismOn Q A :=
  let ⟨T, hT⟩ := h
  ⟨(P.subtype ∘ₗ T ∘ₗ Submodule.inclusion l).codRestrict Q fun φ => Set.mem_of_eq_of_mem (hT ⟨φ, l φ.2⟩) (m φ φ.2), fun φ => hT ⟨φ, l φ.2⟩⟩
theorem IsEndomorphismOn.la (h : ∀ X, IsEndomorphismOn P (D X)) : IsEndomorphismOn P (LieLaplacian e) := by
  choose d hd using h
  exact ⟨∑ i, d (e i) * d (e i), fun φ => by simp [LieLaplacian, hd]⟩
theorem IsEndomorphismOn.act (h : ∀ X, IsEndomorphismOn P (D X)) (q : List (Lie k n) →₀ ℝ) : IsEndomorphismOn P (act q) := by
  choose d hd using h
  have : ∀ (w : List (Lie k n)) φ, ((w.map d).prod φ).1 = w.foldr D φ.1 := fun w φ => by
    induction w with
    | nil => rfl
    | cons X w ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hd, ih]; rfl
  exact ⟨q.sum fun w c => c • (w.map d).prod, fun φ => by simp [BorelJacquet.act, Finsupp.sum, this]⟩
theorem IsEndomorphismOn.tr (y : G k n) (h : ∀ φ ∈ P, R y φ ∈ P) : IsEndomorphismOn P (R y) :=
  ⟨(LinearMap.funLeft ℂ ℂ (· * y)).restrict h, fun _ => rfl⟩
theorem IsEndomorphismOn.pl (h : IsEndomorphismOn P A) (h' : IsEndomorphismOn P B) (c : ∀ φ ∈ P, A (B φ) = B (A φ)) {p φ} (m : φ ∈ P) (z : pl A p φ = 0) : pl A p (B φ) = 0 := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨S, hS⟩ := h'
  have c : Commute T S := LinearMap.ext fun φ => Subtype.ext (by simp only [Module.End.mul_apply, hT, hS, c _ φ.2])
  have c' : Commute (Polynomial.aeval T p) S := by
    rw [Polynomial.aeval_eq_sum_range]
    exact Commute.sum_left _ _ _ fun i _ => (c.pow_left i).smul_left _
  have z' : Polynomial.aeval T p ⟨φ, m⟩ = 0 := Subtype.ext ((pl_coe_eq_aeval T hT p ⟨φ, m⟩).symm.trans z)
  rw [← hS ⟨φ, m⟩, pl_coe_eq_aeval T hT, ← Module.End.mul_apply, c'.eq, Module.End.mul_apply, z', map_zero]; rfl
theorem IsEndomorphismOn.mul (h : IsEndomorphismOn P A) {p φ} (m : φ ∈ P) (z : BorelJacquet.pl A p φ = 0) (q) : BorelJacquet.pl A (q * p) φ = 0 := by
  obtain ⟨T, hT⟩ := h
  have z' : Polynomial.aeval T p ⟨φ, m⟩ = 0 := Subtype.ext ((pl_coe_eq_aeval T hT p ⟨φ, m⟩).symm.trans z)
  rw [pl_coe_eq_aeval T hT _ ⟨φ, m⟩, map_mul, Module.End.mul_apply, z', map_zero]; rfl
theorem IsEndomorphismOn.fin (h : IsEndomorphismOn P A) [FiniteDimensional ℂ P] : ∃ p ≠ 0, ∀ φ ∈ P, BorelJacquet.pl A p φ = 0 := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.charpoly, T.charpoly_monic.ne_zero, fun φ m => by rw [pl_coe_eq_aeval T hT _ ⟨φ, m⟩, T.aeval_self_charpoly]; rfl⟩
theorem opD (h3 : St_lie k n) (l : ∀ φ ∈ Q, IsSmoothWithLevel φ) {X} (m : ∀ φ ∈ Q, D X φ ∈ Q) : IsEndomorphismOn Q (D X) :=
  let ⟨_, _, _, _, d, hP, hd, _⟩ := h3
  IsEndomorphismOn.res ⟨d X, hd X⟩ (fun φ h => (hP φ).2 (l φ h)) m
theorem isEndomorphismOn_laplacian (h3 : St_lie k n) (l : ∀ φ ∈ Q, IsSmoothWithLevel φ) (m : ∀ φ ∈ Q, LieLaplacian e φ ∈ Q) : IsEndomorphismOn Q (LieLaplacian e) :=
  let ⟨_, _, _, _, d, hP, hd, _⟩ := h3
  IsEndomorphismOn.res (IsEndomorphismOn.la fun X => ⟨d X, hd X⟩) (fun φ h => (hP φ).2 (l φ h)) m
theorem D_sum (h3 : St_lie k n) {φ} (h : IsSmoothWithLevel φ) (c : Fin r → ℝ) : D (∑ i, c i • e i) φ = ∑ i, c i • D (e i) φ := by
  obtain ⟨-, -, -, P, d, hP, hd, -⟩ := h3
  have := hd (∑ i, c i • e i) ⟨φ, (hP φ).2 h⟩
  simpa [hd] using this.symm
theorem sm (h3 : St_lie k n) (h12 : SmoothVectorSpaceProperties η U J) (M : (Ad k)ˣ) :
    ∃ Q : Submodule ℂ (G k n → ℂ), (∀ φ, φ ∈ Q ↔ IsSmoothBoundedCuspidalVector η φ ∧ Lev Set.univ M φ) ∧ ∀ X, IsEndomorphismOn Q (D X) := by
  obtain ⟨⟨S, hS⟩, h⟩ := h12
  let L : Submodule ℂ (G k n → ℂ) :=
    { carrier := {φ | Lev Set.univ M φ}
      add_mem' := fun a b y g hy => congrArg₂ (· + ·) (a y g hy) (b y g hy)
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c _ a y g hy => congrArg (c • ·) (a y g hy) }
  exact ⟨S ⊓ L, fun φ => and_congr_left' (hS φ), fun X => opD (Q := S ⊓ L) h3 (fun φ m => (h φ ((hS φ).1 m.1)).1) fun φ m =>
    ⟨(hS _).2 ((h φ ((hS φ).1 m.1)).2.2.2.2 X).1, (h3.2.1 M φ m.2).2.1 X⟩⟩
theorem fs_le {s : Set (G k n → ℂ)} [FiniteDimensional ℂ Q] (h : ∀ φ ∈ s, φ ∈ Q) : FiniteSpan s :=
  Submodule.finiteDimensional_of_le (Submodule.span_le.2 h)
end BorelJacquetFiniteDimension
end GeneralLinearForms.BorelJacquet
