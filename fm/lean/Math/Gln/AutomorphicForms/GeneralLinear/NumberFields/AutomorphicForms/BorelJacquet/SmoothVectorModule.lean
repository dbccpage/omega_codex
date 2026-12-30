import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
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

namespace SmoothVectorModule
variable {A : Type} [AddCommGroup A] [Module ℂ A] (j : A →ₗ[ℂ] H) (F : Submodule ℂ A)
def Rel (φ χ : A) : Prop := χ ∈ F ∧ ∀ f ∈ F, ⟪j f, j (φ - χ)⟫_ℂ = 0
theorem ex [FiniteDimensional ℂ F] (φ : A) : ∃ χ, Rel j F φ χ := by
  obtain ⟨χ, m, e⟩ := (F.map j).starProjection_apply_mem (j φ)
  exact ⟨χ, m, fun f hf => by
    rw [map_sub, e]; exact (F.map j).sub_starProjection_mem_orthogonal (j φ) _ ⟨f, hf, rfl⟩⟩
variable {j F} {φ χ φ' χ' : A}
theorem Rel.add (h : Rel j F φ χ) (h' : Rel j F φ' χ') : Rel j F (φ + φ') (χ + χ') :=
  ⟨F.add_mem h.1 h'.1, fun f m => by rw [add_sub_add_comm, map_add, inner_add_right, h.2 f m, h'.2 f m, add_zero]⟩
theorem Rel.smul (h : Rel j F φ χ) (c : ℂ) : Rel j F (c • φ) (c • χ) :=
  ⟨F.smul_mem c h.1, fun f m => by rw [← smul_sub, map_smul, inner_smul_right, h.2 f m, mul_zero]⟩
theorem Rel.uniq (h : Rel j F φ χ) (h' : Rel j F φ χ') : j χ = j χ' := by
  have m := F.sub_mem h.1 h'.1
  have : ⟪j (χ - χ'), j (χ - χ')⟫_ℂ = 0 := by
    have e : j (χ - χ') = j (φ - χ') - j (φ - χ) := by rw [← map_sub]; congr 1; abel
    conv_lhs => arg 3; rw [e]
    rw [inner_sub_right, h.2 _ m, h'.2 _ m, sub_zero]
  rw [← sub_eq_zero, ← map_sub]; exact inner_self_eq_zero.1 this
theorem Rel.map (h : Rel j F φ χ) {T T' : Module.End ℂ A} (a : ∀ x y, ⟪j x, j (T y)⟫_ℂ = ⟪j (T' x), j y⟫_ℂ) (m : ∀ x ∈ F, T x ∈ F)
    (m' : ∀ x ∈ F, T' x ∈ F) : Rel j F (T φ) (T χ) := ⟨m _ h.1, fun f hf => by rw [← map_sub T, a, h.2 _ (m' f hf)]⟩
theorem Rel.aeval {T : Module.End ℂ A} (a : ∀ x y, ⟪j x, j (T y)⟫_ℂ = ⟪j (T x), j y⟫_ℂ) (m : ∀ x ∈ F, T x ∈ F) (p : Polynomial ℂ)
    (h : Rel j F φ χ) : Rel j F (Polynomial.aeval T p φ) (Polynomial.aeval T p χ) := by
  induction p using Polynomial.induction_on with
  | C c => simpa using h.smul c
  | add p q hp hq => simpa using hp.add hq
  | monomial i c hi =>
    rw [pow_succ', mul_left_comm, map_mul, Polynomial.aeval_X]
    exact hi.map a m m
theorem Rel.le (h : Rel j F φ χ) {a : A} (m : a ∈ F) : ‖j (φ - χ)‖ ≤ ‖j (φ - a)‖ := by
  have e : j (φ - a) = j (χ - a) + j (φ - χ) := by rw [← map_add]; congr 1; abel
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (h.2 _ (F.sub_mem h.1 m))
  rw [← e] at this
  exact abs_le_abs (by nlinarith [norm_nonneg (j (φ - χ)), norm_nonneg (j (φ - a)), mul_self_nonneg ‖j (χ - a)‖])
    (by linarith [norm_nonneg (j (φ - χ)), norm_nonneg (j (φ - a))]) |>.trans' (le_abs_self _) |>.trans (abs_norm _).le
end SmoothVectorModule

variable (n η) in
structure Sp where
  S : Submodule ℂ (G k n → ℂ)
  d : Lie k n →ₗ[ℝ] Module.End ℂ S
  t : G k n → Module.End ℂ S
  mem : ∀ φ, φ ∈ S ↔ IsSmoothBoundedCuspidalVector η φ
  hd : ∀ X φ, (d X φ).1 = D X φ.1
  ht : ∀ y φ, (t y φ).1 = R y φ.1

theorem nonempty_smoothVectorModule (h3 : St_lie k n) (h12 : SmoothVectorSpaceProperties η U J) : Nonempty (Sp n η) := by
  obtain ⟨S, hS⟩ := h12.1
  obtain ⟨P, d, hP, hd, -⟩ := h3.2.2.2
  have le : S ≤ P := fun φ m => (hP φ).2 (h12.2 φ ((hS φ).1 m)).1
  have dm : ∀ X (φ : S), (P.subtype ∘ₗ d X ∘ₗ Submodule.inclusion le) φ ∈ S := fun X φ => by
    change (d X _).1 ∈ S
    rw [hd]; exact (hS _).2 ((h12.2 φ ((hS φ).1 φ.2)).2.2.2.2 X).1
  exact ⟨S, { toFun := fun X => LinearMap.codRestrict S _ (dm X)
              map_add' := fun X Y => LinearMap.ext fun φ => Subtype.ext (by simp)
              map_smul' := fun c X => LinearMap.ext fun φ => Subtype.ext (by simp) },
    fun y => (LinearMap.funLeft ℂ ℂ (· * y)).restrict fun φ m => (hS _).2 ((h12.2 φ ((hS φ).1 m)).2.2.2.1 y).1,
    hS, fun X φ => hd X _, fun _ _ => rfl⟩

namespace Sp
variable (s : Sp n η) (e J)
def j : s.S →ₗ[ℂ] H := J ∘ₗ s.S.subtype
def L : Module.End ℂ s.S := ∑ i, s.d (e i) * s.d (e i)
def O : Module.End ℂ s.S := ∑ i, s.d (e i) * s.d (star (e i))
def K : Module.End ℂ s.S := ∑ i, s.d (e i - star (e i)) * s.d (e i - star (e i))
theorem hL (φ : s.S) : (s.L e φ).1 = LieLaplacian e φ.1 := by simp [L, LieLaplacian, LinearMap.sum_apply, s.hd]
theorem hO (φ : s.S) : (s.O e φ).1 = CasimirOperator₃ e φ.1 := by simp [O, CasimirOperator₃, LinearMap.sum_apply, s.hd]
theorem hK (φ : s.S) : (s.K e φ).1 = CompactLaplacian e φ.1 := by
  simp only [K, CompactLaplacian, LinearMap.sum_apply, Submodule.coe_sum, Module.End.mul_apply, s.hd]
def lev (M : (Ad k)ˣ) : Submodule ℂ s.S where
  carrier := {φ | Lev Set.univ M φ.1}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb y g h => by simp [ha y g h, hb y g h]
  smul_mem' := fun c a ha y g h => by simp [ha y g h]
def V (M : (Ad k)ˣ) (p : Polynomial ℂ) : Submodule ℂ s.S := s.lev M ⊓ LinearMap.ker (Polynomial.aeval (s.L e) p)
variable {e J}
theorem ss (φ : s.S) : IsSmoothBoundedCuspidalVector η φ.1 := (s.mem _).1 φ.2
theorem mem_V {M : (Ad k)ˣ} {p : Polynomial ℂ} (φ : s.S) : φ ∈ s.V e M p ↔ IsKilledByLaplacianPolynomial η e M p φ.1 := by
  rw [IsKilledByLaplacianPolynomial, pl_coe_eq_aeval _ (s.hL e), Submodule.coe_eq_zero]
  exact ⟨fun h => ⟨s.ss φ, h⟩, fun h => h.2⟩
theorem fin (h : St_rel η e) (M : (Ad k)ˣ) {p : Polynomial ℂ} (hp : p ≠ 0) : FiniteDimensional ℂ (s.V e M p) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) := (h M p hp).2.1
  exact FiniteDimensional.of_injective (LinearMap.codRestrict (Submodule.span ℂ {φ | IsKilledByLaplacianPolynomial η e M p φ}) (s.S.subtype ∘ₗ (s.V e M p).subtype)
    fun φ => Submodule.subset_span ((s.mem_V _).1 φ.2)) fun a b e => Subtype.ext (Subtype.ext (by exact (congrArg Subtype.val e :)))
theorem V_of {T : Module.End ℂ s.S} (c : Commute (s.L e) T) {M : (Ad k)ˣ} (l : ∀ φ ∈ s.lev M, T φ ∈ s.lev M) {p : Polynomial ℂ} :
    ∀ φ ∈ s.V e M p, T φ ∈ s.V e M p := fun φ m => ⟨l φ m.1, by
  have : Commute (Polynomial.aeval (s.L e) p) T := by
    rw [Polynomial.aeval_eq_sum_range]; exact Commute.sum_left _ _ _ fun i _ => (c.pow_left i).smul_left _
  have h0 : Polynomial.aeval (s.L e) p φ = 0 := m.2
  change (Polynomial.aeval (s.L e) p * T) φ = 0
  rw [this.eq, Module.End.mul_apply, h0, map_zero]⟩
theorem lev_d (h3 : St_lie k n) (M : (Ad k)ˣ) (X : Lie k n) : ∀ φ ∈ s.lev M, s.d X φ ∈ s.lev M := fun φ m => by
  change Lev _ _ _
  rw [s.hd]; exact (h3.2.1 M _ m).2.1 X
theorem two {F : Submodule ℂ s.S} (h : ∀ X, ∀ φ ∈ F, s.d X φ ∈ F) (a b : Fin r → Lie k n) : ∀ φ ∈ F, (∑ i, s.d (a i) * s.d (b i)) φ ∈ F :=
  fun φ m => by rw [LinearMap.sum_apply]; exact F.sum_mem fun i _ => h _ _ (h _ _ m)
variable (h : SmoothVectorSpaceProperties η U J)
include h
theorem inj {φ : s.S} (z : s.j J φ = 0) : φ = 0 := Subtype.ext (by_contra fun c => ((h.2 _ (s.ss φ)).2.2.1 c).2 z)
theorem jt (y : G k n) (φ : s.S) : s.j J (s.t y φ) = U y (s.j J φ) := by
  change J (s.t y φ).1 = _
  rw [s.ht]; exact ((h.2 _ (s.ss φ)).2.2.2.1 y).2
theorem skew (X : Lie k n) (φ ψ : s.S) : ⟪s.j J (s.d X φ), s.j J ψ⟫_ℂ = -⟪s.j J φ, s.j J (s.d X ψ)⟫_ℂ := by
  change ⟪J (s.d X φ).1, _⟫_ℂ = -⟪_, J (s.d X ψ).1⟫_ℂ
  rw [s.hd, s.hd]; exact ((h.2 _ (s.ss φ)).2.2.2.2 X).2.2.1 _ (s.ss ψ)
theorem adj (a b : Fin r → Lie k n) (φ ψ : s.S) :
    ⟪s.j J φ, s.j J ((∑ i, s.d (a i) * s.d (b i)) ψ)⟫_ℂ = ⟪s.j J ((∑ i, s.d (b i) * s.d (a i)) φ), s.j J ψ⟫_ℂ := by
  simp only [LinearMap.sum_apply, map_sum, inner_sum, sum_inner, Module.End.mul_apply, s.skew h, neg_neg]
theorem inner_laplacian_symm (φ ψ : s.S) : ⟪s.j J φ, s.j J (s.L e ψ)⟫_ℂ = ⟪s.j J (s.L e φ), s.j J ψ⟫_ℂ := s.adj h e e φ ψ
theorem symO (he : IsCasimirFamily e) (φ ψ : s.S) : ⟪s.j J φ, s.j J (s.O e ψ)⟫_ℂ = ⟪s.j J (s.O e φ), s.j J ψ⟫_ℂ := by
  have := (he.2 (Module.End ℂ s.S) ((LinearMap.mul ℝ _).compl₁₂ s.d (s.d ∘ₗ (starLinearEquiv ℝ).toLinearMap))).1
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearEquiv.coe_coe, starLinearEquiv_apply, star_star] at this
  rw [O, s.adj h, this]
theorem sub_d {W : Submodule ℂ H} (w : IsSubrep U W) (X : Lie k n) : ∀ φ ∈ W.comap (s.j J), s.d X φ ∈ W.comap (s.j J) := fun φ m => by
  change J (s.d X φ).1 ∈ W
  rw [s.hd]; exact ((h.2 _ (s.ss φ)).2.2.2.2 X).2.2.2 W w m
end Sp
end GeneralLinearForms.BorelJacquet
