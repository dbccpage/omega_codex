import Gln.GaussianModel.FiniteCovers.IsolatedValues.MarkVariables
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
namespace FiniteCoverTheory.Isolation.Basics
open GaussianFoundations Matrix Set Submodule
open scoped ComplexConjugate ComplexOrder

theorem mem_of_separating {K V X I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (P : Submodule K (X → K))
    (G : X → V) (l : I → V →ₗ[K] K) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) (h : ∀ i, (fun x => l i (G x)) ∈ P) (m : V →ₗ[K] K) :
    (fun x => m (G x)) ∈ P := by
  have : m ∈ span K (range l) := by
    rw [span_eq_top_of_ne_zero (s := range l) fun v ne => by simpa using mt (sep v) ne]; trivial
  induction this using span_induction with
  | mem _ e => obtain ⟨i, rfl⟩ := e; exact h i
  | zero => exact P.zero_mem
  | add _ _ _ _ a b => exact P.add_mem a b
  | smul c _ _ a => exact P.smul_mem c a

def polys (a : ℕ) : Submodule ℂ (ℂˣ → ℂ) where
  carrier := {f | ∃ A : ℕ → ℂ, ∀ u, f u = ∑ h ∈ .range (a + 1), u.1 ^ h * conj u.1 ^ (a - h) * A h}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨A, h⟩ ⟨B, e⟩ => ⟨A + B, by simp [h, e, mul_add, Finset.sum_add_distrib]⟩
  smul_mem' c _ := fun ⟨A, h⟩ => ⟨c • A, by simp [h, Finset.mul_sum, mul_left_comm c]⟩

variable {a : ℕ}

theorem monomial_mem {h : ℕ} (l : h ≤ a) : (fun u : ℂˣ => u.1 ^ h * conj u.1 ^ (a - h)) ∈ polys a :=
  ⟨fun j => if j = h then 1 else 0, by simp [l]⟩

theorem conj_mem {f : ℂˣ → ℂ} (m : f ∈ polys a) : (fun u => conj (f u)) ∈ polys a := by
  obtain ⟨A, e⟩ := m
  refine ⟨fun h => conj (A (a - h)), fun u => ?_⟩
  rw [← Finset.sum_range_reflect]; simp only [e, map_sum]
  refine Finset.sum_congr rfl fun h l => ?_
  simp [Nat.sub_sub_self (Finset.mem_range_succ_iff.1 l), mul_comm]

theorem part_mem {f : ℂˣ → ℂ} (m : f ∈ polys a) (φ : ℂ →ₗ[ℝ] ℝ) : (fun u => (φ (f u) : ℂ)) ∈ polys a := by
  convert add_mem (smul_mem _ (⟨φ 1 / 2, -φ .I / 2⟩ : ℂ) m) (smul_mem _ (⟨φ 1 / 2, φ .I / 2⟩ : ℂ) (conj_mem m)) with u
  have : φ (f u) = φ ((f u).re • 1 + (f u).im • .I) := by simp
  simp only [map_add, map_smul] at this
  apply Complex.ext <;> simp [this] <;> ring

variable {Z : Flow} (R : Rep Z) {ι : ℂˣ →ₜ* Z}

theorem finite_cosets (H : OpenSubgroup Z) : Finite (Z ⧸ H.1) := by
  have := QuotientGroup.discreteTopology H.isOpen
  refine finite_univ_iff.1 ((Z.isCompact_ker.image (QuotientGroup.continuous_mk (N := H.1))).finite_of_discrete.subset ?_)
  rintro ⟨z⟩ -
  exact ⟨z * Z.real (-Z.pos z), by simp [Z.pos_mul, Z.pos_real], QuotientGroup.mk_mul_of_mem z (Cells.real_mem H.isOpen _)⟩

theorem conj_units_mem (H : OpenSubgroup Z) (g : Z) (u : ℂˣ) : g * ι u * g⁻¹ ∈ H :=
  eq_univ_iff_forall.1 ((H.isClopen.preimage (f := fun u => g * ι u * g⁻¹) (by fun_prop)).eq_univ ⟨1, by simp⟩) u

theorem theta_mul {x y : Z} (h : x ∈ R.H ∨ y ∈ R.H) : R.Θ (x * y) = R.Θ x * R.Θ y := by
  by_cases a : x ∈ R.H <;> by_cases b : y ∈ R.H
  · have := map_mul R.ρ ⟨x, a⟩ ⟨y, b⟩
    simp only [MulMemClass.mk_mul_mk] at this
    simp only [Rep.Θ, a, b, mul_mem a b, dite_true, this, Z.pos_mul, mul_add, add_div, Real.exp_add, Complex.ofReal_mul, smul_mul_smul_comm]
    rfl
  · simp [Rep.Θ, b, mul_mem_cancel_left a]
  · simp [Rep.Θ, a, mul_mem_cancel_right b]
  · tauto

theorem theta_real (t : ℝ) : R.Θ (Z.real t) = Real.exp (R.a * t / 2) • 1 := by
  rw [Rep.Θ, dite_eq_left (show Z.real t ∈ R.H from Cells.real_mem R.H.isOpen t), R.ρ_real, Z.pos_real]; rfl

theorem theta_star {x : Z} (h : x ∈ R.H) : (R.Θ x)ᴴ = (Real.exp (R.a * Z.pos x) : ℂ) • R.Θ x⁻¹ := by
  have : R.ρ ⟨x⁻¹, inv_mem h⟩ = _ := map_inv R.ρ ⟨x, h⟩
  simp only [Rep.Θ, h, inv_mem h, dite_true, this, conjTranspose_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.exp_add, Z.pos_inv]
  congr 3; ring

theorem continuous_theta : Continuous R.Θ := by
  refine continuousOn_univ.1 (union_compl_self (R.H : Set Z) ▸ .union_of_isOpen ?_ ?_ R.H.isOpen R.H.isClosed.isOpen_compl)
  · refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr ?_ fun x => (dite_eq_left x.2).symm)
    exact .fun_smul (by fun_prop) R.ρ.continuous.subtype_val
  · exact continuousOn_const.congr fun x h => dite_eq_right h

theorem trace_mem (h : R.IsAlgebraic ι) (g z : Z) : (fun u => R.tr (g * ι u * z)) ∈ polys R.a := by
  let T (u) := R.Θ (g * ι u * g⁻¹)
  have mul (u x) : T u * R.Θ x = R.Θ (g * ι u * g⁻¹ * x) := (theta_mul R (.inl (conj_units_mem ..))).symm
  let V := span ℂ (range T)
  let l (A) : V →ₗ[ℂ] ℂ := traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ A ∘ₗ V.subtype
  have e (A) (X : V) : l A X = (X.1 * A).trace := rfl
  have := mem_of_separating (polys R.a) (fun u => (⟨T u, subset_span ⟨u, rfl⟩⟩ : V)) (fun v => l (T v)) (fun X s => ?_) (fun v => ?_) (l (R.Θ (g * z)))
  · simpa [e, mul, mul_assoc, Rep.tr] using this
  · suffices ∀ Y ∈ V, (X.1 * Yᴴ).trace = 0 from Subtype.ext (trace_mul_conjTranspose_self_eq_zero_iff.1 (this _ X.2))
    refine fun Y m => span_induction ?_ (by simp) (by simp +contextual [mul_add]) (by simp +contextual) m
    rintro _ ⟨u, rfl⟩
    rw [theta_star R (conj_units_mem ..)]
    simpa [e, T, mul_assoc] using s u⁻¹
  · obtain ⟨k, le, tr⟩ := h g
    convert sum_mem fun i (_ : i ∈ Finset.univ) => smul_mem _ (v.1 ^ k i * conj v.1 ^ (R.a - k i)) (monomial_mem (le i)) with u
    have : (T u * T v).trace = R.tr (g * ι (v * u) * g⁻¹) := by rw [mul, mul_comm v]; simp [Rep.tr, mul_assoc]
    rw [e, this, tr]; simp [mul_pow, mul_mul_mul_comm]

def translate : Z →* Module.End ℝ (Z → ℝ) where
  toFun z := LinearMap.funLeft ℝ ℝ (· * z)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

@[simp] theorem translate_apply (z : Z) (f : Z → ℝ) (x : Z) : translate z f x = f (x * z) := rfl

def translates (f : Z → ℝ) : Submodule ℝ (Z → ℝ) := span ℝ (range (translate · f))

theorem finite_translates (φ : ℂ →ₗ[ℝ] ℝ) : FiniteDimensional ℝ (translates fun z => φ (R.tr z)) := by
  have := finite_cosets R.H
  let l (q : Z ⧸ R.H.1) := LinearMap.pi fun x => φ ∘ₗ traceLinearMap _ ℝ ℂ ∘ₗ LinearMap.mulLeft ℝ (R.Θ (x * q.out))
  refine finiteDimensional_of_le (S₂ := ⨆ q, (l q).range) (span_le.2 (range_subset_iff.2 fun z => ?_))
  refine mem_iSup_of_mem (z : Z ⧸ R.H.1) ⟨R.Θ ((z : Z ⧸ R.H.1).out⁻¹ * z), funext fun x => ?_⟩
  simp [l, ← theta_mul R (.inr (QuotientGroup.eq.1 (z : Z ⧸ R.H.1).out_eq')), mul_assoc, Rep.tr]

theorem exists_of_finite {f : Z → ℝ} (fin : FiniteDimensional ℝ (translates f)) (ne : f ≠ 0) (c : Continuous f)
    (real : ∀ t z, f (z * Z.real t) = Real.exp (a * t / 2) * f z) (central : ∃ H : OpenSubgroup Z, ∀ h ∈ H, ∀ z, f (h * z * h⁻¹) = f z) :
    ∃ F : Coef Z, F.a = a ∧ F.f = f ∧ ∀ P : Submodule ℝ (Z → ℝ), (∀ x y, (fun z => f (x * z * y)) ∈ P) → ∀ i j, (F.M · i j) ∈ P := by
  let V := translates f
  have inv (z : Z) : V ≤ V.comap (translate z) := span_le.2 (range_subset_iff.2 fun y => subset_span ⟨z * y, by simp⟩)
  let T : Z →* Module.End ℝ V := ⟨⟨fun z => (translate z).restrict (inv z), by ext; simp⟩, fun _ _ => by ext; simp⟩
  let g (z : Z) : V := ⟨translate z f, subset_span ⟨z, rfl⟩⟩
  have Tg (x y) : T x (g y) = g (x * y) := by ext; simp [T, g]
  have gr (t z) : g (Z.real t * z) = Real.exp (a * t / 2) • g z := by ext; simp [g, Z.real_comm, real]
  have top : ⊤ ≤ span ℝ (g '' {z | Z.pos z = 0}) := by
    refine span_span_coe_preimage.ge.trans (span_le.2 ?_)
    rintro x ⟨z, e⟩
    obtain rfl : g z = x := Subtype.ext e
    rw [← Z.real_mul_phase z, gr]
    exact (span ℝ (g '' _)).smul_mem _ (subset_span ⟨_, Z.pos_phase z, rfl⟩)
  obtain ⟨D, B, h⟩ : ∃ (D : ℕ) (B : Module.Basis (Fin D) ℝ V), ∀ i, ∃ z, Z.pos z = 0 ∧ g z = B i := by
    have := Module.Finite.finite_basis (Module.Basis.ofSpan top)
    exact ⟨_, (Module.Basis.ofSpan top).reindex (Finite.equivFin _), fun i => Module.Basis.ofSpan_subset top ⟨_, (Module.Basis.reindex_apply ..).symm⟩⟩
  choose pt pos e using h
  let M : Z →* Matrix (Fin D) (Fin D) ℝ := (LinearMap.toMatrixAlgEquiv B).toMonoidHom.comp T
  have Me (z i j) : M z i j = B.repr (g (z * pt j)) i := by rw [← Tg, e]; exact LinearMap.toMatrixAlgEquiv_apply ..
  have Mv (z) : M z *ᵥ B.repr (g 1) = B.repr (g z) := (LinearMap.toMatrix_mulVec_repr B B (T z) _).trans (by rw [Tg, mul_one])
  let ev (x : Z) : V →ₗ[ℝ] ℝ := LinearMap.proj x ∘ₗ V.subtype
  have val (z) : (fun i => ev 1 (B i)) ⬝ᵥ M z *ᵥ B.repr (g 1) = f z := by
    rw [Mv, dotProduct_comm]; simpa [-Module.Basis.sum_repr, dotProduct, ev, g] using congrArg (ev 1) (B.sum_repr (g z))
  have mem (P : Submodule ℝ (Z → ℝ)) (h : ∀ x y, (fun z => f (x * z * y)) ∈ P) (i j) : (M · i j) ∈ P := by
    simp only [Me]
    exact mem_of_separating P (fun z => g (z * pt j)) ev (fun v s => Subtype.ext (funext s)) (fun x => by simpa [ev, g] using h x (pt j)) (B.coord i)
  refine ⟨⟨D, a, M, ?_, fun t => ?_, B.repr (g 1), fun i => ev 1 (B i), fun z => ne ?_, pt, pos, fun i => ?_, by simpa only [val]⟩, rfl, funext val, mem⟩
  · exact continuous_matrix (mem (continuousSubmodule Z ℝ ℝ) fun x y => show Continuous _ by fun_prop)
  · ext i j; simp [Me, gr, e, one_apply, Finsupp.single_apply, eq_comm]
  · ext x; simp [← val, z]
  · simp [Mv, e, Finsupp.single_eq_pi_single]

end FiniteCoverTheory.Isolation.Basics
