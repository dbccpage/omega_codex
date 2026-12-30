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

namespace CasimirLaplacianEnv
open UniversalEnvelopingAlgebra (ι)
section
variable {L : Type} [LieRing L] [LieAlgebra ℝ L]
theorem ind {p : UniversalEnvelopingAlgebra ℝ L → Prop} (a : ∀ c, p (algebraMap ℝ _ c)) (i : ∀ x, p (ι ℝ x))
    (m : ∀ x y, p x → p y → p (x * y)) (s : ∀ x y, p x → p y → p (x + y)) (u) : p u := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℝ L t = u := Quotient.exists_rep u
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact a c
  | ι x => exact i x
  | mul x y hx hy => rw [map_mul]; exact m _ _ hx hy
  | add x y hx hy => rw [map_add]; exact s _ _ hx hy
theorem central {z : UniversalEnvelopingAlgebra ℝ L} (h : ∀ x, Commute (ι ℝ x) z) : z ∈ Subalgebra.center ℝ _ :=
  Subalgebra.mem_center_iff.2 (ind (p := fun u => Commute u z) (fun c => Algebra.commutes c z) h (fun _ _ => Commute.mul_left) fun _ _ => Commute.add_left)
theorem words (u : UniversalEnvelopingAlgebra ℝ L) : ∃ p : List L →₀ ℝ, (p.sum fun w c => c • (w.map (ι ℝ)).prod) = u := by
  rw [← Finsupp.mem_span_range_iff_exists_finsupp]
  induction u using ind with
  | a c => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  | i x => exact Submodule.subset_span ⟨[x], by simp⟩
  | m x y hx hy =>
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact ⟨v ++ w, by simp⟩
  | s x y hx hy => exact add_mem hx hy
end

section
variable {B : Type} [Ring B] [Algebra ℝ B] (he : IsCasimirFamily e) (d : Lie k n →ₗ[ℝ] B)
def σ : Lie k n →ₗ[ℝ] Lie k n := { toFun := star, map_add' := star_add, map_smul' := fun a x => by simp }
include he
theorem casimir (h : ∀ X Y, d (X * Y - Y * X) = d X * d Y - d Y * d X) (Y : Lie k n) : Commute (d Y) (∑ i, d (e i) * d (star (e i))) := by
  obtain ⟨a, b⟩ := (he.2 B ((LinearMap.mul ℝ B).compl₁₂ d d)).2 Y
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at a b
  have : ∀ i, d Y * (d (e i) * d (star (e i))) - d (e i) * d (star (e i)) * d Y =
      d (Y * e i) * d (star (e i)) - d (e i * Y) * d (star (e i)) + (d (e i) * d (Y * star (e i)) - d (e i) * d (star (e i) * Y)) := fun i => by
    rw [← sub_mul, ← mul_sub, ← map_sub, ← map_sub, h, h]; noncomm_ring
  rw [commute_iff_eq, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, a, b]; abel
theorem split : ∑ i, d (e i - star (e i)) * d (e i - star (e i)) =
    ∑ i, d (e i) * d (e i) + ∑ i, d (e i) * d (e i) - (∑ i, d (e i) * d (star (e i)) + ∑ i, d (e i) * d (star (e i))) := by
  have a := (he.2 B ((LinearMap.mul ℝ B).compl₁₂ d d)).1
  have b := (he.2 B ((LinearMap.mul ℝ B).compl₁₂ d (d.comp σ))).1
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, σ, LinearMap.coe_mk, AddHom.coe_mk, star_star] at a b
  simp only [map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, a, b]; abel
theorem conjugation₂ (d' : Lie k n →ₗ[ℝ] B) (y : (Lie k n)ˣ) :
    ∑ i, d (y.inv * e i * y.val) * d' (y.inv * star (e i) * y.val) = ∑ i, d (e i) * d' (star (e i)) := by
  have a := ((he.2 B ((LinearMap.mul ℝ B).compl₁₂ (d.comp (LinearMap.mulRight ℝ y.val))
    (d'.comp ((LinearMap.mulRight ℝ y.val).comp (LinearMap.mulLeft ℝ y.inv))))).2 y.inv).1
  have b := ((he.2 B ((LinearMap.mul ℝ B).compl₁₂ d (d'.comp (LinearMap.mulLeft ℝ y.inv)))).2 y.val).2
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at a b
  rw [a]
  simp only [mul_assoc, y.inv_val, mul_one]
  rw [b]
  simp only [← mul_assoc, y.inv_val, one_mul]
theorem sum_sq_conj_unitary_eq (y : (Lie k n)ˣ) (u : y.val ∈ unitary (Lie k n)) :
    ∑ i, d (y.inv * e i * y.val) * d (y.inv * e i * y.val) = ∑ i, d (e i) * d (e i) := by
  have a := conjugation₂ he d (d.comp σ) y
  have : y.inv = star y.val := Units.inv_eq_of_mul_eq_one_left u.1
  rw [this] at a ⊢
  simpa only [LinearMap.comp_apply, σ, LinearMap.coe_mk, AddHom.coe_mk, star_star, star_mul, mul_assoc] using a
end
theorem R_sum (y : G k n) (f : Fin r → G k n → ℂ) : R y (∑ i, f i) = ∑ i, R y (f i) := funext fun g => by simp [R]
end CasimirLaplacianEnv

open CasimirLaplacianEnv UniversalEnvelopingAlgebra in
theorem lf_env (hn : 0 < n) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) :
    St_env e := by
  obtain ⟨-, -, hc, P, d, hP, hd, hb⟩ := h3
  have two : ∀ (a b : Fin r → Lie k n) (φ : P), ∑ i, D (a i) (D (b i) φ.1) = ((∑ i, d (a i) * d (b i)) φ).1 := fun a b φ => by
    simp only [LinearMap.sum_apply, Submodule.coe_sum, Module.End.mul_apply, hd]
  let l := lift ℝ ({ d with map_lie' := fun {X Y} => hb X Y } : Lie k n →ₗ⁅ℝ⁆ Module.End ℂ P)
  have hl : ∀ X, l (ι ℝ X) = d X := fun X => lift_ι_apply _ _ X
  have hw : ∀ (w : List (Lie k n)) (φ : P), w.foldr D φ.1 = (l (w.map (ι ℝ)).prod φ).1 := fun w φ => by
    induction w with
    | nil => rw [List.map_nil, List.prod_nil, map_one]; rfl
    | cons X w ih => rw [List.map_cons, List.prod_cons, map_mul, hl, Module.End.mul_apply, hd, ← ih]; rfl
  have ha : ∀ p (φ : P), act p φ.1 = (l (p.sum fun w c => c • (w.map (ι ℝ)).prod) φ).1 := fun p φ => by
    simp only [act, Finsupp.sum, hw, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
  have hR : ∀ (a b : Fin r → Lie k n) (φ : P) y, ∑ i, D (a i) (D (b i) (R y φ.1)) =
      R y ((∑ i, d ((infPart y).inv * a i * (infPart y).val) * d ((infPart y).inv * b i * (infPart y).val)) φ).1 := fun a b φ y => by
    rw [← two, R_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [((hc _ ((hP _).1 φ.2)).2.2 y).2, ← hd, ((hc _ ((hP _).1 (d _ φ).2)).2.2 y).2]
  intro φ h
  lift φ to P using (hP _).2 h
  refine ⟨?_, fun m => ?_, fun X => ⟨?_, fun p hp => ?_⟩, fun y => ⟨?_, fun u => ?_⟩⟩
  · rw [LieLaplacian, CasimirOperator₃, CompactLaplacian, two, two, two, split he]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Submodule.coe_sub, Submodule.coe_add]
    module
  · obtain ⟨p, hp⟩ := words ((∑ i, ι ℝ (e i) * ι ℝ (star (e i))) ^ m)
    refine ⟨p, ?_, ?_⟩
    · rw [InCentre, hp]
      exact pow_mem (central (casimir he (ι ℝ).toLinearMap fun X Y => (ι ℝ).map_lie X Y)) m
    · rw [ha, hp, map_pow, map_sum]
      simp only [map_mul, hl]
      clear hp h
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, CasimirOperator₃, two, pow_succ']; rfl
  · rw [CasimirOperator₃, CasimirOperator₃, ← hd, two, two, ← hd, ← Module.End.mul_apply, ← (casimir he d hb X).eq]; rfl
  · rw [← hd, ha, ha, ← hd, ← Module.End.mul_apply, ← hl, ← map_mul, ← Subalgebra.mem_center_iff.1 hp, map_mul]; rfl
  · rw [CasimirOperator₃, CasimirOperator₃, hR, two, conjugation₂ he]
  · rw [LieLaplacian, LieLaplacian, hR, two, sum_sq_conj_unitary_eq he d _ u]
end GeneralLinearForms.BorelJacquet
