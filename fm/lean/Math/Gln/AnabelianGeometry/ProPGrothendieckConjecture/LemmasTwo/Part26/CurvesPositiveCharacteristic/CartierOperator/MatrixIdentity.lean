import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.CartierOperator.CoefficientFunctionals

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res MvPowerSeries AbsoluteGrothendieck.ClassGroupPTorsion.C TensorProduct Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
def coeffFrobenius (k : Type) [Field k] (g p : ℕ) [Fact p.Prime] [CharP k p] : MvPowerSeries (Fin g) k →+* MvPowerSeries (Fin g) k := MvPowerSeries.map (frobenius k p)
section
variable {k : Type} [Field k] [IsAlgClosed k] {g : ℕ} (p : ℕ) [hp : Fact p.Prime] [CharP k p]
theorem coeffFrobenius_surjective : Function.Surjective (coeffFrobenius k g p) := fun f => by
  choose z hz using fun e => IsAlgClosed.exists_pow_nat_eq (coeff e f) hp.out.pos
  obtain ⟨f', hf'⟩ : ∃ f' : MvPowerSeries (Fin g) k, ∀ e, coeff e f' = z e := ⟨z, fun _ => rfl⟩
  exact ⟨f', by
    ext e
    rw [coeffFrobenius, coeff_map, hf']
    exact hz e⟩
omit [IsAlgClosed k] in
theorem coeffFrobenius_injective : Function.Injective (coeffFrobenius k g p) := fun a b h => by
  ext e
  have := congrArg (coeff e) h
  rw [coeffFrobenius, coeff_map, coeff_map] at this
  exact frobenius_inj k p this
omit [IsAlgClosed k] in
theorem constantCoeff_coeffFrobenius (f : MvPowerSeries (Fin g) k) : constantCoeff (coeffFrobenius k g p f) = constantCoeff f ^ p := by
  rw [coeffFrobenius, constantCoeff_map, frobenius_def]
end
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {g : ℕ} {d : Derivation k Y.F Y.F} {K D : Dv k Y.F} {n a a' m : ℕ} [hp : Fact (n + 1).Prime] [CharP k (n + 1)]
theorem operator_matrix_pow_exact_form_eq_zero (c : Y.F →+ Y.F) (h1 : ∀ h z, c (z ^ (n + 1) * h) = z * c h) {E E' : Dv k Y.F} (bh : Module.Basis (Fin a) k (RiemannRochSubmodule₅ E)) (bw : Module.Basis (Fin a') k (RiemannRochSubmodule₅ E'))
    (cw : ∀ h : RiemannRochSubmodule₅ E, c h ∈ RiemannRochSubmodule₅ E') (w : RiemannRochSubmodule₅ E) (hw : c w = 0) (b : Fin a') : ∑ j, bw.repr ⟨c (bh j), cw (bh j)⟩ b ^ (n + 1) * bh.repr w j = 0 := by
  choose ν hν using fun j => IsAlgClosed.exists_pow_nat_eq (bh.repr w j) (Nat.succ_pos n)
  have s1 : (w : Y.F) = ∑ j, algebraMap k Y.F (ν j) ^ (n + 1) * (bh j : Y.F) := by
    have := congrArg Subtype.val (bh.sum_repr w)
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, hν, Algebra.smul_def]
  rw [s1, map_sum] at hw
  simp only [h1] at hw
  have s3 : ∑ j, ν j • (⟨c (bh j), cw (bh j)⟩ : RiemannRochSubmodule₅ E') = 0 := Subtype.ext (by
    simpa [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] using hw)
  have s4 : ∑ j, ν j * bw.repr ⟨c (bh j), cw (bh j)⟩ b = 0 := by
    have := congrArg (fun z => bw.repr z b) s3
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact this
  have s5 := congrArg (· ^ (n + 1)) s4
  simp only [sum_pow_char (n + 1), mul_pow, hν, zero_pow (Nat.succ_ne_zero n)] at s5
  rw [← s5]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
def lastComponentProjection (k : Type) [Field k] (g n : ℕ) : Matrix (Fin g × Fin (0 + 1)) (Fin g × Fin (n + 1)) (MvPowerSeries (Fin g) k) := Matrix.of fun x y => if y = (x.1, Fin.last n) then 1 else 0
omit [IsAlgClosed k] hp [CharP k (n + 1)] in
theorem lastComponentProjection_mulVec_single (o : Fin g) : lastComponentProjection k g n *ᵥ Pi.single (o, Fin.last n) 1 = Pi.single (o, Fin.last 0) 1 := by
  ext1 x
  obtain ⟨i, r⟩ := x
  obtain rfl : r = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 r.2)
  rw [Matrix.mulVec_single_one]
  by_cases h : i = o
  · subst h
    simp [lastComponentProjection]
  · simp [lastComponentProjection, h, Ne.symm h]
variable {P : Fin g → Place k Y.F} {u : Fin g → Y.F} {θ : Fin g → Y.F →ₐ[k] LaurentSeries k}
def operatorMatrixPow (c : Y.F →+ Y.F) {E E' : Dv k Y.F} (bh : Module.Basis (Fin a) k (RiemannRochSubmodule₅ E)) (bw : Module.Basis (Fin a') k (RiemannRochSubmodule₅ E')) (cw : ∀ h : RiemannRochSubmodule₅ E, c h ∈ RiemannRochSubmodule₅ E') (g p : ℕ) :
    Matrix (Fin a') (Fin a) (MvPowerSeries (Fin g) k) := Matrix.of fun b j => C (bw.repr ⟨c (bh j), cw (bh j)⟩ b ^ p)
omit [IsAlgClosed k] in
theorem lastComponentProjection_mul_componentMatrix (H : ijD d K D P u θ) (c : Y.F →+ Y.F) (h0 : ∀ h, c h ^ (n + 1) = -d^[n + 1 - 1] h) {E E' : Dv k Y.F} (bh : Module.Basis (Fin a) k (RiemannRochSubmodule₅ E)) (bw : Module.Basis (Fin a') k (RiemannRochSubmodule₅ E'))
    (cw : ∀ h : RiemannRochSubmodule₅ E, c h ∈ RiemannRochSubmodule₅ E') : lastComponentProjection k g n * componentMatrix θ (n + 1) bh =
      (componentMatrix θ (0 + 1) bw).map (coeffFrobenius k g (n + 1)) * operatorMatrixPow c bh bw cw g (n + 1) := by
  refine Matrix.ext fun x j => ?_
  have l : (lastComponentProjection k g n * componentMatrix θ (n + 1) bh) x j = al θ (n + 1) x.1 n (bh j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x.1, Fin.last n) (fun y _ hy => by simp [lastComponentProjection, hy]) (by simp)]
    simp [lastComponentProjection, componentMatrix, componentVector_apply]
  have e2 : componentVector θ (0 + 1) (c (bh j)) x = ∑ b, componentVector θ (0 + 1) (bw b : Y.F) x * C (bw.repr ⟨c (bh j), cw (bh j)⟩ b) :=
    congrFun (componentVector_eq_mulVec θ (0 + 1) bw ⟨c (bh j), cw (bh j)⟩) x
  have r : ((componentMatrix θ (0 + 1) bw).map (coeffFrobenius k g (n + 1)) * operatorMatrixPow c bh bw cw g (n + 1)) x j =
      coeffFrobenius k g (n + 1) (componentVector θ (0 + 1) (c (bh j)) x) := by
    rw [Matrix.mul_apply, e2, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    congr 1
    rw [coeffFrobenius, MvPowerSeries.map_C]
    rfl
  have z : ((x.2 : Fin (0 + 1)) : ℕ) = 0 := Nat.lt_one_iff.1 x.2.2
  rw [l, r, componentVector_apply, z]
  exact (map_frobenius_component_series θ (n + 1) x.1 (c (bh j)) (bh j) (cartier_coeff_pow H (n + 1) c h0 x.1 (bh j))).symm
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
