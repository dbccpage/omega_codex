import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Local
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NoncommutativeSeries
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ClassicalVectors

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.Main
open LT ConjugationScalar
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] [DecidableEq κ]
  (L : Cover B f κ) {d : Type} [Fintype d] [DecidableEq d] {ν : Type} [Fintype ν] [DecidableEq ν]
  {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅) {D : ℕ}

open MvPolynomial in
theorem sym_one : sym D (1 : Matrix d d C) = 1 := by
  ext k k'
  have : ∏ i, (X i : MvPolynomial d C) ^ k.1 i = monomial k.1 1 := by simp [monomial_eq]
  simp [sym, Matrix.one_apply, this, coeff_monomial]

open MvPolynomial in
theorem sym_mul (g h : Matrix d d C) : sym D (g * h) = sym D g * sym D h := by
  ext k k'
  let l (g : Matrix d d C) (i) : MvPolynomial d C := ∑ j, MvPolynomial.C (g i j) * X j
  have a : (∏ i, l g i ^ k.1 i).IsHomogeneous D := by
    have := IsHomogeneous.prod .univ (fun i => l g i ^ k.1 i) _ fun i _ =>
      (IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _).pow (k.1 i)
    simpa only [one_mul, (Finset.mem_finsuppAntidiag.1 k.2).1] using this
  have b : ∏ i, l (g * h) i ^ k.1 i = aeval (l h) (∏ i, l g i ^ k.1 i) := by
    simp only [l, map_prod, map_pow, map_sum, map_mul, aeval_X, aeval_C, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      algebraMap_eq, mul_assoc]
    exact Finset.prod_congr rfl fun i _ => by rw [Finset.sum_comm]
  change _ * coeff _ (∏ i, l (g * h) i ^ k.1 i) = ∑ m : Mon d D, g.det * coeff m.1 (∏ i, l g i ^ k.1 i) * (h.det * coeff k'.1 (∏ i, l h i ^ m.1 i))
  rw [b]
  generalize ∏ i, l g i ^ k.1 i = P at a
  have : P = ∑ m : Mon d D, monomial m.1 (coeff m.1 P) := by
    rw [Finset.sum_coe_sort _ fun m => monomial m (coeff m P)]
    ext m
    simpa [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, Finsupp.degree_eq_sum] using a.coeff_eq_zero (d := m)
  conv_lhs => rw [this, map_sum, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [aeval_monomial]; simp; ring

def ClassicalVectorOfSymbol (n : ℕ) (Φ : (d → WittVector p κ) → Mon d D → C) (α : Idx p d) : C := ∑ k, L.tv n (Φ · k) k.1 α

def pull (n : ℕ) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) (Φ : (d → WittVector p κ) → Mon d D → C)
    (x : d → WittVector p κ) : Mon d D → C := sym D (g⁻¹.map (B.type L.τ₀ n)) *ᵥ Φ (g *ᵥ x + b)

def Ana (n : ℕ) (Φ : (d → WittVector p κ) → Mon d D → C) : Prop := ∀ k, L.IsAnalytic n (Φ · k)

theorem generate (P : Matrix d d (WittVector p κ) → Prop) (h1 : ∀ S g, Tri S g → IsUnit g → P g)
    (h2 : ∀ g g', P g → P g' → P (g * g')) {g} (hg : IsUnit g) : P g := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ g, IsUnit g → WittVector.constantCoeff.mapMatrix g = M → P g) _ (isUnit_mat.1 hg) ?_ ?_ ?_ g hg rfl
  · intro v hv g hg e
    have e (i j) : WittVector.constantCoeff (g i j) = _ := congrFun₂ e i j
    refine h1 ∅ g ⟨?_, ?_⟩ hg <;> simp only [LT.isUnit_iff, p_dvd_iff, e]
    · simpa [Finset.prod_eq_zero_iff] using hv
    · exact fun i j h => .inr (by simp [h.symm])
  · intro ⟨a, b, hab, c⟩ g hg e
    have e (i j) : WittVector.constantCoeff (g i j) = _ := congrFun₂ e i j
    refine h1 {b} g ⟨?_, ?_⟩ hg <;> simp only [LT.isUnit_iff, p_dvd_iff, e] <;>
      simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply] <;> grind
  · intro M N hM _ a b g hg e
    obtain ⟨u, rfl⟩ : ∃ u : Matrix d d (WittVector p κ), WittVector.constantCoeff.mapMatrix u = M := ⟨M.map (WittVector.teichmuller p), rfl⟩
    obtain ⟨u, rfl⟩ := isUnit_mat.2 hM
    rw [← u.mul_inv_cancel_left g]
    exact h2 _ _ (a _ u.isUnit rfl) (b _ (u⁻¹.isUnit.mul hg) (by rw [map_mul, e, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]))

variable {L} {n : ℕ} (h7 : 7 ≤ p)

section scalar
variable {Φ : (d → WittVector p κ) → Mon d D → C} {g : Matrix d d (WittVector p κ)}

theorem Ana.pull (h : Ana L n Φ) (g b) : Ana L n (pull L n g b Φ) :=
  fun _ => .sum .univ _ fun k _ => (h k).comp g b

include h7
theorem TV_conv_and_decay (hΦ : Ana L n Φ) (h : ℕ) (hs : ∀ b, Φ b ≠ 0 → ∀ i, (p : WittVector p κ) ^ h ∣ b i)
    {ρ : B.T} (h1 : ‖(p : WittVector p κ) ^ h • L.ξ‖ < ‖ρ‖) (h2 : ‖ρ‖ < 1) :
    (B.teich n).Conv (fun _ => ρ) (ClassicalVectorOfSymbol L n Φ) ∧ (B.teich n).Decay f (fun _ => ρ) (ClassicalVectorOfSymbol L n Φ) := by
  have H (k : Mon d D) := Cover.testVector_converges_and_decays h7 (hΦ k) h (fun b e => hs b fun c => e (congrFun c k)) (ρ := fun _ => ρ) (fun _ => h1) (fun _ => h2) k.1
  have := And.intro (Teich.Conv.sum .univ 1 fun k _ => (H k).1) (Teich.Decay.sum .univ 1 fun k _ => (H k).2)
  simp only [Pi.one_apply, one_mul] at this
  exact this

theorem TV_pull_eq_op (hΦ : Ana L n Φ) {S} (hg : Tri S g) (hu : IsUnit g) (b) :
    ClassicalVectorOfSymbol L n (pull L n g b Φ) = L.op (B.teich n).tm (fun i => L.rad 0 ^ (if i ∈ S then 2 else 1)) (L.aff g b) 1 (ClassicalVectorOfSymbol L n Φ) := by
  ext α
  have A (b) := hg.adm b (L.rad_zero_bounds h7).1 (L.rad_zero_bounds h7).2
  have := op_sum (A b) .one .univ 1 (fun (k : Mon d D) _ => (Cover.testVector_converges_and_decays h7 (hΦ k) 0 (by simp) (by simpa using (A 1).cen) (A 1).lt k.1).1) α
  simp only [Pi.one_apply, one_mul] at this
  refine Eq.trans ?_ this.symm
  refine (Finset.sum_congr rfl fun k' _ => Cover.testVector_sum h7 .univ _ (fun k _ => (hΦ k).comp g b) k'.1 α).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Cover.testVector_comp_affine h7 (hΦ k) S g b hg.1 hg.2, Finset.mul_sum, mul_left_comm (sym D (g⁻¹.map _) _ _)]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply]
  rw [← sym_mul, ← Matrix.map_mul, g.mul_nonsing_inv (g.isUnit_iff_isUnit_det.1 hu), Matrix.map_one _ (map_zero _) (map_one _), sym_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem op_TV_eq_TV_pull (hΦ : Ana L n Φ) (hg : Tri ∅ g) (hu : IsUnit g) (b) :
    L.op (B.teich n).tm (fun _ => L.rad 0) (L.aff g b) 1 (ClassicalVectorOfSymbol L n Φ) = ClassicalVectorOfSymbol L n (pull L n g b Φ) := by
  simp [TV_pull_eq_op h7 hΦ hg hu]

variable (L) in
theorem transport {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] (τ : Teich p B.T R)
    {𝔼 : Type} [NormedAddCommGroup 𝔼] [Module R 𝔼] [IsBoundedSMul R 𝔼] [CompleteSpace 𝔼] [IsUltrametricDist 𝔼] (hu : IsUnit g) :
    ∀ a : Idx p d → 𝔼, IsConvergentPrincipalPart τ a → ∃ a' : Idx p d → 𝔼, IsConvergentPrincipalPart τ a' ∧ ∀ n (φ : R →+* C) (Ψ : 𝔼 →SL[φ] C) D (Φ : _ → Mon d D → C),
      Spec τ (B.teich n) φ → Ana L n Φ → (ClassicalVectorOfSymbol L n Φ = fun α => Ψ (a α)) → ClassicalVectorOfSymbol L n (pull L n g 0 Φ) = fun α => Ψ (a' α) := by
  revert g
  apply generate
  · intro S g hg hu a ha
    obtain ⟨a', h1, h2⟩ := ha.op C hg (hg.adm 0 (L.rad_zero_bounds h7).1 (L.rad_zero_bounds h7).2) .one
    exact ⟨a', h1, fun n φ Ψ D Φ sp hΦ e => by rw [TV_pull_eq_op h7 hΦ hg hu, e, h2 _ _ _ sp]⟩
  · intro g g' h h' a ha
    obtain ⟨a', h1, h2⟩ := h a ha
    obtain ⟨a'', h3, h4⟩ := h' a' h1
    refine ⟨a'', h3, fun n φ Ψ D Φ sp hΦ e => ?_⟩
    rw [← h4 n φ Ψ D _ sp (hΦ.pull g 0) (h2 n φ Ψ D Φ sp hΦ e)]
    congr 1; ext1 x
    simp only [pull, Matrix.mul_inv_rev, Matrix.map_mul, sym_mul, add_zero, Matrix.mulVec_mulVec]
end scalar

theorem isUnit_operator_matrix (g g' : 𝔅ˣ) : IsUnit (O.mat g g') := by
  rw [Order.mat, LinearMap.isUnit_toMatrix_iff, Module.End.isUnit_iff]
  exact (Units.mulRight_bijective g'⁻¹).comp (Units.mulLeft_bijective g)

theorem dvd_symm (h : ℕ) (b : d → WittVector p κ) : (p : 𝔅) ^ h ∣ O.b.equivFun.symm b ↔ ∀ i, (p : WittVector p κ) ^ h ∣ b i := by
  rw [dvd_def, O.b.equivFun.symm.surjective.exists]
  simp only [ppow_mul κ (𝔅 := 𝔅), ← map_smul, EmbeddingLike.apply_eq_iff_eq, funext_iff, Pi.smul_apply, smul_eq_mul]
  exact (Classical.skolem (p := fun i c => b i = (p : WittVector p κ) ^ h * c)).symm

open Classical in
def cut (Φ : Mon d D → 𝔅 → Matrix ν ν C) (h : ℕ) (y : 𝔅) (i j : ν) (b : d → WittVector p κ) (k : Mon d D) : C :=
  if (p : 𝔅) ^ h ∣ O.b.equivFun.symm b - y then Φ k (O.b.equivFun.symm b) i j else 0

variable (L n) in
def piece (Φ : Mon d D → 𝔅 → Matrix ν ν C) (h : ℕ) (y : 𝔅) (α : Idx p d) : Matrix ν ν C :=
  .of fun i j => ClassicalVectorOfSymbol L n (cut O Φ h y i j) α

variable {O} {U : 𝔅ˣ → Matrix ν ν C} {Φ : Mon d D → 𝔅 → Matrix ν ν C}

theorem analytic_cut_of_isSymbol (hΦ : IsSymbol L O n D U Φ) (h y i j) : Ana L n (cut O Φ h y i j) := fun k =>
  (hΦ.analytic k i j).indicator {b | (p : 𝔅) ^ h ∣ O.b.equivFun.symm b - y} h fun b hb a ha => by
    change (p : 𝔅) ^ h ∣ _
    rw [map_add, add_sub_right_comm]; exact dvd_add hb ((dvd_symm O h a).2 ha)

include h7
theorem pull_cut (hΦ : IsSymbol L O n D U Φ) {h : ℕ} (g g' : 𝔅ˣ) (y : 𝔅) (hy : (p : 𝔅) ^ h ∣ g * y * ↑g'⁻¹ - 1) (i j : ν) :
    ClassicalVectorOfSymbol L n (pull L n (O.mat g g') 0 (cut O Φ h 1 i j)) =
      fun α => ∑ e : ν × ν, U g i e.1 * U g'⁻¹ e.2 j * ClassicalVectorOfSymbol L n (cut O Φ h y e.1 e.2) α := by
  have : pull L n (O.mat g g') 0 (cut O Φ h 1 i j) = fun b k => ∑ e : ν × ν, U g i e.1 * U g'⁻¹ e.2 j * cut O Φ h y e.1 e.2 b k := by
    ext1 b
    obtain ⟨x, rfl⟩ := O.b.equivFun.surjective b
    have l (a : 𝔅) {x : 𝔅} : (p : 𝔅) ^ h ∣ x → (p : 𝔅) ^ h ∣ a * x :=
      fun ⟨c, e⟩ => ⟨a * c, by rw [e, ((Nat.cast_commute p a).pow_left h).left_comm]⟩
    have e : (p : 𝔅) ^ h ∣ g * x * ↑g'⁻¹ - 1 ↔ (p : 𝔅) ^ h ∣ x - y := by
      rw [← dvd_sub_left hy, sub_sub_sub_cancel_right, ← sub_mul, ← mul_sub, Units.dvd_mul_right]
      exact ⟨fun c => by simpa using l ↑g⁻¹ c, l g⟩
    rw [pull, add_zero, mat_mulVec]
    have : cut O Φ h 1 i j (O.b.equivFun (g * x * ↑g'⁻¹)) = sym D ((O.mat g g').map (B.type L.τ₀ n)) *ᵥ
        fun k => ∑ e : ν × ν, U g i e.1 * U g'⁻¹ e.2 j * cut O Φ h y e.1 e.2 (O.b.equivFun x) k := by
      ext k
      simp only [cut, Matrix.mulVec, dotProduct]
      rw [O.b.equivFun.symm_apply_apply, O.b.equivFun.symm_apply_apply, hΦ.equivariant]
      by_cases c : (p : 𝔅) ^ h ∣ x - y
      · simp only [if_pos c, if_pos (e.2 c), Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right,
          mul_right_comm _ (U g'⁻¹ _ _)]
      · simp [if_neg c, if_neg (e.not.2 c)]
    rw [this, Matrix.mulVec_mulVec, ← sym_mul, ← Matrix.map_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_operator_matrix O g g')), Matrix.map_one _ (map_zero _) (map_one _),
      sym_one, Matrix.one_mulVec]
  ext α
  simp only [this, ClassicalVectorOfSymbol, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Cover.testVector_sum h7 _ _ (fun e _ => analytic_cut_of_isSymbol hΦ h y _ _ k) _ _

variable (L O ν) in
theorem exists_reps (h : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (y : ι → 𝔅ˣ), ∀ n D U (Φ : Mon d D → 𝔅 → Matrix ν ν C),
    IsSymbol L O n D U Φ → ∀ α, testVector L O n Φ α = ∑ i, piece L O n Φ h (y i) α := by
  classical
  let r (x : 𝔅ˣ) (i : d) := WittVector.truncate h (O.b.equivFun x i)
  have hr (x y : 𝔅ˣ) : (p : 𝔅) ^ h ∣ x - y ↔ r x = r y := by
    rw [← O.b.equivFun.symm_apply_apply (x - y), dvd_symm, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero, ← WittVector.mem_ker_truncate, map_sub]
    exact RingHom.sub_mem_ker_iff _
  refine ⟨Set.range r, inferInstance, Set.rangeSplitting r, fun n D U Φ hΦ α => ?_⟩
  ext i j
  simp only [testVector, piece, ClassicalVectorOfSymbol, Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Cover.testVector_sum h7 .univ 1 (fun (y : Set.range r) _ => analytic_cut_of_isSymbol hΦ h (Set.rangeSplitting r y).val i j k) k.1 α
  simp only [Pi.one_apply, one_mul] at this
  rw [← this]
  congr 1; ext b
  simp only [cut]
  generalize O.b.equivFun.symm b = x
  by_cases c : IsUnit x
  · obtain ⟨x, rfl⟩ := c
    simp only [hr, Set.apply_rangeSplitting]
    rw [Fintype.sum_eq_single ⟨r x, x, rfl⟩ fun y e => if_neg fun c => e (Subtype.ext c.symm), if_pos rfl]
  · simp [hΦ.support k x c]

end
end ArtinSoluble.P.Phase.Main
