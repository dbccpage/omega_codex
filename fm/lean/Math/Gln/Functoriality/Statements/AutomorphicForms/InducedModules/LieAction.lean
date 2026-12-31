import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.Stab
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin')
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
section mat
variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
theorem lev_N {a b : Fin (∑ i, m i)} (h : (finSigmaFinEquiv.symm a).1 < (finSigmaFinEquiv.symm b).1) (z : 𝕜) (t : ℝ) :
    HasLeviBlocks (matrixExpGL (single a b z) t) (1 : ∀ i, GL (Fin (m i)) 𝕜) := by
  have ne : a ≠ b := by rintro rfl; exact h.false
  refine ⟨fun x y e => ?_, fun i x y => ?_⟩
  · rw [LocalHarmonicAnalysis.Lr.P.exp_s, if_neg ne, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false),
      single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact (h.trans e).false), add_zero]
  · rw [LocalHarmonicAnalysis.Lr.P.exp_s, if_neg ne, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨e1, e2⟩; subst e1 e2; simp at h)]
    simp [one_apply]
theorem lev_L (i : Fin r) (a b : Fin (m i)) (z : 𝕜) (t : ℝ) :
    HasLeviBlocks (matrixExpGL (single (finSigmaFinEquiv (n := m) ⟨i, a⟩) (finSigmaFinEquiv (n := m) ⟨i, b⟩) z) t)
      (Pi.mulSingle i (matrixExpGL (single a b z) t)) := by
  refine ⟨fun x y e => ?_, fun l x y => ?_⟩
  · rw [LocalHarmonicAnalysis.Lr.P.exp_s, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false),
      single_apply_of_ne _ _ _ _ _ (by rintro ⟨e1, e2⟩; subst e1 e2; simp at e), add_zero]
  · by_cases hl : l = i
    · subst hl
      simp [LocalHarmonicAnalysis.Lr.P.exp_s, one_apply, single_apply]
    · rw [Pi.mulSingle_eq_of_ne hl, LocalHarmonicAnalysis.Lr.P.exp_s, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
        rintro ⟨e1, e2⟩; simp at e1; exact hl e1.1.symm)]
      simp [one_apply]
end mat
section flow
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
def IsLinearOneParameterFlow (j : GLFin n 𝕜 →* GK K n) : Prop :=
  ∃ L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n, ∀ X t, j (matrixExpGL X t) = ((RankinSelbergTheory.S1.eX (L X) t, 1) : GK K n)
variable {j : GLFin n 𝕜 →* GK K n}
theorem hd (hj : IsLinearOneParameterFlow j) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GK K n) :
    HasDerivAt (fun t => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0 := by
  obtain ⟨L, hL⟩ := hj
  have d := RankinSelbergTheory.S1.hasDerivAt_lieDerivative hs (L X) g 0
  rw [AutomorphicRepComparison.DeterminantTwist₂.e0, mul_one] at d
  rw [AutomorphicRepComparison.DeterminantTwist₂.lie_of (hL X) hs]
  simpa only [hL] using d
theorem lie_add (hj : IsLinearOneParameterFlow j) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    lieDerivativeAlong j (X + Y) φ = lieDerivativeAlong j X φ + lieDerivativeAlong j Y φ := by
  obtain ⟨L, hL⟩ := hj
  funext g
  rw [Pi.add_apply, AutomorphicRepComparison.DeterminantTwist₂.lie_of (hL _) hs, AutomorphicRepComparison.DeterminantTwist₂.lie_of (hL X) hs, AutomorphicRepComparison.DeterminantTwist₂.lie_of (hL Y) hs]
  simp only [RankinSelbergTheory.S1.dX, map_add]
theorem lie_zero (hj : IsLinearOneParameterFlow j) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) : lieDerivativeAlong j 0 φ = 0 := by
  have := lie_add hj hs 0 0
  rw [add_zero] at this
  exact (left_eq_add.1 this)
theorem isLinearOneParameterFlow_real (w : RP K) : IsLinearOneParameterFlow (K := K) (n := n) (jR w) := ⟨
  { toFun := fun X => (fun w' => if w' = w then X else 0, 0)
    map_add' := fun X Y => by
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
      funext w'; by_cases e : w' = w <;> simp [e]
    map_smul' := fun c X => by
      simp only [Prod.smul_mk, smul_zero, RingHom.id_apply, Prod.mk.injEq, and_true]
      funext w'; by_cases e : w' = w <;> simp [e] }, fun X t => by
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) rfl
  · by_cases e : w' = w
    · subst e
      simp [jR, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, matrixExpGL]
    · simp [jR, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e, Pi.mulSingle_eq_of_ne]
  · simp [jR, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]⟩
theorem isLinearOneParameterFlow_complex (w : CP K) : IsLinearOneParameterFlow (K := K) (n := n) (jC w) := ⟨
  { toFun := fun X => (0, fun w' => if w' = w then X else 0)
    map_add' := fun X Y => by
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
      funext w'; by_cases e : w' = w <;> simp [e]
    map_smul' := fun c X => by
      simp only [Prod.smul_mk, smul_zero, RingHom.id_apply, Prod.mk.injEq, true_and]
      funext w'; by_cases e : w' = w <;> simp [e] }, fun X t => by
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) rfl
  · simp [jC, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
  · by_cases e : w' = w
    · subst e
      simp [jC, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, matrixExpGL]
    · simp [jC, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e, Pi.mulSingle_eq_of_ne]⟩
end flow
section prods
variable {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)]
theorem prods_der (S : ∀ i, Set (H i → ℂ)) (i : Fin r) (c : ℝ → H i)
    (hS : ∀ φ ∈ S i, ∃ φ' ∈ S i, ∀ g, HasDerivAt (fun t => φ (g * c t)) (φ' g) 0) :
    ∀ u ∈ prods S, ∃ u' ∈ prods S, ∀ y, HasDerivAt (fun t => u (y * Pi.mulSingle i (c t))) (u' y) 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨φ, hφ, rfl⟩ := hu
    obtain ⟨φ', h1, h2⟩ := hS _ (hφ i)
    refine ⟨fun y => ∏ l, (Function.update φ i φ' l) (y l), Submodule.subset_span ⟨_, fun l => ?_, rfl⟩, fun y => ?_⟩
    · by_cases e : l = i
      · subst e; simpa using h1
      · simpa [e] using hφ l
    · have e1 : ∀ t, ∏ l, φ l ((y * Pi.mulSingle i (c t)) l) =
          φ i (y i * c t) * ∏ l ∈ Finset.univ.erase i, φ l (y l) := fun t => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun l hl => ?_
          simp [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hl)]
      have e2 : ∏ l, (Function.update φ i φ' l) (y l) = φ' (y i) * ∏ l ∈ Finset.univ.erase i, φ l (y l) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun l hl => ?_
          simp [Finset.ne_of_mem_erase hl]
      simp only [e1, e2]
      exact (h2 (y i)).mul_const _
  | zero => exact ⟨0, zero_mem _, fun y => by simp only [Pi.zero_apply]; exact hasDerivAt_const _ _⟩
  | add u v _ _ hu hv =>
    obtain ⟨u', a1, a2⟩ := hu
    obtain ⟨v', b1, b2⟩ := hv
    exact ⟨u' + v', add_mem a1 b1, fun y => (a2 y).add (b2 y)⟩
  | smul c u _ hu =>
    obtain ⟨u', a1, a2⟩ := hu
    exact ⟨c • u', Submodule.smul_mem _ c a1, fun y => (a2 y).const_mul c⟩
end prods
end InducedModule.Stab
