import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix Polynomial C
open scoped Classical
variable {K n m r : Type} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
def intIndicator (z : K) : K := if ∃ k : ℤ, z = k then 1 else 0
theorem intIndicator_intCast_add (k : ℤ) (z : K) : intIndicator (k + z) = intIndicator z :=
  if_congr ⟨fun ⟨a, e⟩ => ⟨a - k, by rw [Int.cast_sub, ← e, add_sub_cancel_left]⟩, fun ⟨a, e⟩ => ⟨k + a, by rw [e, Int.cast_add]⟩⟩ rfl rfl
theorem genEigenvector_induction_add [IsAlgClosed K] (T : Matrix n n K) (P : (n → K) → Prop) (h : ∀ z v, C.IsGeneralizedEigenvector T z v → P v) (a : ∀ v w, P v → P w → P (v + w)) (v) : P v :=
  Submodule.iSup_induction (fun z => Module.End.maxGenEigenspace (toLin' T) z) (motive := P) (by rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial)
    (fun z v g => h z v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 g)) (h 0 0 ⟨0, mulVec_zero _⟩) a
theorem genEigenvector_bilinear_add_weights (B : (n → K) →ₗ[K] (m → K) →ₗ[K] r → K) {a : Matrix n n K} {b : Matrix m m K} {c : Matrix r r K} (h : ∀ x y, c *ᵥ B x y = B (a *ᵥ x) y + B x (b *ᵥ y))
    {z w x y} (s : C.IsGeneralizedEigenvector a z x) (t : C.IsGeneralizedEigenvector b w y) : C.IsGeneralizedEigenvector c (z + w) (B x y) := by
  obtain ⟨k, s⟩ := s
  obtain ⟨l, t⟩ := t
  induction k generalizing x y l with
  | zero => exact ⟨0, by simp [show x = 0 by simpa using s]⟩
  | succ k i =>
    induction l generalizing y with
    | zero => exact ⟨0, by simp [show y = 0 by simpa using t]⟩
    | succ l j =>
      have u := i (x := aeval a (X - C z) *ᵥ x) (by rwa [mulVec_mulVec, ← map_mul, ← pow_succ]) _ t
      have v := j (y := aeval b (X - C w) *ᵥ y) (by rwa [mulVec_mulVec, ← map_mul, ← pow_succ])
      obtain ⟨d, e⟩ := generalizedEigenvector_iff_mem_maxGenEigenspace.2 (add_mem (generalizedEigenvector_iff_mem_maxGenEigenspace.1 u) (generalizedEigenvector_iff_mem_maxGenEigenspace.1 v))
      refine ⟨d + 1, ?_⟩
      rw [pow_succ, map_mul, ← mulVec_mulVec, ← e]
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, add_smul, add_mulVec]
      congr 1
      abel
def curryMatrixEquiv : (n × n → K) ≃ₗ[K] Matrix n n K := ⟨⟨⟨fun x => of (Function.curry x), fun _ _ => rfl⟩, fun _ _ => rfl⟩, Function.uncurry, fun _ => rfl, fun _ => rfl⟩
def vectorCommutatorBilin : (n × n → K) →ₗ[K] (n × n → K) →ₗ[K] n × n → K :=
  ((LinearMap.mul K (Matrix n n K) - (LinearMap.mul K (Matrix n n K)).flip).compl₁₂ curryMatrixEquiv.toLinearMap curryMatrixEquiv.toLinearMap).compr₂ curryMatrixEquiv.symm.toLinearMap
theorem curryMatrixEquiv_commutator (x y : n × n → K) : curryMatrixEquiv (vectorCommutatorBilin x y) = curryMatrixEquiv x * curryMatrixEquiv y - curryMatrixEquiv y * curryMatrixEquiv x := rfl
theorem commute_vectorCommutator_intIndicator [IsAlgClosed K] {t x y : n × n → K} {D D' S : Matrix (n × n) (n × n) K} {E : K → Matrix (n × n) (n × n) K} {P} (hD : ∀ v, D *ᵥ v = vectorCommutatorBilin t v)
    (hE : ∀ μ, IsFunctionalCalculus (fun z => intIndicator (z - μ)) D (E μ)) (hS : S * D' = D * S) (sx : S *ᵥ x = x) (sy : S *ᵥ y = y) (hx : ∀ μ v, E μ *ᵥ vectorCommutatorBilin x (S *ᵥ v) = vectorCommutatorBilin x (E μ *ᵥ S *ᵥ v))
    (hy : ∀ v, E 0 *ᵥ vectorCommutatorBilin y (S *ᵥ v) = vectorCommutatorBilin y (E 0 *ᵥ S *ᵥ v)) (hP : IsFunctionalCalculus intIndicator (curryMatrixEquiv t) P) : Commute (curryMatrixEquiv (vectorCommutatorBilin x y)) P := by
  have sk : ∀ a b : n × n → K, vectorCommutatorBilin a b = -vectorCommutatorBilin b a := fun a b => curryMatrixEquiv.injective (by simp [curryMatrixEquiv_commutator])
  have s1 : ∀ v, vectorCommutatorBilin (E 0 *ᵥ x) (S *ᵥ v) = vectorCommutatorBilin x (S *ᵥ v) := genEigenvector_induction_add D' _ (fun μ v g => by
    have g := g.map hS
    have : ∀ x', vectorCommutatorBilin (E 0 *ᵥ x') (S *ᵥ v) = E μ *ᵥ vectorCommutatorBilin x' (S *ᵥ v) := genEigenvector_induction_add D _ (fun z x' g' => by
      rw [hE 0 _ _ g', hE μ _ _ (genEigenvector_bilinear_add_weights vectorCommutatorBilin (fun a b => curryMatrixEquiv.injective (by simp only [hD, curryMatrixEquiv_commutator, map_add]; noncomm_ring)) g' g)]
      simp) fun a b u w => by simp only [mulVec_add, map_add, LinearMap.add_apply, u, w]
    rw [this, hx, hE μ _ _ g]
    simp only [sub_self, intIndicator, if_pos (⟨0, Int.cast_zero.symm⟩ : ∃ k : ℤ, (0 : K) = k), one_smul]) fun a b u w => by simp only [mulVec_add, map_add, u, w]
  have s2 : E 0 *ᵥ vectorCommutatorBilin x y = vectorCommutatorBilin x y := by
    rw [sk, mulVec_neg, ← sx, hy, sx, ← sk, ← sy, s1, ← sk]
  rw [← s2]
  refine genEigenvector_induction_add D (fun v => Commute (curryMatrixEquiv (E 0 *ᵥ v)) P) (fun z v g => ?_) (fun a b u w => by simpa only [mulVec_add, map_add] using u.add_left w) _
  simp only [hE 0 _ _ g, sub_zero, intIndicator]
  split_ifs with i
  · obtain ⟨k, rfl⟩ := i
    refine matrix_ext_of_generalizedEigenvectors (curryMatrixEquiv t) fun w u o => ?_
    have := hP _ _ (genEigenvector_bilinear_add_weights (toLin'.toLinearMap ∘ₗ curryMatrixEquiv.toLinearMap) (fun a b => by simp [hD, curryMatrixEquiv_commutator]) g o)
    simp only [one_smul, ← mulVec_mulVec, hP _ _ o, mulVec_smul]
    rw [intIndicator_intCast_add] at this
    exact this.symm
  · simp
end ProPGrothendieck.SurfaceGroupOuterActions.K
