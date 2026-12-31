import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ConstantBaseChange
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.GeometricDeterminant
open HE Matrix
theorem root {K : Type} [Field K] {d e : ℕ} {M : Matrix (Fin d) (Fin d) K} {T : Matrix (Fin e) (Fin e) K} {P : Matrix (Fin d) (Fin e) K}
    {P' : Matrix (Fin e) (Fin d) K} (h1 : P' * P = 1) (h2 : M * P = P * T) {x : K} (hx : x ∈ T.charpoly.roots) : x ∈ M.charpoly.roots := by
  rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff] at hx ⊢
  obtain ⟨v, hv, h⟩ := hx
  refine ⟨P *ᵥ v, fun h0 => hv ?_, ?_⟩
  · rw [← one_mulVec v, ← h1, ← mulVec_mulVec, h0, mulVec_zero]
  · have : (scalar (Fin d) x - M) * P = P * (scalar (Fin e) x - T) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, h2]; congr 1; ext i j; simp [mul_comm]
    rw [mulVec_mulVec, this, ← mulVec_mulVec, h, mulVec_zero]
variable {l : ℕ} [Fact l.Prime] {B : Type} [CommRing B] [IsDomain B]
theorem mul {K : Type} [Field K] {d e : ℕ} (M N : Matrix (Fin d) (Fin d) K) {P : Matrix (Fin d) (Fin e) K} {P' : Matrix (Fin e) (Fin d) K}
    (h : N * P = P * (P' * N * P)) : P' * (M * N) * P = (P' * M * P) * (P' * N * P) := by
  rw [Matrix.mul_assoc (P' * M), ← h]; simp only [Matrix.mul_assoc]
def sub (R : LadicGaloisSystem l B) {e : ℕ} (P : Matrix (Fin R.d) (Fin e) (PadicAlgCl l)) (P' : Matrix (Fin e) (Fin R.d) (PadicAlgCl l)) (h1 : P' * P = 1)
    (h2 : ∀ g, (R.ρ g).val * P = P * (P' * (R.ρ g).val * P)) : LadicGaloisSystem l B where
  d := e
  ρ := MonoidHom.toHomUnits ⟨⟨fun g => P' * (R.ρ g).val * P, by simp [h1]⟩, fun a b => by dsimp only; rw [map_mul, Units.val_mul]; exact mul _ _ (h2 b)⟩
  cont := fun i j => ((continuous_const.matrix_mul (continuous_matrix R.cont)).matrix_mul continuous_const).matrix_elem i j
  fin := by
    obtain ⟨E, hE, h⟩ := R.fin
    let S : Set (PadicAlgCl l) := Set.range (Function.uncurry P) ∪ Set.range (Function.uncurry P')
    have : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
    have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    refine ⟨E ⊔ IntermediateField.adjoin ℚ_[l] S, inferInstance, fun g i j => ?_⟩
    have hS : ∀ x ∈ S, x ∈ E ⊔ IntermediateField.adjoin ℚ_[l] S := fun x hx => (le_sup_right : _ ≤ E ⊔ _) (IntermediateField.subset_adjoin _ _ hx)
    show (P' * (R.ρ g).val * P) i j ∈ _
    simp only [Matrix.mul_apply]
    exact sum_mem fun s _ => mul_mem (sum_mem fun t _ => mul_mem (hS _ (Or.inr ⟨(i, t), rfl⟩)) ((le_sup_left : E ≤ _) (h g t s))) (hS _ (Or.inl ⟨(s, j), rfl⟩))
def dt (R : LadicGaloisSystem l B) : LadicGaloisSystem l B where
  d := 1
  ρ := MonoidHom.toHomUnits ⟨⟨fun g => scalar (Fin 1) (R.ρ g).val.det, by simp⟩, fun a b => by simp⟩
  cont := fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact (continuous_matrix R.cont).matrix_det
  fin := R.fin.imp fun E h => ⟨h.1, fun g i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show (R.ρ g).val.det ∈ E
    rw [det_apply']
    exact sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h.2 _ _ _)⟩
theorem geo_det (h1 : WeightZeroRankOne) {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] [Algebra ka B] {b : B} (hb : Base ka kb l) (h : Nice ka B b) (R : LadicGaloisSystem l B)
    (hR : R.Unr kb ka b) : ∃ M, 1 ≤ M ∧ ∀ g, Geo g → (R.ρ g).val.det ^ M = 1 := by
  have := h1 ka kb l B b (dt R) hb h (fun z hz g hg => Units.ext (by
    show scalar (Fin 1) (R.ρ g).val.det = 1
    simp [hR z hz g hg])) rfl
  have : Finite ((FrobeniusDegreeDensity.G0 B).map (dt R).ρ) := this.to_subtype
  refine ⟨Nat.card ((FrobeniusDegreeDensity.G0 B).map (dt R).ρ), Nat.card_pos, fun g hg => ?_⟩
  have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, g, hg, rfl⟩ : (FrobeniusDegreeDensity.G0 B).map (dt R).ρ)))
  rw [SubmonoidClass.coe_pow, ← map_pow] at this
  have : (R.ρ (g ^ _)).val.det = 1 := congrArg (fun x : GL (Fin 1) (PadicAlgCl l) => x.val 0 0) this
  simpa using this
theorem fd_of {R : LadicGaloisSystem l B} {M : ℕ} (hM : 1 ≤ M) (h : ∀ g, (R.ρ g).val.det ^ M = 1) : R.HasFiniteDeterminant :=
  ((Polynomial.nthRoots M (1 : PadicAlgCl l)).toFinset.finite_toSet).subset (by
    rintro _ ⟨g, rfl⟩; simpa [Polynomial.mem_nthRoots hM] using h g)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.GeometricDeterminant
