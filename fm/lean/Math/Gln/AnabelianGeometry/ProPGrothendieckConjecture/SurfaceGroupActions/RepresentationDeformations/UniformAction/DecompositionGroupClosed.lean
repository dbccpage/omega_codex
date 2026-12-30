import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Weights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace SenTheoryCharts
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {E m n : Type} [Group E] [TopologicalSpace E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
def operatorComparedAlongFamily (B : Set E) (𝓑 : Set (Set E)) (r : E → padicAbsGaloisGroup p) (ρ : E → Matrix n n ℚ_[p]) : Prop :=
  ∃ Θ, EventuallyMatrixRelation B r ρ (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation B r ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ B' ∈ 𝓑, ∀ Ξ, EventuallyMatrixRelation B' r ρ (SenExponentialRelation Ξ) →
    ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
theorem submatrix_exp_equiv (e : m ≃ n) (A : Matrix n n ℂ_[p]) : (exp A).submatrix e e = exp (A.submatrix e e) := by
  simp only [exp_eq_tsum ℂ_[p]]
  have := Function.LeftInverse.map_tsum (L := .unconditional ℕ) (fun k : ℕ => ((k.factorial : ℂ_[p])⁻¹) • A ^ k) (g := reindexAlgEquiv ℂ_[p] ℂ_[p] e.symm)
    (continuous_id.matrix_submatrix _ _) (g' := reindexAlgEquiv ℂ_[p] ℂ_[p] e) (continuous_id.matrix_submatrix _ _) fun x => by simp
  simp only [map_smul, map_pow] at this
  exact this
def reindexGL (e : m ≃ n) (P : GL n ℂ_[p]) : GL m ℂ_[p] := Units.map (reindexAlgEquiv ℂ_[p] ℂ_[p] e.symm).toMonoidHom P
theorem reindexGL_val₈ (e : m ≃ n) (P : GL n ℂ_[p]) : (reindexGL e P).1 = P.1.submatrix e e := rfl
theorem nv_submatrix (e : m ≃ n) {B : Set E} {r : E → padicAbsGaloisGroup p} {ρ : E → Matrix n n ℚ_[p]} {ρ' : E → Matrix m m ℚ_[p]} (h : ∀ s, ρ' s = (ρ s).submatrix e e) {R R'}
    (k : ∀ c P P', R c P P' → R' c (P.submatrix e e) (P'.submatrix e e)) : EventuallyMatrixRelation B r ρ R → EventuallyMatrixRelation B r ρ' R' := fun ⟨P, a⟩ =>
  ⟨reindexGL e P, a.mono fun s a b => by
    have := k _ _ _ (a b)
    rw [← submatrix_mul_equiv _ _ _ e] at this
    rw [h]; exact this⟩
theorem se_submatrix (e : m ≃ n) (Θ : Matrix n n ℂ_[p]) (c P P') (h : SenExponentialRelation Θ c P P') : SenExponentialRelation (Θ.submatrix e e) c (P.submatrix e e) (P'.submatrix e e) := fun l a b => by
  rw [h l a b, ← submatrix_mul_equiv _ _ _ e, submatrix_exp_equiv]; rfl
omit [DecidableEq n] [DecidableEq m] in
theorem commute_submatrix_equiv {R : Type} [CommRing R] (e : m ≃ n) {A B : Matrix n n R} (h : Commute A B) : Commute (A.submatrix e e) (B.submatrix e e) := by
  rw [Commute, SemiconjBy, submatrix_mul_equiv, submatrix_mul_equiv, h.eq]
theorem operatorComparedAlongFamily_submatrix (e : m ≃ n) {B : Set E} {𝓑} {r : E → padicAbsGaloisGroup p} {ρ : E → Matrix n n ℚ_[p]} {ρ' : E → Matrix m m ℚ_[p]} (h : ∀ s, ρ' s = (ρ s).submatrix e e) :
    operatorComparedAlongFamily B 𝓑 r ρ → operatorComparedAlongFamily B 𝓑 r ρ' := fun ⟨Θ, a, b, c⟩ => by
  have h' : ∀ s, ρ s = (ρ' s).submatrix e.symm e.symm := fun s => by simp [h]
  refine ⟨Θ.submatrix e e, nv_submatrix e h (se_submatrix e Θ) a, fun w P k => nv_submatrix e h (fun c P P' k => ?_) (b (w ∘ e.symm) (reindexGL e.symm P) ?_), fun B' hB Ξ k Φ l => ?_⟩
  · rw [k, ← submatrix_mul_equiv _ _ _ e, submatrix_diagonal_equiv]; simp [Function.comp_def]
  · have := congrArg (·.submatrix e.symm e.symm) k
    simp only [← submatrix_mul_equiv _ _ _ e.symm, submatrix_diagonal_equiv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at this
    exact this
  · have := c B' hB _ (nv_submatrix e.symm h' (se_submatrix e.symm Ξ) k) (MvPolynomial.rename (Prod.map e e) Φ) fun T θ u v w => by
      simp only [MvPolynomial.eval_rename]
      refine l (T.submatrix e e) (θ.submatrix e e) ((charpoly_reindex e.symm T).trans (u.trans (charpoly_reindex e.symm Θ).symm)) (fun A hA => ?_) ?_
      · have := v (A.submatrix e.symm e.symm) fun s => h' s ▸ commute_submatrix_equiv e.symm (hA s)
        have q : (bc (A.submatrix e.symm e.symm)).submatrix e e = bc A := by ext; simp
        exact ⟨q ▸ commute_submatrix_equiv e this.1, q ▸ commute_submatrix_equiv e this.2⟩
      · rw [submatrix_mul_equiv, submatrix_mul_equiv, w]; rfl
    simpa [MvPolynomial.eval_rename, Function.comp_def] using this
theorem mem_nhds_one_iff_finite_fixing {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] {U : Set (L ≃ₐ[K] L)} :
    U ∈ 𝓝 1 ↔ ∃ T : Set L, T.Finite ∧ ∀ g : L ≃ₐ[K] L, (∀ x ∈ T, g x = x) → g ∈ U := by
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨fun ⟨E, f, k⟩ => ?_, fun ⟨T, h, k⟩ => ?_⟩
  · obtain ⟨T, rfl⟩ : E.FG := IntermediateField.fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 f))
    exact ⟨T, T.finite_toSet, fun g m => k ((mem_fixingSubgroup_adjoin_iff _ g).2 m)⟩
  · have := h.to_subtype
    exact ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g m => k g ((mem_fixingSubgroup_adjoin_iff T g).1 m)⟩
theorem isClosed_decomposition_group {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (V : ValuationSubring L) : IsClosed {s : L ≃ₐ[K] L | ∀ y, s y ∈ V ↔ y ∈ V} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
  obtain ⟨y, hy⟩ := not_forall.1 hs
  rw [← map_mul_left_nhds_one, mem_map, mem_nhds_one_iff_finite_fixing]
  refine ⟨{y}, Set.finite_singleton y, fun g a b => hy ?_⟩
  have := b y
  rwa [AlgEquiv.mul_apply, a y rfl] at this
end ProPGrothendieck.SurfaceGroupOuterActions.C
