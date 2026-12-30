import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SingleMatrix
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S.Kv
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PP ValLat HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem UltrafilterModuleSystem
set_option backward.isDefEq.respectTransparency false

variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {ι κ μ ν ν' ι' κ' : ExponentialSizeIndexSets b} {S : UltrafilterModuleSystem b R G} {x : S.X ι} {y : S.X κ}
  {𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))} {t : Mat R κ ι}
abbrev IndexMapCondition (ι κ : ExponentialSizeIndexSets b) (f : ∀ j, ι.ι j → κ.ι j) : Prop := (∀ᶠ j in (b.U : Filter ℕ), Function.Injective (f j)) ∧ ι.Sim κ
theorem le_one (x : S.X ι) : S.MatrixCarriesInto (fun _ => 1) x x := (congrArg _ (op_one' x)).mp (MatrixCarriesInto.op .one x)
theorem all' {𝒜 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (R j))} {θ : Mat R ι ι} (q : S.AsymptoticMatrixCondition θ)
    (h : ∀ T : ∀ j, Submodule.span (R j) (𝒜 j), S.MatrixCarriesInto (fun j => (T j).1) x (S.op θ x)) : S.Into (RenamingMatrixPairSets.of 𝒜) x (S.op θ x) :=
  (UltrafilterModuleSystem.all _ (fun _ => ⊥) q (fun _ _ e => by simp [Subgroup.mem_bot.1 e]) (fun γ => by simp only [Subgroup.mem_bot.1 (γ _).2]; exact op_one' x) h).span
    (.of_forall fun _ t a => Submodule.subset_span ⟨t, Submodule.subset_span a, 1, one_mem _, (Matrix.mul_one _).symm⟩)
variable {f : ∀ j, ι.ι j × ν.ι j → ι'.ι j} {f' : ∀ j, κ.ι j × ν'.ι j → κ'.ι j} {Θ : Mat R κ' ι'}
variable (S) in
abbrev cq (ν : ExponentialSizeIndexSets b) (f : ∀ j, ι.ι j × ν.ι j → ι'.ι j) (x : S.X ι) : S.X ι' := S.op (ι := ι.mul ν) (fun j => mx _ (f j)) (S.cp 1 x)
theorem le_tr {f : ∀ j, ι.ι j → κ.ι j} (h : IndexMapCondition ι κ f) (x : S.X ι) : S.MatrixCarriesInto (fun j => (mx _ (f j))ᵀ) (S.op (fun j => mx _ (f j)) x) x ∧
    S.AreNearMatrices (fun _ => 1) fun j => mx (R j) (f j) * (mx (R j) (f j))ᵀ := by
  have e : ∀ᶠ j in (b.U : Filter ℕ), 1 = (mx (R j) (f j))ᵀ * mx (R j) (f j) := h.1.mono fun _ i => (transpose_indexMatrix_mul_self i).symm
  have q := (UltrafilterModuleSystem.AsymptoticMatrixCondition.one.nr (S := S) (.of_eq e)).of_mul h.2
  have L := moduleSystemLawsStatement_holds _ _ _ S
  refine ⟨(congrArg _ ?_).mp (MatrixCarriesInto.op q.1 _), (UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.1 q.1).2.of_le (e.mono fun j e => ⟨S.rk_nn _, ?_⟩)⟩
  · rw [← L.op_mul _ _ q.1 q.2, L.op_nr _ _ .one (.of_eq e), L.op_one]
  · have := (S.rk_mul (1 - mx (R j) (f j) * (mx (R j) (f j))ᵀ) (mx (R j) (f j))ᵀ).2.2
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← e, Matrix.mul_one, Matrix.one_mul, sub_self, S.rk_zero] at this
    linarith
variable (p : IndexMapCondition (ι.mul ν) ι' f) (p' : IndexMapCondition (κ.mul ν') κ' f')
include p p'
theorem le_blk (s : ι'.Sim κ') (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) (m : ∀ᶠ j in (b.U : Filter ℕ), ∀ q' q,
    (Matrix.of fun a' a => Θ j (f' j (a', q')) (f j (a, q))) ∈ Submodule.span (R j) (𝒜 j)) : S.MatrixCarriesInto Θ (cq S ν f x) (cq S ν' f' y) :=
  ((MatrixCarriesInto.op (.mx p'.1 p'.2) _).mul ((MatrixCarriesInto.tn (T := fun j => (Θ j).submatrix (f' j) (f j)) h m).mul (le_tr p _).1
    (.sim ((p'.2.trans s.symm).trans p.2.symm))) (.sim p'.2.symm)).nr s (UltrafilterModuleSystem.AreNearMatrices.trans (.of_eq (.of_forall fun j => by simp))
      ((UltrafilterModuleSystem.AreNearMatrices.mul s (le_tr p' (S.cp 1 y)).2 (UltrafilterModuleSystem.AreNearMatrices.mul (φ := Θ) (.refl _) (.of_eq (.of_forall fun _ => rfl)) (le_tr p (S.cp 1 x)).2)).trans
        (.of_eq (.of_forall fun j => by simp only [← transpose_mul_mul_eq_submatrix, Matrix.mul_assoc]))))
theorem le_ext (s : ι.Sim κ) (s' : ι'.Sim κ') (c : SmallnessTransfers₂ (κ.mul ν') (κ.mul μ)) (h : S.MatrixCarriesInto Θ (cq S ν f x) (cq S ν' f' y)) (g : ∀ j, μ.ι j → ν.ι j) (g' : ∀ j, μ.ι j → ν'.ι j)
    (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ a' q' a q, Θ j (f' j (a', g' j q')) (f j (a, g j q)) = if q' = q then t j a' a else 0) : S.MatrixCarriesInto t x y := by
  have u : ∀ {α : Type} [DecidableEq α] {R : Type} [CommRing R] {M : Matrix α α R} (P : Prop), (∀ a' a, M a' a = if a' = a ∧ P then 1 else 0) →
      M ∈ Submodule.span R {1} := fun P h => Submodule.mem_span_singleton.2 ⟨if P then 1 else 0, by
    ext a' a; by_cases P <;> simp [h, one_apply, *]⟩
  have A := MatrixCarriesInto.tn (T := fun j => mx _ fun a : _ × μ.ι j => (a.1, g j a.2)) (le_one x) (.of_forall fun j q' q => u (q' = g j q) fun _ _ => by simp [mx])
  have D := MatrixCarriesInto.tn (T := fun j => (mx _ fun a : _ × μ.ι j => (a.1, g' j a.2))ᵀ) (le_one y) (.of_forall fun j q' q => u (q = g' j q') fun _ _ => by simp [mx, eq_comm])
  refine MatrixCarriesInto.carriesInto_aux_transfer ((D.mul ((le_tr p' _).1.mul (h.mul ((MatrixCarriesInto.op (.mx p.1 p.2) _).mul A (.sim p.2.symm)) (.sim s'.symm)) (.sim p'.2)) c).congr
    (e.mono fun j e => ?_)) (.sim (s.symm.mul (.refl _)))
  rw [functionMatrix_mul, ← Matrix.mul_assoc, ← transpose_mul, functionMatrix_mul, transpose_mul_mul_eq_submatrix]
  ext a' a; simp [e, one_apply]

end JetModuleSystems.S.Kv
