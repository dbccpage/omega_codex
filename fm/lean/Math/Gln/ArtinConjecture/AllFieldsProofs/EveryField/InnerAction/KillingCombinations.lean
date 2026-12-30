import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.HomologySplitting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.TwoMapDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.Trace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices
open CategoryTheory ArtinAllFields.EF.BlockStep₂

section Coord
variable {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (β : Module.Basis ι K L)

def coordT (κ : ι) (M : Type) [AddCommGroup M] [Module K M] : TensorProduct K L M →ₗ[K] M :=
  (TensorProduct.lid K M).toLinearMap ∘ₗ TensorProduct.map (β.coord κ) LinearMap.id

theorem coordT_tmul (κ : ι) {M : Type} [AddCommGroup M] [Module K M] (a : L) (m : M) :
    coordT β κ M (a ⊗ₜ[K] m) = β.coord κ a • m := by
  simp [coordT]

theorem coordT_base (κ : ι) {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (x : TensorProduct K L M) : coordT β κ N (f.baseChange L x) = f (coordT β κ M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [LinearMap.baseChange_tmul, coordT_tmul, coordT_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Coord

theorem kill_congr {F : Type} [Field F] {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) (E E' : End P)
    (hE : ∀ k v, (E.f k).hom v = (E'.f k).hom v) (h : Kill r E) : Kill r E' := by
  intro k v hr hd
  obtain ⟨y, hy, hy'⟩ := h k v hr hd
  exact ⟨y, hy, by rw [hy', hE]⟩

theorem operatorCombination_mapDomain_apply {F : Type} [Field F] {O : Type*} {P : ArtinAllFields.OperatorCalculus.Cx F} (A : O → End P) (f : O → O) (w : O →₀ F)
    (k : ℤ) (v : P.X k) :
    ((evalLetters (𝔄 := End P) (id : F → F) A (w.mapDomain f)).f k).hom v = w.sum fun T c => c • ((A (f T)).f k).hom v := by
  rw [operatorCombination_f_apply, Finsupp.sum_mapDomain_index (h := fun T c => c • ((A T).f k).hom v) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)]

theorem kill_mul_left {F : Type} [Field F] {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) (A : End P) (A0 : End P0)
    (hA : A ≫ r = r ≫ A0) (E : End P) (h : Kill r E) : Kill r (A * E) := by
  intro k v hr hd
  obtain ⟨y, hy, hy'⟩ := h k v hr hd
  refine ⟨(A.f (k - 1)).hom y, ?_, ?_⟩
  · have h1 : ((A ≫ r).f (k - 1)).hom y = ((r ≫ A0).f (k - 1)).hom y := by rw [hA]
    simp only [comp_apply_f] at h1
    rw [h1, hy, map_zero]
  · rw [comm_apply, hy']
    rfl

theorem kill_mul_right {F : Type} [Field F] {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) (A : End P) (A0 : End P0)
    (hA : A ≫ r = r ≫ A0) (E : End P) (h : Kill r E) : Kill r (E * A) := by
  intro k v hr hd
  have h1 : ((A ≫ r).f k).hom v = ((r ≫ A0).f k).hom v := by rw [hA]
  simp only [comp_apply_f, hr, map_zero] at h1
  obtain ⟨y, hy, hy'⟩ := h k ((A.f k).hom v) h1 (by rw [comm_apply, hd, map_zero])
  exact ⟨y, hy, hy'⟩

theorem Split.split_mat_operatorCombination {F : Type} [Field F] {O : Type*} {Y : ArtinAllFields.OperatorCalculus.Cx F} {i : ℤ} {m : ℕ} (S : Split Y i m)
    (A : O → End Y) (w : O →₀ F) :
    S.mat (evalLetters (𝔄 := End Y) (id : F → F) A w) = w.sum fun T c => c • S.mat (A T) := by
  let mh : End Y →+ Matrix (Fin m) (Fin m) F :=
    { toFun := S.mat, map_zero' := S.mat_zero, map_add' := S.mat_add }
  show mh (w.sum fun T c => id c • A T) = _
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun T _ => S.mat_smul _ _

theorem nilp_of_size_zero {R : Type} [Semiring R] {n : ℕ} (h : n = 0) (M : Matrix (Fin n) (Fin n) R) : IsNilpotent M :=
  ⟨1, by
    ext i j
    exact absurd i.isLt (by omega)⟩

section Span
variable {K L : Type} [Field K] [Field L] (ψ : K →+* L) {O : Type*} {B : Type} {P P0 : B → ArtinAllFields.OperatorCalculus.Cx K}

theorem kill_of_span (r : ∀ b, P b ⟶ P0 b) (A : ∀ b, O → End (P b)) (e : O →₀ L)
    (he : e ∈ Submodule.span L ((Finsupp.mapRange ψ ψ.map_zero) ''
      {e0 : O →₀ K | ∀ b, Kill (r b) (evalLetters (𝔄 := End (P b)) (id : K → K) (A b) e0)})) (b : B) :
    Kill ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map (r b))
      (evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (P b))) (id : L → L) (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (A b T)) e) := by
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e0, he0, rfl⟩ := hx
    rw [← baseChange_map_operatorCombination]
    exact kill_base ψ _ _ (he0 b) (fun k => decomp2 _ _)
  | zero => rw [evalLinear_zero]; exact kill_zero _
  | add x y _ _ hx hy => rw [operatorCombination_add]; exact kill_add _ _ _ hx hy
  | smul c x _ hx => rw [operatorCombination_smul]; exact kill_smul _ _ _ hx

theorem span_of_kill (r : ∀ b, P b ⟶ P0 b) (A : ∀ b, O → End (P b)) (e : O →₀ L)
    (h : ∀ b, Kill ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map (r b))
      (evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (P b))) (id : L → L) (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (A b T)) e)) :
    e ∈ Submodule.span L ((Finsupp.mapRange ψ ψ.map_zero) ''
      {e0 : O →₀ K | ∀ b, Kill (r b) (evalLetters (𝔄 := End (P b)) (id : K → K) (A b) e0)}) := by
  classical
  letI := ψ.toAlgebra
  let β := Module.Basis.ofVectorSpace K L
  let eκ : Module.Basis.ofVectorSpaceIndex K L → O →₀ K := fun κ => e.mapRange (fun x => β.repr x κ) (by simp)
  have hI : ∀ κ b, Kill (r b) (evalLetters (𝔄 := End (P b)) (id : K → K) (A b) (eκ κ)) := by
    intro κ b k v hrv hdv
    let v' : ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj (P b)).X k := (1 : L) ⊗ₜ[K] v
    obtain ⟨y', hy, hy'⟩ := h b k v' (by
        change ((r b).f k).hom.baseChange L ((1 : L) ⊗ₜ[K] v) = 0
        rw [LinearMap.baseChange_tmul, hrv, TensorProduct.tmul_zero]) (by
        change ((P b).d k (k + 1)).hom.baseChange L ((1 : L) ⊗ₜ[K] v) = 0
        rw [LinearMap.baseChange_tmul, hdv, TensorProduct.tmul_zero])
    rw [operatorCombination_f_apply] at hy'
    change TensorProduct K L ((P b).X (k - 1)) at y'
    change ((r b).f (k - 1)).hom.baseChange L y' = 0 at hy
    change ((P b).d (k - 1) k).hom.baseChange L y' = _ at hy'
    refine ⟨coordT β κ _ y', ?_, ?_⟩
    · rw [← coordT_base, hy, map_zero]
    · rw [← coordT_base, hy', operatorCombination_f_apply]
      erw [map_finsuppSum]
      rw [Finsupp.sum_mapRange_index (h := fun T c => c • ((A b T).f k).hom v) (fun _ => zero_smul _ _)]
      refine Finsupp.sum_congr fun T _ => ?_
      show coordT β κ _ (e T • ((A b T).f k).hom.baseChange L ((1 : L) ⊗ₜ[K] v)) = _
      rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, coordT_tmul]
      rfl
  have hsum : e = ∑ κ ∈ e.support.biUnion (fun T => (β.repr (e T)).support),
      β κ • (eκ κ).mapRange ψ ψ.map_zero := by
    ext T
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, eκ, smul_eq_mul]
    by_cases hT : T ∈ e.support
    · conv_lhs => rw [← β.linearCombination_repr (e T), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun T => (β.repr (e T)).support) hT)
        (fun i a => a • β i) (fun _ _ => zero_smul _ _)]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    · rw [Finsupp.notMem_support_iff.mp hT]
      simp
  rw [hsum]
  exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨eκ κ, fun b => hI κ b, rfl⟩)

end Span

end ArtinAllFieldsProofs.ComplexesToMatrices
