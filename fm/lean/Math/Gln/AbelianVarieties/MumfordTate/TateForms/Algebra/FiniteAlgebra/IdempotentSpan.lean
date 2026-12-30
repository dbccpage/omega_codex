import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.IdempotentNakayama
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

section rank
variable {k β : Type} [Field k] [Fintype β] [DecidableEq β]

def MatrixFamilyCombination (ab : β → Matrix β β k) : (β → k) →ₗ[k] Matrix β β k where
  toFun u := ∑ x, u x • ab x
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [smul_smul, Finset.smul_sum]

theorem finrank_le_rank_add_finrank (ab : β → Matrix β β k) (g : Matrix β β k)
    (hg : ∀ u, MatrixFamilyCombination ab (g *ᵥ u) = g * MatrixFamilyCombination ab u)
    (W Z : Submodule k (Matrix β β k)) (hW : W ≤ LinearMap.range (MatrixFamilyCombination ab))
    (hZ : ∀ w ∈ W, g * w = 0 → w ∈ Z) : Module.finrank k W ≤ g.rank + Module.finrank k Z := by
  let f := (LinearMap.mulLeft k g).domRestrict W
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : LinearMap.range f ≤ (LinearMap.range g.mulVecLin).map (MatrixFamilyCombination ab) := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hW hw
    exact ⟨g *ᵥ u, ⟨u, rfl⟩, hg u⟩
  have h3 : Module.finrank k (LinearMap.range f) ≤ Module.finrank k (LinearMap.range g.mulVecLin) :=
    (Submodule.finrank_mono h2).trans (Submodule.finrank_map_le _ _)
  have h4 : (LinearMap.ker f).map W.subtype ≤ Z := by
    rintro _ ⟨⟨w, hw⟩, hk, rfl⟩
    have : g * w = 0 := by simpa [f] using hk
    exact hZ w hw this
  have h5 : Module.finrank k (LinearMap.ker f) ≤ Module.finrank k Z :=
    (Submodule.finrank_map_subtype_eq W _).symm.le.trans (Submodule.finrank_mono h4)
  have h6 : g.rank = Module.finrank k (LinearMap.range g.mulVecLin) := rfl
  omega

theorem rank_traceForm_le_finrank (T C : Matrix β β k) (w : β → Matrix β β k) (W : Submodule k (Matrix β β k))
    (hw : ∀ x, w x ∈ W) (hT : ∀ x x', T x x' = trace (C * w x * w x')) : T.rank ≤ Module.finrank k W := by
  let G : Matrix β β k →ₗ[k] (β → k) :=
    LinearMap.pi fun x => (Matrix.traceLinearMap β k k).comp (LinearMap.mulLeft k (C * w x))
  have h : LinearMap.range T.mulVecLin ≤ W.map G := by
    rintro _ ⟨u, rfl⟩
    refine ⟨∑ x', u x' • w x', Submodule.sum_mem _ fun x' _ => Submodule.smul_mem _ _ (hw x'), ?_⟩
    funext x
    simp only [G, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
      Matrix.mulVecLin_apply, mulVec, dotProduct, hT, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun x' _ => mul_comm _ _
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

theorem finrank_add_finrank_le_card {Q : Type*} [AddCommGroup Q] [Module k Q] (φ : (β → k) →ₗ[k] Q) (hφ : Function.Surjective φ)
    (Ab : (β → k) →ₗ[k] Matrix β β k) (W : Submodule k (Matrix β β k)) (hW : W ≤ (LinearMap.ker φ).map Ab) :
    Module.finrank k Q + Module.finrank k W ≤ Fintype.card β := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank k W ≤ Module.finrank k (LinearMap.ker φ) :=
    (Submodule.finrank_mono hW).trans (Submodule.finrank_map_le _ _)
  omega

theorem trace_pow_card_pow [Fintype k] (M : Matrix β β k) (j : ℕ) :
    trace (M ^ Fintype.card k ^ j) = trace M ^ Fintype.card k ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, FiniteField.trace_pow_card, ih, ← pow_mul]

end rank

section maps
variable {β : Type} [Fintype β] [DecidableEq β]

theorem matrix_map_mul_ringHomClass {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (M N : Matrix β β R) : (M * N).map f = M.map f * N.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

theorem matrix_map_smul_ringHomClass {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (r : R) (X : Matrix β β R) : (r • X).map f = f r • X.map f := by
  ext i j; simp [map_mul]

theorem commute_matrix_map_ringHomClass {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    {X Y : Matrix β β R} (h : Commute X Y) : Commute (X.map f) (Y.map f) := by
  unfold Commute SemiconjBy
  rw [← matrix_map_mul_ringHomClass, ← matrix_map_mul_ringHomClass, h.eq]

theorem finiteAlgebra_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : Option β → Matrix β β R}
    (ha : FAlg a) : FAlg (fun c => (a c).map f) where
  mul c i := by
    rw [← matrix_map_mul_ringHomClass, ha.mul c i]
    ext x y; simp [Matrix.sum_apply, map_sum, map_mul]
  sym c i x := by simp [Matrix.map_apply, ha.sym c i x]
  comm c c' := commute_matrix_map_ringHomClass f (ha.comm c c')

theorem traceForm_map_eq_map_traceForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Option β → Matrix β β R) :
    fT (fun c => (a c).map f) = (fT a).map f := by
  ext x x'
  simp only [fT, Matrix.map_apply]
  rw [← matrix_map_mul_ringHomClass, ← matrix_map_mul_ringHomClass, AddMonoidHom.map_trace f]

end maps

section core3
variable {k Λ β : Type} [Field k] [Fintype k] [CommRing Λ] [Algebra k Λ] [Fintype β] [DecidableEq β]
variable (a : Option β → Matrix β β Λ)

theorem mapMatrix_sum_smul_eq_combination (ε : Λ →ₐ[k] k) (l : β → Λ) :
    ε.mapMatrix (∑ i, l i • a (some i)) = MatrixFamilyCombination (fun x => (a (some x)).map ε) (fun i => ε (l i)) := by
  ext y z
  simp [MatrixFamilyCombination, Matrix.sum_apply, map_sum, map_mul]

theorem matrixFamilyCombination_mulVec (ha : FAlg a) (ε : Λ →ₐ[k] k) {X : Matrix β β Λ} (hX : X ∈ MatrixSubmoduleZero a) (u : β → k) :
    MatrixFamilyCombination (fun x => (a (some x)).map ε) (X.map ε *ᵥ u) = X.map ε * MatrixFamilyCombination (fun x => (a (some x)).map ε) u := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨c, rfl⟩ := hX
    cases c with
    | none => simp [AssociatedMatrixFamily]
    | some c =>
      have hm : ∀ i, (a (some c)).map ε * (a (some i)).map ε = ∑ x, ε (a (some c) x i) • (a (some x)).map ε := by
        intro i
        rw [← matrix_map_mul_ringHomClass, ha.mul]
        ext y z
        simp [Matrix.sum_apply, map_sum, map_mul]
      show MatrixFamilyCombination _ ((a (some c)).map ε *ᵥ u) = (a (some c)).map ε * MatrixFamilyCombination _ u
      simp only [MatrixFamilyCombination, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      simp_rw [mul_smul_comm, hm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mulVec, dotProduct, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.map_apply, mul_comm]
  | zero => simp
  | add X Y _ _ h1 h2 =>
    rw [Matrix.map_add _ (map_add ε), add_mulVec, map_add, h1, h2, add_mul]
  | smul r X _ h => rw [matrix_map_smul_ringHomClass, smul_mulVec, map_smul, h, smul_mul_assoc]

end core3

theorem exists_sum_smul_eq_of_mem_span_range {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    {v : ι → M} {x : M} (hx : x ∈ Submodule.span R (Set.range v)) : ∃ c : ι → R, ∑ i, c i • v i = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx; obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul r x _ hx => obtain ⟨c, rfl⟩ := hx; exact ⟨r • c, by simp [Finset.smul_sum, smul_smul]⟩

end MumfordTateTateForms.LU
