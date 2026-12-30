import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.ScalarAtLevel
import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.GeneralisedEigenvectors
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def BsN (C : Cx D c H) (n : ℕ) {L : Type} [Field L] (σ : LevelWeightDiamondAlgebra D c n →+* L) : ∀ i : ℕ, Submodule L (Fin (C.rk n i) → L)
  | 0 => ⊥
  | m + 1 => LinearMap.range ((C.d n m).map σ).mulVecLin

theorem mem_boundaries_iff_at_level (C : Cx D c H) (n i : ℕ) {L : Type} [Field L] (f : AbstractLevelHeckeAlgebra D c n →+* L)
    (x : Fin (rankAtPoint (f.comp (prT D c n)) fun n => C.rk n i) → L) :
    x ∈ BoundariesAtPoint₂ (f.comp (prT D c n)) C.rk C.d i ↔
      x ∘ (finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n f fun n => C.rk n i)).symm ∈
        BsN C n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) i := by
  cases i with
  | zero =>
    simp only [BoundariesAtPoint₂, BsN, Submodule.mem_bot]
    constructor
    · rintro rfl; rfl
    · intro h; funext a
      have := congrFun h (finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n f fun n => C.rk n 0) a)
      simpa using this
  | succ m =>
    simp only [BoundariesAtPoint₂, BsN, LinearMap.mem_range, Matrix.mulVecLin_apply]
    rw [ArtinGaloisProofs.F8t_cl.matrixAtPoint_levelProj_finCongr]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ (finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n f fun n => C.rk n m)).symm, ?_⟩
      rw [ArtinGaloisProofs.F8t_cl.mulVec_sub_eq]
      funext a; simp
    · rintro ⟨w, hw⟩
      refine ⟨w ∘ (finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n f fun n => C.rk n m)), ?_⟩
      rw [ArtinGaloisProofs.F8t_cl.mulVec_sub_eq]
      funext a
      have := congrFun hw (finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n f fun n => C.rk n (m + 1)) a)
      simpa [Function.comp_def] using this

theorem mulVec_sub_mem_BsN_of_chainHomotopic (C : Cx D c H) (n i : ℕ) {L : Type} [Field L] (σ : LevelWeightDiamondAlgebra D c n →+* L)
    {t t' : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (h : ChainHomotopic (C.d n) t t')
    (x : Fin (C.rk n i) → L) (hx : (C.d n i).map σ *ᵥ x = 0) :
    (t i).map σ *ᵥ x - (t' i).map σ *ᵥ x ∈ BsN C n σ i := by
  obtain ⟨h, h0, hs⟩ := h
  rw [← Matrix.sub_mulVec, ← Matrix.map_sub _ (map_sub σ)]
  cases i with
  | zero =>
    rw [h0, Matrix.map_mul, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | succ m =>
    rw [hs m, Matrix.map_add _ (map_add σ), Matrix.add_mulVec, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, add_zero]
    exact ⟨_, rfl⟩

theorem card_le_rk (C : Cx D c H) (n i : ℕ) {Ω : Type} [Field Ω] {ι : Type} [Fintype ι]
    (g : ι → AbstractLevelHeckeAlgebra D c n →+* Ω) (hg : Function.Injective g) (σ0 : LevelWeightDiamondAlgebra D c n →+* Ω)
    (hσ : ∀ j, (g j).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = σ0)
    (ho : ∀ j, C.OccursInDegree i ((g j).comp (prT D c n))) : Fintype.card ι ≤ C.rk n i := by
  let e : ∀ j, Fin (rankAtPoint ((g j).comp (prT D c n)) fun n => C.rk n i) ≃ Fin (C.rk n i) := fun j =>
    finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n (g j) fun n => C.rk n i)
  choose x hxGE hxB using ho
  let x' : ι → Fin (C.rk n i) → Ω := fun j => x j ∘ (e j).symm
  let M : AbstractLevelHeckeAlgebra D c n → Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) Ω := fun u => (C.opT n u i).map σ0
  let T : AbstractLevelHeckeAlgebra D c n → Module.End Ω (Fin (C.rk n i) → Ω) := fun u => Matrix.toLinAlgEquiv' (M u)
  have hT : ∀ u v, T u v = M u *ᵥ v := fun u v => rfl
  let Zs : Submodule Ω (Fin (C.rk n i) → Ω) := LinearMap.ker ((C.d n i).map σ0).mulVecLin
  have hZs : ∀ v, v ∈ Zs ↔ (C.d n i).map σ0 *ᵥ v = 0 := fun v => LinearMap.mem_ker
  have hpowT : ∀ u (z : Ω) (k : ℕ) v, ((T u - z • (1 : Module.End Ω (Fin (C.rk n i) → Ω))) ^ k) v = ((M u - z • 1) ^ k) *ᵥ v := by
    intro u z k v
    have : (T u - z • (1 : Module.End Ω (Fin (C.rk n i) → Ω))) ^ k = Matrix.toLinAlgEquiv' ((M u - z • 1) ^ k) := by
      simp [T, map_pow, map_sub, map_smul, map_one]
    rw [this]; rfl
  have hZ : ∀ u, ∀ v ∈ Zs, T u v ∈ Zs := by
    intro u v hv
    rw [hZs] at hv ⊢
    rw [hT, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.opT_isChain n u i, Matrix.map_mul, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  have hB : ∀ u, ∀ v ∈ BsN C n σ0 i, T u v ∈ BsN C n σ0 i := by
    intro u v hv
    cases i with
    | zero => simp only [BsN, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
    | succ m =>
      obtain ⟨w, rfl⟩ := hv
      refine ⟨(C.opT n u m).map σ0 *ᵥ w, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [hT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, C.opT_isChain n u m]
  have hc : ∀ s t, ∀ v ∈ Zs, T s (T t v) - T t (T s v) ∈ BsN C n σ0 i := by
    intro s t v hv
    rw [hZs] at hv
    have h1 := mulVec_sub_mem_BsN_of_chainHomotopic C n i σ0 (C.opT_mul n s t) v hv
    have h2 := mulVec_sub_mem_BsN_of_chainHomotopic C n i σ0 (C.opT_mul n t s) v hv
    rw [mul_comm t s] at h2
    have := Submodule.sub_mem _ h2 h1
    rw [hT, hT, hT, hT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.map_mul] at this
    convert this using 1
    abel
  have hinj : Function.Injective fun j => (⇑(g j) : AbstractLevelHeckeAlgebra D c n → Ω) := fun a b hab =>
    hg (RingHom.ext fun u => congrFun hab u)
  have hxZ : ∀ j, x' j ∈ Zs := by
    intro j
    have h1 := (hxGE j).1
    simp only [CyclesAtPoint₂, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1
    rw [ArtinGaloisProofs.F8t_cl.matrixAtPoint_levelProj_finCongr, ArtinGaloisProofs.F8t_cl.mulVec_sub_eq, hσ j] at h1
    rw [hZs]
    funext a
    have := congrFun h1 ((finCongr (ArtinGaloisProofs.F8t_cl.rankAtPoint_comp_levelProj n (g j) fun n => C.rk n (i + 1))).symm a)
    simpa [x', e] using this
  have hxB' : ∀ j, x' j ∉ BsN C n σ0 i := by
    intro j h
    apply hxB j
    rw [mem_boundaries_iff_at_level, hσ j]
    exact h
  have hsg : ∀ u : AbstractLevelHeckeAlgebra D c n, (ArtinGaloisProofs.F8t_cl.sg n u : bT D c).at n = u := by
    intro u; simp [bT.at, ArtinGaloisProofs.F8t_cl.levelSingle_apply]
  have hx : ∀ j u, ∃ k : ℕ, ((T u - (fun j u => g j u) j u • (1 : Module.End Ω (Fin (C.rk n i) → Ω))) ^ k) (x' j) ∈
      BsN C n σ0 i := by
    intro j u
    obtain ⟨k, hk⟩ := (hxGE j).2 (ArtinGaloisProofs.F8t_cl.sg n u)
    refine ⟨k, ?_⟩
    rw [mem_boundaries_iff_at_level, hσ j] at hk
    rw [hpowT]
    convert hk using 1
    rw [ArtinGaloisProofs.F8t_cl.matrixAtPoint_levelProj_finCongr, hσ j]
    have hy : ((g j).comp (prT D c n)) (ArtinGaloisProofs.F8t_cl.sg n u) = g j u := by
      show g j ((ArtinGaloisProofs.F8t_cl.sg n u : bT D c) n) = g j u
      rw [show (ArtinGaloisProofs.F8t_cl.sg n u : bT D c) n = u from hsg u]
    rw [hy, hsg, ArtinGaloisProofs.F8t_cl.sub_pow_submatrix, ArtinGaloisProofs.F8t_cl.mulVec_sub_eq]
    funext a
    simp [x', M, e]
  have := card_le_of_gen Zs (BsN C n σ0 i) T hZ hB hc (fun j u => g j u) hinj x' hxZ hxB' hx
  simpa using this

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
