import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.ComplexAtPoint
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FieldExtensionEigenCoefficients

variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {n : ℕ}

def sg (t : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n) : ArtinGalois.Fam.bT D c := show ∀ m, ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m from Pi.single n t

theorem singleLevel_at (t : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n) : (sg t).at n = t := by
  show (Pi.single n t : ∀ m, ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m) n = t
  exact Pi.single_eq_same _ _

theorem comp_evalLevel_singleLevel {L : Type} [Field L] (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* L) (t : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n) :
    (f.comp (ArtinGalois.Fam.evN n)) (sg t) = f t := by
  show f ((sg t).at n) = f t
  rw [singleLevel_at]

theorem generalizedEigenclass_mem_boundaries_at_point {H : Type} (C : ArtinGalois.Fam.Cx D c H) (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p) {R : Type} [CommRing R]
    (e : ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n →+* R) (y : R →+* ℂ_[J.p])
    (hy : ∀ s, y (e s) = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f (algebraMap _ _ s)))
    (Cl : ArtinGalois.Z.MatrixComplex₂ R (C.rk n)) (hd : ∀ i, Cl.d i = (C.d n i).map e) (i : ℕ) (hi : 0 < i)
    (hdim : C.dimH2 (f.comp (ArtinGalois.Fam.evN n)) i ≠ 0) :
    ∃ x : Fin (C.rk n i) → ℂ_[J.p], (Cl.d i).map y *ᵥ x = 0 ∧ x ∉ Cl.Bd y i ∧
      ∀ t : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n, ∃ k : ℕ, (((C.opT n t i).map e).map y -
        algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f t) • (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) ℂ_[J.p])) ^ k *ᵥ x
          ∈ Cl.Bd y i := by
  obtain ⟨m', rfl⟩ : ∃ m', i = m' + 1 := ⟨i - 1, by omega⟩
  have hx : ∃ x0 ∈ ArtinGalois.Fam.GEy (f.comp (ArtinGalois.Fam.evN n)) C.rk C.d C.opT (m' + 1),
      x0 ∉ ArtinGalois.Fam.BoundariesAtPoint₂ (f.comp (ArtinGalois.Fam.evN n)) C.rk C.d (m' + 1) := by
    by_contra hcon
    push Not at hcon
    apply hdim
    unfold ArtinGalois.Fam.Cx.dimH2
    exact Nat.sub_eq_zero_of_le (Submodule.finrank_mono (Submodule.span_le.2 hcon))
  obtain ⟨x0, ⟨hZ, hG⟩, hB⟩ := hx
  set g := f.comp (algebraMap (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n) (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n)) with hg
  set σ := algebraMap (PadicAlgCl J.p) ℂ_[J.p] with hσ
  have hmap : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n)), (M.map e).map y = (M.map g).map σ := by
    intro a b M
    ext u v
    simp [hy, hg, hσ]
  set e0 := finCongr (rankAtPoint_comp_evalLevel f (fun m => C.rk m m'))
  set e1 := finCongr (rankAtPoint_comp_evalLevel f (fun m => C.rk m (m' + 1)))
  set e2 := finCongr (rankAtPoint_comp_evalLevel f (fun m => C.rk m (m' + 1 + 1)))
  set x1 : Fin (C.rk n (m' + 1)) → PadicAlgCl J.p := x0 ∘ e1.symm with hx1
  have hx0 : x0 = x1 ∘ e1 := by
    funext u
    simp [hx1]
  have hc : (x1 ∘ e1) ∘ e1.symm = x1 := by
    funext u
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hBd : ∀ v : Fin (C.rk n (m' + 1)) → ℂ_[J.p],
      v ∈ Cl.Bd y (m' + 1) ↔ v ∈ LinearMap.range ((Cl.d m').map y).mulVecLin := fun v => Iff.rfl
  refine ⟨σ ∘ x1, ?_, ?_, ?_⟩
  · have h1 : (ArtinGalois.Fam.matrixFamilyAtPoint (f.comp (ArtinGalois.Fam.evN n)) fun m => C.d m (m' + 1)) *ᵥ x0 = 0 := LinearMap.mem_ker.1 hZ
    rw [matrixAtPoint_comp_evalLevel, hx0, Matrix.submatrix_mulVec_equiv, hc] at h1
    have h2 : ((C.d n (m' + 1)).map g) *ᵥ x1 = 0 := by
      funext u
      have := congrFun h1 (e2.symm u)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact this
    rw [hd, hmap, mulVec_map, h2]
    funext u
    simp
  · rw [hBd, hd, hmap]
    apply not_mem_range_map
    intro hmem
    apply hB
    show x0 ∈ LinearMap.range (ArtinGalois.Fam.matrixFamilyAtPoint (f.comp (ArtinGalois.Fam.evN n)) fun m => C.d m m').mulVecLin
    rw [matrixAtPoint_comp_evalLevel, hx0]
    exact (range_sub _ e1 e0 _).2 hmem
  · intro t
    obtain ⟨k, hk⟩ := hG (sg t)
    refine ⟨k, ?_⟩
    have hk2 : ((ArtinGalois.Fam.matrixFamilyAtPoint (f.comp (ArtinGalois.Fam.evN n)) fun m => C.opT m ((sg t).at m) (m' + 1)) -
        (f.comp (ArtinGalois.Fam.evN n)) (sg t) • (1 : Matrix _ _ (PadicAlgCl J.p))) ^ k *ᵥ x0 ∈
        LinearMap.range (ArtinGalois.Fam.matrixFamilyAtPoint (f.comp (ArtinGalois.Fam.evN n)) fun m => C.d m m').mulVecLin := hk
    rw [matrixAtPoint_comp_evalLevel, matrixAtPoint_comp_evalLevel, comp_evalLevel_singleLevel, singleLevel_at, sub_pow, hx0, Matrix.submatrix_mulVec_equiv, hc] at hk2
    have hk3 := (range_sub _ e1 e0 _).1 hk2
    rw [hBd, hd, hmap, hmap, pow_sub_map, mulVec_map]
    exact mem_range_map σ _ _ hk3
end ArtinGaloisProofs.FieldExtensionEigenCoefficients
