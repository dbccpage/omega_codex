import Gln.ArtinConjecture.GaloisFields.Adeles.SymmetricSpace.ConjugateComponent
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairSurjectivity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.PW DworkFamily.St ArtinGaloisProofs.a12_conj
variable {k : Fld} [NumberField k] [IsCMField k]
section
variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (w : RamanujanSelberg.Pl k) {N : ℕ} (y : GL (Fin N) (w.adicCompletion k))

theorem comp_map {T : Type*} [Ring T] (f : RamanujanSelberg.Ad k →+* T) (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) :
    (M * M.map c).map f = M.map f * M.map (f.comp (c : RamanujanSelberg.Ad k →+* RamanujanSelberg.Ad k)) := by
  rw [Matrix.map_mul, Matrix.map_map]
  rfl

theorem e_val {T : Type*} [Ring T] (f : RamanujanSelberg.Ad k →+* T) : f (e c w) = 1 - f (d w 1) - f (c (d w 1)) := by
  simp [e, map_sub]

include hc in
theorem key (hw : conjOf w ≠ w) : ConjugateComponentMatrix c w y * (ConjugateComponentMatrix c w y).map c = 1 := by
  have hw' : w ≠ conjOf w := fun h => hw h.symm
  apply mat_ext
  · rw [comp_map, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [symmetricSpaceMatrix_map c w y _ (fun _ => 0) (fun _ => 0) 1 (fun x => d_fst w x) (fun x => conj_localInclusion_fst c hc w x)
      (by rw [e_val]; show (1 : InfiniteAdeleRing k) - (d w 1).1 - (c (d w 1)).1 = 1; rw [d_fst, conj_localInclusion_fst c hc]; simp)]
    rw [symmetricSpaceMatrix_map c w y _ (fun _ => 0) (fun _ => 0) 1 (fun x => conj_localInclusion_fst c hc w x)
      (fun x => by show (c (c (d w x))).1 = 0; rw [c_invol c hc, d_fst])
      (by rw [e_val]; show (1 : InfiniteAdeleRing k) - (c (d w 1)).1 - (c (c (d w 1))).1 = 1
          rw [c_invol c hc, d_fst, conj_localInclusion_fst c hc]; simp)]
    simp [map_zero_fun]
  · intro u
    rw [comp_map, Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases h1 : u = w
    · subst h1
      rw [symmetricSpaceMatrix_map c u y _ (fun x => x) (fun _ => 0) 0 (fun x => d_self u x) (fun x => conj_localInclusion_snd_of_ne c hc u u hw' x)
        (by rw [e_val]; show (1 : u.adicCompletion k) - (d u 1).2 u - (c (d u 1)).2 u = 0
            rw [d_self, conj_localInclusion_snd_of_ne c hc u u hw']; simp)]
      rw [symmetricSpaceMatrix_map c u y _ (fun _ => 0) (fun x => x) 0 (fun x => conj_localInclusion_snd_of_ne c hc u u hw' x)
        (fun x => by show (c (c (d u x))).2 u = x; rw [c_invol c hc, d_self])
        (by rw [e_val]; show (1 : u.adicCompletion k) - (c (d u 1)).2 u - (c (c (d u 1))).2 u = 0
            rw [c_invol c hc, d_self, conj_localInclusion_snd_of_ne c hc u u hw']; simp)]
      simp [map_zero_fun]
    by_cases h2 : u = conjOf w
    · subst h2
      rw [symmetricSpaceMatrix_map c w y _ (fun _ => 0) (beta c hc w) 0 (fun x => d_ne w _ hw x) (fun x => rfl)
        (by rw [e_val]; show (1 : (conjOf w).adicCompletion k) - (d w 1).2 (conjOf w) - (c (d w 1)).2 (conjOf w) = 0
            rw [d_ne w _ hw, conj_localInclusion_one_snd_conjOf c hc w]; simp)]
      rw [symmetricSpaceMatrix_map c w y _ (beta c hc w) (fun _ => 0) 0 (fun x => rfl)
        (fun x => by show (c (c (d w x))).2 (conjOf w) = 0; rw [c_invol c hc, d_ne w _ hw])
        (by rw [e_val]; show (1 : (conjOf w).adicCompletion k) - (c (d w 1)).2 (conjOf w) - (c (c (d w 1))).2 (conjOf w) = 0
            rw [c_invol c hc, d_ne w _ hw, conj_localInclusion_one_snd_conjOf c hc w]; simp)]
      simp only [map_zero_fun, diagonal_zero, add_zero, zero_add]
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [symmetricSpaceMatrix_map c w y _ (fun _ => 0) (fun _ => 0) 1 (fun x => d_ne w u h1 x) (fun x => conj_localInclusion_snd_of_ne c hc w u h2 x)
        (by rw [e_val]; show (1 : u.adicCompletion k) - (d w 1).2 u - (c (d w 1)).2 u = 1
            rw [d_ne w u h1, conj_localInclusion_snd_of_ne c hc w u h2]; simp)]
      rw [symmetricSpaceMatrix_map c w y _ (fun _ => 0) (fun _ => 0) 1 (fun x => conj_localInclusion_snd_of_ne c hc w u h2 x)
        (fun x => by show (c (c (d w x))).2 u = 0; rw [c_invol c hc, d_ne w u h1])
        (by rw [e_val]; show (1 : u.adicCompletion k) - (c (d w 1)).2 u - (c (c (d w 1))).2 u = 1
            rw [c_invol c hc, d_ne w u h1, conj_localInclusion_snd_of_ne c hc w u h2]; simp)]
      simp [map_zero_fun]

include hc in
theorem key' (hw : conjOf w ≠ w) : (ConjugateComponentMatrix c w y).map c * ConjugateComponentMatrix c w y = 1 := by
  have h : (ConjugateComponentMatrix c w y * (ConjugateComponentMatrix c w y).map c).map (c : RamanujanSelberg.Ad k →+* RamanujanSelberg.Ad k) =
      (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)).map (c : RamanujanSelberg.Ad k →+* RamanujanSelberg.Ad k) := by
    rw [key c hc w y hw]
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [← h]
  congr 1
  ext i j
  exact (c_invol c hc _).symm

end
end ArtinGaloisProofs.SplitPairSurjectivity
