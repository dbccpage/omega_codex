import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.FiniteInertiaImage
set_option autoImplicit false
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties

theorem deg_mul {x : LocalCorrespondence.LF} (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow {x : LocalCorrespondence.LF} (a : x.W) (m : ℤ) : LocalCorrespondence.LF.deg (a ^ m) = m * LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem schur_C {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (hV : V.Irr) {A : LocalCorrespondence.Mat n}
    (hA : ∀ w, Commute A (V.ρ w)) : ∃ c : ℂ, A = c • (1 : LocalCorrespondence.Mat n) := by
  haveI : NeZero n := ⟨hV.1.ne'⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  refine ⟨c, ?_⟩
  have hS := hV.2 (Module.End.eigenspace A.mulVecLin c) (fun w y hy => by
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, (hA w).eq, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul])
  rcases hS with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.1 hc)
  · have hy : ∀ y, A *ᵥ y = c • y := fun y => by
      have : y ∈ Module.End.eigenspace A.mulVecLin c := h ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hy y, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem unip_scalar {n : ℕ} (hn : 0 < n) {c : ℂ} (h : IsNilpotent ((c • (1 : LocalCorrespondence.Mat n)) - 1)) : c = 1 := by
  obtain ⟨k, hk⟩ := h
  have e : (c • (1 : LocalCorrespondence.Mat n)) - 1 = (c - 1) • (1 : LocalCorrespondence.Mat n) := by rw [sub_smul, one_smul]
  rw [e, smul_pow, one_pow] at hk
  have := congrFun (congrFun hk ⟨0, hn⟩) ⟨0, hn⟩
  simp at this
  exact sub_eq_zero.1 this.1

variable {p n : ℕ} [Fact p.Prime]

theorem exists_conj_weilGroup_of_irreducible {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {v : RamanujanSelberg.Pl F}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (hWD : ∀ i, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) (hN : V.N = 0) (hV : V.Irr)
    {P : Ideal Zb} (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 F)) :
    ∃ (f : AbsGaloisRat → (LocalCorrespondence.lf v).W) (X : GL (Fin n) ℂ),
      (∀ g ∈ WeilDeligneTheory.WW F P, ∀ h ∈ WeilDeligneTheory.WW F P, f (g * h) = f g * f h) ∧ (∀ w, ∃ g ∈ WeilDeligneTheory.WW F P, f g = w) ∧
      (∀ g ∈ WeilDeligneTheory.WW F P, LocalCorrespondence.LF.deg (f g) = WeilDeligneTheory.deg F P g) ∧
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup F P, g ∈ Gal N → V.ρ (f g) = 1) ∧
      ∀ g ∈ WeilDeligneTheory.WW F P, (ρ g).val.map ι * X.val = X.val * V.ρ (f g) := by
  obtain ⟨i, hi, -, f, hf, hmul, hsurj, hsm⟩ := exists_map_weilGroup_local hP hv
  obtain ⟨Φ, u, X, hΦ, hu, hc, hm⟩ := weilDeligne_rel_of_monodromy_zero (hWD i hi) hN
  obtain ⟨c, hcu⟩ := schur_C hV hc
  have c1 : c = 1 := unip_scalar hV.1 (hcu ▸ hu)
  have u1 : u = 1 := Units.ext (by rw [hcu, c1, one_smul]; rfl)
  refine ⟨f, X, hmul, hsurj, fun g hg => (hf g hg).2, hsm n V.ρ V.smooth, fun g hg => ?_⟩
  set w := f g with hw
  have hdeg : LocalCorrespondence.LF.deg (Φ ^ LocalCorrespondence.LF.deg w * w) = 0 := by
    rw [deg_mul, deg_zpow, hΦ]
    ring
  have heq : Φ ^ (-LocalCorrespondence.LF.deg w) * (Φ ^ LocalCorrespondence.LF.deg w * w) = w := by
    rw [zpow_neg, inv_mul_cancel_left]
  have himg : RegularReciprocity.St.IsWeilGroupImage i (Φ ^ (-LocalCorrespondence.LF.deg w) * (Φ ^ LocalCorrespondence.LF.deg w * w)) g := by
    rw [heq]; exact (hf g hg).1
  have := hm (-LocalCorrespondence.LF.deg w) _ g hdeg himg
  rw [heq, u1, one_zpow, Units.val_one, mul_one] at this
  exact this

end ArtinGaloisProofs.FormLocalProperties
