import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Statement
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.HeckeRoots
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedSatakeFrobenius
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem p_notMem {K : Fld} [NumberField K] {p : ℕ} {w : RamanujanSelberg.Pl K} {P : Ideal Zb} (hu : P.under (𝓞 K) = w.asIdeal)
    (hp : (p : 𝓞 K) ∉ w.asIdeal) : (p : Zb) ∉ P := fun h => hp <| by
  rw [← hu, Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact h

theorem roots_one (M : Matrix (Fin 1) (Fin 1) ℂ) : M.charpoly.roots = {M 0 0} := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, roots_X_sub_C]

theorem nil_one {M : Matrix (Fin 1) (Fin 1) ℂ} (h : IsNilpotent M) : M = 0 := by
  have h0 : IsNilpotent (M 0 0) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k + 1, ?_⟩
    rw [← Matrix.det_fin_one M, ← Matrix.det_pow, pow_succ, hk, zero_mul, Matrix.det_zero]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h0.eq_zero]
  rfl

theorem read_wd {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K : Fld} [NumberField K] {ρ : Rep p 1} {w : RamanujanSelberg.Pl K}
    {i : Qb →+* (lf w).Kb} {V : LocalCorrespondence.WD (lf w) 1} (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) {a : (lf w).W} {g : AbsGaloisRat}
    (himg : RegularReciprocity.St.IsWeilGroupImage i a g) : V.ρ a 0 0 = ι ((ρ g).val 0 0) := by
  obtain ⟨Φ, t, u, X, dΦ, -, -, -, hu, -, -, hrel⟩ := h
  set m : ℤ := -LocalCorrespondence.LF.deg a with hm
  have hd : LocalCorrespondence.LF.deg ((Φ ^ m)⁻¹ * a) = 0 := by
    rw [F13_zero.deg_mul, F13_zero.deg_inv, F13_zero.deg_zpow, dΦ]
    omega
  have e0 : Φ ^ m * ((Φ ^ m)⁻¹ * a) = a := mul_inv_cancel_left _ _
  have e := hrel m ((Φ ^ m)⁻¹ * a) g hd (by rw [e0]; exact himg)
  have hu1 : u = 1 := Units.ext (sub_eq_zero.1 (nil_one hu))
  rw [e0, nil_one V.nil, smul_zero, IsNilpotent.exp_zero, mul_one, hu1, _root_.one_zpow, Units.val_one, mul_one] at e
  have hn1 : LocalCorrespondence.LF.nrm (0 : ℂ) a = 1 := by simp [LocalCorrespondence.LF.nrm]
  rw [hn1, one_smul] at e
  have hX : X.val 0 0 ≠ 0 := by
    have h1 : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
    rw [Matrix.det_fin_one] at h1
    exact h1.ne_zero
  have e1 := congrFun (congrFun e 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, mul_comm (X.val 0 0)] at e1
  exact (mul_right_cancel₀ hX e1).symm

theorem main : ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility := by
  unfold ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility
  intro hI p _ ι K _ ρ χ hCu _ hIne hWD w hpw
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hI.smo K 1 χ one_pos hCu).1 ar ε r hL w
  refine ⟨?_, fun P f a hP hf ha => ?_⟩
  · obtain ⟨P, hP, hu⟩ := F13_zero.lies_ex w
    obtain ⟨i, θ, hi, himg, hdeg⟩ := ArtinGaloisProofs.UnramifiedParameterAlgebra.model w P hP hu
    have hwd := hWD ar ε r hL w V i hpw hV hi
    have h1 : ∀ b : (lf w).W, LocalCorrespondence.LF.deg b = 0 → V.ρ b = 1 := by
      intro b hb
      have hI0 : (θ b).1 ∈ Ine P ⊓ Gal K :=
        WeilDeligneTheory.isDeg_zero.1 ((hdeg b).trans hb ▸ WeilDeligneTheory.isDeg_deg (θ b).2)
      have e := read_wd hwd (himg b)
      rw [hIne P hP (p_notMem hu hpw) _ hI0, Units.val_one, Matrix.one_apply_eq, map_one] at e
      ext k l
      rw [Subsingleton.elim k 0, Subsingleton.elim l 0, e, Matrix.one_apply_eq]
    have hinv : V.inv = ⊤ := by
      simp only [LocalCorrespondence.WD.inv, eq_top_iff, le_iInf_iff]
      intro b hb x _
      simp [h1 b hb]
    obtain ⟨Φ₀, t, u, X, dΦ, -⟩ := hwd
    refine ⟨(V.ρ Φ₀).charpoly.roots, (hsat V _ hV).2 ⟨⟨nil_one V.nil, hinv⟩, fun Φ dΦ' => ?_⟩⟩
    have h0 := h1 (Φ₀⁻¹ * Φ) (by rw [F13_zero.deg_mul, F13_zero.deg_inv, dΦ, dΦ']; rfl)
    have e : V.ρ Φ = V.ρ Φ₀ := by
      rw [← mul_one (V.ρ Φ₀), ← h0, ← map_mul, mul_inv_cancel_left]
    rw [e]
  · obtain ⟨i, w0, hi, himg, hd⟩ := ArtinGaloisProofs.UnramifiedParameterAlgebra.frob_lift hP hf
    have e := read_wd (hWD ar ε r hL w V i hpw hV hi) himg
    have ea := ((hsat V a hV).1 ha).2 w0 hd
    rw [← ea, roots_one, Multiset.prod_singleton, e, RingEquiv.symm_apply_apply]

end ArtinGaloisProofs.UnramifiedSatakeFrobenius

theorem ArtinGalois.Fam.InducedDetHeckeCharacter.pLoc_holds : ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility := ArtinGaloisProofs.UnramifiedSatakeFrobenius.main
