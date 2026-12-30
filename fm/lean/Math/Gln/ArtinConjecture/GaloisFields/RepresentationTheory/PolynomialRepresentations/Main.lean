import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolynomialRepresentations.ScalarsAndAdjugate
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.z6pol

theorem ev_bind (N : ℕ) (P : MvPolynomial (Fin N × Fin N) ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ev A (MvPolynomial.bind₁ (fun p : Fin N × Fin N => adjugate (genericMatrix₃ N) p.1 p.2) P) =
      MvPolynomial.eval (fun x => adjugate A x.1 x.2) P := by
  have hadj : ∀ p : Fin N × Fin N, ev A (adjugate (genericMatrix₃ N) p.1 p.2) = adjugate A p.1 p.2 := fun p => by
    have h := RingHom.map_adjugate (ev A) (genericMatrix₃ N)
    have h2 : (ev A).mapMatrix (genericMatrix₃ N) = A := gX_map_ev A
    rw [h2] at h
    exact congrFun (congrFun h p.1) p.2
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, hadj]

end ArtinGaloisProofs.z6pol

open ArtinGaloisProofs.z6pol in
theorem ArtinGalois.Z.polHi_holds : ArtinGalois.Z.PolHi := by
  unfold ArtinGalois.Z.PolHi
  intro N d a ξ m hw ham
  obtain ⟨⟨M, P, hP⟩, hirr, v, hv0, hv⟩ := hw
  have hex : ∀ i j, ∃ R : MvPolynomial (Fin N × Fin N) ℂ, ∀ g : GL (Fin N) ℂ,
      g.val.det ^ (-m) * ξ g i j = ev g.val R := by
    intro i j
    refine polyOf (P i j) (-m - M) (fun g => g.val.det ^ (-m) * ξ g i j) (fun g => ?_)
      (fun R => hiBound ξ a m ham M P hP hirr v hv0 hv i j R)
    have hd := Matrix.GeneralLinearGroup.det_ne_zero g
    have h1 : ev g.val (P i j) = ξ g i j * g.val.det ^ M := (hP g i j).symm
    have := pow_ne_zero M hd
    have := zpow_ne_zero m hd
    rw [h1, zpow_sub₀ hd, zpow_natCast, _root_.zpow_neg]
    field_simp
  choose R hR using hex
  refine ⟨Matrix.of R, fun g => ?_⟩
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, ArtinGalois.Z.evalPolynomialMatrix, Matrix.map_apply, Matrix.of_apply]
  exact hR i j g

open ArtinGaloisProofs.z6pol in
theorem ArtinGalois.Z.polLo_holds : ArtinGalois.Z.PolLo := by
  unfold ArtinGalois.Z.PolLo
  intro N d a ξ m hw ham
  obtain ⟨⟨M, P, hP⟩, hirr, v, hv0, hv⟩ := hw
  have hex : ∀ i j, ∃ R : MvPolynomial (Fin N × Fin N) ℂ, ∀ g : GL (Fin N) ℂ,
      g.val.det ^ m * ξ g⁻¹ j i = ev g.val R := by
    intro i j
    refine polyOf (MvPolynomial.bind₁ (fun p : Fin N × Fin N => adjugate (genericMatrix₃ N) p.1 p.2) (P j i))
      (m - ∑ l, a l - ((N - 1) * M : ℕ)) (fun g => g.val.det ^ m * ξ g⁻¹ j i) (fun g => ?_)
      (fun R => loBound ξ a m ham M P hP hirr v hv0 hv i j R)
    have hd := Matrix.GeneralLinearGroup.det_ne_zero g
    have hadj : (adjU g).val.det = g.val.det ^ (N - 1) := by
      simp [adjU, det_adjugate]
    have h1 : ev g.val (MvPolynomial.bind₁ (fun p : Fin N × Fin N => adjugate (genericMatrix₃ N) p.1 p.2) (P j i)) =
        ξ (adjU g) j i * g.val.det ^ ((N - 1) * M) := by
      rw [ev_bind, show (fun x : Fin N × Fin N => adjugate g.val x.1 x.2) = (fun x => (adjU g).val x.1 x.2) from rfl,
        ← hP (adjU g) j i, hadj, pow_mul]
    have hinv : ξ g⁻¹ j i = (g.val.det)⁻¹ ^ (∑ l, a l) * ξ (adjU g) j i := by
      rw [inv_eq g, map_mul, central ξ a hirr v hv0 hv, Matrix.smul_mul, Matrix.one_mul]
      rfl
    have := pow_ne_zero ((N - 1) * M) hd
    have := zpow_ne_zero m hd
    have := zpow_ne_zero (∑ l, a l) hd
    show g.val.det ^ m * ξ g⁻¹ j i = _
    rw [h1, hinv, zpow_sub₀ hd, zpow_sub₀ hd, zpow_natCast, _root_.inv_zpow']
    simp only [_root_.zpow_neg]
    field_simp
  choose R hR using hex
  refine ⟨Matrix.of R, fun g => ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, ArtinGalois.Z.evalPolynomialMatrix, Matrix.map_apply,
    Matrix.of_apply]
  exact hR i j g
