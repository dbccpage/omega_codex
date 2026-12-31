import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SymmetricMeasurability
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaMeasurability

variable {Ω : Type} [MeasurableSpace Ω] {N : ℕ} {e : Ω → Fin N → ℂ}

theorem meas_esymm (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) (j : ℕ) (hj : j ≤ N) :
    Measurable fun o => MvPolynomial.eval (e o) (MvPolynomial.esymm (Fin N) ℂ j) := by
  have key : ∀ o, MvPolynomial.eval (e o) (MvPolynomial.esymm (Fin N) ℂ j) =
      (-1) ^ j * (∏ i, (Polynomial.X - Polynomial.C (e o i))).coeff (N - j) := by
    intro o
    have h1 := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map (e o)) (k := N - j) (by simp)
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.map_map] at h1
    rw [show N - (N - j) = j by omega] at h1
    rw [Finset.prod_eq_multiset_prod]
    have h2 : MvPolynomial.eval (e o) (MvPolynomial.esymm (Fin N) ℂ j) =
        (Finset.univ.val.map (e o)).esymm j := by
      rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin N) ℂ j (e o)]; rfl
    rw [h2]
    erw [h1]
    rw [← mul_assoc, ← mul_pow]; norm_num
  simp_rw [key]
  exact measurable_const.mul (h (N - j))

theorem meas_alg (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) (P : MvPolynomial (Fin N) ℂ) :
    Measurable fun o => MvPolynomial.eval (e o)
      ((MvPolynomial.esymmAlgHom (Fin N) ℂ N P : MvPolynomial.symmetricSubalgebra (Fin N) ℂ) : MvPolynomial (Fin N) ℂ) := by
  simp_rw [MvPolynomial.esymmAlgHom_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (meas_esymm h _ (by omega))

theorem meas_symm (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) (p : MvPolynomial (Fin N) ℂ) (hp : p.IsSymmetric) :
    Measurable fun o => MvPolynomial.eval (e o) p := by
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective ℂ (σ := Fin N) (n := N) (by simp) ⟨p, hp⟩
  have := meas_alg h P
  rw [hP] at this
  exact this

theorem meas_hc (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) (m : ℤ) : Measurable fun o => SymplecticTransfer.hc (e o) m := by
  unfold SymplecticTransfer.hc
  split_ifs
  · exact meas_symm h _ (MvPolynomial.hsymm_isSymmetric _ _ _)
  · exact measurable_const

theorem meas_prod (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) : Measurable fun o => ∏ i, e o i := by
  have hs : (∏ i : Fin N, MvPolynomial.X i : MvPolynomial (Fin N) ℂ).IsSymmetric := by
    intro σ
    rw [map_prod]
    simp only [MvPolynomial.rename_X]
    exact Equiv.prod_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin N) ℂ))
  have := meas_symm h _ hs
  simpa [map_prod] using this

theorem meas_schur (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) (μ : Fin N → ℤ) : Measurable fun o => SymplecticTransfer.schur μ (e o) := by
  unfold SymplecticTransfer.schur
  refine ((meas_prod h).pow_const _).mul ?_
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
  exact Finset.measurable_prod _ fun i _ => by simpa using meas_hc h _

theorem measurable_casselmanShalika (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e) {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (μ : Fin N → ℤ) :
    Measurable fun o => ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.casselmanShalikaValue₂ w μ (e o) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.casselmanShalikaValue₂
  split_ifs
  · exact measurable_const.mul (meas_schur h μ)
  · exact measurable_const

end ArtinGaloisProofs.CasselmanShalikaMeasurability
