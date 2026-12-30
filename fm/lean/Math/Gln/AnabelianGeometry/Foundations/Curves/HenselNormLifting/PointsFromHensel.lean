import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.HenselEquations

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem map_mvPolynomial_eval_eq_eval_map {R k σ : Type} [CommRing R] [CommRing k] (φ : R →+* k)
    (x : σ → R) (p : MvPolynomial σ R) :
    φ (MvPolynomial.eval x p) = MvPolynomial.eval (φ ∘ x) (MvPolynomial.map φ p) := by
  rw [MvPolynomial.eval_map]
  change φ (MvPolynomial.eval₂ (RingHom.id R) x p) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

theorem point_lifting_of_hensel_steps (hCh : NormLiftingChoices) (hTh : NormPolynomialReduction) (hJac : HasseJacobianNonvanishing)
    (hCnt : NormLiftZeroCountEqualDegree) : PrincipalReductionPointLifting := by
  intro E _ O F _ _ Fb _ _ hset hall G hnd h l hl hlk D hD hDb
  obtain ⟨t, g, s, W, ta, G0, ph, Q, hsg, htA, htr, hfd, hsep, hfdb, hsepb, hrank, hinj, hW,
    hG0b, hpole, hG0, hdeg, hph, hphL, hli, hdiv0, hL1, hQ, hprin⟩ :=
    hCh E O F Fb hset hall G hnd h l hl hlk D hD hDb
  obtain ⟨Th, hTh1, hTh2⟩ := hTh E O F Fb hset G t htA htr hfd hfdb hrank s ph
    (fun r => (hph r).1) (fun r => (hph r).2.2)
  have hk : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨hzero, hlin⟩ := hJac (IsLocalRing.ResidueField O) Fb G.isFunField_reduction (G.red t) htr hfdb hsepb
    l g s hlk W ta (G.redDiv2 h G0) (fun r => G.red (ph r)) hinj hW hG0b hphL hli hdiv0 hL1
    (Th.map (MvPolynomial.map (IsLocalRing.residue O))) hTh2
  choose ta' hta' using fun i => IsLocalRing.residue_surjective (ta i)
  let eV : Fin s ⊕ Fin g ≃ Fin (s + g) := finSumFinEquiv
  let eR : Fin (s + g) ≃ Fin g × Fin l :=
    (finCongr (hsg.trans (mul_comm l g))).trans finProdFinEquiv.symm
  let P : Fin (s + g) → MvPolynomial (Fin (s + g)) O := fun k =>
    MvPolynomial.rename eV (HasseDerivativeEquation Th (eR k).1 (eR k).2)
  let a0 : Fin (s + g) → O := fun k => Sum.elim (0 : Fin s → O) ta' (eV.symm k)
  have hP : ∀ k (x : Fin (s + g) → O), MvPolynomial.eval x (P k) =
      MvPolynomial.eval (x ∘ eV) (HasseDerivativeEquation Th (eR k).1 (eR k).2) := fun k x =>
    MvPolynomial.eval_rename _ _ _
  have ha0 : a0 ∘ eV = Sum.elim (0 : Fin s → O) ta' := by
    funext x
    simp [a0]
  have hresx : IsLocalRing.residue O ∘ Sum.elim (0 : Fin s → O) ta' = Sum.elim (0 : Fin s → IsLocalRing.ResidueField O) ta := by
    funext x
    cases x <;> simp [hta']
  have h1 : ∀ k, IsLocalRing.residue O (MvPolynomial.eval a0 (P k)) = 0 := by
    intro k
    rw [hP, ha0, map_mvPolynomial_eval_eq_eval_map, hresx, map_hasseDerivativeEquation]
    exact hzero _ _ (eR k).2.2
  have h2 : IsUnit (IsLocalRing.residue O (Matrix.det (Matrix.of fun i j =>
      MvPolynomial.eval a0 (MvPolynomial.pderiv j (P i))))) := by
    rw [RingHom.map_det]
    apply isUnit_iff_ne_zero.2
    intro hdet
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    apply hw0
    have hv := hlin (fun x => w (eV x)) (by
      intro i j hj
      have e := congrFun hw (eR.symm (i, ⟨j, hj⟩))
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e, ← Equiv.sum_comp eV]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm]
      congr 1
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, P,
        Equiv.apply_symm_apply]
      rw [MvPolynomial.pderiv_rename eV.injective, MvPolynomial.eval_rename, ha0,
        map_mvPolynomial_eval_eq_eval_map, hresx, ← MvPolynomial.pderiv_map, map_hasseDerivativeEquation])
    funext k
    have := congrFun hv (eV.symm k)
    simpa using this
  obtain ⟨b, hb0, hbres⟩ := multivariateHensel_holds E O hset (s + g) P a0 h1 h2
  let c : Fin s → O := fun r => b (eV (Sum.inl r))
  let a : Fin g → O := fun i => b (eV (Sum.inr i))
  have hbe : b ∘ eV = Sum.elim c a := by
    funext x
    cases x <;> rfl
  have hc : ∀ r, IsLocalRing.residue O (c r) = 0 := by
    intro r
    change IsLocalRing.residue O (b (eV (Sum.inl r))) = 0
    rw [hbres]
    simp [a0]
  have ha : ∀ i, IsLocalRing.residue O (a i) = ta i := by
    intro i
    change IsLocalRing.residue O (b (eV (Sum.inr i))) = ta i
    rw [hbres]
    simp [a0, hta']
  have hvan : ∀ i, ∀ j < l, (Polynomial.hasseDeriv j (Th.map (MvPolynomial.eval c))).eval (a i) = 0 := by
    intro i j hj
    have e := hb0 (eR.symm (i, ⟨j, hj⟩))
    rw [hP, hbe, Equiv.apply_symm_apply, eval_sumElim_hasseDerivativeEquation] at e
    exact e
  have hdvd := fun i => X_sub_C_pow_dvd_of_hasseDeriv_eval_eq_zero _ (a i) l (hvan i)
  obtain ⟨hfA, hfred⟩ := affineFunctionFamily_mem_and_red_eq G ph (fun r => (hph r).1) c hc
  have hfL := affineFunctionFamily_mem_lSp ph G0 (fun r => (hph r).2.1) (fun r => (c r : E))
  have hdivf : IsDivOf (IsLocalRing.ResidueField O) Fb (G.red (AffineFunctionFamily ph (fun r => (c r : E))))
      (l • ∑ i, Finsupp.single (W i) (1 : ℤ) - G.redDiv2 h G0) := by
    rw [hfred]; exact hdiv0
  have hN : ∀ i, ∃ q : Polynomial E,
      ((Algebra.norm (IntermediateField.adjoin E ({t} : Set F))
        (AffineFunctionFamily ph (fun r => (c r : E))) : _) : F) =
        Polynomial.eval₂ (algebraMap E F) t
          ((Polynomial.X - Polynomial.C ((a i : O) : E)) ^ l * q) := by
    intro i
    obtain ⟨q, hq⟩ := hdvd i
    refine ⟨q.map O.subtype, ?_⟩
    rw [← hTh1 c, hq, ← Polynomial.eval₂_map]
    simp
  obtain ⟨P', hP'red, hP'div⟩ := hCnt E O F Fb hset hall G hnd h t htA hfd hsep hfdb hrank l g W
    ta G0 _ a hinj hW hpole hG0 hdeg hfA hfL hdivf ha hN
  have hf0 : AffineFunctionFamily ph (fun r => (c r : E)) ≠ 0 := by
    intro h0
    apply hli.ne_zero 0
    change G.red (ph 0) = 0
    rw [← hfred, h0, Defs_red_mem G G.A.zero_mem]
    exact map_zero G.res
  refine ⟨g, P', Q, fun i => (hP'red i).trans (hQ i).symm, ?_⟩
  have hfP : l • ∑ i, Finsupp.single (P' i) (1 : ℤ) - G0 ∈ Prin E F := ⟨_, hf0, hP'div⟩
  have := (Prin E F).sub_mem hfP hprin
  convert this using 1
  rw [Finset.sum_sub_distrib, smul_sub]
  abel

theorem equalChar_lifting_of_hensel_steps (hDisc : Api_Disc5G.{0}) (hRU : Api_RedUnit5G.{0}) (hCh : NormLiftingChoices)
    (hTh : NormPolynomialReduction) (hJac : HasseJacobianNonvanishing) (hCnt : NormLiftZeroCountEqualDegree) : DivisibleDivisorFunctionLifting :=
  equalChar_lifting_of_point_lifting hDisc hRU (point_lifting_of_hensel_steps hCh hTh hJac hCnt)

end G
end PadicSections
