import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.EvaluationLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OffPSatakeIntegrality
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep IsRep)
open ArtinGalois.Data (IndRep)

variable {B : Base} {D : Datum B}

theorem off_p (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 : Set (RamanujanSelberg.Pl D.F)) w) : (B.p : 𝓞 D.K) ∉ w.asIdeal := by
  intro h
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
  have := hP
  refine hw ⟨(ArtinGaloisProofs.DescentsExistUnique.plU D.F P), D.hS0 _ ?_, P, hP, hPw, ((ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := D.F) P).2)⟩
  have h' : (B.p : Zb) ∈ P := by
    rw [← hPw] at h
    simpa [Ideal.under, Ideal.mem_comap] using h
  rw [← (ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := D.F) P).2]
  simpa [Ideal.under, Ideal.mem_comap] using h'

theorem ent_mem (A : F0 D) (c : Coef B) (hV : A.ValIn c) (g : AbsGaloisRat) (hg : g ∈ Gal D.kF) (i j : Fin B.p) :
    (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g).val i j ∈ Oof B c.Ep := by
  rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep (ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A (η := 1) (by simpa using continuous_const))
    (ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A) hg]
  simp only [ArtinGaloisProofs.InducedHodgeTateWeightStep.mat]
  split_ifs with h
  · simpa [F0.psiEta] using hV _ h
  · exact zero_mem _

theorem det_inv (A : F0 D) (g : AbsGaloisRat) (hg : g ∈ Gal D.kF) :
    (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g⁻¹).val.det * (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g).val.det = 1 := by
  have hψ := ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A (η := 1) (by simpa using continuous_const)
  have hc := ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A
  rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ hc (inv_mem hg), ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ hc hg, ← Matrix.det_mul,
    ← ArtinGaloisProofs.InducedHodgeTateWeightStep.mat_mul hψ hc _ hg, inv_mul_cancel, ArtinGaloisProofs.InducedHodgeTateWeightStep.mat_one hψ hc, Matrix.det_one]

theorem coefficientsContainHeckeEigenvalues₂ : ArtinGalois.Fam.TwistedFormsAreAnchors.CoefficientsContainHeckeEigenvalues := by
  intro B D A φ c χ _ _ _ hPi hV hμ hδ hs
  refine ⟨fun n f hf => ?_, fun g => by rw [hμ, MonoidHom.one_apply, Units.val_one]; exact one_mem _⟩
  have hw : ∀ w : PlaceOutsideLevel D n, ∃ (a : Multiset ℂ) (g : AbsGaloisRat), g ∈ Gal D.kF ∧ a.card = B.p ∧ HasSatakeParameters₂ w.1 φ a ∧
      hp B a = A.Pol 1 g⁻¹ := by
    intro w
    have hoff : (B.p : 𝓞 D.K) ∉ w.1.asIdeal :=
      off_p w.1 fun ⟨v, hv, h⟩ => w.2 ⟨v, Or.inl hv, h⟩
    obtain ⟨_, _, -, hu⟩ := hPi
    obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hu w.1 hoff
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w.1
    obtain ⟨g, hg⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
    exact ⟨a, g, ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hg.1, ha.1, ⟨ψ, hψ, hne, ha⟩, hs w.1 P g a hoff hP hg ⟨ψ, hψ, hne, ha⟩⟩
  have hodd : Odd B.p := ⟨B.b, B.hp⟩
  have hcoef : ∀ (w : PlaceOutsideLevel D n) (i : ℕ), 0 < i → i ≤ B.p → f (T D c n w i) ∈ Oof B c.Ep := by
    intro w i h0 hi
    obtain ⟨a, g, hg, -, hsat, hh⟩ := hw w
    have ev : Even (i * (B.p - i)) := by
      rcases Nat.even_or_odd i with he | he
      · exact he.mul_right _
      · exact (Nat.Odd.sub_odd hodd he).mul_left _
    rw [hf.2 w i a h0 hi hsat, RamanujanSelberg.q, sqrt_pow _ _ ev, map_mul, map_pow, map_natCast, esymm_hp, hh]
    refine mul_mem (pow_mem (natCast_mem _ _) _) (mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_)
    exact coeff_charpolyRev_mem _ _ (ent_mem A c hV _ (inv_mem hg)) _
  intro t
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (show MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) ⧸ heckeRelationIdeal D c n from t)
  change f (AbstractLevelHeckeAlgebra.mk D c P) ∈ _
  induction P using MvPolynomial.induction_on with
  | C s => exact scalar_evaluation_mem_integers hμ hδ hf.1 s
  | add x y hx hy =>
    rw [show AbstractLevelHeckeAlgebra.mk D c (x + y) = AbstractLevelHeckeAlgebra.mk D c x + AbstractLevelHeckeAlgebra.mk D c y from rfl, map_add]
    exact add_mem hx hy
  | mul_X x k hx =>
    rw [show AbstractLevelHeckeAlgebra.mk D c (x * MvPolynomial.X k) = AbstractLevelHeckeAlgebra.mk D c x * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X k) from rfl, map_mul]
    refine mul_mem hx ?_
    rcases k with ⟨w, i⟩ | w
    · have hlt : i.val < B.p := i.2
      have e : T D c n w (i.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, i))) := by
        rw [T, dif_pos ⟨Nat.succ_pos _, hlt⟩]
        rfl
      exact e ▸ hcoef w _ (Nat.succ_pos _) hlt
    · have hp0 : 0 < B.p := B.fp.out.pos
      have e : T D c n w B.p = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) := by
        rw [T, dif_pos ⟨hp0, le_rfl⟩]
        rfl
      have e1 : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
        change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ = Ideal.Quotient.mk (heckeRelationIdeal D c n) 1
        refine (map_mul (Ideal.Quotient.mk (heckeRelationIdeal D c n)) _ _).symm.trans (Ideal.Quotient.eq.2 ?_)
        exact Ideal.subset_span ⟨w, rfl⟩
      obtain ⟨a, g, hg, hcard, hsat, hh⟩ := hw w
      have hM : f (T D c n w B.p) = (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g⁻¹).val.det := by
        rw [hf.2 w B.p a hp0 le_rfl hsat, Nat.sub_self, mul_zero, pow_zero, one_mul, esymm_hp, hh, F0.Pol,
          ArtinGaloisProofs.HeckePolysInterpolate.charpolyRev_coeff, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨B.p, rfl⟩, one_mul]
      have e2 := congrArg f e1
      rw [map_mul, ← e, hM, map_one] at e2
      have hX : f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) = (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) g).val.det := by
        have e3 := det_inv A g hg
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e2) (e2.trans e3.symm)
      rw [hX]
      exact det_mem _ _ (ent_mem A c hV g hg)

end ArtinGaloisProofs.OffPSatakeIntegrality

theorem ArtinGalois.Fam.TwistedFormsAreAnchors.coefficientsContainHeckeEigenvalues_holds : ArtinGalois.Fam.TwistedFormsAreAnchors.CoefficientsContainHeckeEigenvalues := ArtinGaloisProofs.OffPSatakeIntegrality.coefficientsContainHeckeEigenvalues₂
