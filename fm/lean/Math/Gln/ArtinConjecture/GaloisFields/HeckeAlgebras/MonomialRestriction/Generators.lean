import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.Faithfulness
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute ArtinGalois.BlockPermutationLemmas

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {n cc : ℕ}

section glob
variable [Fintype (AuxiliaryLevelPlace D n)]

theorem te_apply_zero {x : LocalCorrespondence.LF} {m : ℕ} (ϖ : x.Kˣ) : te (n := m) ϖ (fun _ => 0) = 1 := torusElement_zero ϖ

theorem lam_eq (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (w : AuxiliaryLevelPlace D n) (k : ℕ) :
    iota ϖ (minusculeCocharacterAt w k) = transportedLocalEmbedding D w.1 (lp k (ϖ w) : G (LocalCorrespondence.lf w.1) D.N) := by
  refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun v => ?_
  rw [iota, componentAt_productEmbedding]
  by_cases hv : v = w.1
  · subst hv
    rw [dif_pos w.2, componentAt_transportedLocalEmbedding]
    congr 1
    refine Units.ext (Matrix.ext fun a c => ?_)
    rw [rho_val, lp_eq, torusElement_val]
    by_cases hac : a = c
    · subst hac
      simp [mP, torusElement_mul_permMatrix_val, minusculeCocharacterAt, vec, mem_low]
    · have hc : Fin.cast B.hp c ≠ Fin.cast B.hp a := fun h => hac (Fin.cast_injective _ h).symm
      have h2 : (minusculeCocharacterAt (b := B.b) w k w).2 = 1 := rfl
      simp only [mP, torusElement_mul_permMatrix_val, Matrix.diagonal_apply_ne _ hac]
      rw [if_neg]
      intro h; rw [h2, Equiv.Perm.one_apply] at h; exact hc h
  · rw [atW_jwm_of_ne hv]
    split_ifs with hv'
    · have hne : (⟨v, hv'⟩ : AuxiliaryLevelPlace D n) ≠ w := fun e => hv (congrArg Subtype.val e)
      simp only [mP, minusculeCocharacterAt, hne, false_and, if_false, te_apply_zero, pm_one, mul_one, map_one]
    · rfl

theorem t_eq (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ)
    (hϖe : ∀ w : AuxiliaryLevelPlace D n, ∃ (j : Fin D.r) (_ : PlaceLiesAbove w.1 (D.q j n)) (e : (D.q j n).adicCompletion D.F →+* w.1.adicCompletion D.K),
      (∀ y : D.F, e (algebraMap D.F _ y) = baseToCompletion (D := D) w.1 y) ∧ ((ϖ w : (LocalCorrespondence.lf w.1).Kˣ) : (LocalCorrespondence.lf w.1).K) = e (D.unif j n))
    {w : AuxiliaryLevelPlace D n} {k : ℕ} {t : FiniteAdelicGL₁₁ D} (ht : LocPos D w.1 k t) : t = iota ϖ (minusculeCocharacterAt w k) := by
  rw [lam_eq]
  obtain ⟨j, hov, e, he, hpe⟩ := hϖe w
  refine ArtinGaloisProofs.AuxiliaryPlaceOperator.t_unique ArtinGalois.Fam.eUnif_holds ht ⟨n, j, hov, e, he, ?_⟩
  have := isLoc_lp (D := D) (w := w.1) k (ϖ w)
  rw [hpe] at this
  exact this

theorem gen_eq (hcc : 1 ≤ cc) (hF : ParahoricHeckeRestrictionBijective) {c : Coef B} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)}
    (ϖ : ∀ w : AuxiliaryLevelPlace D n, (LocalCorrespondence.lf w.1).Kˣ) (hϖ : ∀ w, RamanujanSelberg.Unif (LocalCorrespondence.lf w.1).v (ϖ w))
    (hq : ∀ w : AuxiliaryLevelPlace D n, ((LocalCorrespondence.lf w.1).q : Rb D c n 𝔞) = 1) (w : AuxiliaryLevelPlace D n) (k : ℕ) (x : MWt (AuxiliaryLevelPlace D n) B.b) :
    (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) (iota ϖ (minusculeCocharacterAt w k))) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (iota ϖ x) = minusculeDoubleCosetIndicator w k x := by
  rcases subsingleton_or_nontrivial (Rb D c n 𝔞) with hs | hs
  · exact Subsingleton.elim _ _
  unfold setIndicatorFun minusculeDoubleCosetIndicator
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨a, ha, a', ha', e⟩
    have e' : mP ϖ x = hP (n := n) a * mP ϖ (minusculeCocharacterAt w k) * hP (n := n) a' := by
      have := congrArg (hP (n := n)) e
      rwa [hP_mul, hP_mul, iota, iota, productComponents_productEmbedding, productComponents_productEmbedding] at this
    choose σ σ' hσ hσ' hx using fun v => monomial_doubleCoset_injective hF (hϖ v) (hq v) (minusculeCocharacterAt w k v) (x v)
      ⟨hP (n := n) a v, hP_mem hcc ha v, hP (n := n) a' v, hP_mem hcc ha' v, congrFun e' v⟩
    refine ⟨fun v => (0, σ v), fun v => (0, σ' v), fun v => ⟨rfl, hσ v⟩, fun v => ⟨rfl, hσ' v⟩, funext fun v => hx v⟩
  · rintro ⟨u, u', hu, hu', rfl⟩
    exact ⟨iota ϖ u, (iota_U hcc ϖ hϖ u).2 hu, iota ϖ u', (iota_U hcc ϖ hϖ u').2 hu', by rw [iota_mul, iota_mul]⟩

end glob
end ArtinGaloisProofs.HeckeMonomialRestriction
