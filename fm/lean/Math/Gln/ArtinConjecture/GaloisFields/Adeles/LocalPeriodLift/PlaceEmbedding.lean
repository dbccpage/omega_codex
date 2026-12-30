import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.InfinitePart
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_lift
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ConjugateCompletionIso

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem chosen_eq {a b : RamanujanSelberg.Pl k} (ha : Chosen a) (hb : Chosen b) (h : a = conjOf b) : a = b := by
  have ha' : ¬ WellOrderingRel b (conjOf b) := by
    have := ha; unfold Chosen at this; rwa [h, ArtinGaloisProofs.g1true.conjOf_conjOf] at this
  have hb' : ¬ WellOrderingRel (conjOf b) b := hb
  rcases trichotomous_of WellOrderingRel b (conjOf b) with h1 | h1 | h1
  · exact absurd h1 ha'
  · rw [h, ← h1]
  · exact absurd h1 hb'

theorem place_disj {v v' : (places k).V} (hne : v ≠ v') {t : RamanujanSelberg.Pl k} (h1 : t = v.1 ∨ t = conjOf v.1)
    (h2 : t = v'.1 ∨ t = conjOf v'.1) : False := by
  apply hne
  apply Subtype.ext
  have c1 : Chosen v.1 := v.2
  have c2 : Chosen v'.1 := v'.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [← h1, ← h2]
  · exact chosen_eq c1 c2 (h1 ▸ h2)
  · exact (chosen_eq c2 c1 (h2 ▸ h1)).symm
  · exact conjOf_inj (h1 ▸ h2)

theorem conjPlaceEquiv_conjOf_eq_some (w : RamanujanSelberg.Pl k) : ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.cjE w (conjOf w) = some (E w) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.cjE
  have hex : ∃ e : (conjOf w).adicCompletion k ≃+* w.adicCompletion k, Continuous e ∧
      ∀ x : k, e (algebraMap k _ x) = algebraMap k _ (IsCMField.complexConj k x) := ⟨E w, E_cont w, E_alg w⟩
  rw [dif_pos hex]
  congr 1
  exact RingEquiv.ext (E_uniq w _ hex.choose_spec.1 hex.choose_spec.2)

theorem conjugateWhittakerFunction_eq {N : ℕ} (w : RamanujanSelberg.Pl k) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ)
    (a : GL (Fin N) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugateWhittakerFunction w Wf a = Wf (conjOf w) (Matrix.GeneralLinearGroup.map (E w).symm.toRingHom a) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugateWhittakerFunction; rw [conjPlaceEquiv_conjOf_eq_some]

theorem ev_mul {x : LocalCorrespondence.LF} {n : ℕ} (W : x.G n → ℂ) (a b : x.G n) : LocalCorrespondence.ev W (a.val * b.val) = W (a * b) := by
  unfold LocalCorrespondence.ev
  have h : (a.val * b.val).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero (a.isUnit.map Matrix.detMonoidHom).ne_zero (b.isUnit.map Matrix.detMonoidHom).ne_zero
  rw [dif_pos h]
  congr 1
  exact Units.ext rfl

theorem map_symm_map_completionEquiv {N : ℕ} (w : RamanujanSelberg.Pl k) (z : GL (Fin N) ((conjOf w).adicCompletion k)) :
    Matrix.GeneralLinearGroup.map (E w).symm.toRingHom (Matrix.GeneralLinearGroup.map (E w).toRingHom z) = z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (E w).symm ((E w) (z.val i j)) = z.val i j
  exact (E w).symm_apply_apply _

theorem jFin_cast {N : ℕ} {a b : RamanujanSelberg.Pl k} (h : a = b) (z : GL (Fin N) (a.adicCompletion k)) :
    RamanujanSelberg.finitePlaceEmbedding a z = RamanujanSelberg.finitePlaceEmbedding b (Matrix.GeneralLinearGroup.map (cst h).toRingHom z) := by
  subst h; congr 1

end ArtinGaloisProofs.a12_lift
