import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.IntegralPoints
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

theorem cpt_dia_mul_val {N : ℕ} (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) :
    (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val = (z.val.2 w) • (cpt w s).val := by
  rw [map_mul, Units.val_mul]
  have hd : (cpt w (RamanujanSelberg.blockScalarDiagonal (n := N) N z)).val = Matrix.diagonal (fun _ : Fin N => z.val.2 w) := by
    refine Matrix.ext fun i j => ?_
    show ((RamanujanSelberg.blockScalarDiagonal (n := N) N z).val.map _) i j = _
    simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; exact h2 i.2) | skip
  rw [hd, Matrix.smul_eq_diagonal_mul]

theorem unit_cpt_ne (z : (RamanujanSelberg.Ad k)ˣ) (w : RamanujanSelberg.Pl k) : z.val.2 w ≠ 0 := by
  intro h
  have : (z.val * (z⁻¹).val).2 w = 1 := by rw [Units.mul_inv]; rfl
  rw [snd_mul'] at this
  have h2 : (z.val.2 * (z⁻¹).val.2) w = z.val.2 w * (z⁻¹).val.2 w := rfl
  rw [h2, h, zero_mul] at this
  exact zero_ne_one this

theorem anti_norm (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (y : RamanujanSelberg.Ad k) (hy : g.c y = -y) (w : RamanujanSelberg.Pl k) :
    ‖y.2 (conjOf w)‖ = ‖y.2 w‖ := by
  rw [← cnorm hC g, hy]
  show ‖-(y.2 w)‖ = _
  rw [norm_neg]

theorem supp_at (hS : IntegralSupportOfNeZero) (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k)
    (h2 : ‖(2 : w.adicCompletion k)‖ = 1) (x : QL.Tri N → RamanujanSelberg.Ad k) (hx : ∀ p, g.c (x p) = -x p) (z : (RamanujanSelberg.Ad k)ˣ)
    (hz : cpt w (RamanujanSelberg.blockScalarDiagonal N z * g.act 1 (ux x)) ∈ RamanujanSelberg.KO w N) (p : QL.Tri N) : ‖(x p).2 w‖ ≤ 1 := by
  let X : LocalCorrespondence.LF := ⟨k, w⟩
  let y : QL.Tri N → X.K := fun p => (x p).2 w
  have hP : (cpt w (g.act 1 (ux x))).val = (QL.uT0 y)⁻¹ * QL.uT0 (-y) := by
    rw [cpt_act]
    congr 1
    show UnitriangularOfEntries₂ _ = UnitriangularOfEntries₂ _
    congr 1
    funext i j h
    rw [hx]; rfl
  have hM : (cpt w (RamanujanSelberg.blockScalarDiagonal N z * g.act 1 (ux x))).val = (z.val.2 w) • ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) := by
    rw [cpt_dia_mul_val, hP]
  exact hS X N y (z.val.2 w) h2 (unit_cpt_ne z w) (fun i j => by rw [← hM]; exact (norm_entry_le_one_of_mem_integralGL₂ hz i j).1)
    (fun i j => by rw [← hM, ← Matrix.coe_units_inv]; exact (norm_entry_le_one_of_mem_integralGL₂ hz i j).2) p

theorem componentAbovePlace_at (v : (places k).V) (y : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) :
    (componentAbovePlace v y).2 w = if w = v.1 ∨ w = conjOf v.1 then y.2 w else 0 := by
  unfold componentAbovePlace
  by_cases hc : conjOf v.1 = v.1
  · rw [if_pos hc]
    by_cases h : w = v.1
    · subst h; rw [singleAdele_snd_self, if_pos (Or.inl rfl)]
    · rw [singleAdele_snd_of_ne _ h, if_neg]; rintro (h' | h'); exact h h'; exact h (h'.trans hc)
  · rw [if_neg hc, snd_add']
    show (singleTerm₂ v.1 (y.2 v.1)).2 w + (singleTerm₂ (conjOf v.1) (y.2 (conjOf v.1))).2 w = _
    by_cases h : w = v.1
    · subst h; rw [singleAdele_snd_self, singleAdele_snd_of_ne _ (Ne.symm hc), add_zero, if_pos (Or.inl rfl)]
    · by_cases h' : w = conjOf v.1
      · subst h'; rw [singleAdele_snd_of_ne _ h, singleAdele_snd_self, zero_add, if_pos (Or.inr rfl)]
      · rw [singleAdele_snd_of_ne _ h, singleAdele_snd_of_ne _ h', add_zero, if_neg]; rintro (e | e); exact h e; exact h' e

theorem componentAbovePlace_fst (v : (places k).V) (y : RamanujanSelberg.Ad k) : (componentAbovePlace v y).1 = 0 := by
  unfold componentAbovePlace; split_ifs
  · rfl
  · rw [fst_add']; show (0 : InfiniteAdeleRing k) + 0 = 0; rw [add_zero]

theorem chosen_conj (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (h : ¬ Chosen w) : Chosen (conjOf w) := by
  unfold Chosen at *
  rw [not_not] at h
  rw [conjOf_conjOf₃ hC g]
  exact fun h' => (asymm h h')

def chosenPlaceBelow₂ (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) : (places k).V :=
  ⟨if Chosen w then w else conjOf w, by
    by_cases h : Chosen w
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact chosen_conj hC g w h⟩

theorem val_chosenPlaceBelow (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) :
    (chosenPlaceBelow₂ hC g w).1 = if Chosen w then w else conjOf w := by
  rfl

theorem eq_chOf_or_eq_conjOf_chOf (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) :
    w = (chosenPlaceBelow₂ hC g w).1 ∨ w = conjOf (chosenPlaceBelow₂ hC g w).1 := by
  rw [val_chosenPlaceBelow]
  by_cases h : Chosen w
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr (conjOf_conjOf₃ hC g w).symm

theorem above_uniq (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (v v' : (places k).V) (w : RamanujanSelberg.Pl k)
    (h : w = v.1 ∨ w = conjOf v.1) (h' : w = v'.1 ∨ w = conjOf v'.1) : v = v' := by
  have key : ∀ a b : (places k).V, a.1 = conjOf b.1 → a = b := by
    intro a b hab
    by_cases hb : conjOf b.1 = b.1
    · exact Subtype.ext (hab.trans hb)
    · exfalso
      have ha := a.2; have hb2 := b.2
      unfold Chosen at ha hb2
      rw [hab, conjOf_conjOf₃ hC g] at ha
      rcases trichotomous_of WellOrderingRel b.1 (conjOf b.1) with h1 | h1 | h1
      · exact ha h1
      · exact hb h1.symm
      · exact hb2 h1
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Subtype.ext (h.symm.trans h')
  · exact key v v' (h.symm.trans h')
  · exact (key v' v (h'.symm.trans h)).symm
  · have : v.1 = v'.1 := by rw [← conjOf_conjOf₃ hC g v.1, ← h, h', conjOf_conjOf₃ hC g]
    exact Subtype.ext this

theorem cpt_eq (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (x x' : QL.Tri N → RamanujanSelberg.Ad k)
    (h1 : ∀ p, (x p).2 w = (x' p).2 w) (h2 : ∀ p, (x p).2 (conjOf w) = (x' p).2 (conjOf w)) :
    cpt w (g.act 1 (ux x)) = cpt w (g.act 1 (ux x')) := by
  apply Units.ext
  rw [cpt_act, cpt_act]
  have hA : (fun i j h => (x ⟨(i, j), h⟩).2 w) = (fun i j h => (x' ⟨(i, j), h⟩).2 w) := by
    funext i j h; exact h1 _
  have hB : (fun i j h => (g.c (x ⟨(i, j), h⟩)).2 w) = (fun i j h => (g.c (x' ⟨(i, j), h⟩)).2 w) := by
    funext i j h; rw [tau_spec hC g, tau_spec hC g, h2]
  rw [hA, hB]

theorem loc_dep (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (x x' : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k)
    (h1 : ∀ p, (x p).2 v.1 = (x' p).2 v.1) (h2 : ∀ p, (x p).2 (conjOf v.1) = (x' p).2 (conjOf v.1)) :
    loc g n D v (g.act 1 (ux x)) = loc g n D v (g.act 1 (ux x')) := by
  unfold loc
  by_cases hs : (places k).split v
  · rw [dif_pos hs, dif_pos hs]
    have hw := (g.hs v hs).1
    rw [← hw] at h1 h2
    rw [cpt_eq hC g _ x x' h1 h2]
  · rw [dif_neg hs, dif_neg hs]
    have hw := (g.hi v hs).1
    rw [← hw] at h1 h2
    rw [cpt_eq hC g _ x x' h1 h2]

theorem loc_one (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V) (hstd : StdAt g n D v)
    (x : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k) (hx : ∀ p, g.c (x p) = -x p) (hi : ∀ p, ‖(x p).2 v.1‖ ≤ 1) :
    loc g n D v (g.act 1 (ux x)) = 1 := by
  refine (hstd _ (act_one_mem_symmetricSpace_of_standardConj hC g _)).1 (localComponent_act_one_mem_integralGL g v.1 x hi fun p => ?_)
  rw [hx]; show ‖-((x p).2 v.1)‖ ≤ 1; rw [norm_neg]; exact hi p

theorem loc_zero (hS : IntegralSupportOfNeZero) (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (hstd : StdAt g n D v) (h2 : ‖(2 : v.1.adicCompletion k)‖ = 1)
    (x : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k) (hx : ∀ p, g.c (x p) = -x p) (p : QL.Tri (2 * n + 1))
    (hp : ¬ ‖(x p).2 v.1‖ ≤ 1) : loc g n D v (g.act 1 (ux x)) = 0 := by
  by_contra hne
  obtain ⟨z, -, hz, -⟩ := (hstd _ (act_one_mem_symmetricSpace_of_standardConj hC g _)).2 hne
  exact hp (supp_at hS hC g v.1 h2 x hx z hz p)

end ArtinGaloisProofs.LocalOrbitalIntegrals
