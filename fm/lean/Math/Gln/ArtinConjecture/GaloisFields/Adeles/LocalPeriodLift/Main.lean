import Gln.ArtinConjecture.GaloisFields.Adeles.LocalPeriodLift.InertPlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_lift
open ArtinGalois.PW ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ConjugateCompletionIso

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem assemble (g : GlobalChoices k) (n : ℕ) (E : Finset (places k).V) (H : (places k).V → RamanujanSelberg.G k (2 * n + 1))
    (hH : ∀ v, H v ∈ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g (2 * n + 1) ∧ PI (H v) ∧
      ∀ t, t ≠ v.1 → t ≠ conjOf v.1 → ArtinGalois.AutomorphicAnalyticInputs.cpt t (H v) = 1) :
    ∃ hh ∈ ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding.ConjugationFixedSubgroup g (2 * n + 1), PI hh ∧
      (∀ t, (∀ v ∈ E, t ≠ v.1 ∧ t ≠ conjOf v.1) → ArtinGalois.AutomorphicAnalyticInputs.cpt t hh = 1) ∧
      ∀ v ∈ E, ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 hh = ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (H v) ∧
        ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf v.1) hh = ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf v.1) (H v) := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, trivialInfinitePart_one, fun t _ => map_one _, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v E hv ih =>
    obtain ⟨hh, hG, hP, h1, h2⟩ := ih
    refine ⟨H v * hh, mul_mem (hH v).1 hG, trivialInfinitePart_mul (hH v).2.1 hP, ?_, ?_⟩
    · intro t ht
      have hv0 := ht v (Finset.mem_insert_self v E)
      rw [map_mul, (hH v).2.2 t hv0.1 hv0.2, h1 t (fun u hu => ht u (Finset.mem_insert_of_mem hu)), one_mul]
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · have off : ∀ t, (t = u.1 ∨ t = conjOf u.1) → ∀ w ∈ E, t ≠ w.1 ∧ t ≠ conjOf w.1 := by
          intro t ht w hw
          have hne : u ≠ w := fun e => hv (e ▸ hw)
          exact ⟨fun e => place_disj hne ht (Or.inl e), fun e => place_disj hne ht (Or.inr e)⟩
        constructor
        · rw [map_mul, h1 _ (off _ (Or.inl rfl)), mul_one]
        · rw [map_mul, h1 _ (off _ (Or.inr rfl)), mul_one]
      · have hne : v ≠ u := fun e => hv (e ▸ hu)
        obtain ⟨a1, a2⟩ := h2 u hu
        constructor
        · rw [map_mul, (hH v).2.2 _ (fun e => place_disj hne (Or.inl e) (Or.inl rfl))
            (fun e => place_disj hne (Or.inr e) (Or.inl rfl)), one_mul, a1]
        · rw [map_mul, (hH v).2.2 _ (fun e => place_disj hne (Or.inl e) (Or.inr rfl))
            (fun e => place_disj hne (Or.inr e) (Or.inr rfl)), one_mul, a2]

theorem infiniteComponent_eq_one_of_trivial {N : ℕ} {x : RamanujanSelberg.G k N} (hx : PI x) (w : InfinitePlace k) : ArtinGalois.SliceCentralCharacter.cI w x = 1 := by
  refine Matrix.ext fun i j => ?_
  have h := congrFun (congrFun hx i) j
  rw [Matrix.map_apply] at h
  change (x.val i j).1 = (1 : Matrix (Fin N) (Fin N) (InfiniteAdeleRing k)) i j at h
  unfold ArtinGalois.SliceCentralCharacter.cI
  rw [Matrix.map_apply, h, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

end ArtinGaloisProofs.a12_lift

open ArtinGaloisProofs.a12_lift in
theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.xLift_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PeriodLiftClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PeriodLiftClaim ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.Lift
  intro _ k _ _ g n E y hy
  have hloc : ∀ v, ∃ H, HasLocalLiftAt g n v y H := fun v => by
    by_cases hs : (ArtinGalois.PW.places k).split v
    · exact local_split g n v hs y
    · exact local_inert g n v hs y
  choose H hH using hloc
  unfold HasLocalLiftAt at hH
  obtain ⟨hh, hG, hP, h1, h2⟩ := assemble g n E H (fun v => ⟨(hH v).1, (hH v).2.1, (hH v).2.2.1⟩)
  refine ⟨hh, hG, infiniteComponent_eq_one_of_trivial hP, ?_, ?_⟩
  · have hyc : ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ ArtinGalois.PW.conjOf v.1) →
        ArtinGalois.AutomorphicAnalyticInputs.cpt w y ∈ RamanujanSelberg.KO w (2 * n + 1) := by
      by_contra hc
      unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator at hy
      rw [if_neg hc] at hy
      exact zero_ne_one hy
    unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator
    rw [if_pos]
    intro w hw
    rw [map_mul, h1 w hw, one_mul]
    exact hyc w hw
  · intro Wf v hv
    obtain ⟨a1, a2⟩ := h2 v hv
    exact (hH v).2.2.2 (hh * y) (by rw [map_mul, map_mul, a1]) (by rw [map_mul, map_mul, a2]) Wf
