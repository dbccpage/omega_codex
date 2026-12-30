import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Pointwise Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeInducedModuleConv
open ArtinAllFieldsProofs.P3_11

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem gl_ext {g g' : ArithmeticGroupCohomology.GLa E N} (h : ∀ w : AdelicSymplecticBasics.Pl E, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin N) (AdelicSymplecticBasics.Fv E w) => x.val a b) (h w))

theorem cmp_loc (w : AdelicSymplecticBasics.Pl E) (x : GL (Fin N) (AdelicSymplecticBasics.Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : AdelicSymplecticBasics.Pl E} (h : w' ≠ w) (x : GL (Fin N) (AdelicSymplecticBasics.Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem fin_over (p : ℕ) (hp : p ≠ 0) : {v : AdelicSymplecticBasics.Pl E | (p : 𝓞 E) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(p : 𝓞 E)} ≠ 0 := by simpa using hp
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)

theorem exists_part (g : ArithmeticGroupCohomology.GLa E N) (s : Finset (AdelicSymplecticBasics.Pl E)) :
    ∃ a : ArithmeticGroupCohomology.GLa E N, (∀ w ∈ s, ArithmeticGroupCohomology.localComponentGL w a = ArithmeticGroupCohomology.localComponentGL w g) ∧ ∀ w, w ∉ s → ArithmeticGroupCohomology.localComponentGL w a = 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp, fun w _ => map_one _⟩
  | insert v s hv ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    refine ⟨a * ArithmeticGroupCohomology.localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v g), fun w hw => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hw with h | h
      · subst h; rw [map_mul, ha' _ hv, cmp_loc, one_mul]
      · have : w ≠ v := fun e => hv (e ▸ h)
        rw [map_mul, ha _ h, cmp_loc_ne this, mul_one]
    · rw [Finset.mem_insert, not_or] at hw
      rw [map_mul, ha' _ hw.2, cmp_loc_ne hw.1, mul_one]

theorem exists_split (p : ℕ) (hp : p ≠ 0) (g : ArithmeticGroupCohomology.GLa E N) :
    ∃ a : ArithmeticGroupCohomology.GLa E N, (∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w a = ArithmeticGroupCohomology.localComponentGL w g) ∧
      ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w a = 1 := by
  obtain ⟨a, ha, ha'⟩ := exists_part g (fin_over (E := E) p hp).toFinset
  exact ⟨a, fun w hw => ha w (by simpa using hw), fun w hw => ha' w (by simpa using hw)⟩

theorem comm_of (p : ℕ) {a h : ArithmeticGroupCohomology.GLa E N} (ha : ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w a = 1)
    (hh : ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) : a * h = h * a := by
  refine gl_ext fun w => ?_
  by_cases hw : (p : 𝓞 E) ∈ w.asIdeal
  · simp [hh w hw]
  · simp [ha w hw]

theorem cont_entry (w : AdelicSymplecticBasics.Pl E) (i j : Fin N) :
    Continuous fun g : ArithmeticGroupCohomology.GLa E N => (ArithmeticGroupCohomology.localComponentGL w g).val i j :=
  Continuous.comp (g := AutomorphicRepresentationsGL.ev w) (RestrictedProduct.continuous_eval w) (Units.continuous_val.matrix_elem i j)

theorem isClosed_unipotentAboveP (p : ℕ) (Np : Subgroup (ArithmeticGroupCohomology.GLa E N)) (hNp : ∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) :
    IsClosed (Np : Set (ArithmeticGroupCohomology.GLa E N)) := by
  have key : (Np : Set (ArithmeticGroupCohomology.GLa E N)) = ⋂ w : AdelicSymplecticBasics.Pl E, ⋂ i : Fin N, ⋂ j : Fin N,
      {g | ((p : 𝓞 E) ∈ w.asIdeal → (j < i → (ArithmeticGroupCohomology.localComponentGL w g).val i j = 0) ∧ (i = j → (ArithmeticGroupCohomology.localComponentGL w g).val i j = 1)) ∧
        ((p : 𝓞 E) ∉ w.asIdeal → (ArithmeticGroupCohomology.localComponentGL w g).val i j = (1 : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv E w)) i j)} := by
    ext g
    simp only [SetLike.mem_coe, hNp, BorelWeilSchwartzMatch.IsUnipotentAboveP, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h w i j
      exact ⟨fun hw => ⟨fun hji => ((h w).1 hw).1 hji, fun e => by subst e; exact ((h w).1 hw).2 i⟩,
        fun hw => by rw [(h w).2 hw]; rfl⟩
    · intro h w
      exact ⟨fun hw => ⟨fun i j hji => ((h w i j).1 hw).1 hji, fun j => ((h w j j).1 hw).2 rfl⟩,
        fun hw => Units.ext (Matrix.ext fun i j => (h w i j).2 hw)⟩
  rw [key]
  refine isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => ?_
  by_cases hw : (p : 𝓞 E) ∈ w.asIdeal
  · simp only [hw, not_true, false_implies, and_true, true_implies]
    by_cases hji : j < i
    · simp only [hji, hji.ne', false_implies, and_true, true_implies]
      exact isClosed_eq (cont_entry w i j) continuous_const
    · by_cases e : i = j
      · subst e
        simp only [hji, false_implies, true_and, true_implies]
        exact isClosed_eq (cont_entry w i i) continuous_const
      · simp only [hji, e, false_implies, and_self, Set.ofPred_true]
        exact isClosed_univ
  · simp only [hw, not_false_iff, false_implies, true_and, true_implies]
    exact isClosed_eq (cont_entry w i j) continuous_const

theorem J_open (p b : ℕ) (hp : p ≠ 0) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)))
    (hKt : ArithmeticGroupCohomology.IsLev Kt) (J : Subgroup (ArithmeticGroupCohomology.GLa E N)) (hJ : ∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) :
    IsOpen (J : Set (ArithmeticGroupCohomology.GLa E N)) := by
  let U : ∀ w : AdelicSymplecticBasics.Pl E, Set (AdelicSymplecticBasics.Fv E w) := fun w =>
    (fun y => (p : AdelicSymplecticBasics.Fv E w) ^ b * y) '' (w.adicCompletionIntegers E : Set (AdelicSymplecticBasics.Fv E w))
  have hU : ∀ w : AdelicSymplecticBasics.Pl E, IsOpen (U w) := fun w => by
    have hc : (p : AdelicSymplecticBasics.Fv E w) ^ b ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [← map_natCast (algebraMap E (AdelicSymplecticBasics.Fv E w))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp)
    exact (Homeomorph.mulLeft₀ _ hc).isOpenMap _ (Valued.isOpen_valuationSubring _)
  let S : Set (ArithmeticGroupCohomology.GLa E N) := (ArithmeticGroupCohomology.prodGL Kt : Set (ArithmeticGroupCohomology.GLa E N)) ∩
    ⋂ w ∈ {v : AdelicSymplecticBasics.Pl E | (p : 𝓞 E) ∈ v.asIdeal}, ⋂ i : Fin N, ⋂ j : Fin N,
      (fun g : ArithmeticGroupCohomology.GLa E N => (ArithmeticGroupCohomology.localComponentGL w g).val i j - (if i = j then 1 else 0)) ⁻¹' U w
  have hS : IsOpen S := (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hKt).inter ((fin_over (E := E) p hp).isOpen_biInter fun w _ =>
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (hU w).preimage ((cont_entry w i j).sub continuous_const))
  have hsub : S ⊆ J := by
    rintro g ⟨hg, hg'⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at hg'
    refine (hJ g).2 fun w => ⟨fun hw i j => ?_, fun _ => ?_⟩
    · obtain ⟨y, hy, e⟩ := hg' w hw i j
      exact ⟨y, hy, (eq_add_of_sub_eq' e.symm)⟩
    · simp only [SetLike.mem_coe, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg
      exact hg w
  have h1 : (1 : ArithmeticGroupCohomology.GLa E N) ∈ S := by
    refine ⟨one_mem (ArithmeticGroupCohomology.prodGL Kt), ?_⟩
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact fun w _ i j => ⟨0, zero_mem _, by simp [Matrix.one_apply]⟩
  exact Subgroup.isOpen_of_mem_nhds J (Filter.mem_of_superset (hS.mem_nhds h1) hsub)

end ArtinAllFieldsLemmas.HeckeInducedModuleConv
