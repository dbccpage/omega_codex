import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.LocalDefs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section gen
variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {S : Matrix ι ι A}
theorem mem_unitaryGroupOfForm_iff {g : GL ι A} : g ∈ UG S ↔ g.val * S * g.valᴴ = S := Iff.rfl
theorem mat_cont : Continuous (mat : UG S → Matrix ι ι A) := Units.continuous_val.comp continuous_subtype_val
theorem mat_entry_cont (i j) : Continuous fun g : UG S => mat g i j := mat_cont.matrix_elem i j
theorem continuous_unitaryGroupOfForm_of_matrix (hS : S * S = 1) {X : Type*} [TopologicalSpace X] {f : X → UG S}
    (h : Continuous fun x => mat (f x)) : Continuous f := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨h, ?_⟩) _
  have : ∀ x, ((f x).1⁻¹).val = S * (mat (f x))ᴴ * S := fun x => Units.inv_eq_of_mul_eq_one_right (by
    have e : mat (f x) * S * (mat (f x))ᴴ = S := (f x).2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, hS])
  simp only [this]
  exact (continuous_const.matrix_mul h.matrix_conjTranspose).matrix_mul continuous_const
theorem continuous_unitaryGroupMap {B : Type} [CommRing B] [StarRing B] [TopologicalSpace B] {S' : Matrix ι ι B} {f : A →+* B}
    (hf : ∀ x, f (star x) = star (f x)) (hS : S.map f = S') (hc : Continuous f) : Continuous (unitaryGroupMap f hf hS) :=
  Continuous.subtype_mk ((glMap_cont hc).comp continuous_subtype_val) _
instance skew_secondCountableTopology [SecondCountableTopology A] : SecondCountableTopology (Skew n A) :=
  IsEmbedding.subtypeVal.secondCountableTopology
variable [T2Space A]
theorem isClosed_unitaryGroupOfForm : IsClosed (UG S : Set (GL ι A)) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul
    Units.continuous_val.matrix_conjTranspose) continuous_const
theorem isClosedEmbedding_unitaryGroup_val : IsClosedEmbedding (Subtype.val : UG S → GL ι A) := isClosed_unitaryGroupOfForm.isClosedEmbedding_subtypeVal
theorem skew_closedEmb : IsClosedEmbedding (Subtype.val : Skew n A → Matrix (Fin n) (Fin n) A) :=
  IsClosed.isClosedEmbedding_subtypeVal (s := {g : Matrix (Fin n) (Fin n) A | gᴴ = -g})
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_neg)
theorem isClosed_unitaryUnipotentRadical (wt : ι → ℤ) : IsClosed (unitaryUnipotentRadical S wt : Set (UG S)) :=
  (isClosed_unipotentRadicalGL wt).preimage continuous_subtype_val
variable [LocallyCompactSpace A]
instance unitaryGroup_locallyCompactSpace : LocallyCompactSpace (UG S) := locallyCompactSpace_closed_subgroup isClosed_unitaryGroupOfForm
instance skew_locallyCompactSpace : LocallyCompactSpace (Skew n A) := skew_closedEmb.locallyCompactSpace
instance unipotentRadical_locallyCompactSpace (wt : ι → ℤ) : LocallyCompactSpace (unitaryUnipotentRadical S wt) := locallyCompactSpace_closed_subgroup (isClosed_unitaryUnipotentRadical wt)
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem conjPlace_conjPlace₆ (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
@[simp] theorem conjPlaceOver_conjPlaceOver (w : Ov v) : cO (cO w) = w := Subtype.ext (conjPlace_conjPlace₆ w.1)
@[simp] theorem coe_conjPlaceOver (w : Ov v) : (cO w).1 = cP w.1 := rfl
def cOE (v : V E) : Ov v ≃ Ov v := ⟨cO, cO, conjPlaceOver_conjPlaceOver, conjPlaceOver_conjPlaceOver⟩
theorem conjPlaceOver_injective : Function.Injective (cO : Ov v → Ov v) := (cOE v).injective
theorem placeOver_eq_or_eq_conj (w u : Ov v) : u = w ∨ u = cO w := by
  classical
  obtain ⟨t, ht⟩ := v.2
  have a := w.2; have b := u.2
  simp only [ht, Finset.mem_insert, Finset.mem_singleton] at a b
  rcases a with a | a <;> rcases b with b | b <;> simp [Subtype.ext_iff, a, b, conjPlace_conjPlace₆]
instance : Nonempty (Ov v) := ⟨chosenPlaceAbove₂ v⟩
theorem split_iff (w : Ov v) : Split v ↔ cP w.1 ≠ w.1 := ⟨fun h => h w, fun h u => by
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · exact h
  · rw [coe_conjPlaceOver, conjPlace_conjPlace₆]; exact h.symm⟩
theorem split_iff' (w : Ov v) : Split v ↔ cO w ≠ w := (split_iff w).trans (by simp [Subtype.ext_iff])
theorem not_split_iff (w : Ov v) : ¬ Split v ↔ cP w.1 = w.1 := by rw [split_iff w, not_not]
theorem conjPlaceOver_of_not_split (h : ¬ Split v) (w : Ov v) : cO w = w := Subtype.ext ((not_split_iff w).1 h)
theorem placeOver_eq_of_not_split (h : ¬ Split v) (w u : Ov v) : u = w :=
  (placeOver_eq_or_eq_conj w u).elim id fun e => e.trans (conjPlaceOver_of_not_split h w)
@[reducible] def uniquePlaceOverOfNotSplit (h : ¬ Split v) : Unique (Ov v) := ⟨⟨chosenPlaceAbove₂ v⟩, placeOver_eq_of_not_split h _⟩
open Classical in
theorem univ_placesOver_eq_pair (w : Ov v) : (Finset.univ : Finset (Ov v)) = {w, cO w} := by
  ext u; simpa using placeOver_eq_or_eq_conj w u
theorem prod_placesOver_of_split {M : Type*} [CommMonoid M] (h : Split v) (w : Ov v) (f : Ov v → M) :
    ∏ u, f u = f w * f (cO w) := by
  classical rw [univ_placesOver_eq_pair w, Finset.prod_pair ((split_iff' w).1 h).symm]
theorem prod_placesOver_of_not_split {M : Type*} [CommMonoid M] (h : ¬ Split v) (w : Ov v) (f : Ov v → M) : ∏ u, f u = f w :=
  Finset.prod_eq_single w (fun u _ e => absurd (placeOver_eq_of_not_split h w u) e) (by simp)
theorem sum_placesOver_of_split {M : Type*} [AddCommMonoid M] (h : Split v) (w : Ov v) (f : Ov v → M) :
    ∑ u, f u = f w + f (cO w) := by
  classical rw [univ_placesOver_eq_pair w, Finset.sum_pair ((split_iff' w).1 h).symm]
theorem sum_placesOver_of_not_split {M : Type*} [AddCommMonoid M] (h : ¬ Split v) (w : Ov v) (f : Ov v → M) : ∑ u, f u = f w :=
  Finset.sum_eq_single w (fun u _ e => absurd (placeOver_eq_of_not_split h w u) e) (by simp)
theorem prod_comp_conjPlaceOver₂ {M : Type*} [CommMonoid M] (f : Ov v → M) : ∏ u, f (cO u) = ∏ u, f u := (cOE v).prod_comp f
theorem sum_comp_conjPlaceOver {M : Type*} [AddCommMonoid M] (f : Ov v → M) : ∑ u, f (cO u) = ∑ u, f u := (cOE v).sum_comp f
theorem orb_val (w : Ov v) : orb w.1 = v := Subtype.ext (by
  classical
  ext u
  simp only [orb, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h => by simpa [Subtype.ext_iff] using placeOver_eq_or_eq_conj w ⟨u, h⟩⟩
  rintro (rfl | rfl)
  exacts [w.2, (cO w).2])
theorem mem_iff_orb {w : Pl E} : w ∈ v.1 ↔ orb w = v :=
  ⟨fun h => orb_val ⟨w, h⟩, fun h => by subst h; simp [orb]⟩
theorem orbit_conjPlace₂ (w : Pl E) : orb (cP w) = orb w := mem_iff_orb.1 (by simp [orb])
theorem residueCard_conjPlace₅ (w : Pl E) : qv (cP w) = qv w := by
  rw [residueCard_eq_card_quotient₂, residueCard_eq_card_quotient₂]
  congr 1
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj E).surjective _).symm).toEquiv
theorem residueCard_conjPlaceOver (w : Ov v) : qv (cO w).1 = qv w.1 := residueCard_conjPlace₅ _
theorem qv_placeOver_eq_qE (w : Ov v) : qv w.1 = residueCardAbove v := by
  rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
  exacts [rfl, residueCard_conjPlaceOver _]
theorem one_lt_placeResidueCard (v : V E) : 1 < residueCardAbove v := one_lt_residueCard₇ _
theorem two_le_residueCardAbove (v : V E) : 2 ≤ residueCardAbove v := two_le_residueCard₃ _
theorem residueCardAbove_pos₂ (v : V E) : 0 < residueCardAbove v := residueCard_pos₃ _
theorem norm_cL {w u : Pl E} (h : cP w = u) (x) : ‖cL h x‖ = ‖x‖ := by
  subst h
  by_cases hx : x = 0
  · simp [hx]
  have e := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)).symm
  rw [norm_of_val _ e, norm_of_val _ (x := cL rfl x) ((DefiniteUnitaryGroup.valuation_localConj (cA E) rfl x).trans e), residueCard_conjPlace₅]
theorem cL_cont {w u : Pl E} (h : cP w = u) : Continuous (cL h) := DefiniteUnitaryGroup.continuous_localConj _ h
theorem cL_cL' {w u : Pl E} (h : cP w = u) (h' : cP u = w) (x) : cL h' (cL h x) = x := DefiniteUnitaryGroup.localConj_localConj₂ _ h h' x
theorem completionConj_embedding {w u : Pl E} (h : cP w = u) (e : E) : cL h (toV w e) = toV u (star e) := DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h e
instance : CompleteSpace (SemilocalCompletion v) := inferInstanceAs (CompleteSpace ((w : Ov v) → Fv E w.1))
instance : ProperSpace (SemilocalCompletion v) := inferInstanceAs (ProperSpace ((w : Ov v) → Fv E w.1))
instance : SecondCountableTopology (SemilocalCompletion v) := inferInstance
instance : IsUltrametricDist (SemilocalCompletion v) := inferInstanceAs (IsUltrametricDist ((w : Ov v) → Fv E w.1))
instance : NormOneClass (SemilocalCompletion v) := inferInstanceAs (NormOneClass ((w : Ov v) → Fv E w.1))
instance : Nontrivial (SemilocalCompletion v) := NormOneClass.nontrivial
instance localAlgebra_borelSpace : BorelSpace (SemilocalCompletion v) := ⟨rfl⟩
instance skBorel : BorelSpace (Skew n (SemilocalCompletion v)) := ⟨rfl⟩
def mkA (x : (w : Ov v) → Fv E w.1) : SemilocalCompletion v := x
@[simp] theorem semilocalEval_mk (x : (w : Ov v) → Fv E w.1) (w) : evO w (mkA x) = x w := rfl
theorem localAlgebra_ext {x y : SemilocalCompletion v} (h : ∀ w, evO w x = evO w y) : x = y := funext h
theorem continuous_semilocalEval (w : Ov v) : Continuous (evO w) := continuous_apply (A := fun w : Ov v => Fv E w.1) w
theorem continuous_semilocalCompletion_of_eval {X : Type*} [TopologicalSpace X] {f : X → SemilocalCompletion v} (h : ∀ w, Continuous fun x => evO w (f x)) :
    Continuous f := continuous_pi (A := fun w : Ov v => Fv E w.1) h
theorem semilocalEval_star (w : Ov v) (x : SemilocalCompletion v) : evO w (star x) = cL (conjPlace_conjPlace₆ w.1) (evO (cO w) x) := rfl
theorem semilocalEval_star_of_conjPlace_eq {w u : Ov v} (h : cP w.1 = u.1) (x : SemilocalCompletion v) : evO u (star x) = cL h (evO w x) := by
  obtain rfl : w = cO u := Subtype.ext (by rw [coe_conjPlaceOver, ← h, conjPlace_conjPlace₆])
  rfl
theorem semilocalEval_conjPlaceOver_star (w : Ov v) (x : SemilocalCompletion v) : evO (cO w) (star x) = cL rfl (evO w x) := semilocalEval_star_of_conjPlace_eq rfl x
theorem norm_semilocalEval_star (w : Ov v) (x : SemilocalCompletion v) : ‖evO w (star x)‖ = ‖evO (cO w) x‖ := norm_cL (conjPlace_conjPlace₆ w.1) _
instance : ContinuousStar (SemilocalCompletion v) := ⟨continuous_semilocalCompletion_of_eval fun w => (cL_cont (conjPlace_conjPlace₆ w.1)).comp (continuous_semilocalEval (cO w))⟩
theorem norm_semilocalEval_le (w : Ov v) (x : SemilocalCompletion v) : ‖evO w x‖ ≤ ‖x‖ := norm_le_pi_norm (G := fun w : Ov v => Fv E w.1) x w
theorem semilocalCompletion_norm_le_iff {x : SemilocalCompletion v} {r : ℝ} : ‖x‖ ≤ r ↔ ∀ w, ‖evO w x‖ ≤ r :=
  pi_norm_le_iff_of_nonempty (G := fun w : Ov v => Fv E w.1) (f := x)
theorem semilocalCompletion_norm_lt_iff {x : SemilocalCompletion v} {r : ℝ} : ‖x‖ < r ↔ ∀ w, ‖evO w x‖ < r := by
  refine ⟨fun h w => (norm_semilocalEval_le w x).trans_lt h, fun h => ?_⟩
  exact (pi_norm_lt_iff (G := fun w : Ov v => Fv E w.1) (x := x) ((norm_nonneg _).trans_lt (h (chosenPlaceAbove₂ v)))).2 h
theorem semilocalCompletion_norm_eq_max (w : Ov v) (x : SemilocalCompletion v) : ‖x‖ = max ‖evO w x‖ ‖evO (cO w) x‖ :=
  le_antisymm (semilocalCompletion_norm_le_iff.2 fun u => by rcases placeOver_eq_or_eq_conj w u with rfl | rfl <;> simp)
    (max_le (norm_semilocalEval_le _ _) (norm_semilocalEval_le _ _))
theorem semilocalCompletion_norm_eq_of_not_split (h : ¬ Split v) (w : Ov v) (x : SemilocalCompletion v) : ‖x‖ = ‖evO w x‖ := by
  rw [semilocalCompletion_norm_eq_max w, conjPlaceOver_of_not_split h, max_self]
instance : NormedStarGroup (SemilocalCompletion v) := ⟨fun x => semilocalCompletion_norm_le_iff.2 fun w => (norm_semilocalEval_star w x).trans_le (norm_semilocalEval_le _ _)⟩
theorem semilocalCompletion_isUnit_iff {x : SemilocalCompletion v} : IsUnit x ↔ ∀ w, evO w x ≠ 0 :=
  (Pi.isUnit_iff (M := fun w : Ov v => Fv E w.1) (x := x)).trans (forall_congr' fun w => isUnit_iff_ne_zero)
theorem semilocalEval_surjective (w : Ov v) : Function.Surjective (evO w) := by
  classical exact fun x => ⟨mkA (Pi.single w x), by simp⟩
theorem semilocalEval_injective_of_not_split (h : ¬ Split v) (w : Ov v) : Function.Injective (evO w) := fun x y e => localAlgebra_ext fun u => by
  rw [placeOver_eq_of_not_split h w u]; exact e
theorem isOpen_semilocalCompletion_closedBall {r : ℝ} (hr : 0 < r) : IsOpen {x : SemilocalCompletion v | ‖x‖ ≤ r} := by
  simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : SemilocalCompletion v) hr.ne'
theorem isCompact_semilocalCompletion_closedBall (r : ℝ) : IsCompact {x : SemilocalCompletion v | ‖x‖ ≤ r} := by
  simpa [Metric.closedBall] using isCompact_closedBall (0 : SemilocalCompletion v) r
theorem localAlgebra_norm_add_le {x y : SemilocalCompletion v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem norm_semilocal_matrix_mul_apply_le {κ μ ν : Type} [Fintype μ] {g : Matrix κ μ (SemilocalCompletion v)} {h : Matrix μ ν (SemilocalCompletion v)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ i j, ‖g i j‖ ≤ a) (hh : ∀ i j, ‖h i j‖ ≤ b) (i j) :
    ‖(g * h) i j‖ ≤ a * b := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun k _ =>
    (norm_mul_le _ _).trans (mul_le_mul (hg _ _) (hh _ _) (norm_nonneg _) ha)
theorem isOpen_semilocal_matrix_closedBall {κ μ : Type} [Finite κ] [Finite μ] {r : ℝ} (hr : 0 < r) :
    IsOpen {g : Matrix κ μ (SemilocalCompletion v) | ∀ i j, ‖g i j‖ ≤ r} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_semilocalCompletion_closedBall hr).preimage (continuous_id.matrix_elem i j)
theorem isCompact_semilocal_matrix_closedBall {κ μ : Type} (r : ℝ) : IsCompact {g : Matrix κ μ (SemilocalCompletion v) | ∀ i j, ‖g i j‖ ≤ r} := by
  have := isCompact_univ_pi fun _ : κ => isCompact_univ_pi fun _ : μ => isCompact_semilocalCompletion_closedBall (v := v) r
  have e : {g : Matrix κ μ (SemilocalCompletion v) | ∀ i j, ‖g i j‖ ≤ r} =
      (Set.univ.pi fun _ : κ => Set.univ.pi fun _ : μ => {x : SemilocalCompletion v | ‖x‖ ≤ r}) :=
    Set.ext fun g => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [e]; exact this
example : LocallyCompactSpace (LocalOddUnitary n v) := inferInstance
example : SecondCountableTopology (LocalOddUnitary n v) := inferInstance
example : T2Space (LocalOddUnitary n v) := inferInstance
example : IsTopologicalGroup (LocalOddUnitary n v) := inferInstance
example : BorelSpace (LocalOddUnitary n v) := inferInstance
example : BorelSpace (OddUnitaryBorelRadical n (SemilocalCompletion v)) := inferInstance
example : LocallyCompactSpace (OddUnitaryBorelRadical n (SemilocalCompletion v)) := inferInstance
example : LocallyCompactSpace (LocalSiegelLevi n v) := inferInstance
example : BorelSpace (Fin n → SemilocalCompletion v) := inferInstance
example : IsTopologicalAddGroup (Skew n (SemilocalCompletion v)) := inferInstance
end UnitaryLift
