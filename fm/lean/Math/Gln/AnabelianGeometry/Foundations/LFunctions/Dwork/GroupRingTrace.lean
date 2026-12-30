import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ClassSums
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.TraceZero
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
namespace GroupRingTrace
open TraceZero₂
theorem cm {A : Type} [Ring A] (a b : A) : QuotientAddGroup.mk' (CommutatorAddSubgroup A) (a * b) = QuotientAddGroup.mk' (CommutatorAddSubgroup A) (b * a) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨a, b, rfl⟩)
theorem grp {O G Q : Type} [CommRing O] [Group G] [Fintype G] [AddCommGroup Q] (π : MonoidAlgebra O G →+ Q) (hπ : ∀ a b, π (a * b) = π (b * a))
    (y : MonoidAlgebra O G) (h : ∀ c : ConjClasses G, ∑ g with ConjClasses.mk g = c, y.coeff g = 0) : π y = 0 := by
  rw [← y.sum_coeff_single, Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_fiberwise _ ConjClasses.mk, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨a, rfl⟩ := ConjClasses.exists_rep c
  have e := congrArg (π.comp (MonoidAlgebra.singleAddHom a)) (h (ConjClasses.mk a))
  rw [map_zero, map_sum] at e
  rw [map_sum, ← e]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨b, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (Finset.mem_filter.1 hg).2)
  have := hπ (MonoidAlgebra.single b⁻¹ 1) (MonoidAlgebra.single (b * g) (y.coeff g))
  simpa [MonoidAlgebra.single_mul_single] using this
theorem mat {S Q ι : Type} [Ring S] [Fintype ι] [DecidableEq ι] [AddCommGroup Q] (π : Matrix ι ι S →+ Q) (hπ : ∀ a b, π (a * b) = π (b * a))
    (o : ι) (x : Matrix ι ι S) : π x = (π.comp (Matrix.singleAddMonoidHom o o)) x.trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  rw [Matrix.trace, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · simpa using hπ (Matrix.single i o (x i i)) (Matrix.single o i 1)
  · intro j _ hj
    have := hπ (Matrix.single i j (x i j)) (Matrix.single j j 1)
    rw [Matrix.single_mul_single_of_ne _ _ _ _ hj] at this
    simpa using this
  · simp
def ph (O : Type) {G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] (D : ℕ) {d : ℕ} (ρ : G →* GL (Fin d) R) :
    Matrix (Fin D) (Fin D) (MonoidAlgebra O G) →+* Matrix (Fin D × Fin d) (Fin D × Fin d) R :=
  (Matrix.compRingEquiv _ _ R).toRingHom.comp (MonoidAlgebra.lift O (Matrix (Fin d) (Fin d) R) G ((Units.coeHom _).comp ρ)).toRingHom.mapMatrix
theorem groupRingMatrixRep_powerSeries_mk_eq {O G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {D d : ℕ} (ρ : G →* GL (Fin d) R)
    (u : ℕ → Matrix (Fin D) (Fin D) (MonoidAlgebra O G)) : PowerSeriesMatrixMap (ph O D ρ) (PowerSeries.mk u) =
      Matrix.of fun a b : Fin D × Fin d => PowerSeries.mk fun n => ((u n a.1 b.1).coeff.sum fun g c => c • (ρ g).val) a.2 b.2 := by
  ext a b n
  rw [coeff_Ph_apply, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact congrFun₂ (MonoidAlgebra.lift_apply ((Units.coeHom _).comp ρ) (u n a.1 b.1)) a.2 b.2
theorem trace_groupRingMatrixRep {O G R : Type} [CommRing O] [Group G] [Fintype G] [CommRing R] [Algebra O R] {D d : ℕ} (ρ : G →* GL (Fin d) R)
    (x : Matrix (Fin D) (Fin D) (MonoidAlgebra O G)) : (ph O D ρ x).trace = ∑ g, x.trace.coeff g • (ρ g).val.trace := by
  have : (ph O D ρ x).trace = (MonoidAlgebra.lift O (Matrix (Fin d) (Fin d) R) G ((Units.coeHom _).comp ρ) x.trace).trace := by
    rw [show x.trace = ∑ i, x i i from rfl, map_sum, Matrix.trace_sum, Matrix.trace, Fintype.sum_prod_type]
    rfl
  rw [this, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp), Matrix.trace_sum]
  simp
end GroupRingTrace
open GroupRingTrace TraceZero₂ in
theorem groupRingSeriesDetEqOne_holds : GroupRingSeriesDetEqOne := by
  intro Om _ _ _ O G _ _ D u h0 H R _ _ d ρ
  have := Fintype.ofFinite G
  rw [← groupRingMatrixRep_powerSeries_mk_eq]
  refine main (PowerSeries.mk u) (by simpa using h0) (fun n v y hv e => ?_) _ _ _
  generalize hx : PowerSeries.constantCoeff y = x
  rcases isEmpty_or_nonempty (Fin D) with _ | ⟨⟨o⟩⟩
  · rw [Subsingleton.elim x 0]; exact zero_mem _
  refine (QuotientAddGroup.eq_zero_iff _).1 ((mat (QuotientAddGroup.mk' _) cm o x).trans (grp _ (fun a b => ?_) _ fun c => ?_))
  · simpa using cm (Matrix.single o o a) (Matrix.single o o b)
  · have := ClassSums.sums (fun g => (x.trace.coeff g : Om)) (fun d τ => by
      have := tr0 (ph O D τ) (by rw [groupRingMatrixRep_powerSeries_mk_eq]; exact H d τ) hv e
      rw [hx, trace_groupRingMatrixRep] at this
      exact this) c
    exact_mod_cast this
end PadicSections.G.FunctionFieldLanglands.DworkTheory
