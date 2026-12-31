import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Saturation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DeterminantDerivative

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters)
open ProPGrothendieck.SurfaceGroupOuterActions.B (freeAlgebra_span_pow_induction exists_eq_X_pow_mul_of_coeff_eq map_freeAlgebra_lift_matrix constantCoeffAlgHom powerSeriesVariable)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {A R G : Type} [CommRing A] [Ring R] [Algebra A R] [Group G] {t : A} {α : G →* R} (h : ∀ q, ∃ y, α q = 1 + t • y) {D : G → R} (d : ∀ x y, D (x * y) = D x * α y + α x * D y)
include h d
theorem exists_derivation_commutator_eq_sq_smul {a b : G} {Y Z ξ η : R} (u : α a = 1 + t • Y) (v : α b = 1 + t • Z) (u' : D a = t • ξ) (v' : D b = t • η) :
    ∃ S, D (a * b * a⁻¹ * b⁻¹) = t ^ 2 • (Y * η - Z * ξ + (ξ * Z - η * Y) + t • S) := by
  obtain ⟨y, e⟩ := h (b * a)⁻¹
  have i : α (b * a) * (1 + t • y) = 1 := by rw [← e, ← map_mul, mul_inv_cancel, map_one]
  have i' : ∀ x : R, x = x * α (b * a) * (1 + t • y) := fun x => by rw [mul_assoc, i, mul_one]
  have c : a * b * a⁻¹ * b⁻¹ * (b * a) = a * b := by group
  generalize a * b * a⁻¹ * b⁻¹ = c' at c
  have k : α c' = 1 + t ^ 2 • ((Y * Z - Z * Y) * (1 + t • y)) := by
    rw [← sub_eq_iff_eq_add', i' (α c' - 1), sub_mul, ← map_mul, c, ← smul_mul_assoc, map_mul, map_mul, u, v]
    congr 1
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  generalize (Y * Z - Z * Y) * (1 + t • y) = r at k
  have l := d c' (b * a)
  rw [c, ← sub_eq_iff_eq_add] at l
  refine ⟨(Y * η - Z * ξ + (ξ * Z - η * Y)) * y - r * (η * α a + α b * ξ) * (1 + t • y), ?_⟩
  rw [i' (D c'), ← l, d, d, k, u', v', u, v]
  simp only [mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]; module
theorem derivation_prod_eq_sq_smul {g : ℕ} (c : Fin g → G) (v : Fin g → R) (e : ∀ i, ∃ S, D (c i) = t ^ 2 • (v i + t • S)) : ∃ S, D (List.ofFn c).prod = t ^ 2 • (∑ i, v i + t • S) := by
  induction g with
  | zero => exact ⟨0, by simpa using d 1 1⟩
  | succ g j =>
    obtain ⟨S, a⟩ := j _ _ fun i => e i.succ
    obtain ⟨T, b⟩ := e 0
    obtain ⟨y, u⟩ := h (c 0)
    obtain ⟨z, w⟩ := h (List.ofFn fun i => c i.succ).prod
    refine ⟨S + T + (v 0 + t • T) * z + y * (∑ i : Fin g, v i.succ + t • S), ?_⟩
    rw [List.ofFn_succ, List.prod_cons, d, a, b, u, w, Fin.sum_univ_succ]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
end
theorem exists_eq_scalar_add_X_pow_smul {C n I : Type} [Field C] [Fintype n] [DecidableEq n] {Y : I → Matrix n n C} (h : ∀ Z, (∀ j, Z * Y j = Y j * Z) → ∃ s, Z = scalar n s) (m : ℕ) {U : Matrix n n (PowerSeries C)}
    (e : ∀ j, ∃ η, ⁅U, (Y j).map PowerSeries.C⁆ = (PowerSeries.X : PowerSeries C) ^ m • η) : ∃ (s : PowerSeries C) (V : _), U = s • 1 + (PowerSeries.X : PowerSeries C) ^ m • V := by
  choose! s hs using fun i (l : i < m) => h (U.map (PowerSeries.coeff i)) fun j => Matrix.ext fun a b => by
    obtain ⟨η, e⟩ := e j
    have := PowerSeries.X_pow_dvd_iff.1 ⟨_, congrFun (congrFun e a) b⟩ i l
    simpa [Ring.lie_def, mul_apply, sub_eq_zero] using this
  choose V hV using fun a b => (PowerSeries.X_pow_dvd_iff (n := m) (φ := (U - PowerSeries.mk s • 1) a b)).2 fun i l => by
    have := congrFun (congrFun (hs i l) a) b
    by_cases c : a = b <;> simp_all
  exact ⟨.mk s, of V, sub_eq_iff_eq_add'.1 (Matrix.ext hV)⟩
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X) {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
abbrev FramedMarkedGroup.freeGeneratorBelowMark (c : Fin M.N.n) : X.Q := X.z (M.e (.inl (M.N.e (.inr c))))
theorem frame_map_generator_eq (i) : M.f (M.B.z i) = X.z (M.e (.inl i)) := congrFun M.gen.1 i
theorem frame_conjugator_zero : M.ζ 0 = 1 := by rw [M.gen.2.1]; rfl
theorem zeta_succ_eq_generator (c : Fin M.N.n) : M.ζ c.succ = X.z (M.e (.inr c)) := by rw [M.gen.2.1]; rfl
theorem zeta_succ_mul_mark_eq (c : Fin M.N.n) : M.ζ c.succ * M.x c.succ = M.freeGeneratorBelowMark c * M.ζ c.succ := by rw [M.gen.2.2.1, M.N.gen, frame_map_generator_eq]
theorem commutator_prod_mul_freeGeneratorBelowMark_eq_one : (List.ofFn fun i => M.a (.inl i) * M.a (.inr i) * (M.a (.inl i))⁻¹ * (M.a (.inr i))⁻¹).prod * (M.x 0 * (List.ofFn M.freeGeneratorBelowMark).prod) = 1 := by
  have a := congrArg M.f M.N.ms.2.2.1
  have b := M.gen.2.2.1 0 (.ofAdd 1)
  rw [frame_conjugator_zero, one_mul, mul_one] at b
  simp only [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.prod_cons, map_mul, map_one, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, M.N.gen, frame_map_generator_eq, ← b] at a
  exact a
theorem forall_frame_index_of_cases {P : X.I → Prop} (a : ∀ j, P (M.e (.inl (M.N.e (.inl j))))) (b : ∀ c, P (M.e (.inl (M.N.e (.inr c))))) (c : ∀ c, P (M.e (.inr c))) : ∀ i, P i :=
  M.e.surjective.forall.2 (Sum.forall.2 ⟨M.N.e.surjective.forall.2 (Sum.forall.2 ⟨a, b⟩), c⟩)
theorem exists_hom_killing_marks_of_values (β : HandleIndex M.N.g → ℤ_[p]) (γ : Fin M.N.n → ℤ_[p]) : ∃ l ∈ ClosedSurfaceCharacters p M.x, (∀ j, (l (M.a j)).toAdd = β j) ∧ (∀ c, (l (M.ζ c.succ)).toAdd = γ c) ∧ (β = 0 → l.comp M.f = 1) := by
  obtain ⟨l, c, e⟩ := exists_continuous_hom_padicInt_eq X.pro X.fr (Sum.elim (Sum.elim β 0 ∘ M.N.e.symm) γ ∘ M.e.symm)
  have y : ∀ c, l (M.freeGeneratorBelowMark c) = 1 := fun c => by simpa using e (M.e (.inl (M.N.e (.inr c))))
  have a : ∀ j, (l (M.a j)).toAdd = β j := fun j => (e _).trans (by simp)
  refine ⟨l, ⟨c, Fin.cases (by simpa [map_list_prod, List.map_ofFn, Function.comp_def, y] using congrArg l (commutator_prod_mul_freeGeneratorBelowMark_eq_one M)) fun c => by simpa [y] using congrArg l (zeta_succ_mul_mark_eq M c)⟩, a,
    fun c => by rw [zeta_succ_eq_generator]; exact (e _).trans (by simp), fun b => MonoidHom.ext fun q => ?_⟩
  · refine mem_closed_subgroup_of_frame_generators (l.comp M.f).ker (isClosed_singleton.preimage (c.comp M.con.2.1)) (M.N.e.surjective.forall.2 ?_) q
    rintro (j | j)
    · exact (congrArg l (frame_map_generator_eq M _)).trans (by simpa [b] using a j)
    · exact (congrArg l (frame_map_generator_eq M _)).trans (y j)
theorem De_character_smul (f : IsIntegralFamily₂ ρ) {l : X.Q →* Multiplicative ℤ_[p]} (c : Continuous l) : IsFamilyDerivation ρ fun y => zC p (l y).toAdd • ρ y :=
  ⟨fun a b I => (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp c).smul (f a b I).1, fun x y => by simp [add_smul]⟩
theorem exists_isFamilyDerivation_of_values [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) (ξ : _ → _) (η U : _ → _) : ∃ D, IsFamilyDerivation ρ D ∧ (∀ j, D (M.a j) = ξ j) ∧ (∀ c, D (M.freeGeneratorBelowMark c) = η c) ∧ ∀ c : Fin M.N.n, D (M.ζ c.succ) = U c := by
  obtain ⟨D, ⟨d, e⟩, -⟩ := derivation_with_given_values p X σ n ρ f (Sum.elim (Sum.elim ξ η ∘ M.N.e.symm) U ∘ M.e.symm)
  exact ⟨D, d, fun j => (congrFun e _).trans (by simp), fun j => (congrFun e _).trans (by simp), fun c => by rw [zeta_succ_eq_generator]; exact (congrFun e _).trans (by simp)⟩
theorem De_ext_of_eq_on_free_generators [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) {D D'} (d : IsFamilyDerivation ρ D) (d' : IsFamilyDerivation ρ D') (a : ∀ j, D (M.a j) = D' (M.a j)) (b : ∀ c, D (M.freeGeneratorBelowMark c) = D' (M.freeGeneratorBelowMark c))
    (c : ∀ c : Fin M.N.n, D (M.ζ c.succ) = D' (M.ζ c.succ)) : D = D' := De_ext_of_eq_on_generators f d d' (forall_frame_index_of_cases M a b fun j => zeta_succ_eq_generator M j ▸ c j)
theorem isFamilyDerivation_word_and_kills_marks (si : SymbolsDifferByInnerDerivations) [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ) (w : WordCombination X) : IsFamilyDerivation ρ (cw (ev w) ρ) ∧ ∀ c, cw (ev w) ρ (M.x c) = 0 :=
  ⟨((unipotentFunctions_RP_of_AN an_holds₄).2 p X σ n ρ f).2.1 w, fun c => Matrix.ext fun k l => funext fun I => (si p X M).1 w c _ ((integralFamily_mem_evM (unipotentFunctions_RP_of_AN an_holds₄) f).1 k l I)⟩
end
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
