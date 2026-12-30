import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.BaseChangeEulerRoots
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.LimitEulerPolynomials
open Fam Filter Ultra Polynomial
variable {p : ℕ} [Fact p.Prime] {O : Coef p} {H H' : ℕ → ℂ_[p][X]} {Q Q' : O.WW[X]} {N : ℕ} {F : Type} [Field F] {w : Place p}

theorem ev_aeval {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
    [CompleteSpace C] {ι : O.WW →+* C} (h : IsPoint ι) (g : G) (χ : Chars G C) : ev ι (Q.aeval (Iwasawa.of O.WW g)) χ = Q.eval₂ ι (χ g) := by
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C, eval₂_C, ev_algebraMap]
  | add _ _ a b => rw [map_add, h.ev_add, a, b, eval₂_add]
  | monomial n c a => rw [pow_succ, ← mul_assoc, map_mul, h.ev_mul, a, aeval_X, ev_of, eval₂_mul_X]; rfl

variable (O) in
def lims : Subring ((ℕ → ℂ_[p]) × O.WW) where
  carrier := {x | HasLim x.1 x.2.1}
  zero_mem' := HasLim.zero
  one_mem' := HasLim.one
  add_mem' := HasLim.add
  mul_mem' := HasLim.mul
  neg_mem' := HasLim.neg

variable (H Q) in
def Lim : Prop := ∀ i, HasLim (fun m => (H m).coeff i) (Q.coeff i).1

theorem exists_poly {R : Type} [Semiring R] (a : ℕ → R) (N : ℕ) : ∃ A : R[X], ∀ i, A.coeff i = if i ≤ N then a i else 0 :=
  ⟨PowerSeries.trunc (N + 1) (.mk a), by simp [PowerSeries.coeff_trunc]⟩

theorem lim_zero (d : ∀ᶠ m in NatHyperfilter, (H m).natDegree ≤ N) {i} (h : ¬ i ≤ N) : HasLim (fun m => (H m).coeff i) 0 :=
  HasLim.zero.congr (d.mono fun m d => (coeff_eq_zero_of_natDegree_lt (by omega)).symm)

def at' (m : ℕ) : lims O →+* ℂ_[p] := (Pi.evalRingHom _ m).comp ((RingHom.fst _ _).comp (lims O).subtype)
def toLim : lims O →+* O.WW := (RingHom.snd _ _).comp (lims O).subtype

theorem Lim.lift (h : Lim H Q) (d : ∀ᶠ m in NatHyperfilter, (H m).natDegree ≤ N) : ∃ A : (lims O)[X], A.map toLim = Q ∧ ∀ᶠ m in NatHyperfilter, A.map (at' m) = H m := by
  obtain ⟨A, e⟩ := exists_poly (fun i => (⟨(fun m => (H m).coeff i, Q.coeff i), h i⟩ : lims O)) N
  refine ⟨A, Polynomial.ext fun i => ?_, d.mono fun m d => Polynomial.ext fun i => ?_⟩ <;> rw [coeff_map, e] <;> split_ifs with k
  exacts [rfl, Subtype.ext ((lim_zero d k).unique (h i)), rfl, (coeff_eq_zero_of_natDegree_lt (p := H m) (by omega)).symm]

theorem roots_closed {R : Type} [CommRing R] [Nontrivial R] {A A' : R[X]} (one : A.coeff 0 = 1) {f : ℕ → R →+* ℂ_[p]} {j : R →+* F}
    (ker : ∀ a, (∀ᶠ m in NatHyperfilter, f m a = 0) → j a = 0) (h : ∀ᶠ m in NatHyperfilter, ∀ z, A.eval₂ (f m) z = 0 → A'.eval₂ (f m) z = 0) {z} (hz : A.eval₂ j z = 0) :
    A'.eval₂ j z = 0 := by
  have mo : A.reverse.Monic := by rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp [one]), one]
  have rev {F : Type} [Field F] (j : R →+* F) {z : F} (n : z ≠ 0) (A : R[X]) : A.reverse.eval₂ j z⁻¹ = 0 ↔ A.eval₂ j z = 0 :=
    let _ := invertibleOfNonzero n; eval₂_reverse_eq_zero_iff j z A
  have dv {F : Type} [Field F] (j : R →+* F) (M : R[X]) : A.reverse.map j ∣ M.map j ↔ ∀ i, j ((M %ₘ A.reverse).coeff i) = 0 := by
    rw [← modByMonic_eq_zero_iff_dvd (mo.map j), ← map_modByMonic j mo, Polynomial.ext_iff]; simp
  have z0 : z ≠ 0 := by rintro rfl; simp [one] at hz
  have := (dv j ((X * A'.reverse) ^ A.reverse.natDegree)).2 fun i => ker _ <| h.mono fun m h => (dv (f m) _).1 (by
    have s := IsAlgClosed.splits (A.reverse.map (f m))
    refine (s.eq_prod_roots_of_monic (mo.map _)).dvd.trans ?_
    rw [Polynomial.map_pow, ← mo.natDegree_map (f m), s.natDegree_eq_card_roots, ← Multiset.prod_replicate, ← Multiset.map_const']
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => dvd_iff_isRoot.2 ?_
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    have := h a⁻¹
    rw [← rev _ (inv_ne_zero a0), ← rev _ (inv_ne_zero a0), inv_inv, ← eval_map] at this
    rw [IsRoot, eval_map, eval₂_mul, this (isRoot_of_mem_roots ha), mul_zero]) i
  have := eval_eq_zero_of_dvd_of_eval_eq_zero (x := z⁻¹) this (by rwa [eval_map, rev j z0])
  rw [eval_map, eval₂_pow, eval₂_mul, eval₂_X] at this
  exact (rev j z0 _).1 ((mul_eq_zero.1 (eq_zero_of_pow_eq_zero this)).resolve_left (inv_ne_zero z0))

theorem Lim.roots (h : Lim H Q) (h' : Lim H' Q') (d : ∀ᶠ m in NatHyperfilter, (H m).natDegree ≤ N) (d' : ∀ᶠ m in NatHyperfilter, (H' m).natDegree ≤ N)
    (one : ∀ᶠ m in NatHyperfilter, (H m).coeff 0 = 1) {r : ℕ} (k : ∀ᶠ m in NatHyperfilter, ∀ z, (H m).eval z = 0 → (H' m).eval (z ^ r) = 0) (ι : O.WW →+* F) (z)
    (hz : Q.eval₂ ι z = 0) : Q'.eval₂ ι (z ^ r) = 0 := by
  have o : Q.coeff 0 = 1 := Subtype.ext (((h 0).congr one).unique .one)
  obtain ⟨A, rfl, a⟩ := h.lift d
  obtain ⟨A', rfl, a'⟩ := h'.lift d'
  rw [coeff_map] at o
  rw [eval₂_map] at hz ⊢
  rw [← eval₂_X_pow (ι.comp toLim), ← eval₂_comp]
  refine roots_closed (A := A + C (1 - A.coeff 0)) (f := at') (by simp) (fun x e => ?_) ?_ (by simp [hz, o])
  · exact (congrArg ι (Subtype.ext ((HasLim.congr x.2 e).unique .zero) : toLim x = 0)).trans (map_zero ι)
  filter_upwards [a, a', one, k] with m a a' o k z e
  rw [← a, coeff_map] at o
  rw [eval₂_comp, eval₂_X_pow, ← eval_map, a']
  exact k z (by rw [← a, eval_map]; simpa [o] using e)

end ArtinSoluble.L.Purity₂.Mod.LimitEulerPolynomials
