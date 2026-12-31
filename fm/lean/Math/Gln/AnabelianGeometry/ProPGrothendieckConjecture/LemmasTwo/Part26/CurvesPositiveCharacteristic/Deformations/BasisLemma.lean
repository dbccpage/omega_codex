import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Deformations.SpanCoefficients
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Matrix Module
open scoped Classical

theorem nonempty_basis_ker_of_surjective {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {g a b : ℕ} (h : a + 1 = b + g)
    (φ : ((Fin a → R) × R) →ₗ[R] (Fin b → R)) (su : Function.Surjective φ) : Nonempty (Basis (Fin g) R (LinearMap.ker φ)) := by
  obtain ⟨s, hs⟩ := projective_lifting_property φ LinearMap.id su
  let π : ((Fin a → R) × R) →ₗ[R] LinearMap.ker φ := (LinearMap.id - s ∘ₗ φ).codRestrict _ fun v => by
    have : φ (s (φ v)) = φ v := LinearMap.congr_fun hs (φ v)
    simp [this]
  have e : π ∘ₗ (LinearMap.ker φ).subtype = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp [π]
  have : Projective R (LinearMap.ker φ) := Projective.of_split _ π e
  have : Module.Finite R (LinearMap.ker φ) := Module.Finite.of_surjective π fun v => ⟨v, LinearMap.congr_fun e v⟩
  have : Free R (LinearMap.ker φ) := free_of_flat_of_isLocalRing
  have r := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  rw [(φ.quotKerEquivOfSurjective su).finrank_eq] at r
  simp only [finrank_prod, finrank_fin_fun, finrank_self] at r
  exact ⟨finBasisOfFinrankEq R _ (by omega)⟩

theorem span_range_basis_eq_range_functional {R P : Type} [CommRing R] [AddCommGroup P] [Module R P] {g : ℕ} (β : Basis (Fin g) R P) (y : P →ₗ[R] R) :
    Ideal.span (Set.range fun i => y (β i)) = LinearMap.range y := by
  rw [LinearMap.range_eq_map, ← β.span_eq, Submodule.map_span, ← Set.range_comp]; rfl

theorem vecMul_toMatrix_eq_comp {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] {g : ℕ} (β : Basis (Fin g) R P) (β' : Basis (Fin g) R Q)
    (f : P →ₗ[R] Q) (x : Q →ₗ[R] R) : (fun i => x (β' i)) ᵥ* LinearMap.toMatrix β β' f = fun i => (x ∘ₗ f) (β i) := by
  ext1 j
  rw [LinearMap.comp_apply, ← β'.sum_repr (f (β j)), map_sum]
  simp [vecMul, dotProduct, LinearMap.toMatrix_apply, mul_comm]

theorem eq_zero_of_det_toMatrix_ne_zero {R P Q : Type} [CommRing R] [IsDomain R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] {g : ℕ} (β : Basis (Fin g) R P) (β' : Basis (Fin g) R Q)
    (f : P →ₗ[R] Q) (d : (LinearMap.toMatrix β β' f).det ≠ 0) (p : P) (z : f p = 0) : p = 0 := by
  have := eq_zero_of_mulVec_eq_zero d (v := β.repr p) (by rw [LinearMap.toMatrix_mulVec_repr, z]; simp)
  exact β.repr.injective (by ext1 i; simpa using congrFun this i)

theorem basis_lemma_of_hypothesis : W → LA := by
  intro hW k _ g a b a' b' α α' c c' e h h' hc s s' u n v v1 v2
  have : IsDomain (MvPowerSeries (Fin g) k) := NoZeroDivisors.to_isDomain _
  let φ := α.mulVecLin.coprod (-LinearMap.toSpanSingleton (MvPowerSeries (Fin g) k) _ e)
  let φ' := α'.mulVecLin.coprod (-LinearMap.toSpanSingleton (MvPowerSeries (Fin g) k) _ (c' *ᵥ e))
  have m : ∀ w, w ∈ LinearMap.ker φ ↔ w.2 • e = α *ᵥ w.1 := fun w => by
    simp [φ, add_neg_eq_zero, eq_comm]
  have m' : ∀ w, w ∈ LinearMap.ker φ' ↔ w.2 • c' *ᵥ e = α' *ᵥ w.1 := fun w => by
    simp [φ', add_neg_eq_zero, eq_comm]
  obtain ⟨β⟩ := nonempty_basis_ker_of_surjective h φ fun w => by obtain ⟨v, r, rfl⟩ := s w; exact ⟨(v, -r), by simp [φ]⟩
  obtain ⟨β'⟩ := nonempty_basis_ker_of_surjective h' φ' fun w => by obtain ⟨v, r, rfl⟩ := s' w; exact ⟨(v, -r), by simp [φ']⟩
  let f : LinearMap.ker φ →ₗ[MvPowerSeries (Fin g) k] LinearMap.ker φ' := (c.mulVecLin.prodMap LinearMap.id).restrict fun w hw => by
    rw [m']; rw [m] at hw
    change w.2 • c' *ᵥ e = α' *ᵥ c *ᵥ w.1
    rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, ← hw, mulVec_smul]
  let x := LinearMap.snd _ _ _ ∘ₗ (LinearMap.ker φ').subtype
  have d := hW k g (fun i => x (β' i)) (LinearMap.toMatrix β β' f) (by
    rw [span_range_basis_eq_range_functional]; ext r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← u]
    exact ⟨by rintro ⟨w, rfl⟩; exact ⟨_, (m' _).1 w.2⟩, fun ⟨w, hw⟩ => ⟨⟨(w, r), (m' _).2 hw⟩, rfl⟩⟩) (by
    rw [vecMul_toMatrix_eq_comp, span_range_basis_eq_range_functional]
    intro r hr
    refine (Ideal.span_le (s := Set.range MvPowerSeries.X)).2 ?_ (w_span Finset.univ _ fun m hm => ?_)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨N, w, hw⟩ := n i
      exact ⟨N, ⟨(w, _), (m _).2 hw⟩, rfl⟩
    · obtain rfl : m = 0 := by ext s; simpa using hm s (by simp)
      simpa [MvPowerSeries.isUnit_iff_constantCoeff] using hr)
  let p : LinearMap.ker φ := ⟨(v, 0), (m _).2 (by simp [v1])⟩
  exact congrArg (fun w => w.1.1) (eq_zero_of_det_toMatrix_ne_zero β β' f d p (Subtype.ext (Prod.ext v2 rfl)))

theorem basis_lemma_holds : LA := basis_lemma_of_hypothesis w_holds

end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
