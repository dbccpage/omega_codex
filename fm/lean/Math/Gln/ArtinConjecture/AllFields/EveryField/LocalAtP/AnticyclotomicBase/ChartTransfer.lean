import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Chart
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.ChartTransfer
open ArtinSoluble ArtinSoluble.CA IsLocalRing Gal MC.ParallelDensity Matrix
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {R : Type} [CommRing R] [IsCNL R] {F' : Subgroup (𝔾 p)} {χ : 𝔾 p → Fin (n + 1) → R}

theorem omul_one_diagonal (a b : Fin (n + 1) → R) : triangularAlgebraMul 1 (diagonal a) (diagonal b) = diagonal (a * b) := by
  rw [Pi.mul_def, ← diagonal_mul_diagonal]; ext; simp [triangularAlgebraMul, cst, Matrix.mul_apply, -diagonal_mul_diagonal]

theorem chart_iff (a b η : Fin (n + 1) → R) : diagonal a = 1 + orderPolyShift 1 η (diagonal b) ↔ ∀ x, a x = 1 + ∑ i, η i * (b x - 1) ^ i.1 := by
  let f : (Fin (n + 1) → R) →ₐ[R] Ot (1 : Fin n → R) :=
    .ofLinearMap ((Ot.of 1).toLinearMap ∘ₗ diagonalLinearMap _ R R) rfl fun a b => congrArg (Ot.of 1) (omul_one_diagonal a b).symm
  have e (a) : Ot.of 1 (diagonal a) = f a := rfl
  have : 1 + orderPolyShift 1 η (diagonal b) = diagonal (1 + ∑ i, η i • (b - 1) ^ i.1) := (Ot.of 1).injective <| by
    rw [map_add, ← ChartTransfer₂.orderPoly_eq_of_orderPolyShift, ChartTransfer₂.po, Fintype.linearCombination_apply, e, e]; simp
  simp [this]

theorem chart_move (le : D.F.toSubgroup ≤ F') (mul : ∀ g ∈ F' ⊓ D.E.E, ∀ h ∈ F' ⊓ D.E.E, χ (g * h) = χ g * χ h)
    (anti : ∀ g ∈ F' ⊓ D.E.E, χ (complexConjugation p * g * (complexConjugation p)⁻¹) * χ g = 1) (small : ∀ g ∈ D.k, ∀ x, χ g x - 1 ∈ maximalIdeal R)
    (cont : ∀ x, IsCont R fun g : D.k.toSubgroup => χ g x) {w w' : D.K.Prime} (all : w.place.prime F' ⊆ D.all.set) (tame : ¬ Wild w) (tame' : ¬ Wild w')
    (same : w'.place.prime F' = w.place.prime F') {e : Fin (n + 1) → R} (he : ∀ i, e i ∈ maximalIdeal R)
    (eq : ∀ x, χ (tau w) x = 1 + ∑ i, e i * (χ (frob w) x - 1) ^ i.1) :
    ∃ η : Fin (n + 1) → R, (∀ i, η i ∈ maximalIdeal R) ∧ ∀ x, χ (tau w') x = 1 + ∑ i, η i * (χ (frob w') x - 1) ^ i.1 := by
  have k {g} (m : g ∈ D.k) : g ∈ F' ⊓ D.E.E := ⟨le m.1, m.2⟩
  have pr : IsPr D.k .univ 1 fun g => diagonal (χ g) := by
    refine ⟨⟨fun g m i j => ?_, fun g a h b => by rw [omul_one_diagonal, mul g (k a) h (k b)], fun i j => ?_, by simp⟩, fun g m => by rw [diagonal_transpose, omul_one_diagonal, anti g (k m)]; rfl⟩
    · obtain rfl | h := eq_or_ne i j
      · simpa using small g m i
      · simp [h]
    · obtain rfl | h := eq_or_ne i j
      · simpa using cont i
      · simp [h, isCont_self_iff]
  have m := same.le (Place.mem_prime_self F' _)
  have a := all (Place.mem_prime_self F' _)
  have has := ChartTransfer₂.has pr a (isTau_tau tame).1 (isFrob_frob w).mem_D ((chart_iff ..).2 eq) he
  simp only [← chart_iff]
  refine ChartTransfer₂.Has.chart pr ?_ (all m) le_rfl (isFrob_frob w') (isTau_tau tame').1.1.1
  obtain ⟨γ, m, q⟩ := m
  have inner {γ g} (a : γ ∈ F' ⊓ D.E.E) (b : g ∈ F' ⊓ D.E.E) : χ (γ * g * γ⁻¹) = χ g := by
    rw [mul _ (mul_mem a b) _ (inv_mem a), mul_comm, ← mul _ (inv_mem a) _ (mul_mem a b), inv_mul_cancel_left]
  obtain ⟨s, ss, e⟩ : ∃ s : ℤ, s * s = 1 ∧ ∀ g ∈ D.k, χ g = χ (γ * g ^ s * γ⁻¹) := by
    by_cases E : γ ∈ D.E.E
    · exact ⟨1, rfl, fun g b => by rw [zpow_one, inner ⟨m, E⟩ (k b)]⟩
    refine ⟨-1, rfl, fun g b => ?_⟩
    have c := k (D.galois_k.conj_mem _ D.c_mem _ (inv_mem b))
    have := congrArg (· * χ g) (anti _ (k (inv_mem b)))
    rw [mul_assoc (χ _), ← mul _ (k (inv_mem b)) _ (k b), inv_mul_cancel, ← mul _ c _ (one_mem _), mul_one, one_mul] at this
    rw [← this, ← inner (γ := γ * (complexConjugation p)⁻¹) ⟨mul_mem m (F'.inv_mem (le D.c_mem)), ChartTransfer₂.mul_E.2 (by simp [E, ChartTransfer₂.c_E])⟩ c]; group
  rw [← q]
  intro g m
  replace m := zpow_mem (Place.mem_I_smul.1 m) s
  have := has _ m
  dsimp only at this
  rw [e _ (ChartTransfer₂.le_k a (w.place.I_le_D m)), ← _root_.zpow_mul, ss, show γ * (γ⁻¹ * g * γ) ^ (1 : ℤ) * γ⁻¹ = g by group] at this
  refine smul_mono_right (maximalIdeal R) (ChartTransfer₂.commutatorSpan_le fun g m => ?_) this
  rw [e g (ChartTransfer₂.le_k a m)]
  exact ChartTransfer₂.mem_commutatorSpan_of_mem_decomposition (x := fun g => diagonal (χ g)) (Place.mem_D_smul.2 (by convert zpow_mem m s using 1; group))

end ArtinAllFields.EF.LocalAtP.ChartTransfer
