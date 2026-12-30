import Gln.AnabelianGeometry.Foundations.RepresentationTheory.DeterminantCongruence.KroneckerDeterminants
noncomputable section
open Classical Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TopTermIdentity
open Matrix GroupRingUnramifiedFrobenius KroneckerDeterminants
variable {H : Type} [Group H] {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {d d' : ℕ}
def Eqn (u v : H →₀ O) (h k γ : H) (z : O) (A : H → Matrix (Fin d) (Fin d) R) (B : H → Matrix (Fin d') (Fin d') R) : Prop :=
  (∑ g ∈ v.support, algebraMap O R (v g) • A g ⊗ₖ B g).det * (A k ⊗ₖ B k).det =
    ((∑ g ∈ u.support, algebraMap O R (u g) • A g) * A h).det ^ d' * (algebraMap O R z • B γ).det ^ d
theorem alg {u v : H →₀ O} {h k γ x y : H} {z : O} {A : H →* Matrix (Fin d) (Fin d) R} {B : H →* Matrix (Fin d') (Fin d') R}
    (hx : A x * A k = A h) (hy : B y * B k = B γ) : Eqn u v h k γ z A B ↔ (∑ g ∈ v.support, algebraMap O R (v g) • A g ⊗ₖ B g).det =
      (∑ g ∈ u.support, algebraMap O R (z * u g) • A (g * x) ⊗ₖ B y).det := by
  have e : (∑ g ∈ u.support, algebraMap O R (z * u g) • A (g * x) ⊗ₖ B y) * (A k ⊗ₖ B k) =
      ((∑ g ∈ u.support, algebraMap O R (u g) • A g) * A h) ⊗ₖ (algebraMap O R z • B γ) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [smul_mul_assoc, ← mul_kronecker_mul, map_mul, mul_assoc, hx, hy]
    ext i j
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 := congrArg det e
  rw [det_mul, det_kronecker ((_ : Matrix _ _ R) * _), Fintype.card_fin, Fintype.card_fin] at e2
  have un : IsUnit (A k ⊗ₖ B k).det := by
    rw [det_kronecker]
    exact (((Group.isUnit k).map (detMonoidHom.comp A)).pow _).mul (((Group.isUnit k).map (detMonoidHom.comp B)).pow _)
  rw [Eqn, ← e2, un.mul_left_inj]
def ch (φ : H →* Rˣ) : H →* Matrix (Fin 1) (Fin 1) R := (algebraMap R _ : R →+* _).toMonoidHom.comp ((Units.coeHom R).comp φ)
theorem character_eq_one_of_eq_one {φ : H →* Rˣ} {g : H} (h : φ g = 1) : ch φ g = 1 := by simp [ch, h]
theorem character_identity_of_group_ring_equation {u v : H →₀ O} {h k γ : H} {z : O} {φ ψ : H →* Rˣ} (e : Eqn u v h k γ z (ch φ) (ch ψ)) (h1 : ∀ g ∈ u.support, φ g = 1)
    (h2 : ∀ g ∈ v.support, φ g = 1 ∧ ψ g = 1) : algebraMap O R (∑ g ∈ v.support, v g) * (φ k * ψ k) = algebraMap O R (∑ g ∈ u.support, u g) * algebraMap O R z * (φ h * ψ γ) := by
  rw [Eqn, Finset.sum_congr rfl fun g hg => by rw [character_eq_one_of_eq_one (h2 g hg).1, character_eq_one_of_eq_one (h2 g hg).2],
    Finset.sum_congr (s₁ := u.support) rfl fun g hg => by rw [character_eq_one_of_eq_one (h1 g hg)], ← Finset.sum_smul, ← Finset.sum_smul] at e
  simp [ch, algebraMap_matrix_apply, det_kronecker, -algebraMap_smul] at e
  rw [map_sum, map_sum, e]; ring
theorem core [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {l : ℕ} [Fact l.Prime] [TotallyDisconnectedSpace H] (hS : GroupRingUnitsOnProduct) [Algebra ℤ_[l] O] {si : O ≃+* O}
    (hO : IsUnramifiedWithFrobenius l O si) [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] (N : Fin 2 → Subgroup H) [∀ i, (N i).Normal] (hN : ∀ i, IsClosed (N i : Set H))
    {De : Subgroup H} {F : H} (hD : N 0 ≤ De) (hF : Dense ((De ⊔ Subgroup.zpowers F : Subgroup H) : Set H))
    (h : ∀ i, Fre l (De.map (QuotientGroup.mk' (N i))) (QuotientGroup.mk' (N i) F)) (hl : IsNilpotent (l : R))
    (M : H →* Matrix (Fin d) (Fin d) R) (W : H →* Matrix (Fin d') (Fin d') R) (oM : IsOpen {g | M g = 1}) (oW : IsOpen {g | W g = 1})
    (hM : ∀ g ∈ N 0, M g = 1) (hW : ∀ g ∈ N 1, W g = 1) : ∃ U V : OpenNormalSubgroup H, N 0 ≤ U.toSubgroup ∧ N 1 ≤ V.toSubgroup ∧
      (∀ g ∈ U.toSubgroup, M g = 1) ∧ (∀ g ∈ V.toSubgroup, W g = 1) ∧ IsPGroup l (De.map (QuotientGroup.mk' (U ⊓ V).toSubgroup)) ∧
      ∀ (u v : H →₀ O) (h k γ : H) (z : O), (∀ g ∈ u.support, g ∈ De) → (∀ g ∈ v.support, g ∈ De) → IsUnit (∑ g ∈ v.support, v g) →
      (∀ e e' (σ : H →* Matrix (Fin e) (Fin e) (PadicAlgCl l)) (σ' : H →* Matrix (Fin e') (Fin e') (PadicAlgCl l)), (∀ g ∈ U.toSubgroup, σ g = 1) → (∀ g ∈ V.toSubgroup, σ' g = 1) →
        Eqn u v h k γ z σ σ') → Eqn u v h k γ z M W := by
  obtain ⟨U₀, V₀, a1, a2, a3⟩ := sk hS hO N hN h hl M W oM oW hM hW
  have nD : De.Normal := by
    have := (h 0).1.comap (QuotientGroup.mk' (N 0))
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hD] at this
  let U : OpenNormalSubgroup H := U₀ ⊓ ⟨⟨M.ker, oM⟩, M.normal_ker⟩
  let V : OpenNormalSubgroup H := V₀ ⊓ ⟨⟨W.ker, oW⟩, W.normal_ker⟩
  have b1 : N 0 ≤ U.toSubgroup := fun g hg => ⟨a1 hg, hM g hg⟩
  have b2 : N 1 ≤ V.toSubgroup := fun g hg => ⟨a2 hg, hW g hg⟩
  refine ⟨U, V, b1, b2, fun g hg => hg.2, fun g hg => hg.2, ?_, fun u v h k γ z c1 c2 c3 c4 => ?_⟩
  · rintro ⟨_, g, hg, rfl⟩
    obtain ⟨a, ha⟩ := pw (h 0) U b1 hg
    obtain ⟨b, hb⟩ := pw (h 1) V b2 hg
    refine ⟨a + b, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, ← map_pow]
    refine (QuotientGroup.eq_one_iff _).2 ⟨?_, ?_⟩
    · rw [pow_add, pow_mul]; exact U.toSubgroup.pow_mem ha _
    · rw [pow_add, mul_comm, pow_mul]; exact V.toSubgroup.pow_mem hb _
  have q : ∀ φ ψ : H →* (PadicAlgCl l)ˣ, (∀ g ∈ De, φ g = 1) → (∀ g ∈ U.toSubgroup, φ g = 1) → (∀ g ∈ De, ψ g = 1) → (∀ g ∈ V.toSubgroup, ψ g = 1) → _ :=
    fun φ ψ d1 d2 d3 d4 => character_identity_of_group_ring_equation (c4 _ _ (ch φ) (ch ψ) (fun g hg => character_eq_one_of_eq_one (d2 g hg)) fun g hg => character_eq_one_of_eq_one (d4 g hg)) (fun g hg => d1 g (c1 g hg))
      fun g hg => ⟨d1 g (c2 g hg), d3 g (c2 g hg)⟩
  have q1 := q 1 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  simp only [MonoidHom.one_apply, Units.val_one, mul_one] at q1
  simp only [← q1, (c3.map (algebraMap O (PadicAlgCl l))).mul_right_inj, ← Units.val_mul, Units.val_inj] at q
  obtain ⟨x, hx, x', hx', ex⟩ := exists_mul_eq_of_characters_trivial (k := PadicAlgCl l) hF U (h * k⁻¹) fun φ d1 d2 => by
    have := q φ 1 d1 d2 (fun _ _ => rfl) fun _ _ => rfl
    simp only [MonoidHom.one_apply, mul_one] at this
    simp [this]
  obtain ⟨y, hy, y', hy', ey⟩ := exists_mul_eq_of_characters_trivial (k := PadicAlgCl l) hF V (γ * k⁻¹) fun φ d1 d2 => by
    have := q 1 φ (fun _ _ => rfl) (fun _ _ => rfl) d1 d2
    simp only [MonoidHom.one_apply, one_mul] at this
    simp [this]
  rw [eq_mul_inv_iff_mul_eq] at ex ey
  subst ex ey
  refine (alg (x := x) (y := y) (by simp [show M x' = 1 from hx'.2]) (by simp [show W y' = 1 from hy'.2])).2
    (a3 _ _ _ _ _ _ _ _ (fun g hg => ⟨c2 g hg, c2 g hg⟩) (fun g hg => ⟨De.mul_mem (c1 g hg) hx, hy⟩) c3 fun e e' σ σ' d1 d2 => ?_)
  exact (alg (by simp [d1 x' hx'.1]) (by simp [d2 y' hy'.1])).1 (c4 _ _ σ σ' (fun g hg => d1 g hg.1) fun g hg => d2 g hg.1)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TopTermIdentity
