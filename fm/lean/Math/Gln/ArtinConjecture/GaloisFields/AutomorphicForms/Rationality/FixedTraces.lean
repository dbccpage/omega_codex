import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Mathlib

set_option autoImplicit false
open scoped Classical Polynomial
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.DescentRationality
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem charpoly_eq_of_trace_pow_eq₄ (ι : Ql p ≃+* ℂ) {A B : Matrix (Fin n) (Fin n) (Ql p)}
    (h : ∀ k : ℕ, (A ^ k).trace = (B ^ k).trace) : A.charpoly = B.charpoly := by
  apply Polynomial.map_injective ι.toRingHom ι.injective
  have e : ∀ M : Matrix (Fin n) (Fin n) (Ql p), ∀ k : ℕ,
      ((M.map ι.toRingHom) ^ k).trace = ι (M ^ k).trace := fun M k => by
    show (ι.toRingHom.mapMatrix M ^ k).trace = _
    rw [← map_pow]
    simp [Matrix.trace, map_sum]
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots, AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots (B.map _)]
  refine congrArg _ (AutomorphicRepresentationsGL.psum_inj fun k => ?_)
  rw [← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow, e, e, h]

theorem fixed_rev (ι : Ql p ≃+* ℂ) (σ : Ql p ≃+* Ql p) (M : Matrix (Fin n) (Fin n) (Ql p))
    (h : ∀ k : ℕ, 0 < k → σ (M ^ k).trace = (M ^ k).trace) :
    M.charpolyRev.map σ.toRingHom = M.charpolyRev ∧ σ M.det = M.det := by
  have t : ∀ k : ℕ, ((M.map σ.toRingHom) ^ k).trace = (M ^ k).trace := fun k => by
    show (σ.toRingHom.mapMatrix M ^ k).trace = _
    rw [← map_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc _ = σ (M ^ k).trace := by simp [Matrix.trace, map_sum]
        _ = _ := h k hk
  have c := charpoly_eq_of_trace_pow_eq₄ ι t
  constructor
  · rw [← Matrix.reverse_charpoly M]
    conv_rhs => rw [← c, Matrix.charpoly_map]
    simp only [Polynomial.reverse, Polynomial.natDegree_map_eq_of_injective (f := σ.toRingHom) σ.injective, Polynomial.reflect_map]
  · conv_rhs => rw [Matrix.det_eq_sign_charpoly_coeff, ← c, Matrix.charpoly_map, Polynomial.coeff_map]
    rw [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, map_neg, map_one]
    rfl

theorem lift_equiv {R L : Type} [CommRing R] [Field L] [Algebra R L] [IsAlgClosed L] {ι : Type} {v : ι → L}
    (hv : IsTranscendenceBasis R v) (e : MvPolynomial ι R ≃+* MvPolynomial ι R) :
    ∃ σ : L ≃+* L, ∀ P, σ (MvPolynomial.aeval v P) = MvPolynomial.aeval v (e P) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let u := hv.1.aevalEquiv
  let f := u.symm.toRingEquiv.trans (e.trans u.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv L L f, fun P => ?_⟩
  have a : ∀ Q, algebraMap (Algebra.adjoin R (Set.range v)) L (u Q) = MvPolynomial.aeval v Q :=
    fun Q => hv.1.algebraMap_aevalEquiv Q
  rw [← a, ← a, IsAlgClosure.equivOfEquiv_algebraMap]
  simp [f]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_of_fixed {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (E : Subfield L) {z : L}
    (h : ∀ σ : L ≃+* L, (∀ x ∈ E, σ x = x) → σ z = z) : z ∈ E := by
  have hA : IsAlgebraic E z := by
    by_contra hT
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := E) (s := ({z} : Set L))
      (algebraicIndependent_unique_type_iff.2 hT)
    let i : t := ⟨z, ht rfl⟩
    let g : MvPolynomial t E →ₐ[E] MvPolynomial t E :=
      MvPolynomial.aeval fun j => MvPolynomial.X j + if j = i then 1 else 0
    let g' : MvPolynomial t E →ₐ[E] MvPolynomial t E :=
      MvPolynomial.aeval fun j => MvPolynomial.X j - if j = i then 1 else 0
    have e1 : g.comp g' = AlgHom.id E _ := MvPolynomial.algHom_ext fun j => by
      by_cases hj : j = i <;> simp [g, g', hj]
    have e2 : g'.comp g = AlgHom.id E _ := MvPolynomial.algHom_ext fun j => by
      by_cases hj : j = i <;> simp [g, g', hj]
    obtain ⟨σ, hσ⟩ := lift_equiv hb (AlgEquiv.ofAlgHom g g' e1 e2).toRingEquiv
    have fix : ∀ x ∈ E, σ x = x := fun x hx => by
      have := hσ (MvPolynomial.C ⟨x, hx⟩)
      simp [g] at this
      exact this
    have := h σ fix
    have hz := hσ (MvPolynomial.X i)
    simp [g, i, this] at hz
  by_contra hz
  let A := algebraicClosure E L
  have : IsAlgClosure E A := algebraicClosure.isAlgClosure E L
  have : Normal E A := IsAlgClosure.normal E A
  let x : A := ⟨z, mem_algebraicClosure_iff.2 hA⟩
  have hx : x ∉ (⊥ : IntermediateField E A) := fun hb => by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hb
    refine hz ?_
    have := congrArg Subtype.val hy
    change ((y : E) : L) = z at this
    exact this ▸ y.2
  have : IsGalois E A := ⟨⟩
  obtain ⟨α, hα⟩ : ∃ α : A ≃ₐ[E] A, α x ≠ x := by
    by_contra hh
    push Not at hh
    exact hx ((InfiniteGalois.mem_bot_iff_fixed x).2 hh)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨σ, hσ⟩ := lift_equiv hs (MvPolynomial.mapEquiv s α.toRingEquiv)
  have fix : ∀ y : A, σ (y : L) = (α y : L) := fun y => by
    have := hσ (MvPolynomial.C y)
    simp at this
    exact this
  refine hα (Subtype.ext ?_)
  rw [← fix x]
  exact h σ fun y hy => by
    have := fix (algebraMap E A ⟨y, hy⟩)
    rw [α.commutes] at this
    exact this

end ArtinGaloisProofs.DescentRationality
