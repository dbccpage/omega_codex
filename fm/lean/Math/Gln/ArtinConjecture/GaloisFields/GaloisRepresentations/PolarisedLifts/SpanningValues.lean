import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.GermHypotheses
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.IntegralModel
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.LimitExtension

set_option autoImplicit false

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton Filter IsLocalRing
open scoped Classical Pointwise

noncomputable section

namespace ArtinGaloisProofs.PolarizedExtensionReduction

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem coefficientEmbedding_injective₂ : Function.Injective (iE E) := fun _ _ h => Subtype.ext (congrArg (fun z : E => (z : Ql p)) h)

theorem haus_O {x : OE E} (h : ∀ j : ℕ, x ∈ Ideal.span {(p : OE E) ^ j}) : x = 0 := by
  by_contra hx
  have hx' : (0 : ℝ) < ‖(x : Ql p)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hx' (LocalLiftingRing.norm_l (l := p))
  have := LocalLiftingRing.norm_of_dvd (Ideal.mem_span_singleton.1 (h j))
  simp at this
  linarith

theorem span_p_le : Ideal.span {(p : OE E) ^ 1} ≤ maximalIdeal (OE E) := by
  rw [pow_one, Ideal.span_le, Set.singleton_subset_iff]
  exact mem_lam.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one

def Near (r₀ : G → GL (Fin p) (OE E)) (g : ℕ → G) (X : GL (Fin p) (OE E)) : Prop :=
  ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ j})) X =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) (r₀ (g n))

variable {r₀ : G → GL (Fin p) (OE E)} {g g' : ℕ → G} {X Y : GL (Fin p) (OE E)}

theorem Near.unique (hX : Near r₀ g X) (hY : Near r₀ g Y) : X = Y := by
  refine Units.ext (Matrix.ext fun a b => sub_eq_zero.1 (haus_O fun j => ?_))
  obtain ⟨n, h1, h2⟩ := ((hX j).and (hY j)).exists
  exact Ideal.Quotient.eq.1 (congrArg (fun Z : GL (Fin p) _ => Z.val a b) (h1.trans h2.symm))

theorem Near.const (a : G) : Near r₀ (fun _ => a) (r₀ a) := fun _ => Filter.Eventually.of_forall fun _ => rfl

theorem Near.mul {δ : Qb} {F : Fld} (hr : IsTwistedGroupHom (chi δ) (Gal F) r₀) (ha : g ∈ EventuallyGaloisSequences F) (hb : g' ∈ EventuallyGaloisSequences F)
    (hX : Near r₀ g X) (hY : Near r₀ g' Y) : Near r₀ (g * g') (X * th (ultralimitQuadraticCharacter δ g) Y) := fun j => by
  filter_upwards [hX j, hY j, ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ g, ha, hb] with n h1 h2 h3 h4 h5
  rw [map_mul, ArtinGaloisProofs.UltralimitLink.map_th, h1, h2, h3, ← ArtinGaloisProofs.UltralimitLink.map_th, ← map_mul]
  exact congrArg _ (hr (g n) h4 (g' n) h5).symm

theorem Near.of_red {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
    (π : A →ₐ[E] E) (M : Matrix (Fin p) (Fin p) A)
    (h : ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
      o - (r₀ (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} ∧
        M a b - algebraMap E A (iE E o) ∈ maximalIdeal A) :
    ∃ X, Near r₀ g X ∧ X.val.map (iE E) = M.map π := by
  have hπ : ∀ a ∈ maximalIdeal A, π a = 0 := fun a ha => by
    by_contra hne
    have h1 : IsUnit (a - algebraMap E A (π a)) := by
      by_contra hu
      have : algebraMap E A (π a) ∈ maximalIdeal A := by simpa using sub_mem ha ((mem_maximalIdeal _).2 hu)
      exact (mem_maximalIdeal _).1 this ((isUnit_iff_ne_zero.2 hne).map _)
    have := h1.map π
    simp at this
  obtain ⟨n, hn⟩ := (h 0).exists
  choose o _ ho using hn
  have key : ∀ a b, π (M a b) = iE E (o a b) := fun a b => by
    have := hπ _ (ho a b)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at this
  let X₀ : Matrix (Fin p) (Fin p) (OE E) := o
  have hc : ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      X₀.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ j})) = (r₀ (g n)).val.map (Ideal.Quotient.mk _) :=
    fun j => (h j).mono fun n hn => Matrix.ext fun a b => by
      obtain ⟨o', h1, h2⟩ := hn a b
      have h3 := hπ _ h2
      rw [map_sub, AlgHom.commutes, sub_eq_zero, key] at h3
      obtain rfl : o a b = o' := coefficientEmbedding_injective₂ h3
      exact Ideal.Quotient.eq.2 h1
  obtain ⟨n, hn⟩ := (hc 1).exists
  have hu : IsUnit X₀ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have e := congrArg Matrix.det hn
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      Ideal.Quotient.eq] at e
    have hd : IsUnit (r₀ (g n)).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (r₀ (g n)).isUnit
    by_contra hx
    have := sub_mem ((mem_maximalIdeal _).2 hx) (span_p_le e)
    rw [sub_sub_cancel] at this
    exact (mem_maximalIdeal _).1 this hd
  exact ⟨hu.unit, fun j => (hc j).mono fun n hn => Units.ext hn, Matrix.ext fun a b => (key a b).symm⟩

theorem span_of_indep {N : ℕ} (hN : 0 < N) {g : Fin (N * N) → Matrix (Fin N) (Fin N) E}
    {h : Fin (N * N) → Matrix (Fin N) (Fin N) (Ql p)} (X : GL (Fin N) (Ql p))
    (hh : LinearIndependent (Ql p) h) (e : ∀ i, (g i).map (fun z : E => (z : Ql p)) = X.val * h i * (X⁻¹).val) :
    Submodule.span E (Set.range g) = ⊤ := by
  have hne : Nonempty (Fin (N * N)) := ⟨⟨0, Nat.mul_pos hN hN⟩⟩
  refine LinearIndependent.span_eq_top_of_card_eq_finrank ?_ (by simp [Module.finrank_matrix])
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  have h0 : ∑ i, (w i : Ql p) • h i = 0 := by
    have h1 : ∑ i, (w i : Ql p) • (X.val * h i * (X⁻¹).val) = 0 := by
      refine Matrix.ext fun a b => ?_
      have := congrArg (fun z : E => (z : Ql p)) (congrFun (congrFun hw a) b)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
      simp only [← e, Matrix.map_apply]
      simpa using this
    have h2 := congrArg (fun Z => (X⁻¹).val * Z * X.val) h1
    simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc] using h2
  exact Subtype.ext (Fintype.linearIndependent_iff.1 hh (fun i => (w i : Ql p)) h0 i)

end ArtinGaloisProofs.PolarizedExtensionReduction
