import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_integral {E : Cf p} {y : Ql p} (h : IsIntegral (OE E) y) : ‖y‖ ≤ 1 := by
  by_contra hy
  rw [not_le] at hy
  obtain ⟨f, hf, e⟩ := h
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, map_one, one_mul] at e
  have key : ‖∑ i ∈ Finset.range f.natDegree, algebraMap (OE E) (Ql p) (f.coeff i) * y ^ i‖ ≤
      ‖y‖ ^ (f.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖algebraMap (OE E) (Ql p) (f.coeff i)‖ ≤ 1 := LocalLiftingRing.nle _
    have h2 : ‖y‖ ^ i ≤ ‖y‖ ^ (f.natDegree - 1) :=
      pow_le_pow_right₀ hy.le (by have := Finset.mem_range.1 hi; omega)
    nlinarith [pow_nonneg (norm_nonneg y) i]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [h0] at e; simp at e
  · have e2 : y ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree,
        algebraMap (OE E) (Ql p) (f.coeff i) * y ^ i := by linear_combination e
    have h3 : ‖y‖ ^ f.natDegree ≤ ‖y‖ ^ (f.natDegree - 1) := by
      rw [← norm_pow, e2, norm_neg]; exact key
    have h4 : ‖y‖ ^ (f.natDegree - 1) < ‖y‖ ^ f.natDegree := pow_lt_pow_right₀ hy (by omega)
    linarith

def ιE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section gal
variable {E : Cf p} {N : IntermediateField E (Ql p)}

theorem gal_int (g : N ≃ₐ[E] N) (y : N) (hy : ‖(y : Ql p)‖ ≤ 1) : ‖((g y : N) : Ql p)‖ ≤ 1 := by
  obtain ⟨f, hf, e⟩ := LocalLiftingRing.integral_of_norm (E := E) hy
  apply norm_le_of_integral (E := E)
  refine ⟨f, hf, ?_⟩
  let ι : OE E →+* E := ιE E
  have h1 : ∀ z : N, eval₂ (algebraMap (OE E) (Ql p)) (z : Ql p) f =
      ((aeval z (f.map ι) : N) : Ql p) := fun z => by
    rw [← IntermediateField.coe_val, ← aeval_algHom_apply, aeval_def, eval₂_map]
    rfl
  rw [h1] at e ⊢
  rw [aeval_algEquiv, AlgHom.comp_apply, show aeval y (f.map ι) = 0 from Subtype.ext e, map_zero]
  rfl
end gal

section act
variable {E : Cf p} (N : IntermediateField E (Ql p))

theorem mem_of_mem_integers_restrictScalars {x : Ql p} (h : x ∈ OE (N.restrictScalars ℚ_[p])) : x ∈ N := h.1

def galoisActionOnIntegers (g : N ≃ₐ[E] N) : OE (N.restrictScalars ℚ_[p]) ≃+* OE (N.restrictScalars ℚ_[p]) where
  toFun x := ⟨((g ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ : N) : Ql p), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(g ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩).2,
    gal_int g ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ (LocalLiftingRing.nle x)⟩⟩
  invFun x := ⟨((g.symm ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ : N) : Ql p), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(g.symm ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩).2,
    gal_int g.symm ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ (LocalLiftingRing.nle x)⟩⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    show ((g (⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ * ⟨y, mem_of_mem_integers_restrictScalars N y.2⟩) : N) : Ql p) = _
    rw [map_mul]; rfl)
  map_add' x y := Subtype.ext (by
    show ((g (⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ + ⟨y, mem_of_mem_integers_restrictScalars N y.2⟩) : N) : Ql p) = _
    rw [map_add]; rfl)

def galoisActionOnIntegersHom : (N ≃ₐ[E] N) →* RingAut (OE (N.restrictScalars ℚ_[p])) where
  toFun := galoisActionOnIntegers N
  map_one' := RingEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := RingEquiv.ext fun _ => Subtype.ext rfl
end act

theorem fieldStep (E E₀ : Cf p) (fd : FiniteDimensional ℚ_[p] E) (fd₀ : FiniteDimensional ℚ_[p] E₀) :
    ∃ (E' : Cf p) (hE : E ≤ E'), E₀ ≤ E' ∧ FiniteDimensional ℚ_[p] E' ∧
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (act : G →* RingAut (OE E')),
        (∀ g (o : OE E), act g (LocalLiftingRing.inc hE o) = LocalLiftingRing.inc hE o) ∧
        ∀ x : OE E', (∀ g, act g x = x) → ∃ o : OE E, LocalLiftingRing.inc hE o = x := by
  let K : Cf p := E ⊔ E₀
  have fdK : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_sup E E₀
  let Ke : IntermediateField E (Ql p) := IntermediateField.extendScalars (le_sup_left : E ≤ K)
  have : FiniteDimensional ℚ_[p] Ke := fdK
  haveI : FiniteDimensional E Ke := Module.Finite.of_restrictScalars_finite ℚ_[p] E Ke
  haveI : Algebra.IsAlgebraic E (Ql p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) E
  haveI : IsAlgClosure E (Ql p) := ⟨inferInstance, inferInstance⟩
  let N : IntermediateField E (Ql p) := IntermediateField.normalClosure E Ke (Ql p)
  haveI : FiniteDimensional E N := inferInstance
  haveI : IsGalois E N := ⟨⟩
  let E' : Cf p := N.restrictScalars ℚ_[p]
  have hE : E ≤ E' := fun x hx => N.algebraMap_mem ⟨x, hx⟩
  have hK : K ≤ E' := fun x hx => IntermediateField.le_normalClosure Ke hx
  haveI : FiniteDimensional ℚ_[p] N := Module.Finite.trans E N
  have fd' : FiniteDimensional ℚ_[p] E' := this
  refine ⟨E', hE, le_trans le_sup_right hK, fd', N ≃ₐ[E] N, inferInstance, Fintype.ofFinite _, galoisActionOnIntegersHom N,
    fun g o => by
      apply Subtype.ext
      have := congrArg Subtype.val (g.commutes ⟨(o : Ql p), o.2.1⟩)
      exact this, fun x hx => ?_⟩
  have hy : ∀ g : N ≃ₐ[E] N, g ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ = ⟨x, mem_of_mem_integers_restrictScalars N x.2⟩ := fun g =>
    Subtype.ext (by have := congrArg Subtype.val (hx g); exact this)
  obtain ⟨e, he⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 hy)
  have hex : (e : Ql p) = x := congrArg Subtype.val he
  refine ⟨⟨e, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨e.2, hex ▸ LocalLiftingRing.nle x⟩⟩, Subtype.ext hex⟩
end ArtinGaloisProofs.B3large
