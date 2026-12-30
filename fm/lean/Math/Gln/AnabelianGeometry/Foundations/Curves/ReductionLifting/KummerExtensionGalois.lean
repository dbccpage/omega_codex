import Mathlib

noncomputable section
namespace PadicSections
namespace G
open Polynomial

variable {F F'' : Type} [Field F] [Field F''] [Algebra F F''] {l : ℕ}

theorem adjoinRoot_root_pow_eq_of (f : F'') :
    AdjoinRoot.root (X ^ l - C f) ^ l = AdjoinRoot.of (X ^ l - C f) f := by
  have h := AdjoinRoot.eval₂_root (X ^ l - C f)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.1 h

def AdjoinRootExtendAut (f : F'') (σ : F'' ≃ₐ[F] F'') (j : ℕ) (u : F'')
    (h : σ f = f ^ j * u ^ l) : AdjoinRoot (X ^ l - C f) →+* AdjoinRoot (X ^ l - C f) :=
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ l - C f)).comp (σ : F'' →+* F''))
    (AdjoinRoot.root (X ^ l - C f) ^ j * AdjoinRoot.of (X ^ l - C f) u) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← pow_mul, mul_comm j l, pow_mul,
        adjoinRoot_root_pow_eq_of, RingHom.comp_apply]
      change _ - AdjoinRoot.of _ (σ f) = 0
      rw [h, map_mul, map_pow, map_pow, sub_self])

def AdjoinRootRotate (f : F'') (z : F'') (hz : z ^ l = 1) :
    AdjoinRoot (X ^ l - C f) →+* AdjoinRoot (X ^ l - C f) :=
  AdjoinRoot.lift (AdjoinRoot.of (X ^ l - C f))
    (AdjoinRoot.of (X ^ l - C f) z * AdjoinRoot.root (X ^ l - C f)) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, adjoinRoot_root_pow_eq_of, ← map_pow, hz, map_one,
        one_mul, sub_self])


theorem isGalois_adjoinRoot_X_pow_sub_C_and_finrank [FiniteDimensional F F''] [IsGalois F F''] (hl : l.Prime) (f : F'')
    (hf0 : f ≠ 0) [Fact (Irreducible (X ^ l - C f))] {ζ : F} (hζ : IsPrimitiveRoot ζ l)
    (hσ : ∀ σ : F'' ≃ₐ[F] F'', ∃ j : ℕ, ∃ u : F'', σ f = f ^ j * u ^ l) :
    ∃ _ : FiniteDimensional F (AdjoinRoot (X ^ l - C f)),
      IsGalois F (AdjoinRoot (X ^ l - C f)) ∧
      Module.finrank F (AdjoinRoot (X ^ l - C f)) = Module.finrank F F'' * l := by
  have hpdeg : (X ^ l - C f).natDegree = l := natDegree_X_pow_sub_C
  have hp0 : (X ^ l - C f) ≠ 0 := X_pow_sub_C_ne_zero hl.pos f
  have hpd : (X ^ l - C f).degree ≠ 0 := by
    rw [degree_eq_natDegree hp0, hpdeg]; exact_mod_cast hl.ne_zero
  let pb := AdjoinRoot.powerBasis hp0
  have hfin'' : FiniteDimensional F'' (AdjoinRoot (X ^ l - C f)) := pb.finite
  have hr'' : Module.finrank F'' (AdjoinRoot (X ^ l - C f)) = l := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hpdeg]
  have hfin : FiniteDimensional F (AdjoinRoot (X ^ l - C f)) := Module.Finite.trans F'' _
  have hr : Module.finrank F (AdjoinRoot (X ^ l - C f)) = Module.finrank F F'' * l := by
    rw [← Module.finrank_mul_finrank F F'' (AdjoinRoot (X ^ l - C f)), hr'']
  refine ⟨hfin, ?_, hr⟩
  choose J U hJU using hσ
  have hz : IsPrimitiveRoot (algebraMap F F'' ζ) l := hζ.map_of_injective (algebraMap F F'').injective
  have hzi : ∀ i : ℕ, (algebraMap F F'' ζ ^ i) ^ l = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hofinj := AdjoinRoot.of.injective_of_degree_ne_zero hpd
  let φr : Gal(F''/F) × Fin l → (AdjoinRoot (X ^ l - C f) →+* AdjoinRoot (X ^ l - C f)) :=
    fun q => (AdjoinRootExtendAut f q.1 (J q.1) (U q.1) (hJU q.1)).comp
      (AdjoinRootRotate f _ (hzi q.2))
  have hφof : ∀ q x, φr q (AdjoinRoot.of _ x) = AdjoinRoot.of _ (q.1 x) := by
    intro q x
    simp only [φr, RingHom.comp_apply, AdjoinRootRotate, AdjoinRootExtendAut, AdjoinRoot.lift_of]
    rfl
  have hφroot : ∀ q, φr q (AdjoinRoot.root _) = AdjoinRoot.of _ (algebraMap F F'' ζ ^ (q.2 : ℕ)) *
      (AdjoinRoot.root _ ^ J q.1 * AdjoinRoot.of _ (U q.1)) := by
    intro q
    simp only [φr, RingHom.comp_apply, AdjoinRootRotate, AdjoinRootExtendAut, AdjoinRoot.lift_root,
      map_mul, AdjoinRoot.lift_of]
    congr 1
    change AdjoinRoot.of _ (q.1 (algebraMap F F'' ζ ^ (q.2 : ℕ))) = _
    rw [map_pow, q.1.commutes]
  have hcomm : ∀ q (c : F), φr q (algebraMap F _ c) = algebraMap F _ c := by
    intro q c
    rw [AdjoinRoot.algebraMap_eq']
    change φr q (AdjoinRoot.of _ (algebraMap F F'' c)) = AdjoinRoot.of _ (algebraMap F F'' c)
    rw [hφof, q.1.commutes]
  let Φ : Gal(F''/F) × Fin l → Gal((AdjoinRoot (X ^ l - C f))/F) := fun q =>
    AlgEquiv.ofBijective ({ φr q with commutes' := hcomm q } : _ →ₐ[F] _) (AlgHom.bijective _)
  have hΦ : Function.Injective Φ := by
    rintro ⟨σ1, i1⟩ ⟨σ2, i2⟩ h
    have h1 : ∀ x, φr (σ1, i1) x = φr (σ2, i2) x := fun x => congrArg (fun g => g x) h
    have hσ : σ1 = σ2 := by
      ext x
      have := h1 (AdjoinRoot.of _ x)
      rw [hφof, hφof] at this
      exact hofinj this
    subst hσ
    have := h1 (AdjoinRoot.root _)
    rw [hφroot, hφroot] at this
    have hroot0 : AdjoinRoot.root (X ^ l - C f) ≠ 0 := by
      intro h0
      have := adjoinRoot_root_pow_eq_of (l := l) f
      rw [h0, zero_pow hl.ne_zero] at this
      exact hf0 (hofinj (by rw [← this, map_zero]))
    have hU0 : U σ1 ≠ 0 := by
      intro h0
      apply hf0
      have := hJU σ1
      rw [h0, zero_pow hl.ne_zero, mul_zero] at this
      exact (_root_.map_eq_zero_iff σ1 σ1.injective).1 this
    have hw : AdjoinRoot.root (X ^ l - C f) ^ J σ1 * AdjoinRoot.of _ (U σ1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hroot0) (fun h0 => hU0 (hofinj (by rw [h0, map_zero])))
    have := mul_right_cancel₀ hw this
    have := hofinj this
    have := hz.pow_inj i1.2 i2.2 this
    simp only [Prod.mk.injEq, true_and]
    exact Fin.ext this
  apply IsGalois.of_card_aut_eq_finrank
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  · rw [hr, ← IsGalois.card_aut_eq_finrank F F'']
    have h2 := Nat.card_le_card_of_injective Φ hΦ
    rwa [Nat.card_prod, Nat.card_fin] at h2

end G
end PadicSections
