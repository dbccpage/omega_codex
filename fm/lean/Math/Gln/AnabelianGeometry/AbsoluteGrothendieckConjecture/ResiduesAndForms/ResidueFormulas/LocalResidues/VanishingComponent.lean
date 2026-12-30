import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem eval2_mul_of_isHomogeneous₃ {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (g : Fin n → S) (c : S) (m : ℕ) (P : MvPolynomial (Fin n) R) (hP : P.IsHomogeneous m) :
    eval₂ f (fun j => c * g j) P = c ^ m * eval₂ f g P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i, s i = m := by
    have h1 := hP (mem_support_iff.mp hs)
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem noPlaceOnVanishingComponent_holds : noPlaceOnVanishingComponent := by
  intro k _ _ Ω _ _ n v hv b G _ _ _ _ _ ι hι q a hqa m B hB hBq hBv V hover
  have hpre : ∀ j, ∃ t : G, ι t = v j / v a := by
    intro j
    have hmem : v j / v a ∈ (IntermediateField.adjoin k (Set.range v) : Set Ω) :=
      div_mem (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
        (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)
    rw [← hι.1] at hmem
    exact hmem
  choose t ht using hpre
  have htV : ∀ j, t j ∈ V.1 := fun j => (hover j (t j) (ht j)).1
  have hlt : ∀ j, V.1.valuation (t j - algebraMap k G (q j / q a)) < 1 :=
    fun j => (hover j (t j) (ht j)).2
  have hBt : eval₂ (algebraMap k G) t B = 0 := by
    apply (ι : G →+* Ω).injective
    rw [map_zero, eval₂_comp_left]
    have e1 : ((ι : G →+* Ω).comp (algebraMap k G)) = algebraMap k Ω := by
      ext c; simp
    have e2 : ((ι : G →+* Ω) ∘ t) = fun j => (v a)⁻¹ * v j := by
      funext j; simp [ht j, div_eq_inv_mul]
    rw [e1, e2, eval2_mul_of_isHomogeneous₃ _ _ _ m B hB, hBv, mul_zero]
  let R := V.1
  let cR : k →+* R := (algebraMap k G).codRestrict R.toSubring (fun c => V.2.1 c)
  let tR : Fin n → R := fun j => ⟨t j, htV j⟩
  let φ := IsLocalRing.residue R
  have hcong : ∀ j, φ (tR j) = φ (cR (q j / q a)) := by
    intro j
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    have : ((tR j - cR (q j / q a) : R) : G) = t j - algebraMap k G (q j / q a) := rfl
    simpa [ValuationSubring.valuation, this] using hlt j
  have hR0 : eval₂ cR tR B = 0 := by
    apply Subtype.val_injective
    have : ((eval₂ cR tR B : R) : G) = eval₂ (algebraMap k G) t B := by
      rw [show ((eval₂ cR tR B : R) : G) = R.subtype (eval₂ cR tR B) from rfl, eval₂_comp_left]
      rfl
    rw [this, hBt]; rfl
  have hφ : φ (eval₂ cR tR B) = (φ.comp cR) (eval (fun j => q j / q a) B) := by
    rw [eval₂_comp_left, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
    congr 1
    funext j
    exact hcong j
  have hne : eval (fun j => q j / q a) B ≠ 0 := by
    have e : (fun j => q j / q a) = fun j => (q a)⁻¹ * q j := by
      funext j; rw [div_eq_inv_mul]
    rw [e, eval, coe_eval₂Hom, eval2_mul_of_isHomogeneous₃ _ _ _ m B hB]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hqa)) hBq
  have hunit : IsUnit (cR (eval (fun j => q j / q a) B)) := (Ne.isUnit hne).map cR
  rw [hR0, map_zero, RingHom.comp_apply] at hφ
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit hφ.symm

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
