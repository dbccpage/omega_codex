import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Polynomial RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.DecompositionDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

theorem image_fiber (v : Pl k) :
    (fun x : Pl k' => x.asIdeal) '' {x | x.under (𝓞 k) = v} = v.asIdeal.primesOver (𝓞 k') := by
  ext Q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hx).symm⟩⟩
  · rintro ⟨hQ, hl⟩
    have hne : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hQ, hl⟩
    exact ⟨⟨Q, hQ, hne⟩, HeightOneSpectrum.ext hl.over.symm, rfl⟩

theorem ncard_fiber (v : Pl k) :
    {x : Pl k' | x.under (𝓞 k) = v}.ncard = (v.asIdeal.primesOver (𝓞 k')).ncard := by
  rw [← image_fiber, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h)]

theorem card_le_of_pow_eq (L : Type*) [Field L] [Finite L] (q : ℕ) (hq : 1 < q)
    (h : ∀ y : L, y ^ q = y) : Nat.card L ≤ q := by
  classical
  have := Fintype.ofFinite L
  have hne : (X ^ q - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hsub : (Finset.univ : Finset L) ⊆ (X ^ q - X : L[X]).roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hne]
    simp [h y]
  calc Nat.card L = (Finset.univ : Finset L).card := by simp [Nat.card_eq_fintype_card]
    _ ≤ (X ^ q - X : L[X]).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (X ^ q - X : L[X]).roots := Multiset.toFinset_card_le _
    _ ≤ (X ^ q - X : L[X]).natDegree := card_roots' _
    _ = q := FiniteField.X_pow_card_sub_X_natDegree_eq L hq

theorem deg_one_of_frob_one [IsGalois k k'] (W : Pl k')
    (hF : IsArithFrobAt (𝓞 k) (1 : Gal(k'/k)) W.asIdeal) : W.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  set P := W.asIdeal
  set p := (W.under (𝓞 k)).asIdeal
  have : P.LiesOver p := ⟨rfl⟩
  have : P.IsMaximal := W.isMaximal
  have : p.IsMaximal := (W.under (𝓞 k)).isMaximal
  let : Field (𝓞 k ⧸ p) := Ideal.Quotient.field p
  let : Field (𝓞 k' ⧸ P) := Ideal.Quotient.field P
  have hf := Ideal.inertiaDeg_eq_of_isMaximal p P
  have hcard : Nat.card (𝓞 k' ⧸ P) = Nat.card (𝓞 k ⧸ p) ^ Module.finrank (𝓞 k ⧸ p) (𝓞 k' ⧸ P) :=
    Module.natCard_eq_pow_finrank
  have hq : 1 < Nat.card (𝓞 k ⧸ p) := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hroot : ∀ y : 𝓞 k' ⧸ P, y ^ Nat.card (𝓞 k ⧸ p) = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx := hF x
    simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hx
    rw [← map_pow, Ideal.Quotient.eq]
    have hx' := P.neg_mem_iff.mpr hx
    rwa [neg_sub] at hx'
  have hle := card_le_of_pow_eq (𝓞 k' ⧸ P) _ hq hroot
  have hpos : 0 < P.inertiaDeg (𝓞 k) := Ideal.inertiaDeg_pos P (𝓞 k)
  rw [hcard] at hle
  rw [hf] at hpos ⊢
  have : Module.finrank (𝓞 k ⧸ p) (𝓞 k' ⧸ P) ≤ 1 := by
    by_contra hc
    have : Nat.card (𝓞 k ⧸ p) ^ 2 ≤ Nat.card (𝓞 k ⧸ p) ^ Module.finrank (𝓞 k ⧸ p) (𝓞 k' ⧸ P) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  omega

end
end GeneralLinearForms.Proofs₂.DecompositionDegree
