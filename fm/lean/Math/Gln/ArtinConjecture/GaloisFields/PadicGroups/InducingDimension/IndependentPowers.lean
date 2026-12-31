import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.CharacterDuality
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem pow_indep {k : Type} [Field k] (hn : 1 ≤ n) (β : Matrix (Fin n) (Fin n) k) (hβ : Irreducible β.charpoly) :
    LinearIndependent k (fun i : Fin n => β ^ (i : ℕ)) := by
  have : Nontrivial (Matrix (Fin n) (Fin n) k) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hmin : minpoly k β = β.charpoly := by
    have hd := Matrix.minpoly_dvd_charpoly β
    have ha := (hβ.dvd_iff.1 hd).resolve_left (minpoly.not_isUnit k β)
    exact (Polynomial.eq_of_monic_of_associated (Matrix.charpoly_monic β) (minpoly.monic (Matrix.isIntegral β)) ha).symm
  have e : (minpoly k β).natDegree = n := by rw [hmin, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have := (linearIndependent_pow β).comp (Fin.cast e.symm) (Fin.cast_injective _)
  simpa [Function.comp_def] using this

theorem indep_bar {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1)) (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (Ψ : AddChar (O x) ℂ) (hΨm : ∀ y, p ^ m ∣ y → Ψ y = 1) (hΨ1 : Ψ (p ^ (m - 1)) ≠ 1)
    (ψ₀ : AddChar (IsLocalRing.ResidueField (O x)) ℂ) (hψ : ψ₀ ≠ 1)
    (β : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (O x))) (hβ : Irreducible β.charpoly)
    (B : Matrix (Fin n) (Fin n) (O x))
    (hB : ∀ X : Matrix (Fin n) (Fin n) (O x), Ψ (p ^ (m - 1) * trace (B * X)) =
      ψ₀ (trace (β * X.map (IsLocalRing.residue (O x))))) :
    LinearIndependent (IsLocalRing.ResidueField (O x))
      (fun i : Fin n => (B.map (IsLocalRing.residue (O x))) ^ (i : ℕ)) := by
  let res := IsLocalRing.residue (O x)
  let ψ' : AddChar (IsLocalRing.ResidueField (O x)) ℂ :=
    quotientAddChar (IsLocalRing.maximalIdeal (O x)) (Ψ.mulShift (p ^ (m - 1))) (fun y hy => by
      rw [AddChar.mulShift_apply]
      refine hΨm _ ?_
      obtain ⟨c, rfl⟩ := (res_eq_zero_iff hp).1 ((IsLocalRing.residue_eq_zero_iff y).2 hy)
      exact ⟨c, by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]⟩)
  have hψ' : ∀ y, ψ' (res y) = Ψ (p ^ (m - 1) * y) := fun y => rfl
  have hsep : ∀ b, (∀ y, ψ' (b * y) = 1) → b = 0 := by
    intro b hb
    by_contra hb0
    have := hb (b⁻¹ * res 1)
    rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul, hψ', mul_one] at this
    exact hΨ1 this
  obtain ⟨a, ha⟩ := dual_of_inj ψ' hsep ψ₀
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hψ
    ext y
    rw [ha, zero_mul, AddChar.map_zero_eq_one, AddChar.one_apply]
  have hs := IsLocalRing.residue_surjective (R := O x)
  have key : B.map res - a • β = 0 := by
    refine tr_sep ψ' hsep _ fun Y => ?_
    let X : Matrix (Fin n) (Fin n) (O x) := Y.map (Function.surjInv hs)
    have hX : X.map res = Y := by
      ext i j; simp only [X, Matrix.map_apply]; exact Function.surjInv_eq hs _
    have e1 : trace (B.map res * Y) = res (trace (B * X)) := by
      rw [AddMonoidHom.map_trace, ← hX, Matrix.map_mul]
    have e2 : ψ' (trace (B.map res * Y)) = ψ' (a * trace (β * Y)) := by
      rw [e1, hψ', hB, hX, ha]
    rw [sub_mul, trace_sub, AddChar.map_sub_eq_div, smul_mul_assoc, trace_smul, smul_eq_mul, e2,
      div_self (addChar_apply_ne_zero ψ' _)]
  have hBb : B.map res = a • β := sub_eq_zero.1 key
  rw [hBb]
  simp_rw [smul_pow]
  have h1 := (pow_indep hn β hβ).units_smul (fun i : Fin n => (Units.mk0 a ha0) ^ (i : ℕ))
  convert h1 using 1
  funext i
  show a ^ (i : ℕ) • β ^ (i : ℕ) = (Units.mk0 a ha0 ^ (i : ℕ)) • β ^ (i : ℕ)
  rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_mk0]

end ArtinGaloisProofs.InducingDimensionUpperBound
