import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.TorsionCoordinates

noncomputable section

namespace PadicSections
namespace G

theorem trace_nsmulTorsion_eq_toZModPow_matrix_trace (l : ℕ) [Fact l.Prime] {J : Type} [AddCommGroup J] {r : ℕ}
    (E : J ≃+ (Fin r → PadicQuotientInt l)) (B : J →+ J) (β : Matrix (Fin r) (Fin r) ℤ_[l])
    (hβ : ∀ x i, E (B x) i = ∑ j, β i j • E x j) (c : ℕ) (Mc : Type) [AddCommGroup Mc]
    [Module (ZMod (l ^ c)) Mc] (e : Mc ≃+ NsmulTorsion J (l ^ c)) (T : Mc →ₗ[ZMod (l ^ c)] Mc)
    (hT : ∀ x : Mc, ((e (T x) : NsmulTorsion J (l ^ c)) : J) = B (e x : J)) :
    LinearMap.trace (ZMod (l ^ c)) Mc T = PadicInt.toZModPow c (Matrix.trace β) := by
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hmem : ∀ j, E.symm (Pi.single j (pruferInvPow l c)) ∈ NsmulTorsion J (l ^ c) := by
    intro j
    show (l ^ c) • E.symm (Pi.single j (pruferInvPow l c)) = 0
    have h0 : (l ^ c) • (Pi.single j (pruferInvPow l c) : Fin r → PadicQuotientInt l) = 0 := by
      funext i
      rw [Pi.smul_apply, Pi.zero_apply]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same, pow_nsmul_pruferInvPow]
      · rw [Pi.single_eq_of_ne hij, nsmul_zero]
    rw [← map_nsmul, h0, map_zero]
  let bv : Fin r → Mc := fun j => e.symm ⟨E.symm (Pi.single j (pruferInvPow l c)), hmem j⟩
  let Φl : (Fin r → ZMod (l ^ c)) →ₗ[ZMod (l ^ c)] Mc :=
    { toFun := fun k => ∑ j, k j • bv j
      map_add' := fun k k' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a k => by simp [Finset.smul_sum, mul_smul] }
  have hΦ : ∀ k, E ((e (Φl k) : NsmulTorsion J (l ^ c)) : J) = fun i => (k i).val • pruferInvPow l c := by
    intro k
    have h1 : ((e (Φl k) : NsmulTorsion J (l ^ c)) : J) =
        ∑ j, (k j).val • E.symm (Pi.single j (pruferInvPow l c)) := by
      show (NsmulTorsion J (l ^ c)).subtype (e (∑ j, k j • bv j)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [zmod_smul_eq_val_nsmul Mc (l ^ c), map_nsmul, map_nsmul]
      simp [bv]
    rw [h1, map_sum]
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have hEinj : ∀ m m' : Mc, E ((e m : NsmulTorsion J (l ^ c)) : J) = E ((e m' : NsmulTorsion J (l ^ c)) : J) →
      m = m' := fun m m' h => e.injective (Subtype.ext (E.injective h))
  have hinj : Function.Injective Φl := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have h2 := hΦ k
    rw [hk, map_zero] at h2
    funext i
    have h3 := congrFun h2 i
    simp only [ZeroMemClass.coe_zero, map_zero, Pi.zero_apply] at h3
    exact eq_zero_of_val_nsmul_pruferInvPow_eq_zero l c (k i) h3.symm
  have hsurj : Function.Surjective Φl := by
    intro m
    have hd : ∀ i, (l ^ c) • E ((e m : NsmulTorsion J (l ^ c)) : J) i = 0 := by
      intro i
      have hm : (l ^ c) • ((e m : NsmulTorsion J (l ^ c)) : J) = 0 := (e m).2
      rw [← Pi.smul_apply, ← map_nsmul, hm, map_zero, Pi.zero_apply]
    choose n hn using fun i => exists_eq_nsmul_pruferInvPow_of_pow_nsmul_eq_zero l c _ (hd i)
    refine ⟨fun i => (n i : ZMod (l ^ c)), hEinj _ _ ?_⟩
    rw [hΦ]
    funext i
    rw [natCast_val_nsmul_pruferInvPow, ← hn i]
  let Φ := LinearEquiv.ofBijective Φl ⟨hinj, hsurj⟩
  let βb : Matrix (Fin r) (Fin r) (ZMod (l ^ c)) := β.map (PadicInt.toZModPow c)
  have hcomm : ∀ k, T (Φl k) = Φl (βb.mulVec k) := by
    intro k
    apply hEinj
    rw [hT, hΦ]
    funext i
    rw [hβ, hΦ]
    simp only [βb, Matrix.mulVec, dotProduct, Matrix.map_apply]
    have h4 : (∑ j, (PadicInt.toZModPow c) (β i j) * k j).val • pruferInvPow l c =
        zmodPowToPrufer l c (∑ j, (PadicInt.toZModPow c) (β i j) * k j) := rfl
    rw [h4, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [zmodPowToPrufer_mul, smul_nsmul_pruferInvPow]
  have hconj : T = Φ.conj (Matrix.toLin' βb) := by
    apply LinearMap.ext
    intro m
    obtain ⟨k, rfl⟩ := Φ.surjective m
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
    exact hcomm k
  rw [hconj, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace (ZMod (l ^ c)) (Pi.basisFun (ZMod (l ^ c)) (Fin r)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', AddMonoidHom.map_trace]

end G
end PadicSections
