import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FunctionsFixedByPower

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_ringEquiv_aeval_eq_aeval_map {ι : Type u} (a : ι → F)
    (hgen : IntermediateField.adjoin k (Set.range a) = ⊤) (fr : k ≃+* k)
    (hI : RingHom.ker (MvPolynomial.aeval a : MvPolynomial ι k →ₐ[k] F).toRingHom =
      (RingHom.ker (MvPolynomial.aeval a : MvPolynomial ι k →ₐ[k] F).toRingHom).map
        (MvPolynomial.mapEquiv ι fr : MvPolynomial ι k →+* MvPolynomial ι k)) :
    ∃ σ : F ≃+* F, ∀ p : MvPolynomial ι k,
      σ (MvPolynomial.aeval a p) = MvPolynomial.aeval a (MvPolynomial.map (fr : k →+* k) p) := by
  set f : MvPolynomial ι k →+* F := (MvPolynomial.aeval a : MvPolynomial ι k →ₐ[k] F).toRingHom
    with hf
  have hrange : (f.range : Set F) = Algebra.adjoin k (Set.range a) := by
    rw [← MvPolynomial.aeval_range]; rfl
  have : IsFractionRing f.range F := IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range a) := by
      rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    rw [← SetLike.mem_coe, ← hrange] at hr hs
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩
  let e := RingHom.quotientKerEquivRange f
  let ψ : f.range ≃+* f.range :=
    e.symm.trans ((Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv ι fr) hI).trans e)
  refine ⟨IsFractionRing.ringEquivOfRingEquiv (K := F) (L := F) ψ, fun p => ?_⟩
  have he : ∀ p : MvPolynomial ι k, e (Ideal.Quotient.mk _ p) = ⟨f p, p, rfl⟩ := fun p => rfl
  have h1 : MvPolynomial.aeval a p = algebraMap f.range F ⟨f p, p, rfl⟩ := rfl
  rw [h1, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  have h2 : ψ ⟨f p, p, rfl⟩ = ⟨f (MvPolynomial.map (fr : k →+* k) p), _, rfl⟩ := by
    simp only [ψ, RingEquiv.trans_apply]
    rw [← he p, RingEquiv.symm_apply_apply, Ideal.quotientEquiv_mk, he]
    rfl
  rw [h2]; rfl

theorem frobeniusDescent_holds (q : ℕ) : FrobeniusDescentToFiniteField.{u} q := by
  intro k F _ _ _ _ _ hq hk hF
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hF.1
  let a : t → F := Subtype.val
  have hra : Set.range a = (t : Set F) := Subtype.range_coe
  set f : MvPolynomial t k →+* F := (MvPolynomial.aeval a : MvPolynomial t k →ₐ[k] F).toRingHom
    with hf
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (RingHom.ker f) : (RingHom.ker f).FG)
  let C : Finset k := G.biUnion fun g => g.support.image fun m => g.coeff m
  choose n hn0 hn using hk
  let s : ℕ := ∏ c ∈ C, n c
  have hs0 : 0 < s := Finset.prod_pos fun c _ => hn0 c
  have hsC : ∀ c ∈ C, c ^ (q ^ s) = c := fun c hc => by
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem n hc
    change c ^ (q ^ (∏ c ∈ C, n c)) = c
    rw [hr, pow_mul]
    exact pow_pow_eq_self_of_pow_eq_self₁₁ c (q ^ n c) (hn c) r
  let fr : k ≃+* k := iterateFrobeniusEquiv k q s
  have hfr : ∀ c : k, fr c = c ^ (q ^ s) := fun c => iterateFrobeniusEquiv_def k q s c
  have hfix : ∀ g ∈ G, MvPolynomial.map (fr : k →+* k) g = g := fun g hg => by
    ext m
    rw [CompatibilityTheory.MvPolynomial.coeff_map]
    by_cases hm : m ∈ g.support
    · change fr _ = _
      rw [hfr]
      exact hsC _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, map_zero]
  have hI : RingHom.ker f = (RingHom.ker f).map
      (MvPolynomial.mapEquiv t fr : MvPolynomial t k →+* MvPolynomial t k) := by
    conv_rhs => rw [← hG]
    rw [Ideal.map_span]
    have himg : (⇑(MvPolynomial.mapEquiv t fr : MvPolynomial t k →+* MvPolynomial t k)) ''
        (G : Set (MvPolynomial t k)) = G := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change MvPolynomial.map (fr : k →+* k) y ∈ (G : Set _)
        rw [hfix y hy]; exact hy
      · intro hx
        exact ⟨x, hx, hfix x hx⟩
    rw [himg, ← hG]
  have hgen : IntermediateField.adjoin k (Set.range a) = ⊤ := by rw [hra]; exact ht
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_aeval_eq_aeval_map a hgen fr hI
  have hσc : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (fr c) := fun c => by
    rw [← MvPolynomial.aeval_C a c, hσ, MvPolynomial.map_C, MvPolynomial.aeval_C]; rfl
  have hσa : ∀ i : t, σ (a i) = a i := fun i => by
    rw [← MvPolynomial.aeval_X (R := k) a i, hσ, MvPolynomial.map_X]
  let pi : ConstantPreservingAut₃ k F :=
    { σ := σ
      keep := fun c => ⟨fr c, hσc c⟩
      keep_symm := fun c => ⟨fr.symm c, by
        rw [RingEquiv.symm_apply_eq, hσc, RingEquiv.apply_symm_apply]⟩ }
  refine ⟨s, pi, hs0, fun c => by rw [← hfr]; exact hσc c, ?_⟩
  rw [eq_top_iff, ← ht]
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  exact IntermediateField.subset_adjoin k _ (hσa ⟨x, hx⟩)

end

end O
end PadicSections
