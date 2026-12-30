import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.SlopeCongruence
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.MatrixDescent
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.RamifiedWittVectors
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open DworkRamifiedWittVectors
theorem decaying_map_of_dvd {R R' : Type} [CommRing R] [CommRing R'] (F : R →+* R') {π : R} {π' : R'} (h : π' ∣ F π) {Φ : ℕ → ℕ → R} (hΦ : Dec π Φ) :
    Dec π' fun u w => F (Φ u w) := fun c => by
  obtain ⟨H, hH⟩ := hΦ c
  have : ∀ x, π ^ c ∣ x → π' ^ c ∣ F x := fun x hx => (pow_dvd_pow_of_dvd h c).trans (by rw [← map_pow]; exact map_dvd F hx)
  exact ⟨H, fun u hu w => ⟨this _ (hH u hu w).1, this _ (hH u hu w).2⟩⟩
theorem pow_dvd_twistedNormTrace_sub_sum_slopes (hS : SymmetricFunctionAlgebra.Slope) (hB : Blk) {p : ℕ} [Fact p.Prime] (E : ℤ[X]) {A L : Type} [CommRing A] [CommRing L] (hL : IsField L)
    (σ : L ≃+* L) (j : A →+* L) (g0 : Dg p E L) (g1 : ∀ k, 1 ≤ k → Dg p (expand ℤ k E) L) (Φ : ℕ → ℕ → RamifiedWittVector₂ p E A) (hΦ : Dec (la p E A) Φ) (b : ℕ) :
    ∃ k, 1 ≤ k ∧ ∃ T : Finset L, ∀ (A' : Type) [CommRing A'] (i : A →+* A') (f : A' →+* L) (σ' : A' ≃+* A'), Function.Injective f → f.comp i = j →
      (∀ x, σ (f x) = f (σ' x)) → Dg p (expand ℤ k E) A' → (∀ a ∈ T, ∃ y, f y = a ∧ (a ≠ 0 → IsUnit y)) →
      ∃ (N : ℕ) (d s : Fin N → ℕ) (W : (i : Fin N) → GL (Fin (d i)) (RamifiedWittVector₂ p (expand ℤ k E) A')), ∀ n, 1 ≤ n → ∃ h₀, ∀ h', h₀ ≤ h' →
        ∀ (R' : Type) [CommRing R'] [IsDomain R'] (F : RamifiedWittVector₂ p (expand ℤ k E) A' →+* R'), F (la p _ A') ≠ 0 → (∀ x, F ((sg _ σ')^[n] x) = F x) →
        F (la p _ A') ^ ((k * b + 1) * n) ∣ nrm (sg _ σ') F n (cut (fun u w => mp _ i (up E k A (Φ u w))) h') -
          ∑ i, F (la p _ A') ^ (s i * n) * nrm (sg _ σ') F n (W i).val := by
  have := hL.nontrivial
  have := g0.dom
  obtain ⟨_, _⟩ := (g0.irreducible_and_complete_discreteValuationRing hL).2
  obtain ⟨k, hk, H⟩ := hS (RamifiedWittVector₂ p E L) (sg E σ) (la p E L) (fun u w => mp E j (Φ u w)) b (g0.irreducible_and_complete_discreteValuationRing hL).1 (ramifiedWittMap_root ..)
    (decaying_map_of_dvd (mp E j) (by rw [ramifiedWittMap_root]) hΦ)
  have g := g1 k hk
  have := g.dom
  obtain ⟨_, _⟩ := (g.irreducible_and_complete_discreteValuationRing hL).2
  let _ := (up (p := p) E k L).toAlgebra
  have hal : algebraMap (RamifiedWittVector₂ p E L) (RamifiedWittVector₂ p (expand ℤ k E) L) = up E k L := RingHom.algebraMap_toAlgebra _
  obtain ⟨h, c, D, hD, P, P', sl, U, hP, ht, hE, hs, h1, hU⟩ := H (RamifiedWittVector₂ p (expand ℤ k E) L) (sg _ σ) (la p _ L) (g.irreducible_and_complete_discreteValuationRing hL).1 (by rw [hal, ramifiedExtensionMap_root_eq_pow]) (by rw [ramifiedWittEquiv_apply, ramifiedWittMap_root])
    (fun x => by rw [hal, ramifiedWittEquiv_apply, ramifiedWittEquiv_apply, up_mp])
  rw [hal] at ht hE
  choose T hT using g.exists_finset_approx_mod_pow (c + (c + (k * b + 1) + 1))
  obtain ⟨δ, y, hδ⟩ := g.dig (U.submatrix (Fin.castLE hD) (Fin.castLE hD)).det
  have hδ0 : δ ≠ 0 := fun e => g.nu (by rw [hδ, e, ramifiedTeichmuller_zero₂, zero_add] at hU; exact isUnit_of_mul_isUnit_left hU)
  refine ⟨k, hk, insert δ (Finset.univ.biUnion fun x : Fin h × Fin h => T (P x.1 x.2) ∪ T (P' x.1 x.2)), fun A' _ i f σ' hf hi hσ g' hA => ?_⟩
  have m1 : ∀ u w, ∃ y, la p _ L ^ (c + (c + (k * b + 1) + 1)) ∣ mp _ f y - P u w := fun u w => hT _ A' f fun a ha =>
    (hA a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(u, w), Finset.mem_univ _, Finset.mem_union_left _ ha⟩))).imp fun _ e => e.1
  have m2 : ∀ u w, ∃ y, la p _ L ^ (c + (c + (k * b + 1) + 1)) ∣ mp _ f y - P' u w := fun u w => hT _ A' f fun a ha =>
    (hA a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(u, w), Finset.mem_univ _, Finset.mem_union_right _ ha⟩))).imp fun _ e => e.1
  choose P₁ a1 using m1
  choose P₂ a2 using m2
  have := g'.dom
  have := g'.isAdicComplete₃
  have hla := ramifiedWittMap_root (p := p) (expand ℤ k E) f
  have h0 : mp (expand ℤ k E) f (la p _ A') ≠ 0 := by rw [hla]; exact g.ne
  have hd := g'.desc g f hf
  have hΦ' : ∀ x, up E k L (mp E j x) = mp _ f (mp (p := p) _ i (up E k A x)) := fun x => by rw [up_mp, mp_mp, hi]
  simp only [hΦ'] at ht hE
  rw [← hla] at hP ht hE h1 a1 a2 hδ
  obtain ⟨Q, W, q1, q2, q3⟩ := exists_descended_matrix_approximation (mp _ f) (la p _ A') h0 hd (sg _ σ') (sg _ σ) (by rw [hla]; exact ramifiedWittMap_root ..)
    (fun x => by rw [ramifiedWittEquiv_apply, ramifiedWittEquiv_apply, mp_mp, mp_mp]; congr 2; exact RingHom.ext hσ) h c (k * b + 1)
    (cut (fun u w => mp _ i (up E k A (Φ u w))) h) (Matrix.of P₁) (Matrix.of P₂) P P' U sl (fun u => by have := hs u; omega) hP hE a1 a2
  have hw : ∀ x, mp _ f (la p (expand ℤ k E) A') ^ (2 * c + k * b + 2) ∣ mp _ f x → la p _ A' ^ (c + (k * b + 1) + 1) ∣ x := fun x hx =>
    (pow_dvd_pow _ (by omega)).trans (pow_dvd_of_map_pow_dvd_map _ _ h0 hd _ x hx)
  refine pow_dvd_norm_sub_sum_slope_norms hB (la p _ A') (sg _ σ') _ (ramifiedWittMap_root ..) g'.ne
    (decaying_map_of_dvd ((mp _ i).comp (up E k A)) (by rw [RingHom.comp_apply, ramifiedExtensionMap_root_eq_pow, map_pow, ramifiedWittMap_root]; exact dvd_pow_self _ (by omega)) hΦ)
    h c D (k * b + 1) hD _ Q W sl q1 (fun u hu w => ⟨hw _ (ht u hu w).1, hw _ (ht u hu w).2⟩) q2 (fun u => by have := hs u; omega)
    (fun u w e => hd _ (by simpa using dvd_add (q3 u w) (h1 u w e))) ?_
  rw [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨x, rfl, hx⟩ := hA δ (Finset.mem_insert_self _ _)
  have e1 := dvd_det_sub_det_of_dvd_entries (mp _ f (la p _ A')) (Y := (mp _ f).mapMatrix (W.submatrix (Fin.castLE hD) (Fin.castLE hD)))
    (X := U.submatrix (Fin.castLE hD) (Fin.castLE hD)) fun u w => q3 _ _
  rw [← RingHom.map_det, hδ, ← ramifiedWittMap_teichmuller, ← sub_sub, dvd_sub_left (Dvd.intro _ rfl), ← map_sub] at e1
  obtain ⟨z, hz⟩ := hd _ e1
  rw [sub_eq_iff_eq_add'.1 hz]
  exact g'.unit (hx hδ0) z
end PadicSections.G.FunctionFieldLanglands.DworkTheory
