import Mathlib
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.HidaVanishing

theorem exists_const {B Zr L : Type} [CommRing B] [Nontrivial B] [CommRing Zr] [IsDomain Zr] [Algebra B Zr] [CommRing L]
    (e : Zr) (he : e ≠ 0) (hi : IsIntegral B e) :
    ∃ c : B, c ≠ 0 ∧ ∀ z : Zr →+* L, z e = 0 → z (algebraMap B Zr c) = 0 := by
  classical
  have hex : ∃ d, ∃ f : B[X], f ≠ 0 ∧ f.natDegree = d ∧ aeval e f = 0 := by
    obtain ⟨f, hm, hf⟩ := hi
    exact ⟨_, f, hm.ne_zero, rfl, hf⟩
  obtain ⟨f, hf0, hfd, hfe⟩ := Nat.find_spec hex
  refine ⟨f.coeff 0, ?_, ?_⟩
  · intro hc
    have hX : X * divX f = f := by simpa [hc] using X_mul_divX_add f
    have hd0 : divX f ≠ 0 := by
      intro h; rw [h, mul_zero] at hX; exact hf0 hX.symm
    have hde : aeval e (divX f) = 0 := by
      have := congrArg (aeval e) hX
      rw [map_mul, aeval_X, hfe] at this
      exact (mul_eq_zero.mp this).resolve_left he
    have hlt : (divX f).natDegree < Nat.find hex := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hfd]
      have hpos : 0 < f.natDegree := by
        by_contra hz
        have h0 : f.natDegree = 0 := by omega
        have : divX f = 0 := by
          rw [divX_eq_zero_iff]; exact eq_C_of_natDegree_eq_zero h0
        exact hd0 this
      omega
    exact Nat.find_min hex hlt ⟨divX f, hd0, rfl, hde⟩
  · intro z hz
    have h1 : z (aeval e f) = 0 := by rw [hfe, map_zero]
    rw [aeval_def, hom_eval₂, hz, eval₂_at_zero] at h1
    simpa using h1

theorem dvd_pow_of_roots {L : Type} [Field L] [IsAlgClosed L] (f g : L[X]) (hf : f.Monic)
    (hg : ∀ r, f.IsRoot r → g.eval r = 0) : f ∣ g ^ f.natDegree := by
  classical
  have hcard : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have key : (f.roots.map fun a => X - C a).prod ∣ g ^ Multiset.card f.roots := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const']
    apply Multiset.prod_dvd_prod_of_dvd
    intro r hr
    rw [dvd_iff_isRoot]
    exact hg r ((mem_roots hf.ne_zero).mp hr)
  rwa [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcard, hcard] at key


theorem core {B Zr L : Type} [CommRing B] [IsDomain B] [CommRing Zr] [IsDomain Zr] [Algebra B Zr]
    [Module.Finite B Zr] [Field L] [IsAlgClosed L]
    (t : Zr) (P Q : B[X]) (hP : P.Monic) (Good : (B →+* L) → Prop)
    (hden : ∀ g : B, g ≠ 0 → ∃ x', Good x' ∧ x' g ≠ 0) (h : B) (hh : h ≠ 0)
    (hroot : ∀ x', Good x' → x' h ≠ 0 → ∀ r, (P.map x').IsRoot r →
      (Q.map x').eval r = 0 ∨ ∃ z : Zr →+* L, z.comp (algebraMap B Zr) = x' ∧ z t = r)
    (x0 : B →+* L) (r0 : L) (h0 : (P.map x0).eval r0 = 0) (hQ0 : (Q.map x0).eval r0 ≠ 0) :
    aeval t P = 0 := by
  classical
  by_contra he
  obtain ⟨c, hc0, hc⟩ := exists_const (L := L) (aeval t P) he (Algebra.IsIntegral.isIntegral (R := B) _)
  have hR : Q ^ P.natDegree %ₘ P = 0 := by
    ext i
    rw [coeff_zero]
    by_contra hi
    have hg : (Q ^ P.natDegree %ₘ P).coeff i * c * h ≠ 0 := mul_ne_zero (mul_ne_zero hi hc0) hh
    obtain ⟨x', hx', hxg⟩ := hden _ hg
    rw [map_mul, map_mul] at hxg
    have hxR : x' ((Q ^ P.natDegree %ₘ P).coeff i) ≠ 0 := fun e => hxg (by rw [e]; ring)
    have hxc : x' c ≠ 0 := fun e => hxg (by rw [e]; ring)
    have hxh : x' h ≠ 0 := fun e => hxg (by rw [e]; ring)
    have hall : ∀ r, (P.map x').IsRoot r → (Q.map x').eval r = 0 := by
      intro r hr
      rcases hroot x' hx' hxh r hr with h1 | ⟨z, hz, hzt⟩
      · exact h1
      · exfalso
        apply hxc
        have hz0 : z (aeval t P) = 0 := by
          rw [aeval_def, hom_eval₂, hzt, hz, ← eval_map]
          exact hr
        have := hc z hz0
        rw [← hz, RingHom.comp_apply]
        exact this
    have hdvd := dvd_pow_of_roots (P.map x') (Q.map x') (hP.map x') hall
    rw [hP.natDegree_map] at hdvd
    have hm : (Q ^ P.natDegree %ₘ P).map x' = 0 := by
      rw [map_modByMonic x' hP, Polynomial.map_pow]
      exact (modByMonic_eq_zero_iff_dvd (hP.map x')).mpr hdvd
    apply hxR
    have := congrArg (fun p => p.coeff i) hm
    simpa [coeff_map] using this
  obtain ⟨G, hG⟩ := (modByMonic_eq_zero_iff_dvd hP).mp hR
  have := congrArg (fun p => (p.map x0).eval r0) hG
  simp only [Polynomial.map_pow, Polynomial.map_mul, eval_pow, eval_mul, h0, zero_mul] at this
  exact hQ0 (pow_eq_zero_iff'.mp this).1

end ArtinGaloisProofs.HidaVanishing
