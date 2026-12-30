import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RecognisingDeterminants.Coefficients
namespace ArtinSoluble.G
open Matrix Charts
set_option linter.unusedSectionVars false
variable {σ σ' ι κ R R' R'' K K' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Field K] [Field K']
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open PrincipalMinorRecognition MvPolynomial in
theorem recognise [IsAlgClosed K] [Uncountable K] [CharZero K] {a : Finset ι → K} {b : Finset ι → K'} (ha : a ∅ = 1) (hb : b ∅ = 1)
    (five : 5 ≤ Fintype.card ι) {f : Fin 4 → ι} (hf : Function.Injective f)
    (h1 : ∀ t : ι → K, (∀ i, t (f i) = 0) → ev a t ≠ 0 → ∃ G : Matrix (Fin 4) (Fin 4) K, pminor G = part f (slope a t))
    (h2 : ∀ X : Finset ι, Spec a fun J => b (J ∩ X) * b (J \ X))
    (h3 : ∀ i j, i ≠ j → br b i j ≠ 0) (h4 : disc b (f 0) (f 1) (f 2) ≠ 0) : ∃ G : Matrix ι ι K, pminor G = a := by
  have ne {i j : Fin 4} (h : i ≠ j := by decide) : f i ≠ f j := hf.ne h
  obtain ⟨z, hz⟩ : ∃ z, ∀ i, f i ≠ z := by
    by_contra! h
    simpa using five.trans (Fintype.card_le_of_surjective f h)
  obtain ⟨br0, disc0⟩ : (∀ i j, i ≠ j → br a i j ≠ 0) ∧ disc a (f 0) (f 1) (f 2) ≠ 0 := by
    obtain ⟨A, _, u, v, y, inj, -, e, e'⟩ := (show Spec a b by simpa [hb, Finset.sdiff_eq_inter_compl] using h2 .univ).exists_hom
    have k (x) (h : u x = 0) : v x = 0 := by rw [(map_eq_zero_iff u inj).1 h, map_zero]
    exact ⟨fun i j n => mt (by simpa [br, e, e'] using k (br y i j)) (h3 i j n),
      mt (by simpa [disc, tripleBracket, br, e, e', map_ofNat] using k (disc y (f 0) (f 1) (f 2))) h4⟩
  have ma := multiAffine_der a ∅
  have A1 : constantCoeff (der a ∅) = 1 := (cc_der a ∅).trans ha
  have := hf.nontrivial
  have pd (i) : pderiv i (der a ∅) ≠ 0 := let ⟨j, h⟩ := exists_ne i; ne_of_phi (phi_ne ha h.symm (br0 i j h.symm))
  have D1 : constantCoeff (dis (der a ∅) (f 0) (f 1) (f 2)) ≠ 0 := by rwa [constantCoeff_discriminant ha ne ne ne]
  have sq := isSquare_of_lines (w := f 3) (Z := {f 0, f 1, f 2}) (A1.trans_ne one_ne_zero) D1 (by simp [hf.eq_iff])
    (fun y hy => ma.pderiv_discriminant_eq_zero (by simpa using hy))
    (even_of_spec (u := f 3) (v := z) (fun A => dis A (f 0) (f 1) (f 2)) (fun _ _ => map_discriminant₂ ..) (h2 _) hb h3 (hz 3)
      (by simp [hf.eq_iff]) (by simp [(hz _).symm]) (ma.degreeOf_discriminant_le_four _ _ _) h4 (discriminant_split hb ne ne ne))
    fun t t3 ht h0 => by
      rw [eval_der_empty] at h0
      obtain ⟨G, hG⟩ := h1 t (fun i => by fin_cases i; exacts [ht _ (by simp), ht _ (by simp), ht _ (by simp), t3]) h0
      exact isSquare_line hf t3 h0 hG
  obtain ⟨P, Q, e, hP, hQ⟩ := ma.exists_factor (ne_zero_of_map D1) sq
  have ent {P} (d : P ∣ phi (der a ∅) (f 0) (f 1)) (h : degreeOf (f 2) P ≤ 1) : Entry (f 0) (f 1) P := by
    have p0 := phi_ne ha ne (br0 (f 0) (f 1) ne)
    have l := pderiv_eq_zero_of_dvd d p0 (ma.phi_left _ _)
    have r := pderiv_eq_zero_of_dvd d p0 (ma.phi_right _ _)
    obtain ⟨k, hk⟩ := even_of_spec (u := f 2) (v := f 3) (fun A => phi A (f 0) (f 1)) (fun _ _ => map_phi ..)
      (h2 {f 0, f 1}) hb h3 ne (by simp [hf.eq_iff]) (by simp [hf.eq_iff]) (ma.deg_phi _ _)
      (neg_ne_zero.2 (h3 (f 0) (f 1) ne)) (phi_split hb ne) P d
    refine ⟨fun y => ?_, l, r⟩
    by_cases hy : y = f 0 ∨ y = f 1
    · rcases hy with rfl | rfl <;> simp [deg_zero l, deg_zero r]
    · rwa [hk y (by simpa using hy), ← hk (f 2) (by simp [hf.eq_iff])]
  have pr := ma.prime (mt pderiv_eq_zero_of_degreeOf_eq_zero (pd z)) fun i j n _ _ => phi_ne ha n (br0 i j n)
  have := (Ideal.span_singleton_prime pr.ne_zero).2 pr
  have H : Hyper (der a ∅) (algebraMap _ (Ideal.span {der a ∅}).ResidueField) :=
    ⟨ma, pd, fun _ => Ideal.algebraMap_residueField_eq_zero.trans Ideal.mem_span_singleton⟩
  obtain ⟨T⟩ := exists_adj (i := f 0) (j := f 1) H ne (indep h2 hb h3 ne) e (ent ⟨Q, e⟩ hP) (ent (Dvd.intro_left P e.symm) hQ)
  obtain ⟨G, hG⟩ := T.exists_dvd H A1 z
  exact ⟨G, principalMinor_eq_of_dvd_det ha pd hG⟩

end ArtinSoluble.G
