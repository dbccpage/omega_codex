import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.HeckeRoots
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.ReflectionPolynomial
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameterAlgebra
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt IsFrob)
open ArtinGalois.Fam ArtinGaloisProofs.F13_zero
open LocalCorrespondence (lf)
variable {B : Base} {D : Datum B}

theorem qN_eq_absNorm₂ {K : Fld} [NumberField K] {w : RamanujanSelberg.Pl K} {P : Ideal Zb} (h : P.under (𝓞 K) = w.asIdeal) :
    DworkFamily.St.qN K P = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, ← h]
  rfl

theorem frob_refl (A : F0 D) {n : ℕ} {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} {P : Ideal Zb} (hP : P.IsMaximal)
    (hPw : P.under (𝓞 D.K) = w.asIdeal) (hPq : P.under (𝓞 D.F) = (D.q i n).asIdeal)
    (hn : ∀ (i : Fin D.r) (P : Ideal Zb) (f : AbsGaloisRat), Lies P (D.q i n) → IsFrob D.F P f → A.ω f = -1) :
    ∃ f, IsFrob D.K P f ∧ A.ω f⁻¹ = -1 := by
  haveI := hP
  obtain ⟨f, hf⟩ := WeilDeligneTheory.ex_frob D.F P
  have hD := D.q_splitsCompletely i n P hP hPq
  have e := (deg_one D.hFK P hPw hPq hD).1
  have hK : f ∈ Gal D.K := hD ⟨CharactersWithLocalConditions.frob_Dec hf, hf.1⟩
  have hf' : IsFrob D.K P f := ⟨hK, fun x => by
    rw [qN_eq_absNorm₂ hPw, e, ← qN_eq_absNorm₂ hPq]
    exact hf.2 x⟩
  exact ⟨f, hf', by rw [ArtinGaloisProofs.F8E_8a.ω_inv A hf.1]; exact hn i P f ⟨hP, hPq⟩ hf⟩

theorem block_of_frobenius_omega_eq_neg_one (hI : AutomorphicInputs) (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} {φ : RamanujanSelberg.G D.K D.N → ℂ} (χ : Arith D)
    (hη : IsOfFinOrder η) (h : A.IsPi η φ) (hδ : χ.δ = 1) {n : ℕ}
    (hn : ∀ (i : Fin D.r) (P : Ideal Zb) (f : AbsGaloisRat), Lies P (D.q i n) → IsFrob D.F P f → A.ω f = -1)
    (i : Fin D.r) (w : RamanujanSelberg.Pl D.K) (hw : PlaceLiesAbove w (D.q i n)) : Blk χ i n w φ := by
  intro a ε r hL V V' hV hpq hd
  obtain ⟨P, hP, hPw⟩ := lies_ex w
  haveI := hP
  have hPq := under_eq_of_over D.hFK hw P hP hPw
  have hD := D.q_splitsCompletely i n P hP hPq
  have hv := (deg_one D.hFK P hPw hPq hD).2.2
  have hpw : (B.p : 𝓞 D.K) ∉ w.asIdeal := by
    intro hmem
    refine D.qS i n (D.hS0 _ ?_)
    have hP' : ((B.p : ℕ) : Zb) ∈ P := by
      rw [← hPw, Ideal.mem_comap, map_natCast] at hmem
      exact hmem
    rw [← hPq, Ideal.mem_comap, map_natCast]
    exact hP'
  obtain ⟨-, am, ha⟩ : ArtinGalois.Aut.Sph φ ∧ UnrAt w φ := by
    obtain ⟨hs, ψ, hψ, hψ0, am, ham⟩ := h.2.2.2 w hpw
    exact ⟨hs, am, ψ, hψ, hψ0, ham⟩
  obtain ⟨f, hf, hω⟩ := frob_refl A hP hPw hPq hn
  have hg : f⁻¹ ∈ Gal D.K := inv_mem hf.1
  obtain ⟨v, hv1, hv2, hv3⟩ := roots_refl A hη hg hω
  have polarization_condition := satAll hI A h hpw ⟨hP, hPw⟩ hf ha
  obtain ⟨uV, rV⟩ := (par hI.smo A h hL w).2 V am hV ha
  obtain ⟨-, g0, -, -, hg0⟩ := frob_lift (K := D.K) ⟨hP, hPw⟩ hf
  have hroots : am = (Finset.univ : Finset (Fin D.N)).val.map (fun j => B.iC (v j)) := by
    set M := (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val with hM
    have e1 : M.charpoly.roots = (Finset.univ : Finset (Fin D.N)).val.map v := roots_eq M v hv3
    have hp1 : hp B am = M.charpolyRev := polarization_condition
    have e3 : am.map B.iC.symm = M.charpoly.roots := by
      have e4 : ((am.map B.iC.symm).map fun z => X - C z).prod = M.charpoly := by
        have hr : (((am.map B.iC.symm).map fun z => X - C z).prod).reverse = M.charpoly.reverse := by
          rw [reverse_prod, Matrix.reverse_charpoly, ← hp1, hp, Multiset.map_map]
          rfl
        have hd' : (((am.map B.iC.symm).map fun z => X - C z).prod).natDegree = M.charpoly.natDegree := by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Matrix.charpoly_natDegree_eq_dim,
            Fintype.card_fin, ← rV g0 hg0, ← (IsAlgClosed.splits (V.ρ g0).charpoly).natDegree_eq_card_roots,
            Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        rw [Polynomial.reverse, Polynomial.reverse, hd'] at hr
        ext k
        have := congrArg (fun q => Polynomial.coeff q (Polynomial.revAt M.charpoly.natDegree k)) hr
        simp only [coeff_reflect, Polynomial.revAt_invol] at this
        exact this
      rw [← e4, Polynomial.roots_multiset_prod_X_sub_C]
    have e5 := congrArg (Multiset.map B.iC) e3
    rw [e1, Multiset.map_map, Multiset.map_map] at e5
    simpa [Function.comp_def] using e5
  obtain ⟨U0, hU0, -⟩ := unr_toral uV hg0
  have key : ∃ (W : Fin D.N → LocalCorrespondence.WD (lf w) 1) (d : Fin D.N → Ql B.p), V'.Unr ∧ LocalCorrespondence.WD.IsSum W 0 V' ∧
      (∀ j, j.val < B.b + 1 → ‖d j - 1‖ < 1) ∧ (∀ j, B.b + 1 ≤ j.val → ‖d j + 1‖ < 1) ∧
      (Finset.univ : Finset (Fin D.N)).val.map (fun j => cval (W j) g0) = (Finset.univ : Finset (Fin D.N)).val.map (fun j => B.iC (d j)) := by
    by_cases ho : PlaceLiesAbove w (D.qt i n)
    · obtain rfl := hpq ho
      exact ⟨U0, v, uV, hU0, hv1, hv2, by rw [← sum_roots hU0, rV g0 hg0, hroots]⟩
    · have hdu := hd ho
      refine ⟨fun j => inverseCharacter₅ (U0 j), fun j => (v j)⁻¹, dual_unr uV hdu, sum_dual uV.1 hU0 hdu,
        fun j hj => near_inv (hv1 j hj), fun j hj => ?_, ?_⟩
      · have := near_inv (x := -(v j)) (by rw [show -v j - 1 = -(v j + 1) by ring, norm_neg]; exact hv2 j hj)
        rwa [show (-v j)⁻¹ - 1 = -((v j)⁻¹ + 1) by rw [inv_neg]; ring, norm_neg] at this
      · have e := rV g0 hg0
        rw [sum_roots hU0, hroots] at e
        have e' := congrArg (Multiset.map fun z : ℂ => z⁻¹) e
        rw [Multiset.map_map, Multiset.map_map] at e'
        simp only [cval_inverseCharacter, map_inv₀]
        exact e'
  obtain ⟨W, d, uV', hW, hd1, hd2, hm⟩ := key
  obtain ⟨p, hpm⟩ := exists_perm hm
  have hWu := sum_unr uV' hW
  refine ⟨fun j => W (p j), sum_perm hW p, fun e he j => ?_⟩
  have hy : Valued.v (e.f (D.unif i n)) = WithZero.exp (-1 : ℤ) := (hv e he _).trans (D.hunif i n)
  have hval : ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = e.f (D.unif i n) → ChV (D := D) a (W (p j)) x z →
      B.iC.symm z = d j := by
    intro x z hx hz
    obtain ⟨g, hg'⟩ := (hL.1 (lf w)).1 x
    have dg : LocalCorrespondence.LF.deg g = -1 := deg_of_val hL.1 (by rw [hg']; exact hx) hy
    have hz0 : z = B.iC (d j) := (hz g hg').symm.trans ((cval_eq_of_deg_eq (hWu (p j)) (dg.trans hg0.symm)).trans (hpm j))
    rw [hz0, RingEquiv.symm_apply_apply]
  refine ⟨fun hj => ⟨hWu (p j), fun x z hx hz => ?_⟩, fun hj => ⟨?_, fun x z hx hz => ?_⟩⟩
  · rw [hval x z hx hz]; exact hd1 j hj
  · intro u y t hu1 _ _ g hg'
    have dg : LocalCorrespondence.LF.deg g = 0 := deg_of_val hL.1 (by rw [hg']) (hu1.trans WithZero.exp_zero.symm)
    rw [rho_one (hWu (p j)) dg]
    simp [Arith.dl, hδ]
  · rw [hval x z hx hz]; exact hd2 j hj

end ArtinGaloisProofs.UnramifiedParameterAlgebra
