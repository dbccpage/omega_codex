import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.PolynomialIdentity
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.InductionReindex
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.WeilFrobenius
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.GaloisImage
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.RankOneIsomorphism
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.InductionPolynomialRoots
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem prod_sum_lin {k : ℕ} (N : Fin k → Multiset ℂ) (s : Finset (Fin k)) :
    ((∑ j ∈ s, N j).map lin).prod = ∏ j ∈ s, ((N j).map lin).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]

theorem reverse_map_ringEquiv {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : (Ql p)[X]) :
    (q.map ι.toRingHom).reverse = (q.reverse).map ι.toRingHom := by
  simp only [reverse, natDegree_map_eq_of_injective (RingHom.injective ι.toRingHom), reflect_map]

set_option maxHeartbeats 800000 in
theorem main (hLI : ArtinGalois.Fam.InductionLocalCompatibility.LocInd) : ArtinGalois.Fam.HeckeWeakInduction.HeckeCharWeakInduction := by
  intro _ ins hWeightRingProperties h0 hdesc hform B D A η φ hOK hS0 hη hD hE hnf χ h hB
  have hAri := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hη
  have hMid := ArtinGaloisProofs.DescentMatchAlmostAll.mid A
  have hCu : IsAlmostSphericalCuspForm χ := ⟨h, hB.1⟩
  have hpar : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl ↥(D.K ⊔ A.M)) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
      (B.p : 𝓞 ↥(D.K ⊔ A.M)) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i →
        RegularReciprocity.St.IsWeilDeligneAwayFromP B.iC (A.psiEta η) i V 0 := by
    intro ar ε r hr w V i hw hV hi
    obtain ⟨σ, hσ, hiso⟩ := hV
    have h1 := (hB.2.2.2 ar ε r hr w σ i hσ hi).1 hw
    obtain ⟨Φ, t, u, X, hΦ, ht1, ht2, ht3, -⟩ := id h1
    exact ArtinGaloisProofs.RankOneHeckeRestriction.isWeilDeligne_of_rank_one Φ hΦ t ht1 ht2 ht3
      (fun w g hg => by rw [ArtinGaloisProofs.RankOneHeckeRestriction.iso1 hiso w]; exact ArtinGaloisProofs.RankOneHeckeRestriction.entry_eq_of_isWeilDeligneAwayFromP h1 w g hg)
  unfold IsWeakAutomorphicInduction₃
  filter_upwards [hE, ArtinGaloisProofs.DescentMatchAlmostAll.off_p B D.K] with v hEv hpv
  intro b fd a hb ha
  obtain ⟨ar, ε, r, hr⟩ := ins.llc.2.2.1
  obtain ⟨ι, _, wv, e, P, Vi, hov, hP, hind, hVu, i0, hi0, hch⟩ :=
    hLI ins B D A η hAri D.K hMid (D.K ⊔ A.M) le_sup_left rfl χ hCu hpar v hpv ar ε r hr
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 := (ins.llc.2.1.1 (lf v)).2.2
  obtain ⟨g, hg⟩ := ((ArtinGalois.Fam.LocalInductionOfCharacter.wGal_holds D.K v).2 i0 hi0).1 Φ
  have hgi := ArtinGaloisProofs.UnramifiedSplitting.img_inv' hg
  have hdeg1 : LocalCorrespondence.LF.deg Φ⁻¹ = 1 := by
    show -LocalCorrespondence.LF.deg Φ = 1
    rw [hΦ]; rfl
  have hfrob := ArtinGaloisProofs.UnramifiedSplitting.img_frob hi0 hdeg1 hgi
  have hlies : Lies (ArtinGaloisProofs.F10_two.prime i0) v := ⟨ArtinGaloisProofs.UnramifiedSplitting.prime_max hi0, ArtinGaloisProofs.F10_two.prime_under i0 hi0⟩
  have polarization_condition := hEv _ _ a hlies hfrob ha
  rw [inv_inv] at polarization_condition
  have hchΦ := hch Φ g hΦ hg
  have key1 : (Vi.ρ Φ).charpolyRev = (a.map lin).prod := by
    rw [← Matrix.reverse_charpoly, hchΦ, reverse_map_ringEquiv, Matrix.reverse_charpoly]
    have e1 : (↑(ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g) : Matrix (Fin B.p) (Fin B.p) (Ql B.p)).charpolyRev =
      A.Pol η g := rfl
    rw [e1, ← polarization_condition, hp, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp [lin]
  have hWD := ArtinGalois.EL.weilRepThirdReduction_holds ins.llc (ArtinGalois.EL.weilRepFirstReduction_holds ins.llc)
  obtain ⟨σ⟩ : Nonempty (Fin (Fintype.card ι) ≃ ι) := ⟨(Fintype.equivFin ι).symm⟩
  have hind' := isInd_equiv hind σ
  have hΨ : ∀ j, ∃ Ψ : (lf (wv (σ j)).1).W, LocalCorrespondence.LF.deg Ψ = -1 := fun j => (ins.llc.2.1.1 _).2.2
  choose Ψ hΨ using hΨ
  have hLs := fun s => (hWD (lf v) _ B.p (fun j => lf (wv (σ j)).1) (fun j => e (σ j)) 1 (fun j => P (σ j)) Vi
    hind').2.2 Φ Ψ s hΦ hΨ
  have hov' : ∀ j, PlaceLiesAbove (wv (σ j)).1 v := fun j => (ArtinGaloisProofs.UnramifiedSplitting.over_iff₂ le_sup_left _ _).2 (wv (σ j)).2
  have hsmo : ∀ j, (P (σ j)).Unr ∧ b (wv (σ j)).1 = {(P (σ j)).ρ (Ψ j) 0 0} := by
    intro j
    have hsat : RamanujanSelberg.Sat (wv (σ j)).1 χ (b (wv (σ j)).1) := (hb (wv (σ j)).1 (hov' j)).2
    have hSat : SatAt (wv (σ j)).1 χ (b (wv (σ j)).1) :=
      ⟨χ, Submodule.subset_span ⟨hB.1, h, Filter.Eventually.of_forall fun _ _ h => h⟩, h.ne, hsat⟩
    have hs1 := (@ins.smo (D.K ⊔ A.M) hnf 1 χ one_pos hCu).1 ar ε r hr (wv (σ j)).1
    have hs2 := hs1.2.2 (P (σ j)) (b (wv (σ j)).1) (hP (σ j))
    have hs3 := hs2.1 hSat
    refine ⟨hs3.1, ?_⟩
    have hr3 := hs3.2 (Ψ j) (hΨ j)
    rw [roots_charpoly_one] at hr3
    exact hr3.symm
  have hfd : ∀ j, (lf (wv (σ j)).1).q = (lf v).q ^ fd (wv (σ j)).1 := fun j => (hb (wv (σ j)).1 (hov' j)).1.2
  have hq1 : 1 < (lf v).q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hfpos : ∀ j, 0 < fd (wv (σ j)).1 := by
    intro j
    rcases Nat.eq_zero_or_pos (fd (wv (σ j)).1) with h0 | h0
    · have h1 : 1 < (lf (wv (σ j)).1).q := NumberField.HeightOneSpectrum.one_lt_absNorm (wv (σ j)).1
      have e1 := hfd j
      rw [h0, pow_zero] at e1
      omega
    · exact h0
  have key2 : (Vi.ρ Φ).charpolyRev = ∏ j, (1 - C ((P (σ j)).ρ (Ψ j) 0 0) * X ^ fd (wv (σ j)).1) := by
    apply eq_of_pow hq1
    intro m
    have e0 := eval_charpolyRev (Vi.ρ Φ) (((lf v).q : ℂ) ^ m)
    refine e0.trans ?_
    have e2 := hLs (-(m : ℂ))
    rw [linv_eq_det_of_unramified hVu, neg_neg, Complex.cpow_natCast] at e2
    refine e2.trans ?_
    rw [eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    refine (linv_eq_det_of_unramified (hsmo j).1 (Ψ j) (-(m : ℂ))).trans ?_
    refine (det_one_sub _).trans ?_
    simp only [neg_neg, Complex.cpow_natCast, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    have hqc : ((lf (wv (σ j)).1).q : ℂ) = ((lf v).q : ℂ) ^ fd (wv (σ j)).1 :=
      (congrArg (Nat.cast : ℕ → ℂ) (hfd j)).trans (Nat.cast_pow _ _)
    have hqm : ((lf (wv (σ j)).1).q : ℂ) ^ m = (((lf v).q : ℂ) ^ m) ^ fd (wv (σ j)).1 :=
      (congrArg (· ^ m) hqc).trans (by ring)
    linear_combination (-(P (σ j)).ρ (Ψ j) 0 0) * hqm
  have key3 : ∏ j, (1 - C ((P (σ j)).ρ (Ψ j) 0 0) * X ^ fd (wv (σ j)).1) =
      ((∑ j, nthRoots (fd (wv (σ j)).1) ((P (σ j)).ρ (Ψ j) 0 0)).map lin).prod := by
    exact (Finset.prod_congr rfl fun j _ => lin_pow (hfpos j) _).trans (prod_sum_lin _ _).symm
  obtain ⟨Λ, hΛ0, hΛc, hΛ⟩ := charpolyRev_prod (Vi.ρ Φ) (det_rho_ne Vi Φ)
  have hS0 : (0 : ℂ) ∉ ∑ j, nthRoots (fd (wv (σ j)).1) ((P (σ j)).ρ (Ψ j) 0 0) := by
    rw [Multiset.mem_sum]
    rintro ⟨j, -, hj⟩
    exact zero_notMem_nthRoots (hfpos j) (rho_ne_one _ _) hj
  have hSΛ := filter_eq_of_prod hΛ0 ((key3.symm.trans key2.symm).trans hΛ)
  rw [Multiset.filter_eq_self.2 (fun z hz => by rintro rfl; exact hS0 hz)] at hSΛ
  have haΛ : a = Λ := eq_of_prod hΛ0 (by rw [hΛc, Fintype.card_fin]; exact ha.1) (key1.symm.trans hΛ)
  rw [haΛ, ← hSΛ]
  have hset : {w' | PlaceLiesAbove w' v} = Set.range (fun j => ((wv (σ j)) : RamanujanSelberg.Pl ↥(D.K ⊔ A.M))) := by
    ext w'
    constructor
    · intro hw
      have hu := (ArtinGaloisProofs.UnramifiedSplitting.over_iff₂ le_sup_left w' v).1 hw
      obtain ⟨i, hi⟩ := wv.surjective ⟨w', hu⟩
      exact ⟨σ.symm i, by simp [hi]⟩
    · rintro ⟨j, rfl⟩
      exact hov' j
  have hinj : Function.Injective (fun j => ((wv (σ j)) : RamanujanSelberg.Pl ↥(D.K ⊔ A.M))) :=
    fun j j' h => σ.injective (wv.injective (Subtype.ext h))
  symm
  calc (∑ᶠ (w') (_ : PlaceLiesAbove w' v), (b w').bind (nthRoots (fd w')))
      = ∑ᶠ w' ∈ Set.range (fun j => ((wv (σ j)) : RamanujanSelberg.Pl ↥(D.K ⊔ A.M))), (b w').bind (nthRoots (fd w')) := by
        rw [← hset]; rfl
    _ = ∑ᶠ j, (b (wv (σ j)).1).bind (nthRoots (fd (wv (σ j)).1)) := finsum_mem_range hinj
    _ = ∑ j, (b (wv (σ j)).1).bind (nthRoots (fd (wv (σ j)).1)) := finsum_eq_sum_of_fintype _
    _ = ∑ j, nthRoots (fd (wv (σ j)).1) ((P (σ j)).ρ (Ψ j) 0 0) :=
        Finset.sum_congr rfl fun j _ =>
          (congrArg (fun t : Multiset ℂ => t.bind (nthRoots (fd (wv (σ j)).1))) (hsmo j).2).trans
            (Multiset.singleton_bind _ _)

end ArtinGaloisProofs.InductionPolynomialRoots
