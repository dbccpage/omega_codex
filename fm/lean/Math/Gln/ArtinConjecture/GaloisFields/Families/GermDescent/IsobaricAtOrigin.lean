import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.SolubleCompositum
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.FrobeniusPolynomial
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main

set_option autoImplicit false

open Polynomial Filter ArtinGalois.Fam ArtinGalois.BImp
open scoped NumberField Classical

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem cc_j (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (F : Germ U.Gr.D U.c) :
    MvPowerSeries.constantCoeff (V.j F) = IntermediateField.inclusion U.hcS (MvPowerSeries.constantCoeff F) := by
  have hL := V.hLocal
  have hnu : ¬ IsUnit (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  have h0 : MvPowerSeries.constantCoeff (V.j (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F))) = 0 := by
    by_contra hne
    exact hnu (isUnit_of_map_unit V.j _ (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne)))
  have e : V.j F = V.j (MvPowerSeries.C (MvPowerSeries.constantCoeff F)) +
      V.j (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) := by
    rw [← map_add, add_sub_cancel]
  rw [e, map_add, h0, add_zero, V.scal, MvPowerSeries.constantCoeff_C]

theorem reflect_multiset {R' : Type} [CommRing R'] : ∀ m : Multiset R',
    reflect (Multiset.card m) ((m.map fun z => 1 - C z * X).prod) = (m.map fun z => X - C z).prod := by
  intro m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h1 : (1 - C a * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le a 1))
    have h2 : ((m.map fun z => 1 - C z * X).prod).natDegree ≤ Multiset.card m := by
      refine (natDegree_multiset_prod_le _).trans ?_
      rw [Multiset.map_map]
      refine (Multiset.sum_map_le_sum_map _ (fun _ => 1) fun z _ => ?_).trans (by simp)
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le z 1))
    have e := reflect_mul _ _ h1 h2
    rw [Nat.add_comm 1 (Multiset.card m)] at e
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, e, reflect_one_sub, ih, Multiset.map_cons,
      Multiset.prod_cons]

set_option maxHeartbeats 800000 in
theorem isobaric_sum_above_origin (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (h : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (h' : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K)
    (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c)
    (x1 : T.A →+* DworkFamily.St.Ql U.B.p) (g1 : T.A →+* Germ U.Gr.D U.c)
    (hpt : ∃ φ1 χ, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 ∧ Arith.IsOrigin χ ∧ T.IsPt χ x1 φ1)
    (hg1 : ToGerm (D := U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') x1 g1)
    (hc : ∀ (χ : Arith (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h')) (x : T.A →+* DworkFamily.St.Ql U.B.p), χ.IsOrigin →
        EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A)) →
        ∃ S : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F), S.rank = U.Gr.D.N ∧
          ∀ w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F), (U.B.p : 𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) ∉ w.asIdeal →
            ∃ a, S.HasIsobaricSatakeParameters w a ∧ (T.H fun _ => w).map x = hp U.B a) :
    IsobaricPointsOn U V K0 h h' T g1 := by
  intro y hy
  have hyx : y.comp (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A) =
      x1.comp (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A) := by
    ext s
    rw [RingHom.congr_fun hy s]
    show algebraMap U.S.E (DworkFamily.St.Ql U.B.p) (MvPowerSeries.constantCoeff (V.j (g1 (algebraMap _ T.A s)))) = _
    rw [cc_j, RingHom.comp_apply, ← hg1.2.2.2]
    rfl
  have hWeightRingProperties : WeightRingProperties := ArtinGalois.Fam.weightRingImplication_holds coefficientRingProperties_holds
  obtain ⟨φ1, χ, -, hχ, hpt⟩ := hpt
  obtain ⟨g, hg, -⟩ := ((hWeightRingProperties U.B (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c).2.2.1 χ).1
  have hμ : IsOfFinOrder χ.μ := by rw [hχ.1]; exact IsOfFinOrder.one
  have hx1 : x1.comp (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A) = g := by
    ext x
    obtain ⟨l, hl, hiff⟩ := (hWeightRingProperties U.B (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c).2.1
    obtain ⟨s, rfl⟩ := hl x
    have hlim : IsLimS _ U.c s (l s) := (hiff s (l s)).2 rfl
    rw [RingHom.comp_apply, ← T.compat s _ hlim]
    exact ArtinGaloisProofs.AnchorFamilyExistence.limit_levelwiseAlgebraMap hWeightRingProperties hμ hpt.1.2 hg hlim
  obtain ⟨S, hrank, hS⟩ := hc χ y hχ (by rw [hyx, hx1]; exact hg)
  refine ⟨S, fun P v hPm hpP hv => ?_⟩
  have := hPm
  obtain ⟨a, hSat, hH⟩ := hS v (p_not_mem P v hv U.B.p hpP)
  have hcard : Multiset.card a = U.Gr.D.N := by
    obtain ⟨b, hb, ha⟩ := hSat
    rw [ha, ← hrank, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map]; exact (hb i).1
  have hsph : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := fun i => by
    have hfin := ArtinGaloisProofs.FrobeniusPolynomialPowerRoots.fin_p (K := K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (p := U.B.p) U.B.fp.out.ne_zero
    refine Filter.mem_of_superset hfin.compl_mem_cofinite fun w hw => ?_
    obtain ⟨a', ⟨b', hb', -⟩, -⟩ := hS w hw
    exact ⟨b' i, hb' i⟩
  refine ⟨a, ?_, ?_⟩
  · obtain ⟨b, hb, ha⟩ := hSat
    exact ⟨b, fun i => ⟨(S.f i).φ, ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical (S.f i).cusp (hsph i), (S.f i).cusp.ne, hb i⟩, ha⟩
  · have h1 : ∃ w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F), w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) :=
      ⟨v, hv⟩
    have hch : h1.choose = v := IsDedekindDomain.HeightOneSpectrum.ext (h1.choose_spec.trans hv.symm)
    have eH1 : H1 U K0 h h' T P = reflect U.Gr.D.N (T.H fun _ => h1.choose) := dif_pos h1
    rw [eH1, hch, ← reflect_map, hH, hp, ← hcard, ← U.Δ.base.2.2.1]
    have e2 := reflect_multiset (a.map fun z => U.B.iC.symm z)
    rw [Multiset.card_map, Multiset.map_map] at e2
    rw [Multiset.map_map] at e2
    convert e2 using 1
    · rfl
    · rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp

end ArtinGaloisProofs.ReflectedHeckePolynomial
