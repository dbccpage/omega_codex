import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.RootCriterion
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.CompletedGroupRings
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.HidaVanishing
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinSoluble
open DworkFamily.St (Ql)

theorem eval_sum_le {A K : Type} [CommRing A] [CommRing K] (x : A →+* K) (Q : A[X]) (d : ℕ)
    (hd : Q.natDegree ≤ d) (z : K) :
    (Q.map x).eval z = ∑ i ∈ Finset.range (d + 1), x (Q.coeff i) * z ^ i := by
  rw [eval_eq_sum_range' (n := d + 1)]
  · simp [coeff_map]
  · exact Nat.lt_succ_of_le (natDegree_map_le.trans hd)

theorem tendsto_eval_var {A K : Type} [CommRing A] [NormedField K] (x : A →+* K) (m : ℕ → A[X]) (P : A[X])
    (F : Filter ℕ) (hc : ∀ i, Tendsto (fun n => x ((m n).coeff i)) F (𝓝 (x (P.coeff i))))
    (hd : ∀ᶠ n in F, (m n).natDegree ≤ P.natDegree) (β : ℕ → K) (r : K) (hβ : Tendsto β F (𝓝 r)) :
    Tendsto (fun n => ((m n).map x).eval (β n)) F (𝓝 ((P.map x).eval r)) := by
  rw [eval_sum_le x P P.natDegree le_rfl]
  have h : Tendsto (fun n => ∑ i ∈ Finset.range (P.natDegree + 1), x ((m n).coeff i) * β n ^ i) F
      (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1), x (P.coeff i) * r ^ i)) :=
    tendsto_finsetSum _ fun i _ => (hc i).mul (hβ.pow i)
  refine h.congr' ?_
  filter_upwards [hd] with n hn
  rw [eval_sum_le x (m n) P.natDegree hn]

theorem norm_O' {B : Base} (c : Coef B) (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have h := o.2.2
  exact (Valuation.mem_valuationSubring_iff _ _).1 h

theorem norm_p' (B : Base) : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem pRx : ArtinGalois.Fam.HidaVanishing.PRx := by
  unfold ArtinGalois.Fam.HidaVanishing.PRx
  intro _ hH hL hO hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap s P hS
  have hOapi := hH.2.1
  have hSS := hH.2.2.1
  obtain ⟨hyO, -, hμ, hEv, hLim, -⟩ := hA
  obtain ⟨m0, ⟨eW⟩⟩ := (hSS B D c).1
  have : IsFiniteZpModule B.p (WeightGroup D) := ArtinGaloisProofs.F8_zero.zpFinite eW
  have : PComplete B.p b.c'.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hOapi b.c'
  obtain ⟨f, hf, -⟩ := (hSS B D c).2.2.2.2.2.1 b
  set x : WeightIwasawaAlgebra D b.c' →+* Ql B.p := y.comp Z.bB with hx
  have hxg : ∀ g : WeightGroup D, x (Iwasawa.of b.c'.O g) = (χ.μ g : Ql B.p) := by
    intro g
    have e1 := ArtinGaloisProofs.ClassicalPointsDense.isTo_of hf (g, 1)
    simp only [map_one, Units.val_one, mul_one] at e1
    have e2 := hZ.1 f hf (Iwasawa.of c.O (g, 1))
    have e3 := hEv.2.1 (g, 1)
    simp only [map_one, Units.val_one, mul_one] at e3
    rw [hx, RingHom.comp_apply, ← e1]
    show y (algebraMap Z.Z Z.bar (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z (f _))) = _
    rw [← e2]
    exact e3
  obtain ⟨M, hM, hMe⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  have hopen := ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow eW hM χ.μ hMe
  let U : OpenSubgroup (WeightGroup D) := ArtinGaloisProofs.F8_zero.kerOpenSubgroup χ.μ hopen
  have hU : ∀ g ∈ U, χ.μ g = 1 := fun g hg => hg
  have hxe : x = ArtinGaloisProofs.CharFieldExtFamilyAxis.evU (O := Oof B b.c'.Ep) χ.μ U hU := by
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open (p := B.p) U ?_ ?_ ?_
    · intro g hg; rw [hxg, hU g hg]; rfl
    · intro a; rw [ArtinGaloisProofs.CharFieldExtFamilyAxis.evU_algebraMap]; exact hyO a
    · intro g; rw [hxg, ArtinGaloisProofs.CharFieldExtFamilyAxis.evU_of]
  have hc : ∀ i, Tendsto (fun n => x ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i)) ArtinGalois.Fam.NatHyperfilter₂
      (𝓝 (x (P.coeff i))) := by
    intro i
    rw [hxe]
    exact ArtinGaloisProofs.CharFieldExtFamilyAxis.tendsto_evU_of_isIwasawaUltralimit (norm_p' B) (norm_O' b.c') χ.μ hμ U hU (hS.2.2.1 i)
  obtain ⟨f', hf', hl'⟩ := hLim
  have hβ := hl' s
  have T := tendsto_eval_var x (fun n => minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))) P ArtinGalois.Fam.NatHyperfilter₂ hc
    (by filter_upwards [hS.2.2.2.1] with n hn; rw [hn.1, hn.2]) (fun n => f' n (s n)) _ hβ
  have h0 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x).eval (f' n (s n)) = 0 := by
    filter_upwards [hCap, hf'] with n hn hFn
    obtain ⟨yn, ⟨hyn1, hyn2⟩, -⟩ := hn
    have hfe : f' n = yn.comp (Zn n).bT := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hSS hFn.1 hFn.2 hyn2
    have key : ∀ a : AbstractLevelHeckeAlgebra D c n, ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ a)).map (yn.comp (Zn n).bB)).eval
        (yn ((Zn n).bT a)) = 0 := by
      intro a
      rw [eval_map, ← hom_eval₂]
      show yn (eval₂ ((algebraMap (Zn n).Z (Zn n).bar).comp (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z))
        (algebraMap (Zn n).Z (Zn n).bar ((Zn n).ρ a)) _) = 0
      rw [← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero, map_zero]
    have k2 := key (prT D c n s)
    rw [hyn1] at k2
    rw [hfe]
    exact k2
  exact tendsto_nhds_unique T (tendsto_const_nhds.congr' (h0.mono fun n hn => hn.symm))

end ArtinGaloisProofs.HidaVanishing
