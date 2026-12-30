import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.ValueAtForm
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
set_option autoImplicit false
open Filter Polynomial NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql Zb AbsGaloisRat IsFrob)
set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}

theorem p_notMem {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) : (B.p : 𝓞 D.K) ∉ w.asIdeal := by
  intro hp
  obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  haveI := hP
  have hPp : (B.p : Zb) ∈ P := by
    have : (B.p : 𝓞 D.K) ∈ P.under (𝓞 D.K) := e ▸ hp
    simpa [Ideal.under] using this
  have hm : (B.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := by simpa [Ideal.under] using hPp
  refine hw ⟨⟨P.under (𝓞 D.F), inferInstance, fun h => ?_⟩, D.hS0 _ hm, P, hP, e, rfl⟩
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hm
  exact B.fp.out.ne_zero hm

theorem esymm_eq {a a' : Multiset ℂ} (h : hp B a = hp B a') (i : ℕ) : a.esymm i = a'.esymm i := by
  have e : ∀ b : Multiset ℂ, (hp B b).coeff i = (-1) ^ i * B.iC.symm (b.esymm i) := fun b => by
    have hmap : b.map (fun z => 1 - C (B.iC.symm z) * X) = (b.map B.iC.symm).map (fun z => 1 - C z * X) := by
      rw [Multiset.map_map]; rfl
    rw [hp, hmap, ArtinGaloisProofs.F8E_7c.coeff_prod_one_sub]
    congr 1
    exact ArtinGaloisProofs.F8E_7c.esymm_map_hom (B.iC.symm : ℂ →+* Ql B.p) b i
  have h1 := congrArg (fun P : (Ql B.p)[X] => P.coeff i) h
  simp only [e] at h1
  exact B.iC.symm.injective (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1)

theorem sat_eq [CanP] (hins : AutomorphicInputs) (A : F0 D) {φ0 φ : RamanujanSelberg.G D.K D.N → ℂ} (h0 : A.IsPi 1 φ0) (h1 : A.IsPi 1 φ)
    {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w) {a a' : Multiset ℂ} (ha : SatAt w φ0 a) (ha' : SatAt w φ a') (i : ℕ) :
    a.esymm i = a'.esymm i := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  obtain ⟨f, hf⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := D.K) P hP.1
  have e1 := ArtinGalois.Fam.TwistedFormsAreAnchors.satAll_holds B D A 1 φ0 hins h0 w P f a (p_notMem hw) hP hf ha
  have e2 := ArtinGalois.Fam.TwistedFormsAreAnchors.satAll_holds B D A 1 φ hins h1 w P f a' (p_notMem hw) hP hf ha'
  exact esymm_eq (e1.trans e2.symm) i

theorem evaluation_eq_of_isPi_of_isPi [CanP] (hS : WeightRingProperties) (hins : AutomorphicInputs) (A : F0 D) {n : ℕ} {χ : Arith D} {φ0 φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hφ0 : IsForm n χ φ0) (hφ : IsForm n χ φ) (h0 : A.IsPi 1 φ0) (h1 : A.IsPi 1 φ)
    {f g : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hf : EvF n χ φ0 f) (hg : EvF n χ φ g) : f = g := by
  have hs := (((hS B D c).2.2.1 χ).2 n hφ.2.1).1.unique hf.1 hg.1
  have hT : ∀ j : PlaceOutsideLevel D n × Fin D.N, f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl j))) =
      g (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl j))) := by
    rintro ⟨w, j⟩
    obtain ⟨_, ψ, hψ1, hψ2, a, ha⟩ := hφ0.2.2.2.1 w.1 w.2
    obtain ⟨_, ψ', hψ1', hψ2', a', ha'⟩ := hφ.2.2.2.1 w.1 w.2
    have hTe : T D c n w (j.val + 1) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) := by
      rw [T, dif_pos ⟨Nat.succ_pos _, j.2⟩]
      congr
    have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w.1 := fun ⟨v, hv, hov⟩ => w.2 ⟨v, Or.inl hv, hov⟩
    rw [← hTe, hf.2 w _ a (Nat.succ_pos _) j.2 ⟨ψ, hψ1, hψ2, ha⟩, hg.2 w _ a' (Nat.succ_pos _) j.2 ⟨ψ', hψ1', hψ2', ha'⟩,
      sat_eq hins A h0 h1 hw ⟨ψ, hψ1, hψ2, ha⟩ ⟨ψ', hψ1', hψ2', ha'⟩]
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => ?_) fun x => ?_)
  · exact RingHom.congr_fun hs s
  · rcases x with j | w
    · exact hT j
    · have h1 : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
        rw [AbstractLevelHeckeAlgebra.mk, AbstractLevelHeckeAlgebra.mk]
        refine (map_mul _ _ _).symm.trans ((Ideal.Quotient.eq.2 ?_).trans (map_one _))
        exact Ideal.subset_span ⟨w, rfl⟩
      have hfa := congrArg f h1
      have hga := congrArg g h1
      rw [map_mul, map_one] at hfa hga
      rw [← hT] at hga
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hfa) (hfa.trans hga.symm)

theorem lim_two [CanP] (hS : WeightRingProperties) (hins : AutomorphicInputs) (A : F0 D) {χ : Arith D} {φ0 φ : RamanujanSelberg.G D.K D.N → ℂ}
    (h0 : A.IsPi 1 φ0) (h1 : A.IsPi 1 φ) {y y' : bT D c →+* Ql B.p}
    (h : LimOf χ y fun _ => φ0) (h' : LimOf χ y' fun _ => φ) : y = y' := by
  obtain ⟨f, hf, hl⟩ := h
  obtain ⟨g, hg, hl'⟩ := h'
  refine RingHom.ext fun t => tendsto_nhds_unique (hl t) ((hl' t).congr' ?_)
  filter_upwards [hf, hg] with n hn hn'
  rw [evaluation_eq_of_isPi_of_isPi hS hins A hn.1 hn'.1 h0 h1 hn.2 hn'.2]

end ArtinGaloisProofs.IwasawaCoefficientChange
