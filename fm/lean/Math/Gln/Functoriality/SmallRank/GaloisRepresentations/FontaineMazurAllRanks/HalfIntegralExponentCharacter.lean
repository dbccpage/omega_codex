import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
namespace HalfExponentHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
open PolarisedDeformation PolarisedDeformation.quotientKrullDim

theorem unr_mul {η : Hecke K} {v : AutomorphicTensorProduct.Pl K} (z : ℂ) (u : η.Unr v) : (η.mul (AutomorphicRepresentationsGL.Hecke.abs K z)).Unr v :=
  fun x hx => (LocalCoefficients.Lift.mul_loc η (AutomorphicRepresentationsGL.Hecke.abs K z) _ x).trans
    ((congrArg₂ (· * ·) (u x hx) (abs_unr (K := K) z _ x hx)).trans (mul_one 1))

theorem abs_unif (x : WeilDeligneTheory.Pt) (z : ℂ) :
    (x.q : ℂ) ^ z * (((AutomorphicRepresentationsGL.Hecke.abs x.k z).loc x.v (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ) = 1 := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  show _ * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ (SymplecticTransfer.unif _)) : ℝ) : ℂ) ^ z = 1
  have qq : SymplecticTransfer.qv x.v = (x.q : ℝ) := by rw [(WeilDeligneTheory.weil.phi x).2.2.2]; rfl
  have h0 : (x.q : ℝ) ≠ 0 := by
    have := (WeilDeligneTheory.weil.phi x).2.2.1
    exact_mod_cast (zero_lt_one.trans this).ne'
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, qq, show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← Complex.ofReal_mul, mul_inv_cancel₀ h0]
  simp

theorem attached_mul_abs_half_exponent (ι : Ql l ≃+* ℂ) (e : ℤ) (θ : G → (Ol l)ˣ) {η : Hecke K}
    (hr : IsRep (Gal K) (c1 θ)) (hc : IsGaloisCharacterOfHecke ι η fun g => ((θ g : Ol l) : Ql l)) :
    AutomorphyLifting.E.IsAttachedHalfExponent (η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2))).cusp ι e (c1 θ) := by
  obtain ⟨B, hB⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae η)).and (AutomorphicRepresentationsGL.ae_off l Fact.out)
  refine ⟨hr, B, fun P hP o => ?_⟩
  obtain ⟨u, hl⟩ := hB P hP o
  have u : η.Unr (AutomorphicRepresentationsGL.ptk K P hP).v := u hP
  have uχ := unr_mul ((e : ℂ) / 2) u
  have ine : ∀ g ∈ Ine P ⊓ Gal K, θ g = 1 := fun g hg => by
    have h1 := reciprocityChar_eq_one_on_inertia hc hP hl u hg
    exact Units.ext (Subtype.ext (by simpa using h1))
  refine ⟨⟨hP, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 uχ⟩, fun g hg => c1_one θ (ine g hg), fun φ hφ => ?_⟩
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi := hc.1.1
  have q1 : ((θ φ⁻¹ : Ol l) : Ql l) = ((θ (WeilDeligneTheory.Phi K P) : Ol l) : Ql l) := by
    have a : ((θ (φ * WeilDeligneTheory.Phi K P) : Ol l) : Ql l) = 1 := reciprocityChar_eq_one_on_inertia hc hP hl u p2
    have c : ((θ (φ * WeilDeligneTheory.Phi K P) : Ol l) : Ql l) = ((θ φ : Ol l) : Ql l) * ((θ (WeilDeligneTheory.Phi K P) : Ol l) : Ql l) :=
      mi _ hφ.1 _ p1
    rw [c] at a
    have b : ((θ (φ⁻¹ * φ) : Ol l) : Ql l) = ((θ φ⁻¹ : Ol l) : Ql l) * ((θ φ : Ol l) : Ql l) :=
      mi _ (inv_mem hφ.1) _ hφ.1
    have o : ((θ 1 : Ol l) : Ql l) = 1 := hc.1.2.1
    rw [inv_mul_cancel, o] at b
    calc ((θ φ⁻¹ : Ol l) : Ql l)
        = ((θ φ⁻¹ : Ol l) : Ql l) * (((θ φ : Ol l) : Ql l) * ((θ (WeilDeligneTheory.Phi K P) : Ol l) : Ql l)) := by
          rw [a, mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  have key : ι ((θ φ⁻¹ : Ol l) : Ql l) = (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) *
      (((η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2))).loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) := by
    have m : (((η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2))).loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) =
        ((η.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) *
          (((AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2)).loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) :=
      (congrArg Units.val (LocalCoefficients.Lift.mul_loc η (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2)) _ _)).trans (Units.val_mul _ _)
    have a : (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) *
        (((AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2)).loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = 1 :=
      abs_unif (AutomorphicRepresentationsGL.ptk K P hP) _
    rw [q1, rc_phi hc hP hl u]
    exact (mul_one _).symm.trans ((congrArg _ a.symm).trans ((mul_left_comm _ _ _).trans (congrArg _ m.symm)))
  rw [charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, c1_val, AutomorphyLifting.E.hp, satake_heckeChar_eq_singleton _ uχ]
  simp [key]

theorem inf_abs (η : Hecke K) (z : ℂ) (φ : K →+* ℂ) :
    (η.mul (AutomorphicRepresentationsGL.Hecke.abs K z)).cusp.inf φ = (η.cusp.inf φ).map (· + z) := by
  obtain ⟨k, u, e, h⟩ := η.exists_embeddingParam_cusp LocalCoefficients.locInf φ
  rw [LocalCoefficients.Lift.inf_eq_pz_parE, LocalCoefficients.Lift.inf_eq_pz_parE, e, AutomorphicRepresentationsGL.Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf _ φ k (u + z) fun y => ?_]
  · simp [AutomorphicRepresentationsGL.pz]; ring
  have n0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simp
  show (η.χ (AutomorphicRepresentationsGL.iE φ y) : ℂ) * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.iE φ y) : ℝ) : ℂ) ^ z = _
  rw [h, TotallyRealModularity.Ch.abI_iE_eq_norm_sq, AutomorphicRepresentationsGL.chC, AutomorphicRepresentationsGL.chC, mul_add, Complex.cpow_add _ _ n0, mul_assoc, sq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), two_mul z, Complex.cpow_add _ _ n0]

theorem conjSelfDual_of_conj_eq_inv {χ : Hecke K} [IsCMField K]
    (e : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj χ (IsCMField.complexConj K).toRingEquiv = χ.pow (-1)) : IsUnitaryConjSelfDual χ.cusp := by
  refine ⟨AutomorphicRepresentationsGL.Hecke.unitary_of _ ?_, inferInstance, by rw [LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, LocalCoefficients.Lift.cusp_dual, e]⟩
  have := congr(($e).χ (AutomorphicRepresentationsGL.aI 1))
  simp only [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj, AutomorphicRepresentationsGL.Hecke.pow, MonoidHom.comp_apply, AutomorphicRepresentationsGL.ideleConjHom, MonoidHom.mk'_apply, AutomorphicRepresentationsGL.ideleTransport_archIdele] at this
  have h2 : ∀ x, (χ.χ ^ (-1 : ℤ)) x = (χ.χ x)⁻¹ := fun x => by simp
  rw [h2] at this
  have h3 : χ.χ (AutomorphicRepresentationsGL.aI 1) * χ.χ (AutomorphicRepresentationsGL.aI 1) = 1 := mul_eq_one_iff_eq_inv.2 this
  have h4 : ‖((χ.χ (AutomorphicRepresentationsGL.aI 1) : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
    rw [sq, ← norm_mul, ← Units.val_mul, h3]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4

theorem conj_mul_abs_half_eq_inv [IsCMField K] {η : Hecke K} {e : ℤ}
    (h : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj η (IsCMField.complexConj K).toRingEquiv = (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))).pow (-1)) :
    AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj (η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2))) (IsCMField.complexConj K).toRingEquiv =
      (η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2))).pow (-1) := by
  refine AutomorphicRepresentationsGL.Hecke.ext' fun x => ?_
  have h1 := congr((($h).χ x : ℂ))
  have a0 := AutomorphicRepresentationsGL.idelicNorm_ne_zero x
  have b : (((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ (e : ℂ)) =
      ((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ ((e : ℂ) / 2) * ((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ ((e : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ a0, add_halves]
  have va : ∀ (c : Hecke K) y, (((c.pow (-1)).χ y : ℂˣ) : ℂ) = ((c.χ y : ℂˣ) : ℂ)⁻¹ := fun c y => by
    show (((c.χ ^ (-1 : ℤ)) y : ℂˣ) : ℂ) = _
    simp
  have e1 : (((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj (η.mul (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2))) (IsCMField.complexConj K).toRingEquiv).χ x : ℂˣ) : ℂ) =
      (((AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj η (IsCMField.complexConj K).toRingEquiv).χ x : ℂˣ) : ℂ) * ((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ ((e : ℂ) / 2) := by
    show (((η.χ (AutomorphicRepresentationsGL.cjI _ x) * (AutomorphicRepresentationsGL.Hecke.abs K ((e : ℂ) / 2)).χ (AutomorphicRepresentationsGL.cjI _ x) : ℂˣ)) : ℂ) = ((η.χ (AutomorphicRepresentationsGL.cjI _ x) : ℂˣ) : ℂ) * _
    rw [Units.val_mul]
    congr 1
    show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.cjI _ x) : ℝ) : ℂ) ^ ((e : ℂ) / 2) = _
    rw [AutomorphicRepresentationsGL.idelicNorm_ideleTransport]
  have vm : ∀ z : ℂ, (((η.mul (AutomorphicRepresentationsGL.Hecke.abs K z)).χ x : ℂˣ) : ℂ) = ((η.χ x : ℂˣ) : ℂ) * ((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ z :=
    fun z => rfl
  have c0 : ((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ ((e : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => a0 h.1
  have u0 : ((η.χ x : ℂˣ) : ℂ) ≠ 0 := (η.χ x).ne_zero
  rw [e1, h1, va, va, vm, vm, b]
  field_simp

end HalfExponentHeckeCharacter

open HalfExponentHeckeCharacter PolarisedDeformation PolarisedDeformation.quotientKrullDim in
theorem chE : ChE := by
  intro l _ K _ ι e θ w hF hr polarization_condition hdR
  obtain ⟨η, a, ν, hc, hw, hν, he⟩ := setup ι θ hr fun P hP hl => ⟨_, hdR P hP hl⟩
  obtain ⟨cm, -⟩ := PolarisedDeformation.fd_cm K hF
  obtain ⟨c, hc'⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hm : IsGaloisCharacterOfHecke ι (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))) (fun g => ((θ g : Ol l) : Ql l) * eps l g ^ e) :=
    LocalCoefficients.Lift.rc_mul hc (LocalCoefficients.Gal.rc_abs e)
  have h1 : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj η (IsCMField.complexConj K).toRingEquiv = (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))).pow (-1) :=
    LocalCoefficients.Lift.rc_inj (LocalCoefficients.Lift.isRC_conj hc (AutomorphicRepresentationsGL.La.cc_eq hc') fun g hg => conj_mem_gal_of_isCx hc' hg) (LocalCoefficients.Lift.rc_inv hm)
      fun g hg => eq_inv_of_mul_eq_one_right (by
        have h := polarization_condition c (PolarisedDeformation.kb.conj_mem hc') (complexConj_not_mem_gal₄ hc') g hg
        rw [← h]; ring)
  refine ⟨_, conjSelfDual_of_conj_eq_inv (conj_mul_abs_half_eq_inv h1), attached_mul_abs_half_exponent ι e θ hr hc, fun j => ?_, fun P hP hl hcr => ⟨hP, ?_⟩⟩
  · have t : a (rsC K ((ι : Ql l →+* ℂ).comp j)) = w j := ht_eq hν he hdR j
    rw [inf_abs, (hw _).2]
    simp [AutomorphicRepresentationsGL.rhoB]
    rw [t]
    ring
  · exact (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 (unr_mul _ (unr_of_cris hν he hP hl hcr))

end DworkFamily.AutomorphicInductionAllRanks
