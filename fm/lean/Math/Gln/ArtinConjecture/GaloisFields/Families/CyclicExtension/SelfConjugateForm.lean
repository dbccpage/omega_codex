import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PartsStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaAndFrobenius
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FixedAnchorSelfConjugate
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem satAt_uniq (hS : StrongMultiplicityOneHypothesis) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a b : Multiset ℂ} (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b := by
  obtain ⟨ψ, -, hψ, hs⟩ := (hS K n φ hn h).2.2
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w a ha) (hs w b hb)

theorem map_HW_eq_hp_of_old_point (hO : CoefficientRingProperties) (hS : StrongMultiplicityOneHypothesis) {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hc : IsAlmostSphericalCuspForm φ) {y : bT D c →+* Ql B.p} (h : LimOf χ y fun _ => φ) {w : RamanujanSelberg.Pl D.K}
    (hw : Off D fun _ => w) {a : Multiset ℂ} (ha : SatAt w φ a) : (LimitHeckePolynomial₂ D c fun _ => w).map y = hp B a := by
  obtain ⟨b, hb, hl⟩ := ArtinGaloisProofs.AnchorFamilyExistence.ht_lim hO h hw
  have e : ∀ᶠ n in NatHyperfilter₂, b n = a := hb.mono fun n hn => satAt_uniq hS B.fp.out.pos hc hn ha
  refine Polynomial.ext fun k => ?_
  have t2 : Tendsto (fun n => (hp B (b n)).coeff k) NatHyperfilter₂ (𝓝 ((hp B a).coeff k)) :=
    tendsto_const_nhds.congr' (e.mono fun n hn => by simp only [hn])
  exact tendsto_nhds_unique (hl k) t2

theorem fixed_anchor_selfConjugate : AnchorFixedByGenerator := by
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQP hgQ χ' x' φ'
    hanc happ hQx
  obtain ⟨-, hI, hO, -⟩ := hyp
  have hold := hanc.2.1
  have hc : IsAlmostSphericalCuspForm φ' := ⟨hold.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hold.1⟩
  refine ⟨hc, ?_⟩
  have hxg : ∀ u, x' (g u) = x' u := fun u => by
    have := hQx (hgQ u)
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  have hsat : ∀ w : RamanujanSelberg.Pl D'.K, (B.p : 𝓞 D'.K) ∉ w.asIdeal → ∀ a, SatAt w φ' a →
      (𝓕'.FamilyHeckePolynomial fun _ => w).map x' = hp B a := fun w hw a ha => by
    rw [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map]
    exact map_HW_eq_hp_of_old_point hO hI.smo hc happ.2.1 (ArtinGaloisProofs.FamilyInductionBase.off_const hs'.2.1 w hw) ha
  obtain ⟨S, hS⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (show ∀ᶠ w in cofinite, (B.p : 𝓞 D'.K) ∉ w.asIdeal ∧ ∃ a, RamanujanSelberg.Sat w φ' a from
    (ArtinGaloisProofs.DescentsExistUnique.ev_off B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B)).and hc.2)
  have hA : RegularReciprocity.AEv fun P => ∀ w', Lies (Y.γ • P) w' → (B.p : 𝓞 D'.K) ∉ w'.asIdeal ∧ ∃ a, RamanujanSelberg.Sat w' φ' a :=
    ⟨S, fun P hP o w' hw' => by
      have e := hS (Y.γ • P) hw'.1 fun q hq hqp hm => o q hq hqp (ArtinGaloisProofs.QuadraticDescentOffP.mem_smul_nat.1 hm)
      refine (congrArg (fun w : RamanujanSelberg.Pl D'.K => (B.p : 𝓞 D'.K) ∉ w.asIdeal ∧ ∃ a, RamanujanSelberg.Sat w φ' a)
        (HeightOneSpectrum.ext (hw'.2.symm : w'.asIdeal = _))).mpr e⟩
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D'.K) hA, ArtinGaloisProofs.DescentsExistUnique.ev_off (K := D'.K) B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B)]
    with w hw hp P w' b hP hP' hb
  obtain ⟨hp', b', hb'⟩ := hw P hP w' hP'
  have e1 := hsat w hp b (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hc hb)
  have e2 := hsat w' hp' b' (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hc hb')
  have descentField2 := hg.2 (fun _ => w) (fun _ => w') (ArtinGaloisProofs.FamilyInductionBase.off_const hs'.2.1 w hp)
    (Eventually.of_forall fun _ => ⟨P, hP, hP'⟩)
  have he : (𝓕'.FamilyHeckePolynomial fun _ => w).map x' = (𝓕'.FamilyHeckePolynomial fun _ => w').map x' := by
    rw [← descentField2, Polynomial.map_map]
    congr 1
    ext u
    exact (hxg u).symm
  rw [e1, e2] at he
  have := ArtinGaloisProofs.DescentsExistUnique.hp_inj (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero hc.1.ne hb) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero hc.1.ne hb') he
  exact this ▸ hb'

end ArtinGaloisProofs.FixedAnchorSelfConjugate
