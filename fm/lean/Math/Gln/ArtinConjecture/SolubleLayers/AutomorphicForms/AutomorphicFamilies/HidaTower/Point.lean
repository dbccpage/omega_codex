import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerSatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.Approximants.EulerPolynomialConvergence
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.NormalisationFinite
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CoefficientRingNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeUniversalPolynomials
open NumberField Filter
open scoped TensorProduct
set_option maxHeartbeats 1000000
noncomputable section
namespace ArtinSoluble.X.Fr.TowHida
open ArtinGalois.Fam
open DworkFamily.St (Ql Fld)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {b : FiniteOrderDiamondBase D c} {m : ℕ}

theorem finite_right (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (_ : Module.Finite R A) :
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom.Finite :=
  RingHom.Finite.comp (g := (Algebra.TensorProduct.comm R B A).toRingEquiv.toRingHom) (RingEquiv.finite _)
    (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite B (B ⊗[R] A)))

theorem eR_finite_of_normFin (h : ArtinGalois.HidaTowerFiniteness.NormFin) {T : Type} [CommRing T] (Z : ArtinGalois.Fam.Over b T) : (Z.eR (integersToCompletedUnramified b.c')).Finite := by
  obtain ⟨_, _⟩ := h J D b.c'
  have := Z.fin
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 Z.inj
  have : IsDomain (WeightIwasawaAlgebra D b.c') := Z.inj.isDomain _
  have : CharZero (WeightIwasawaAlgebra D b.c') := (Iwasawa.aug b.c'.O (WeightGroup D)).toRingHom.charZero
  exact finite_right (WeightIwasawaAlgebra D b.c') (Via Z.bB) (Via (S := WeightIwasawaAlgebra D b.c') (Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c'))) (ArtinGaloisProofs.NormalisationBaseChange.bar_finite (B := WeightIwasawaAlgebra D b.c') (Z := Z.Z))

theorem lift_algebraMap_weight (x : WeightIwasawaAlgebra D c) : liftLevelToIwasawa D c (algebraMap _ (LevelWeightDiamondAlgebra D c m) x) = inW D c x := by
  have : diamondRepresentativeLift (1 : DiamondGroupModPow D m) = 1 := by ext; simp [diamondRepresentativeLift]
  have one : Iwasawa.of c.O ((1, 1) : WeightGroup D × Dg D) = 1 := (Iwasawa.of c.O).map_one
  change ∑ e : DiamondGroupModPow D m, inW D c (Finsupp.single 1 x e) * _ = _
  rw [Fintype.sum_eq_single 1 fun e h => by rw [Finsupp.single_eq_of_ne h, map_zero, zero_mul], Finsupp.single_eq_same, this]
  exact (congrArg (inW D c x * ·) one).trans (mul_one (inW D c x))

theorem eR_iwasawa_of_eq_eL [CanP] (hS : WeightRingProperties) {𝔊 : Loci D c} {Z : ArtinGalois.Fam.Over b (AbstractLevelHeckeAlgebra D c m)} (H : IsHida 𝔊 m Z) (g : WeightGroup D) :
    Z.eR (integersToCompletedUnramified b.c') (Iwasawa.of _ g) = Z.eL _ (Z.bT (algebraMap (LevelWeightDiamondAlgebra D c m) _ (algebraMap (WeightIwasawaAlgebra D c) _ (Iwasawa.of c.O g)))) := by
  obtain ⟨f, hf, -⟩ := (hS J D c).2.2.2.2.2.1 b
  have e : f (liftLevelToIwasawa D c (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c m) (Iwasawa.of c.O g))) = Iwasawa.of b.c'.O g :=
    (congrArg f (lift_algebraMap_weight _)).trans ((RingHom.congr_fun hf.1 _).trans (Iwasawa.mapCoeff_of _ g))
  have k : Z.bT (algebraMap (LevelWeightDiamondAlgebra D c m) _ (algebraMap (WeightIwasawaAlgebra D c) _ (Iwasawa.of c.O g))) = Z.bB (Iwasawa.of b.c'.O g) :=
    congrArg (algebraMap Z.Z Z.bar) ((H.2.2.1 f hf _).trans (congrArg _ e))
  refine (congrArg _ (Iwasawa.mapCoeff_of (integersToCompletedUnramified b.c') g).symm).trans (Eq.trans ?_ (congrArg _ k.symm))
  exact (Algebra.TensorProduct.includeRight (R := WeightIwasawaAlgebra D b.c') (A := Via Z.bB) (B := Via (S := WeightIwasawaAlgebra D b.c') (Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c')))).commutes (Iwasawa.of b.c'.O g)

def pl (K : Fld) [NumberField K] (v : QPlace) : RamanujanSelberg.Pl K :=
  ⟨v.ideal.under (𝓞 K), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩

theorem off [CanP] {S : Set (Place J.p)} {S'} (sub : FamilyThroughAnchor.SR D ⊆ S) (seq : Z.IsSetSeq S S') :
    ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ v ∉ S' m, ∀ w, ArtinGalois.Z.Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w := by
  have k : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ¬ ∃ v ∉ S' m, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m) (pl D.K v) := Ultrafilter.eventually_not.2 fun h => by
    obtain ⟨v, h⟩ := h.choice
    obtain ⟨m, a, b⟩ := (h.and (ArtinGaloisProofs.ZApU_f.off_seq (D := D) (v := v) (w := fun n => pl D.K (v n))
      (fun s => let ⟨_, a, b⟩ := (h.and ((seq v).1 (sub s))).exists; a.1 b) fun n => ⟨inferInstance, rfl⟩)).exists
    exact b a.2
  refine k.mono fun m k v hv w u i => k ⟨v, hv, ?_⟩
  rwa [Set.union_eq_left.2 (show D.P ⊆ D.S0 from fun v h => D.hS0 v (ArtinGaloisProofs.f6_64.P_p D h)), show w = pl D.K v from IsDedekindDomain.HeightOneSpectrum.ext u] at i

theorem hecke (hT : BaseChangeTowerProperties) {K : Fld} [NumberField K] (r : Reach D.K K) {ι : ℂ →+* ℂ_[J.p]} (hι : ∀ x : PadicAlgCl J.p, ι (J.iC x) = x) {v : QPlace}
    (hv : ∀ w, ArtinGalois.Z.Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w) (i : ℕ) :
    ∃ t : AbstractLevelHeckeAlgebra D c m, ∀ χ φ (f : AbstractLevelHeckeAlgebra D c m →+* Ql J.p) (φ' : RamanujanSelberg.G K D.N → ℂ) π, IsForm m χ φ → EvF m χ φ f → IsCuspidalBaseChange₃ φ φ' → ArtinGalois.ZW.IsOf π φ' →
      algebraMap _ ℂ_[J.p] (f t) = (π.H ι v).coeff i := by
  have le : D.K ≤ K := Relation.ReflTransGen.rec (motive := fun K _ => D.K ≤ K) le_rfl (fun _ ⟨_, h⟩ k => k.trans h.1) r
  obtain ⟨w, d, o⟩ := ArtinGaloisProofs.InvariantCyclicDescent.exists_place_under_degree le (pl K v)
  have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m) w := fun ⟨s, a, b⟩ => hv w (by
    obtain ⟨P, -, x, y⟩ := o.1
    exact y.symm.trans (Ideal.ext fun z => SetLike.ext_iff.1 x (RingOfIntegers.mapRingHom (IntermediateField.inclusion le).toRingHom z))) ⟨s, a.imp_left .inl, b⟩
  obtain ⟨U, hU⟩ := ArtinSoluble.L.Crys.CrystallineJets.SatAlg.exists_univ D.N d i
  refine ⟨U.eval₂ (Int.castRingHom _) (LevelHeckePolynomial D c m ⟨w, hw⟩).coeff, ?_⟩
  rintro χ φ f φ' _ hF hf bc ⟨pos, cu, odd, sp, k, inf, rfl⟩
  obtain ⟨-, ψ, hψ, h0, a, hs⟩ := hF.2.2.2.1 w hw
  have ha : SatAt w φ a := ⟨ψ, hψ, h0, hs⟩
  have := ArtinGaloisProofs.F9_one.tcD D
  obtain ⟨-, eu, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := ⟨K, ⟨D.N, pos, φ', cu⟩, 0, odd, sp, k, inf⟩) (w := pl K v) rfl
    ((hT J D.K K _ pos r φ φ' bc).1 _ _ _ _ o ha)
  have e : (LevelHeckePolynomial D c m ⟨w, hw⟩).map (J.iC.toRingHom.comp f) = Z.ofRoots a := by
    rw [← Polynomial.map_map, ArtinGaloisProofs.F9_one.map_heckePolynomial_eq_eulerFactor hf ⟨w, hw⟩ ha]
    simp [Z.ofRoots, hp, Polynomial.map_multiset_prod]
  rw [Z.Form.H, Polynomial.coeff_map]
  refine (hι _).symm.trans (congrArg ι (Eq.trans ?_ ((hU a hs.1).trans (congrArg (·.coeff i) eu.symm))))
  refine (MvPolynomial.eval₂_comp_left (J.iC.toRingHom.comp f) _ _ U).trans (congrArg₂ (U.eval₂ · ·) (Subsingleton.elim _ _) (funext fun j => ?_))
  rw [← e, Polynomial.coeff_map]; rfl
end ArtinSoluble.X.Fr.TowHida
