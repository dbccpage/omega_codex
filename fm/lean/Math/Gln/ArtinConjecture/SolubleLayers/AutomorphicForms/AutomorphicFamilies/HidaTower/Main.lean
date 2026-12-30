import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HidaTower.FiniteMap
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HidaTower.Point
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.TowerOfLevels
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.FixedBaseChange
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.CoefficientRings
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
open NumberField Filter
open scoped TensorProduct
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.Fr.TowHida
open ArtinGalois.Fam
open ArtinGalois.Z (WittExtendedSubring Geo)
open DworkFamily.St (Ql Fld)

theorem same_sat {K K' : Fld} [NumberField K] [NumberField K'] (r : Reach K K') {n} {φ : RamanujanSelberg.G K n → ℂ} {ψ ξ : RamanujanSelberg.G K' n → ℂ} (h : IsCuspidalBaseChange₃ φ ψ) (k : IsCuspidalBaseChange₃ φ ξ) :
    ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w ψ a ↔ RamanujanSelberg.Sat w ξ a := by
  have le : K ≤ K' := Relation.ReflTransGen.rec (motive := fun K' _ => K ≤ K') le_rfl (fun _ ⟨_, h⟩ k => k.trans h.1) r
  have c : IsAlmostSphericalCuspForm ψ := ⟨h.2.1, h.2.2.2.1⟩
  have d : IsAlmostSphericalCuspForm ξ := ⟨k.2.1, k.2.2.2.1⟩
  open ArtinGaloisProofs.InvariantCyclicDescent in
  filter_upwards [eqv_of_hasBaseChangeParameters le (bb_of_baseChange le h) (bb_of_baseChange le k), eventually_satake_pr c, eventually_satake_pr d] with w e s t a
  exact ⟨fun u => by rwa [← satakeParameter_eq c u, e], fun u => by rwa [← satakeParameter_eq d u, ← e]⟩

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {m : ℕ}

variable (D m) in
def Lifts (K : Fld) : Prop := ∃ (D' : Datum J) (ν : WeightGroup D' →ₜ* WeightGroup D), D'.K = K ∧ Reach D.K D'.K ∧ D'.SatisfiesStandingConditions ∧ ν.toMonoidHom.range.FiniteIndex ∧
  (∀ S : Set QPlace, (∀ v ∉ S, ∀ w, ArtinGalois.Z.Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w) → ∀ v ∉ S, ∀ w, ArtinGalois.Z.Under D'.K v w → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.P) w) ∧
  ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), IsOfFinOrder χ.μ → IsForm m χ φ → IsCuspidalBaseChange₃ φ φ' →
    ∃ (χ' : Arith D') (ψ : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧ (∀ g, χ'.μ g = χ.μ (ν g)) ∧ IsForm 0 χ' ψ

def IsPoint (K : Fld) [NumberField K] {b : FiniteOrderDiamondBase D c} (Zm : ArtinGalois.Fam.Over b (AbstractLevelHeckeAlgebra D c m)) (Y : Zm.ext (integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π : Z.Form) : Prop :=
  ∃ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (y : Zm.bar →+* Ql J.p), IsOfFinOrder χ.μ ∧ IsForm m χ φ ∧
    EvF m χ φ (y.comp Zm.bT) ∧ Y.comp (Zm.eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp y ∧
    (∀ o : b.c'.Br, Y (Zm.eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧ ∃ φ' : RamanujanSelberg.G K D.N → ℂ, IsCuspidalBaseChange₃ φ φ' ∧ ArtinGalois.ZW.IsOf π φ'

section
variable [CanP] (hT : BaseChangeTowerProperties) (br : ArtinGalois.IntegralGeneratorsFiniteness.CoefficientExtensionFiniteSpan) (dim : ArtinGalois.HidaTowerFiniteness.DimPos) (nf : ArtinGalois.HidaTowerFiniteness.NormFin) (hS : WeightRingProperties) (lev : ArtinGalois.ZZ.TensoredComplexIsLevel) (lat : ArtinGalois.ZZ.CommensurableTensorLatticeExists)
  (h51 : InterpolatingComplexExists) (h53 : SpecializedCohomologyLowDegrees)
include hT br dim nf hS lev lat h51 h53

theorem one_field {K : Fld} [NumberField K] (h : Lifts D m K) (𝔊 : Loci D c) (b : FiniteOrderDiamondBase D c) {B : Z.Base J.p} (fits : ArtinGalois.ZZ.FitsZ B) {star S T}
    (mod : B.IsModulus star K.fixingSubgroup S T) (off : ∀ v ∉ S, ∀ w, ArtinGalois.Z.Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w) :
    ∃ t : Σ G : Geo B star ∅, ArtinGalois.ZZ.Tower G, (t.1.G = K.fixingSubgroup ∧ t.1.S = S ∧ t.1.T = T) ∧ ∀ Zm : ArtinGalois.Fam.Over b (AbstractLevelHeckeAlgebra D c m), IsHida 𝔊 m Zm →
      ∃ ι : t.2.Lim →+* Zm.ext (integersToCompletedUnramified b.c'), ι.Finite ∧ (∀ Y π, IsPoint K Zm Y π → ∃ (j : ℕ) (y : (t.2.D j).R →+* ℂ_[J.p]) (ev : WittExtendedSubring t.1.O ⊗[t.1.O] (t.2.D j).R →+* ℂ_[J.p]),
        (t.2.D j).OccursInComplex (RingHom.id _) y π ∧ (∀ o r, ev (o ⊗ₜ r) = o * y r) ∧ ∀ a : t.2.Lim, Y (ι a) = ev (a.1 j)) ∧
      ∀ v ∉ t.1.S, ∀ i, ∃ h : Zm.ext (integersToCompletedUnramified b.c'), ∀ Y π, IsPoint K Zm Y π → Y h = (π.H B.ι v).coeff i := by
  obtain ⟨D', ν, rfl, reach, ok, fi, ram, form⟩ := h
  choose G hG t e sur ker tr alg occ using TowLev.exists_tower c dim hS lev lat h51 h53 fits ok 0 mod (by
    rw [Datum.AuxiliaryPlaceSet₂, if_pos rfl, Set.union_empty]; exact ram S off)
  have : PComplete J.p c.O := (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties coefficientRingProperties_holds c).fin.1
  have : PComplete J.p b.c'.Br := ArtinGaloisProofs.F8_one.pComplete_Br coefficientRingProperties_holds
  have : Subsingleton (DiamondGroupModPow D' 0) := inferInstanceAs (Subsingleton (Fin D'.r → ZMod 1))
  have : ∃ κ : c.O ≃+* G.O, ∀ o, (κ o).1 = algebraMap (Ql J.p) ℂ_[J.p] o.1 := by
    rw [hG.2.2.2]; exact ⟨Subring.equivMapOfInjective _ _ (algebraMap (Ql J.p) ℂ_[J.p]).injective, fun _ => rfl⟩
  choose κ hκ using this
  have le : WittExtendedSubring G.O ≤ Obr (Oof J b.c'.Ep) := by
    rw [hG.2.2.2]
    exact sup_le (fun _ ⟨x, m, e⟩ => subset_closure (Subring.subset_closure (.inl ⟨x, ⟨b.le m.1, m.2⟩, e⟩)))
      (closure_mono (Subring.closure_mono fun _ ⟨n, d, e⟩ => .inr ⟨n, (J.fp.out.coprime_iff_not_dvd.2 d).symm, e⟩))
  choose Φ fin val using exists_map (Δ := DiamondGroupModPow D' 0) ν t κ _ le e fi (by rw [hG.2.2.2]; exact br J c b.c' b.le) sur ker tr fun j o => alg j _ _ ⟨o, hκ o, rfl⟩
  refine ⟨⟨G, t⟩, ⟨hG.1, hG.2.1, hG.2.2.1⟩, fun Zm H => ⟨(Zm.eR _).comp Φ, (eR_finite_of_normFin nf Zm).comp fin, fun Y π h => ?_, fun v hv i => ?_⟩⟩
  · choose χ φ y fo is ev eL eR φ' bc hπ using h
    choose χ' ψ bc' hμ is' using form χ φ φ' fo is bc
    choose f hf using (((hS J D' c).2.2.1 χ').2 0 is'.2.1).1.exists
    choose U hU using exists_open χ.μ χ.cμ fo
    have hY (w : WeightGroup D) : Y.comp (Zm.eR _) (Iwasawa.of b.c'.Br w) = algebraMap (Ql J.p) ℂ_[J.p] (χ.μ w) :=
      (congrArg Y (eR_iwasawa_of_eq_eL hS H w)).trans ((RingHom.congr_fun eL _).trans (congrArg (algebraMap (Ql J.p) ℂ_[J.p]) (ev.1.1.2.1 w)))
    have fo' : IsOfFinOrder χ'.μ := isOfFinOrder_iff_pow_eq_one.2 (fo.exists_pow_eq_one.imp fun n h =>
      ⟨h.1, MonoidHom.ext fun g => (congrArg (· ^ n) (hμ g)).trans (DFunLike.congr_fun h.2 (ν g))⟩)
    choose j y' E hy r using val (Y.comp (Zm.eR _)) U ((algebraMap (Ql J.p) ℂ_[J.p]).comp f) (fun w m => (hY w).trans (by rw [hU w m]; exact map_one _)) eR
      (fun o => (congrArg (algebraMap (Ql J.p) ℂ_[J.p]) (hf.1.1 o)).trans (hκ o).symm)
      fun w => (congrArg (algebraMap (Ql J.p) ℂ_[J.p]) ((hf.1.2.1 w).trans (congrArg Units.val (hμ w)))).trans (hY _).symm
    exact ⟨j, y', E, occ j y' π ⟨χ', ψ, φ', f, is', fo', hπ, same_sat reach bc bc', hf, hy⟩, r⟩
  · choose x hx using hecke (c := c) hT reach fits.ι (off v (hG.2.1 ▸ hv)) i
    refine ⟨Zm.eL _ (Zm.bT x), fun Y π h => ?_⟩
    choose χ φ y fo is ev eL eR φ' bc hπ using h
    exact (RingHom.congr_fun eL _).trans (hx χ φ _ φ' π is ev bc hπ)

theorem towHida (h : ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (A : F0 D) (R : ArtinGalois.ZW.Reached D A), D.SatisfiesStandingConditions → ∀ᶠ m in ArtinSoluble.NatHyperfilter, Lifts D m (R.F R.m m)) : ArtinGalois.FiniteOrderLevelPoints.TowHida := by
  intro J D c A 𝔊 _ 𝓕 _ b _ B seed _ _ _ fits R star S S' T' _ sub seq mod
  have := R.inst
  have all := ((h J D A R seed.1).and (mod.and (off sub seq))).mono fun m k => one_field hT br dim nf hS lev lat h51 h53 k.1 𝔊 b ⟨fits.1, fits.2⟩ k.2.1 k.2.2
  choose t ht using all.choice
  exact ⟨fun m => (t m).1, fun m => (t m).2, ht.mono fun _ k => k.1, fun _ Zn _ H => (ht.and H).mono fun m k => k.1.2 (Zn m) k.2⟩
end
end TowHida

theorem TowHidaN_holds : ArtinGalois.HidaTowerSatakeParameters.TowHidaN := by
  intro hT _ _ _ br _ _ dat dim nf _ hS _ lev lat _ h51 h53 _ _ api _ _ _ _
  refine TowHida.towHida hT br dim nf hS lev lat h51 h53 fun J D A R ok => (dat J D A R ok).mono ?_
  rintro m ⟨D', L, e, r, s, ok', fi, q, ram⟩
  obtain ⟨nn, hnn, -, o, f⟩ := api J D D' L m r q s ok ok'
  exact ⟨D'.lv nn hnn, ⟨L.ν, L.cont⟩, e, L.reach, o, fi, ram, f⟩
end ArtinSoluble.X.Fr
