import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionBase
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

omit [CanP] in
theorem origin_unique (c : Coef B) (hS : WeightRingProperties) {χ χ' : Arith D} (h : χ.IsOrigin) (h' : χ'.IsOrigin) : χ = χ' := by
  obtain ⟨-, -, -, -, hext, -⟩ := hS B D c
  exact hext χ χ' (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

omit [CanP] in
theorem isEtaleAt_of_away {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A)
    (h : Algebra.Etale R (Localization.Away a)) (Q : Ideal A) [hQ : Q.IsPrime] (ha : a ∉ Q) :
    Algebra.IsEtaleAt R Q := by
  have h' : Algebra.FormallyEtale R (Localization.Away a) := inferInstance
  exact (Algebra.basicOpen_subset_etaleLocus_iff.2 h') (show (⟨Q, hQ⟩ : PrimeSpectrum A) ∈ _ from ha)

variable {H : Type} (C : Cx D c H)

omit [CanP] in
theorem dense_unr {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (Z : Cmp D c) (h21 : IsFamilyThroughForm C χ0 φ0 Z)
    (hunr : ∀ w, UnrAt w φ0) (t : Z.A)
    (h : ∀ (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), IsOfFinOrder χ.μ →
      LimOf χ (x.comp Z.π) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w, ¬ D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x t = 0) : t = 0 := by
  obtain ⟨-, -, -, -, x0, -, -, hdense, happ, hd⟩ := h21
  refine Ideal.mem_bot.1 (hdense ▸ Submodule.mem_sInf.2 ?_)
  rintro _ ⟨χ, x, hcls, rfl⟩
  obtain ⟨⟨Fs, hFs⟩, -⟩ := happ χ x hcls
  refine h χ x Fs hcls.2.1 hFs.1 ?_
  obtain ⟨f, hf, -⟩ := hFs.1
  filter_upwards [hf, hd χ x Fs hcls hFs] with n hn hn' w hw
  by_cases hin : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w
  · exact ((hn'.2.1 w hin).2) (hunr w)
  · have hout : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
      rintro ⟨v, hv, hov⟩
      by_cases hP : v ∈ D.P
      · exact hw ⟨v, Or.inl hP, hov⟩
      rcases hv with hv | hv
      · exact hin ⟨v, ⟨hv, hP⟩, hov⟩
      · exact hw ⟨v, Or.inr hv, hov⟩
    obtain ⟨-, ψ, h1, h2, a, ha⟩ := hn.1.2.2.2.1 w hout
    exact ⟨a, ψ, h1, h2, ha⟩

omit [CanP] in
theorem system_at (h61 : OccurringPointsClosed) (hC0 : C.FamilyComplexHypotheses) (h9 : C.OperatorEigenvalueHypotheses) (hS0 : D.S0p) (T : Cmp D c) (hX : T.LiesInOccurrenceLocus C.loci)
    (χ : Arith D) (x : T.A →+* Ql B.p) (hχ : χ.IsOrigin)
    (hev : EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) T.A))) :
    ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ ∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∉ w.asIdeal →
      ∃ a, S.HasIsobaricSatakeParameters w a ∧ (T.H fun _ => w).map x = hp B a := by
  have hfin : IsOfFinOrder χ.μ := by rw [hχ.1]; exact IsOfFinOrder.one
  have hocc : C.OccursInDegree D.β (x.comp T.π) := by
    refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C h61 hC0 D.β _ (κ := Unit) (fun _ => FractionRing T.A)
      (fun _ => T.gen) (fun _ => hX) fun t ht => ?_
    have h0 : T.π t = 0 := IsFractionRing.injective T.A (FractionRing T.A) ((ht ()).trans (map_zero _).symm)
    show x (T.π t) = 0
    rw [h0, map_zero]
  obtain ⟨S, hr, hsat⟩ := h9.iso χ (x.comp T.π) hχ.2 (Or.inl hfin)
    ⟨_, hev, fun s z hz => congrArg x (T.compat s z hz)⟩ hocc
  refine ⟨S, hr, fun w hw => ?_⟩
  have hout : ¬ D.LiesAbovePlaceSet₂ D.S0 w := by
    rintro ⟨v, hv, P, -, h1, h2⟩
    have := (hS0 v).1 hv
    rw [← h2, Ideal.mem_comap, map_natCast] at this
    exact hw (by rw [← h1, Ideal.mem_comap, map_natCast]; exact this)
  obtain ⟨a, ha, he⟩ := hsat w hout
  exact ⟨a, ha, (Polynomial.map_map _ _ _).trans he⟩

theorem comp_unique (hR : ApiRec) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (hcomp : 𝓕.toCmp.IsComp 𝔊) (hgood : 𝔊.good (Ql B.p) (𝓕.x0.comp 𝓕.π))
    (Z : Cmp D c) (hZ : Z.IsComp 𝔊) (x : Z.A →+* Ql B.p) (hx : x.comp Z.π = 𝓕.x0.comp 𝓕.π) :
    RingHom.ker Z.π = RingHom.ker 𝓕.π := by
  have hk : RingHom.ker 𝓕.π ≤ RingHom.ker Z.π := by
    obtain ⟨f, hf⟩ := ((hR B D c 𝔊 φ0 𝓕).2 Z.A Z.π (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) Z.compat
      (fun r hr => ⟨FractionRing Z.A, inferInstance, algebraMap Z.A (FractionRing Z.A),
        fun h0 => hr (IsFractionRing.injective Z.A (FractionRing Z.A) (h0.trans (map_zero _).symm)), hZ.1⟩)
      ⟨Ql B.p, inferInstance, x, by rw [hx]; exact hgood, fun t ht => by
        rw [hx]
        show 𝓕.x0 (𝓕.π t) = 0
        rw [RingHom.mem_ker.1 ht, map_zero]⟩).1
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    rw [← hf, RingHom.comp_apply, ht, map_zero]
  exact (hZ.2 𝓕.toCmp hcomp.1 hk).symm

end ArtinGaloisProofs.FamilyInductionBase
