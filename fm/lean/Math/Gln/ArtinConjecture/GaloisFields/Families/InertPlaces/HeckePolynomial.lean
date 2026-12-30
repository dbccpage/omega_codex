import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.RootPairing
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Matrix ArtinGalois.Fam
open scoped Classical Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep IsFrob)
open ArtinGalois.Data (IndRep Cosets)
noncomputable section
namespace ArtinGaloisProofs.DescentMatchAlmostAll
variable {B : Base} {D : Datum B} {A : F0 D}

theorem satAt_of_unr {K : Fld} [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ}
    (h : ArtinGalois.Aut.Unr w φ) : ∃ a, SatAt w φ a := by
  obtain ⟨-, ψ, hψ, hne, a, ha⟩ := h
  exact ⟨a, ψ, hψ, hne, ha⟩

theorem satAt_self {K : Fld} [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} {a : Multiset ℂ}
    (hu : ArtinGalois.Aut.Unr w φ) (hc : RamanujanSelberg.IsCuspForm φ) (h : RamanujanSelberg.Sat w φ a) : SatAt w φ a :=
  ⟨φ, Submodule.subset_span ⟨hu.1, hc, Eventually.of_forall fun _ _ h => h⟩, hc.ne, h⟩

theorem off_p (B : Base) (K : Type) [Field K] [NumberField K] :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, (B.p : 𝓞 K) ∉ w.asIdeal := by
  have hp : B.p ≠ 0 := by have := B.hp; omega
  rw [eventually_cofinite]
  refine (Ideal.finite_factors (I := Ideal.span {(B.p : 𝓞 K)}) ?_).subset fun w hw => ?_
  · simpa [Ideal.span_singleton_eq_bot] using hp
  · simpa [Ideal.dvd_span_singleton] using hw

theorem inert_eq (hdesc : DescentsExistUnique) (hrat : DescentRationality) (hOK : D.SatisfiesStandingConditions) (hS : D.S0p) (c : Coef B) (hv : A.ValIn c)
    {R : Type} [CommRing R] [IsDomain R] (ι : A.AxisIwasawaAlgebra c →+* R) (hinj : Function.Injective ι) (hfin : ι.Finite)
    (H : RamanujanSelberg.Pl D.K → R[X]) (w : RamanujanSelberg.Pl D.K) (hpw : (B.p : 𝓞 D.K) ∉ w.asIdeal) {f : AbsGaloisRat} (hf : f ∈ Gal D.K)
    (hpow : PowRoots D.N 2 (H w) ((A.InducedAxisMatrix c (f⁻¹ ^ 2)).charpolyRev.map ι))
    (hdet : (-1) ^ D.N * (H w).coeff D.N = ι (A.InducedAxisMatrix c f⁻¹).det)
    (hint : ∀ η e (x : R →+* Ql B.p) φ, A.Ari η → A.EvI η e → x.comp ι = e → A.IsDescE η D.K φ →
      ∀ w a, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → (H w).map x = hp B a)
    (c0 : A.AxisIwasawaAlgebra c) (cs : Fin B.b → A.AxisIwasawaAlgebra c)
    (hP : (A.InducedAxisMatrix c f⁻¹).charpolyRev = (1 - C c0 * X) * ∏ i, (1 - C (cs i) * X ^ 2))
    (hval : ∀ i, ∃ η e E, A.Ari η ∧ A.EvI η e ∧ A.ContainsFrobeniusValues η E ∧ e (cs i) ≠ 0 ∧ (∀ z ∈ E, z ^ 2 ≠ e (cs i)) ∧
      e (cs i) ∈ E ∧ e (cs i) ≠ e c0 ^ 2 ∧ ∀ k, k ≠ i → e (cs i) ≠ e (cs k))
    {η0 : A.Wax →* (Ql B.p)ˣ} {e0 : A.AxisIwasawaAlgebra c →+* Ql B.p} (_he0 : A.EvI η0 e0) :
    H w = (A.InducedAxisMatrix c f⁻¹).charpolyRev.map ι := by
  have hN : D.N = 2 * B.b + 1 := B.hp
  have : IsDomain (A.AxisIwasawaAlgebra c) := hinj.isDomain ι
  let L := AlgebraicClosure (FractionRing R)
  let y : R →+* L := algebraMap R L
  have hy : Function.Injective y := by
    change Function.Injective (algebraMap R L)
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) L]
    exact (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))
  let T := integralClosure R L
  let f0 : A.AxisIwasawaAlgebra c →+* T := (algebraMap R T).comp ι
  have hf0i : Function.Injective f0 := fun a b h => hinj (hy (congrArg Subtype.val h))
  have hf0 : f0.IsIntegral := hfin.to_isIntegral.trans _ _
    (algebraMap_isIntegral_iff.mpr inferInstance)
  let v : T →+* L := T.val.toRingHom
  have h2 : (2 : L) ≠ 0 := by
    obtain ⟨x, -⟩ := exists_ext ι hinj hfin.to_isIntegral e0
    rw [← map_ofNat y 2]
    refine (map_ne_zero_iff y hy).mpr fun h => ?_
    have h := congrArg x h
    rw [map_ofNat, map_zero] at h
    exact two_ne_zero h
  have hc : ∀ i, cs i ≠ 0 := fun i h => by
    obtain ⟨η, e, E, -, -, -, hne, -⟩ := hval i
    exact hne (by rw [h, map_zero])
  have hcinj : Function.Injective cs := fun i k h => by
    by_contra ne
    obtain ⟨η, e, E, -, -, -, -, -, -, -, hd⟩ := hval i
    exact hd k (Ne.symm ne) (by rw [h])
  have htopI := coeff_charpolyRev_card (A.InducedAxisMatrix c f⁻¹)
  rw [hP] at htopI
  have h0 : c0 ≠ 0 := fun h => by
    have := (det_unit A c hv (inv_mem hf)).ne_zero
    have e := coeff_top (0 : A.AxisIwasawaAlgebra c) cs
    rw [← show B.p = 2 * B.b + 1 from B.hp] at e
    rw [h, e] at htopI
    simp only [neg_zero, zero_mul, zero_eq_mul] at htopI
    exact htopI.elim (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) this
  obtain ⟨α, hα, hα2⟩ := hpow L y
  have hQ := sq_shape _ c0 cs hP
  rw [pow_two, induced_axis_mul_of_mem_gal A c hv _ (inv_mem hf), hQ, Polynomial.map_map] at hα2
  let u : A.AxisIwasawaAlgebra c →+* L := y.comp ι
  have hu : Function.Injective u := hy.comp hinj
  have hPu : (A.InducedAxisMatrix c f⁻¹).charpolyRev.map u = (1 - C (u c0) * X) * ∏ i, (1 - C (u (cs i)) * X ^ 2) := by
    rw [hP, Polynomial.map_mul, map_quad]; simp
  have htop : (∏ m, (1 - C (α m) * X)).coeff D.N =
      ((1 - C (u c0) * X) * ∏ i, (1 - C (u (cs i)) * X ^ 2)).coeff D.N := by
    rw [← hα, ← hPu, coeff_map, coeff_map, coeff_charpolyRev_card, map_mul, map_pow, map_neg, map_one]
    change y _ = _ * y (ι _)
    rw [← hdet, map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨B.p, rfl⟩, one_mul]
  have hQ' : ∏ m, (1 - C (α m ^ 2) * X) = (1 - C (u c0 ^ 2) * X) * ∏ i, (1 - C (u (cs i)) * X) ^ 2 := by
    rw [← hα2]
    simp [Polynomial.map_prod, u]
  obtain ⟨hsq, hex⟩ := squares hN α (u c0) (fun i => u (cs i)) ((map_ne_zero_iff u hu).mpr h0)
    (fun i => (map_ne_zero_iff u hu).mpr (hc i)) htop hQ'
  have hαT : ∀ m, α m ∈ T := fun m => by
    refine IsIntegral.of_pow two_pos ?_
    rcases hsq m with h | ⟨k, h⟩ <;> rw [h]
    · exact (isIntegral_algebraMap (x := ι c0)).pow 2
    · exact isIntegral_algebraMap (x := ι (cs k))
  let αT : Fin D.N → T := fun m => ⟨α m, hαT m⟩
  have hH : (H w).map (algebraMap R T) = ∏ m, (1 - C (αT m) * X) := by
    apply Polynomial.map_injective v Subtype.val_injective
    rw [Polynomial.map_map, map_lin]
    exact hα
  have hsqT : ∀ m, αT m ^ 2 = f0 c0 ^ 2 ∨ ∃ k, αT m ^ 2 = f0 (cs k) := fun m => by
    rcases hsq m with h | ⟨k, h⟩
    · exact .inl (Subtype.ext h)
    · exact .inr ⟨k, Subtype.ext h⟩
  have hpairs : ∀ i, ∃ m m', α m ^ 2 = u (cs i) ∧ α m' = -α m := fun i => by
    obtain ⟨η, e, E, hAri, he, hE, hne, hns, hiE, hd0, hd⟩ := hval i
    obtain ⟨m, hm⟩ := hex i
    obtain ⟨g, hg⟩ := exists_ext f0 hf0i hf0 e
    have hgc : ∀ z, g (f0 z) = e z := fun z => RingHom.congr_fun hg z
    obtain ⟨φ, hφ⟩ := (hdesc B D A η hAri D.K (mid A)).1
    obtain ⟨a, ha⟩ := satAt_of_unr (hφ.2.1 w hpw)
    have hx := hint η e (g.comp (algebraMap R T)) φ hAri he (by rw [RingHom.comp_assoc]; exact hg) hφ w a hpw ha
    rw [← Polynomial.map_map, hH, map_lin] at hx
    obtain ⟨m', hm'⟩ := pairs αT (f0 c0) (fun k => f0 (cs k)) hsqT g E
      (fun k => by rw [hx]; exact hrat B D A η φ E hOK hS hAri hφ hE w a k hpw ha) i
      (by rw [hgc]; exact hne) (by rw [hgc]; exact hiE) (fun z hz => by rw [hgc]; exact hns z hz)
      (by rw [hgc, hgc]; exact hd0) (fun k hk => by rw [hgc, hgc]; exact hd k hk) m (Subtype.ext hm)
    exact ⟨m, m', hm, congrArg Subtype.val hm'⟩
  have key := sign hN h2 α (u c0) (fun i => u (cs i)) (fun i => (map_ne_zero_iff u hu).mpr (hc i))
    (hu.comp hcinj) htop hpairs
  apply Polynomial.map_injective y hy
  rw [hα, key, ← hPu, Polynomial.map_map]

end ArtinGaloisProofs.DescentMatchAlmostAll

namespace ArtinGalois.Fam
open ArtinGaloisProofs.DescentMatchAlmostAll

theorem familyAlmostEverywhereImplication_holds : ArtinGalois.Fam.FamilyAlmostEverywhereImplication := by
  intro _ _ h0 hdesc hrat hfam hval B D A η φ hOK hS hη hD
  obtain ⟨c, R, iR, iD, ι, H, hv, hinj, hfin, hrel, hint⟩ := hfam B D A hOK hS
  have hAri := arithmetic_of_isOfFinOrder A h0 hη
  obtain ⟨e, he⟩ := exists_evaluation_of_isOfFinOrder A c hAri.1 hη
  obtain ⟨x, hx⟩ := exists_ext ι hinj hfin.to_isIntegral e
  filter_upwards [hD.2.2, hval B D A c hv, off_p B D.K] with w hw hvw hpw P f a hP hf hs
  obtain ⟨-, h⟩ := hw P f a hP hf hs
  by_cases hω : A.ω f = 1
  · simpa [hω, F0.Pol] using h
  have hω' : A.ω f = -1 := (A.ωpm f).resolve_left hω
  obtain ⟨c0, cs, hPw, hv'⟩ := hvw P f hP hf hω'
  obtain ⟨hpow, hdet⟩ := hrel w P f hpw hP hf hω'
  have hH := inert_eq hdesc hrat hOK hS c hv ι hinj hfin H w hpw hf.1 hpow hdet hint c0 cs hPw hv' he
  rw [← hint η e x φ hAri he hx hD w a hpw (satAt_self (hD.2.1 w hpw) hD.1 hs), hH, Polynomial.map_map, hx,
    map_charpolyRev, induced_axis_map_eq_indRep A c hv he (inv_mem hf.1)]
  rfl

end ArtinGalois.Fam
