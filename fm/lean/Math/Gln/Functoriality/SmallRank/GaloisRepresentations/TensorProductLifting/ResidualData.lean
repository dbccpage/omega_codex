import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1

structure Kx (l n c e' k₁ i₁ : ℕ) [Fact l.Prime] (K L M Mt L₂ : Fld) [NumberField K] [NumberField L] [NumberField M]
    (σ : Fin c → G) (ι : Ql l ≃+* ℂ) (w : Fin c → ℤ) (D : Set (Ideal Zb)) (θ : G → (Ol l)ˣ)
    (W : Rep c (Ol l)) (χ : Cusp M (Fin 1)) (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (A : Cusp L (Fin n)) : Prop where
  fm : IsTypedIwahoriForm π c l D ∅
  att : IsAttachedIntegerExponent π ι (hf n) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)
  dv : IsSplitPlaceSetAwayFromEll l K D
  two : Two D ∅
  twr : FieldTower₃ K L
  har : HarrisFields c L M Mt L₂ σ
  fil : Fil L M Mt L₂ σ ι e' w D θ W χ
  imW : ImW L (red W)
  locD : ∀ P ∈ D, loc K P ≤ Gal L
  localGroupLeGaloisGroupOfMem : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L
  qD : ∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ k₁
  iD : ∀ P ∈ D, (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) = i₁
  i0 : 0 < i₁
  iJ : i₁ ≤ PrimeOrderBound n
  cop : k₁.Coprime n
  residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (k₁ * n) ≡ 1 [MOD l]
  im : ImageBigOrPrimeToEll L (red r)
  irL : Irr (Gal L ⊓ Gal (cyc l)) (red r)
  irM : Irr (Gal Mt ⊓ Gal (cyc l)) (red r)
  lc : ¬ l ∣ c
  l2 : l ≠ 2
  pn : n.Prime
  n2 : n ≠ 2
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P
  hE : (n - 1) / 2 + e' = (n * c - 1) / 2
  hw : ∀ j, w j = e' + j - hf c
  uA : A.Unitary
  bA : IsWeakBaseChangeOf π A

section
variable {l n c e' k₁ i₁ : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι w D θ W χ π r A)
include x

theorem n0 : 0 < n := x.pn.pos
theorem on : Odd n := x.fm.rg.odd
theorem odd_auxiliary_degree : Odd c := x.har.odd
theorem c0 : 0 < c := x.odd_auxiliary_degree.pos
theorem fK : Fd K := x.fm.rg.fd
theorem fL : Fd L := x.har.fdL
theorem kL : K ≤ L := mh1.le_of_fieldTower₃ x.twr
theorem dvL : IsSplitPlaceSetAwayFromEll l L D := mt1.isSplitPlaceSetAwayFromEll_of_le x.fK x.fL x.kL x.dv
theorem leM : Gal Mt ≤ Gal L := x.har.cap ▸ inf_le_left.trans (Gal_anti x.har.le)
theorem leI (P : Ideal Zb) : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L := inf_le_inf_left _ x.leM
theorem scD (hLo : PolarisedDeformation.K.Lo) : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P hP => by
  obtain ⟨e, ϑ, -, -, -, it⟩ := x.fm.ty P hP
  exact (hLo n K π P x.n0 x.fK x.fm.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it

theorem exact_inertial_type_residual (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) {P : Ideal Zb}
    (hP : P ∈ D) : ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound n < e ∧ e ≠ l ∧ IsDepthZeroSupercuspidalType A P e ϑ ∧ Tm Mt P e ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e) = n ∧ e.Coprime (GaloisComparison.qq Mt P) ∧ InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) ∧
      InT ι Mt P r (charPowerOrbit n (GaloisComparison.qq Mt P) ϑ) :=
  mt1.inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k₁) x.fm.rg x.twr x.uA x.bA x.att x.ss x.dv x.two (x.scD hLo) hP
    (x.fm.ty P hP) (x.locD P hP) x.cop x.n0 (x.qD P hP) (x.leI P) (by rw [x.iD P hP]; exact x.i0.ne') (by rw [x.iD P hP]; exact x.iJ)

theorem cmp (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hLo : PolarisedDeformation.K.Lo) : Cmp π ι r := by
  obtain ⟨P₀, h0, -⟩ := id x.two
  exact (hG l n K ι π P₀ x.fm.rg (x.dv.spl _ h0) (x.scD hLo P₀ h0) (x.dv.ne _ h0)).1 r x.att x.ss

theorem attached_known_form (hAt : PolarisedDeformation.K.At) : IsAttachedIntegerExponent A ι (hf n) r :=
  ((hAt l n K ι π (hf n) r x.n0 x.fm.rg.conjSelfDual₂.1 x.att).1 L A x.kL).1 x.bA

theorem polarised_gen (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hLo : PolarisedDeformation.K.Lo) : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp L) L (eps l) (gen r) := by
  have e : 2 * ((n - 1) / 2) = n - 1 := by obtain ⟨t, rfl⟩ := x.on; omega
  rw [e]
  exact mt1.polarisation_of_le x.fK.1 x.fL.1 x.kL fun s hs hn g hg => (x.cmp hG hLo).1 s hs hn g hg

theorem hE' : (((n - 1) / 2 : ℕ) + e' : ℤ) = hf (n * c) := by
  exact_mod_cast x.hE

theorem split_of_ell_mem : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P := fun P hP h =>
  mh1.spl_mono x.fK.1 x.fL.1 x.kL (x.ell P hP h)

theorem hw' : ∀ j, w j = (e' : ℤ) + j - hf c := x.hw

theorem known (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hAdq : H.TensorAdequacy) :
    ∃ B' : Cusp L (Fin (n * c)), Known L ι B' (tn r W) D ∧
      Big L (red (tn r W)) ∧ (∀ P ∈ D, DivAt True L P (tn r W) (tn r W)) ∧
      ∀ P ∈ D, TyM A l Mt P ∧ Irr (loc Mt P) (red r) ∧ Irr (loc L P) (red (tn r W)) := by
  have lp : l.Prime := Fact.out
  have up := hUp n K L π A x.fK x.twr x.fm.rg.conjSelfDual₂.1 x.uA x.bA
  have conjSelfDual₂ := up.2.1 x.fm.rg.conjSelfDual₂
  have att' : IsAttachedIntegerExponent A ι (((n - 1) / 2 : ℕ) : ℤ) r := x.attached_known_form hAt
  have ty : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n ∧ InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := fun P hP => by
    obtain ⟨e, ϑ, p1, j1, n1, t1, t2, t3, -, i1, -⟩ := x.exact_inertial_type_residual hUp hLo hGt hP
    exact ⟨e, ϑ, fun z => n1 ((Nat.prime_dvd_prime_iff_eq lp p1).1 z).symm, t1, t2, t3, i1⟩
  have tile : ∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1 := fun φ => by
    rw [(up.2.2.2.2.2.1 c).1 x.fm.ap φ]
    exact mh1.tile_ap x.odd_auxiliary_degree x.hw'
  have sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P := fun P hP h =>
    (up.2.2.2.2.2.2 P).2.1 (x.fm.sph P hP h (Set.notMem_empty _))
  obtain ⟨B', w0, rg, aB, cmp, lB, box, div, kn⟩ := mh1.core1 hInd hLo hG hShp x.har x.fil x.on x.fm.rg.one x.dvL x.two conjSelfDual₂ att'
    (x.polarised_gen hG hLo) x.hE' tile sph x.split_of_ell_mem ty
  have big : Big L (red (tn r W)) := by
    obtain ⟨P₀, h0, -⟩ := id x.two
    have hm := x.dv.max _ h0
    have hn := x.dv.ne _ h0
    obtain ⟨ea, ϑa, pa, ja, na, ta, tMa, oMa, cMa, iLa, iMa⟩ := x.exact_inertial_type_residual hUp hLo hGt h0
    exact ((hAdq l n c L M Mt L₂ σ ι e' w D θ W χ r P₀ ea x.pn x.n2 (fun h => (x.l2 h).elim)
      x.fL.1.fd (x.att.1.mono (Gal_anti x.kL)) ⟨pa, ja, na, hm, hn, ϑa, ta.1, ta.2.1, ta.2.2.1, iLa⟩ x.im).2 x.har x.fil x.imW
      x.dvL h0 ⟨pa, ja, na, hm, hn, ϑa, tMa, cMa, oMa, iMa⟩ (fun z => (x.lc z).elim)).1 x.irM
  have sh : ∀ P ∈ D, DivAt True L P (tn r W) (tn r W) ∧ TyM A l Mt P ∧
      Irr (loc Mt P) (red r) ∧ Irr (loc L P) (red (tn r W)) := fun P hP => by
    obtain ⟨e₀, ϑ, a, b, c', d, f⟩ := ty P hP
    obtain ⟨i1, i2, k', S, -, qk, p, hp, pP, z⟩ := hShp l n c e₀ L M Mt L₂ σ ι e' w D θ W χ r P ϑ
      x.har x.fil x.dvL hP (att'.1.mono loc_le) a b.1 c' b.2.1 b.2.2.1 d f
    refine ⟨⟨k', S, fun _ => ?_, e₀ * p, ?_, fun g hg => ⟨z g hg, z g hg⟩⟩, ⟨e₀, ϑ, a, b, c', d⟩, i1, i2⟩
    · rw [qk, x.qD P hP, mh1.residueCard_eq_of_split₂ x.kL (x.dv.max _ hP) (x.locD P hP), ← pow_mul]
      exact x.residueCard_pow_not_modEq_one P hP
    · rw [lp.dvd_mul]
      rintro (y | y)
      · exact a y
      · rw [Nat.prime_dvd_prime_iff_eq lp hp] at y
        subst y
        exact x.dv.ne _ hP pP
  exact ⟨B', kn big.1, big, fun P hP => (sh P hP).1, fun P hP => (sh P hP).2⟩
end Kx
end
end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1

section
variable {l n c e' k₁ i₁ : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι w D θ W χ π r A)
include x

lemma red_eq {ρ : Rep n (Ol l)} (eq : ∀ g ∈ Gal K, red ρ g = red r g) {g : G} (hg : g ∈ Gal L) :
    red (tn ρ W) g = red (tn r W) g := by
  rw [mt1.red_tensor, mt1.red_tensor]
  exact tensor_congr_apply (eq g (Gal_anti x.kL hg)) rfl

theorem aut (hUn : H.Uninducing) (hAt : PolarisedDeformation.K.At) {B' : Cusp L (Fin (n * c))}
    (kn : Known L ι B' (tn r W) D) (tyI : ∀ P ∈ D, TyM A l Mt P ∧ Irr (loc Mt P) (red r) ∧ Irr (loc L P) (red (tn r W)))
    {Y : TameTypeData l (n * c)} (dU : IsSplitPlaceSetAwayFromEll l L (Y.U L))
    {Ps : Ideal Zb → Prop} (h2 : ∀ (b : Bool) R, Tgt L R (tn r W) (D ∪ Y.U L) → (∀ P, Ps P → Y.S L b P R) →
      (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) → ∃ π, Out ι B' π R D (Y.U L) ∅ ∧ Y.Lev ι b π)
    {ρ : Rep n (Ol l)} (rep : IsRep (Gal K) ρ) (pol : Pol (kp K) K (eps l) (gen ρ)) (eq : ∀ g ∈ Gal K, red ρ g = red r g)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ Y.U L → (l : Zb) ∉ P → Unram K P ρ)
    (hS : ∀ P, Ps P → Y.S L false P (tn ρ W)) :
    ∃ A₂ : Cusp L (Fin n), Rg A₂ ∧ IsAttachedIntegerExponent A₂ ι (hf n) ρ ∧
      (∀ φ, multisetSumset (A₂.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (P ∉ D → P ∉ Y.U L → Sph A₂ P) ∧ (P ∈ D → IsSupercuspidalAt₂ A₂ P ∧ ∃ Y, IsPotentiallyPrincipalSeries A₂ P Y) ∧
        (P ∉ D → loc L P ≤ Gal Mt → P ∈ Y.T → ∃ X, IsUnlinkedPrincipalSeries A₂ P X) := by
  have kL := x.kL
  have isρ : IsRep (Gal L) ρ := rep.mono (Gal_anti kL)
  have e2 : 2 * ((n - 1) / 2) = n - 1 := by obtain ⟨t, rfl⟩ := x.on; omega
  have polρ : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp L) L (eps l) (gen ρ) := by
    rw [e2]
    exact mt1.polarisation_of_le x.fK.1 x.fL.1 kL fun s hs hn g hg => pol s hs hn g hg
  have e3 : 2 * ((n - 1) / 2) + 2 * e' = n * c - 1 := by
    have := x.hE
    obtain ⟨t, ht⟩ := x.on.mul x.odd_auxiliary_degree
    omega
  have pol' : Pol (kp L) L (eps l) (gen (tn ρ W)) := fun s hs hn g hg => by
    have := mt1.polarisation_tensor₂ polρ x.fil.pol s hs hn g hg
    rwa [e3] at this
  have tgt : Tgt L (tn ρ W) (tn r W) (D ∪ Y.U L) := by
    refine ⟨mt1.isRep_tensor₂ isρ x.fil.rep, pol', ⟨1, fun g hg => ?_⟩, fun P hP h hl g hg => ?_⟩
    · rw [← x.red_eq eq hg]; simp
    · exact mt1.tensor_eq_one_of_eq_one₂ _ _ g (unr P hP h hl g ⟨hg.1, Gal_anti kL hg.2⟩)
        ((x.fil.out P hP fun z => h (.inl z)).2.2 hl g hg)
  obtain ⟨B, ⟨w0, aB, sB, ut⟩, lev⟩ := h2 false _ tgt hS (fun h => absurd h (by simp))
  have gd : Gd B := fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (x.dvL.spl P h)
    · by_cases h' : P ∈ Y.U L
      · exact .inl (dU.spl P h')
      · exact .inr (sB P hP h h')
  have leK : ∀ {g : G} {P : Ideal Zb}, g ∈ loc Mt P → g ∈ Gal K := fun hg => Gal_anti kL (x.leM hg.2)
  obtain ⟨A₂, rgA, attA, infA, lA⟩ := hUn l n c ((n - 1) / 2) L M Mt L₂ σ ι e' w D ∅ θ W χ B B' A ρ r x.har x.fil x.on
    x.fm.rg.one x.dvL x.two x.split_of_ell_mem x.hE' w0 gd aB isρ polρ x.uA kn.w0.1.1 (x.attached_known_form hAt)
    ⟨W, θ, χ, w, x.fil, kn.att, fun _ _ _ _ _ _ => rfl⟩ (fun P hP => by
      obtain ⟨t, i1, i2⟩ := tyI P hP
      exact ⟨t, TensorProductLifting.irr_gen (mt1.irr_congr (fun g hg => (eq g (leK hg)).symm) i1),
        TensorProductLifting.irr_gen (mt1.irr_congr (fun g hg => (x.red_eq eq hg.2).symm) i2), fun _ => ut P hP (Set.notMem_empty _)⟩)
  refine ⟨A₂, rgA, attA, infA, fun P hP => ⟨fun d d' => (lA P hP).1 d (sB P hP d d'),
    fun d => (lA P hP).2.1 d (Set.notMem_empty _), fun d m hy => ?_⟩⟩
  have lv := lev P hy
  rw [if_neg (by simp)] at lv
  obtain ⟨ξ, -, hξ⟩ := lv
  exact ((lA P hP).2.2 d m).1 _ hξ

theorem desc (hDe : PolarisedDeformation.K.DescentAlongOneStep) (hUp : PolarisedDeformation.K.Up) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) {ρ : Rep n (Ol l)} (rep : IsRep (Gal K) ρ)
    (pol : Pol (kp K) K (eps l) (gen ρ)) (ir : Irr (Gal L ⊓ Gal (cyc l)) (red ρ)) {A₂ : Cusp L (Fin n)}
    (rg : Rg A₂) (att : IsAttachedIntegerExponent A₂ ι (hf n) ρ) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ A₂ P) (sp : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph A₂ P)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → ¬ Spl K P → Unram K P ρ) :
    ∃ π'' : Cusp K (Fin n), Rg π'' ∧ IsAttachedIntegerExponent π'' ι (hf n) ρ ∧ ∀ P ∈ D, IsSupercuspidalAt₂ π'' P := by
  have irL := TensorProductLifting.irr_gen ir
  have e2 : 2 * ((n - 1) / 2) = n - 1 := by obtain ⟨t, rfl⟩ := x.on; omega
  have kL := x.kL
  have key : ∀ a, FieldTower₃ a L → FieldTower₃ K a → ∃ (_ : NumberField a) (p : Cusp a (Fin n)), Rg p ∧ IsAttachedIntegerExponent p ι (hf n) ρ ∧ (∀ P ∈ D, IsSupercuspidalAt₂ p P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph p P := by
    intro a t
    induction t using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ⟨inferInstance, A₂, rg, att, sc, sp⟩
    | @head a a' st t ih =>
      intro ta
      obtain ⟨d, st⟩ := st
      have fa := st.1
      have fa' := st.2.1
      have := mt1.nf fa
      have := mt1.nf fa'
      have aa' := st.2.2.2.1
      have ka := mh1.le_of_fieldTower₃ ta
      have la := mh1.le_of_fieldTower₃ t
      obtain ⟨_, p', rg', att', sc', sp'⟩ := ih (ta.tail ⟨d, st⟩)
      obtain ⟨P₀, h0, -⟩ := id x.two
      have splUp : ∀ {P : Ideal Zb}, Spl K P → Spl a P := fun h => mh1.spl_mono x.fK.1 fa.1 ka h
      have polA : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp a) a (eps l) (gen ρ) := by
        rw [e2]
        exact mt1.polarisation_of_le x.fK.1 fa.1 ka fun s hs hn g hg => pol s hs hn g hg
      have irA : ∀ b : Fld, b ≤ L → Irr (Gal b) (gen ρ) := fun b hb => irL.mono (inf_le_left.trans (Gal_anti hb))
      obtain ⟨p, rgp, bc, attp⟩ := hDe l n d ((n - 1) / 2) a a' ι p' ρ P₀ st rg'
        (.inr fun P hP hl => splUp (x.ell P hP hl)) (rep.mono (Gal_anti ka)) polA (irA a' la) att' (splUp (x.dv.spl _ h0)) (sc' _ h0)
        (x.dv.ne _ h0) (fun P hP => (sp' P hP).imp_left splUp)
      have tw : FieldTower₃ a a' := .tail .refl ⟨d, st⟩
      have up := hUp n a a' p p' fa tw rgp.conjSelfDual₂.1 rg'.conjSelfDual₂.1 bc
      have scp : ∀ P ∈ D, IsSupercuspidalAt₂ p P := fun P hP => (up.2.2.2.2.2.2 P).2.2.2.2.2.1 (sc' P hP)
      refine ⟨inferInstance, p, rgp, attp, scp, fun P hP => ?_⟩
      by_cases hs : Spl K P
      · exact .inl hs
      · right
        have hl : (l : Zb) ∉ P := fun z => hs (x.ell P hP z)
        obtain ⟨P', h', -, f⟩ := mh1.two_far x.two hP
        have sph' : Sph p' P := (sp' P hP).resolve_left hs
        refine (hGt l n a ι p ρ P P' rgp attp (splUp (x.dv.spl _ h')) (scp _ h') (x.dv.ne _ h') f
          (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (irA a (aa'.trans la))) hP hl).2 a' p' tw rg'.conjSelfDual₂.1 bc sph' fun g hg => ?_
        exact unr P hP hs g ⟨hg.1, Gal_anti ka hg.2⟩
  obtain ⟨_, p, h1, h2, h3, -⟩ := key K x.twr .refl
  exact ⟨p, h1, h2, h3⟩
end Kx
end
end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

lemma chi_hom {ι : Ql l ≃+* ℂ} {H : Subgroup G} {ρ : Rep n (Ol l)} (hom : IsHom H ρ) {χ : Fin n → G → ℂ}
    {Y : GL (Fin n) (Ql l)} (e : ∀ g ∈ H, (Y * gen ρ g * Y⁻¹).val.map ι = Matrix.diagonal fun j => χ j g) :
    ∃ f : Fin n → H →* ℂ, (∀ j (g : H), f j g = χ j g) ∧
      ∀ g : H, ∑ j, χ j g = ι (gen ρ g).val.trace := by
  have mul : ∀ a ∈ H, ∀ b ∈ H, gen ρ (a * b) = gen ρ a * gen ρ b := fun a ha b hb => by
    simp only [gen]; rw [hom a ha b hb, map_mul]
  have one : gen ρ 1 = 1 := by
    have := mul 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have dm : ∀ a ∈ H, ∀ b ∈ H, ∀ j, χ j (a * b) = χ j a * χ j b := fun a ha b hb j => by
    have h1 := e _ (mul_mem ha hb)
    have h2 : (Y * gen ρ (a * b) * Y⁻¹).val = (Y * gen ρ a * Y⁻¹).val * (Y * gen ρ b * Y⁻¹).val := by
      rw [mul a ha b hb, ← Units.val_mul]; congr 1; group
    rw [h2, Matrix.map_mul, e a ha, e b hb, Matrix.diagonal_mul_diagonal] at h1
    exact (congrFun (Matrix.diagonal_injective h1) j).symm
  have d1 : ∀ j, χ j 1 = 1 := fun j => by
    have h1 := e 1 (one_mem _)
    rw [one] at h1
    have h2 : (Y * 1 * Y⁻¹ : GL (Fin n) (Ql l)) = 1 := by group
    rw [h2] at h1
    have := congrFun (congrFun h1 j) j
    simpa using this.symm
  refine ⟨fun j => ⟨⟨fun g => χ j g, d1 j⟩, fun a b => dm a a.2 b b.2 j⟩, fun _ _ => rfl, fun g => ?_⟩
  have h1 := congrArg Matrix.trace (e g g.2)
  rw [Matrix.trace_diagonal] at h1
  rw [← h1]
  have t : (Y * gen ρ g * Y⁻¹).val.trace = (gen ρ g).val.trace := by
    simp only [Units.val_mul]
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [← t]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

theorem inertialType_of_trace_eq {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {ρ ρ₁ : Rep n (Ol l)} {Y X : Multiset (G → ℂ)}
    (a : InT ι K P ρ Y) (b : InT ι K P ρ₁ X) (hom : IsHom (Ine P ⊓ Gal K) ρ) (hom₁ : IsHom (Ine P ⊓ Gal K) ρ₁)
    (tr : ∀ g ∈ Ine P ⊓ Gal K, (gen ρ g).val.trace = (gen ρ₁ g).val.trace) : InT ι K P ρ X := by
  refine mt1.inertialType_of_rel a ?_
  obtain ⟨χ, Z, e1, e2⟩ := a
  obtain ⟨χ', Z', e1', e2'⟩ := b
  obtain ⟨f, hf, sf⟩ := chi_hom hom e2
  obtain ⟨f', hf', sf'⟩ := chi_hom hom₁ e2'
  have hm := multiset_monoidHom_eq_of_sum_eq f f' fun g => by
    simp only [hf, hf', sf, sf', tr g g.2]
  rw [← e1, ← e1', Multiset.rel_map]
  have := Multiset.rel_map.1 (Multiset.rel_eq.2 hm)
  refine this.mono fun i _ j _ h g hg => ?_
  have := DFunLike.congr_fun h ⟨g, hg⟩
  rwa [hf, hf'] at this

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι w D θ W χ π r A)
include x

theorem concl (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLo : PolarisedDeformation.K.Lo) {ρ ρ₀ : Rep n (Ol l)} {π'' : Cusp K (Fin n)}
    {A₂ : Cusp L (Fin n)} {Zs : Set (Ideal Zb)} (rep : IsRep (Gal K) ρ) (rg : Rg π'') (att : IsAttachedIntegerExponent π'' ι (hf n) ρ)
    (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π'' P) (irK : Irr (Gal K) (gen ρ)) (rgA : Rg A₂) (attA : IsAttachedIntegerExponent A₂ ι (hf n) ρ)
    (tile : ∀ φ, multisetSumset (A₂.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1)
    (hsph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ Zs → Sph A₂ P) (hD : ∀ P ∈ D, ∃ Y, IsPotentiallyPrincipalSeries A₂ P Y)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ Zs → (l : Zb) ∉ P → Unram K P ρ)
    (hTr : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal K, (gen ρ g).val.trace = (gen r g).val.trace)
    {w₀ : Ideal Zb} {X₀ : Multiset (G → ℂ)} (mw : w₀.IsMaximal) (lw : (l : Zb) ∉ w₀) (hPw : ∃ X, IsUnlinkedPrincipalSeries A₂ w₀ X)
    (Iw : Ine w₀ ⊓ Gal K ≤ Gal L) (iT : InT ι K w₀ ρ₀ X₀) (h₀ : IsHom (Ine w₀ ⊓ Gal K) ρ₀)
    (hTw : ∀ g ∈ Ine w₀ ⊓ Gal K, (gen ρ g).val.trace = (gen ρ₀ g).val.trace) :
    HasArithmeticProgressionWeights π'' c ∧ IsPotentiallyPrincipalSeries π'' w₀ X₀ ∧ (∀ P ∈ D, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ Zs → Sph π'' P := by
  have kL := x.kL
  have fK := x.fK
  have fL := x.fL
  have uA := rgA.conjSelfDual₂.1
  have u'' := rg.conjSelfDual₂.1
  have bc : IsWeakBaseChangeOf π'' A₂ := ((hAt l n K ι π'' (hf n) ρ x.n0 u'' att).1 L A₂ kL).2 attA
  have up := hUp n K L π'' A₂ fK x.twr u'' uA bc
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ρ) := AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK
  have gt : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (∀ X, IsPotentiallyPrincipalSeries π'' P X → InT ι K P ρ X ∧ ∀ X', InT ι K P ρ X' → IsPotentiallyPrincipalSeries π'' P X') ∧
      ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf π'' π' → Sph π' P →
        Unram K P ρ → Sph π'' P := fun P hP hl => by
    obtain ⟨P', h', -, f⟩ := mh1.two_far x.two hP
    exact hGt l n K ι π'' ρ P P' rg att (x.dv.spl _ h') (sc _ h') (x.dv.ne _ h') f ss hP hl
  have hom : ∀ P : Ideal Zb, IsHom (Ine P ⊓ Gal K) ρ := fun P a ha b hb => rep.1 a ha.2 b hb.2
  have homr : ∀ P : Ideal Zb, IsHom (Ine P ⊓ Gal K) r := fun P a ha b hb => x.att.1.1 a ha.2 b hb.2
  have ap : HasArithmeticProgressionWeights π'' c := by
    refine (up.2.2.2.2.2.1 c).2 fun φ => PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) ?_
      ((tile φ).trans (mh1.tile_ap x.odd_auxiliary_degree x.hw').symm)
    intro z
    have := congrArg Multiset.card z
    simp only [Multiset.card_map, Multiset.card_zero, Finset.card_val, Finset.card_univ, Fintype.card_fin] at this
    exact x.c0.ne' this
  refine ⟨ap, ?_, fun P hP e ϑ he ty => ?_, fun P hP d z => ?_⟩
  · obtain ⟨X, hX⟩ := hPw
    have p1 := ((hLo n L A₂ w₀ x.n0 fL uA).2.2.2.2.2.2.2.1 X hX).1
    have p2 := (up.2.2.2.2.2.2 w₀).2.2.2.2.2.2.1 X Iw p1
    have g := (gt w₀ mw lw).1 X p2
    exact g.2 _ (inertialType_of_trace_eq g.1 iT (hom _) h₀ hTw)
  · obtain ⟨X, hX⟩ := hD P hP
    have p2 := ((up.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (x.locD P hP)).2.2.2.1 X |>.2 hX
    have g := (gt P (x.dv.max P hP) (x.dv.ne P hP)).1 X p2
    obtain ⟨P', h', -, f⟩ := mh1.two_far x.two (x.dv.max P hP)
    have iT' := ((hGt l n K ι π r P P' x.fm.rg x.att (x.dv.spl _ h') (x.scD hLo _ h') (x.dv.ne _ h') f x.ss (x.dv.max P hP) (x.dv.ne P hP)).1 _ ty.2.2.2).1
    exact ⟨ty.1, ty.2.1, ty.2.2.1, g.2 _ (inertialType_of_trace_eq g.1 iT' (hom _) (homr _) (hTr P hP))⟩
  · have hs := hsph P hP d z
    by_cases hl : (l : Zb) ∈ P
    · exact ((up.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (x.localGroupLeGaloisGroupOfMem P hP hl)).1 hs
    · exact (gt P hP hl).2 L A₂ x.twr uA bc hs (unr P hP d z hl)
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

def Sw (l : ℕ) (K : Fld) (D : Set (Ideal Zb)) (w : Ideal Zb) : Set (Ideal Zb) :=
  {P | P ∈ D ∨ (∃ g ∈ Gal (kp K), P = g • w) ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)}

lemma cyc_conj (g : G) {h : G} (hh : h ∈ Gal (cyc l)) : g * h * g⁻¹ ∈ Gal (cyc l) :=
  mem_Gal_cyc.2 fun z hz => by
    have e : (g⁻¹ z) ^ l = 1 := by rw [← map_pow, hz, map_one]
    have := mem_Gal_cyc.1 hh _ e
    simp only [AlgEquiv.mul_apply, this]
    simp

theorem exists_field_red_locally_trivial (hFl : PolarisedDeformation.K.Fl) {K X : Fld} (fd : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    {D : Set (Ideal Zb)} (dv : IsSplitPlaceSetAwayFromEll l K D) {w : Ideal Zb} (mw : w.IsMaximal) (wD : w ∉ D) (lw : (l : Zb) ∉ w)
    (Dw : Dec w ≤ Gal K) {r : Rep n (Ol l)} (rep : IsRep (Gal K) r) (uw : Unram K w (red r)) :
    ∃ (K₁ : Fld) (T : Finset (Ideal Zb)), FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois (kp K) (kp K₁) X ∧ LinearlyDisjointFromGalois K K₁ X ∧
      GreenbergWilesCohomology.Reps (kp K) T ∧ w ∈ T ∧ (∀ P ∈ T, P ∈ Sw l K D w) ∧
      (∀ P ∈ Sw l K D w, ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q) ∧
      (∀ P, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      (∀ g ∈ Gal (kp K), Spl K₁ (g • w) ∧ Ine (g • w) ⊓ Gal K ≤ Gal K₁) ∧
      ∀ s ∈ Gal K, ∀ x ∈ loc K₁ (s • w), red r x = 1 ∧ x ∈ Gal (cyc l) := by
  have lp : l.Prime := Fact.out
  have fK := fd.1.fd
  obtain ⟨N₁, fN, hN⟩ := AutomorphyLiftingStatement.exists_ker' fK rep
  let Nw : Fld := N₁ ⊔ cyc l
  have fNw : FiniteDimensional ℚ Nw := fd_sup fN (fd_cyc lp.pos)
  obtain ⟨p, hp, hpw⟩ := CharactersWithLocalConditions.exists_prime_under w
  have pl : p ≠ l := fun e => lw (e ▸ hpw)
  obtain ⟨B₀, hB₀⟩ := dv.fin
  let B : Finset ℕ := insert l (insert p B₀)
  have hS : ∀ P, P ∈ Sw l K D w → P.IsMaximal ∧ ¬ Off B P := by
    rintro P (h | ⟨g, hg, rfl⟩ | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun q hq => o q (by simp [B, hq])⟩
    · exact ⟨smul_max g mw, fun o => o p (by simp [B]) hp (mh1.nat_mem_smul.2 hpw)⟩
    · exact ⟨h, fun o => o l (by simp [B]) lp h'⟩
  obtain ⟨T, hs, hT, hpair, hcov⟩ := th2.exists_representatives_superset (th2.finiteDimensional_kp₂ fK) (· ∈ Sw l K D w) B hS {w}
    (by simp [Sw]; exact .inr (.inl ⟨1, one_mem _, by simp⟩)) (by simp)
  have wT : w ∈ T := hs (by simp)
  have rT : GreenbergWilesCohomology.Reps (kp K) T := ⟨fun P hP => (hS P (hT P hP)).1, hpair⟩
  let Nf : Ideal Zb → Fld := fun P => if P = w then Nw else ⊥
  obtain ⟨K₁, t1, f1, d1, d2, h5⟩ := hFl.1 K X T Nf fd fX gX rT fun P hP => by
    by_cases e : P = w
    · subst e
      have : Nf P = Nw := if_pos rfl
      rw [this]
      refine ⟨fNw, fun g hg h hh => ?_⟩
      have gK : g ∈ Gal K := Dw hg.1
      obtain ⟨a, b⟩ := mem_Gal_sup.1 hh.2
      refine mem_Gal_sup.2 ⟨(hN _).2 ⟨mul_mem (mul_mem gK hh.1.2) (inv_mem gK), ?_⟩, ?_⟩
      · have hK := ((hN h).1 a)
        have hr := rep.1.red
        rw [hr _ (mul_mem gK hK.1) _ (inv_mem gK), hr g gK h hK.1, hK.2, mul_one, hr.inv gK, mul_inv_cancel]
      · exact cyc_conj g b
    · have : Nf P = ⊥ := if_neg e
      rw [this]
      exact ⟨inferInstance, fun g _ x _ => Gal_bot _⟩
  have fw : Nf w = Nw := if_pos rfl
  have cov : ∀ P ∈ Sw l K D w, ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q := fun P hP => by
    obtain ⟨Q, hQ, g, hg, e⟩ := hcov P hP
    exact ⟨Q, hQ, g, hg, e⟩
  refine ⟨K₁, T, t1, f1, d1, d2, rT, wT, hT, cov, fun P hP => ?_, fun g hg => ⟨(h5 w wT g hg).1, fun x hx => ?_⟩,
    fun s hs' x hx => ?_⟩
  · have hPS : P ∈ Sw l K D w := hP.elim .inl fun h => .inr (.inr h)
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cov P hPS
    have Qw : Q ≠ w := fun e => by
      subst e
      rcases hP with h | h
      · have := dv.inv _ h g⁻¹ (inv_mem hg)
        simp at this
        exact wD this
      · exact lw (mh1.nat_mem_smul.1 h.2)
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have fQ : Nf Q = ⊥ := if_neg Qw
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [mh1.loc_smul fd.1 hg]
    have := b (g⁻¹ * x * g)
    rw [fQ] at this
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨-, b⟩ := h5 w wT g hg
    rw [fw] at b
    have yI : g⁻¹ * x * g ∈ Ine w := mem_Ine_smul.1 hx.1
    have yD : g⁻¹ * x * g ∈ Dec w := Ideal.inertia_le_stabilizer w yI
    have yK := Dw yD
    have y1 : g⁻¹ * x * g ∈ Gal N₁ := (hN _).2 ⟨yK, by
      have := uw _ ⟨yI, yK⟩
      exact this⟩
    have y2 : g⁻¹ * x * g ∈ Gal (cyc l) := mem_Gal_cyc.2 fun z hz =>
      LocalLiftingRing.B.inertia_fixes_rootOfUnity₃ mw hp hpw ((Nat.coprime_primes lp hp).2 pl.symm) hz yI
    have := (b _).2 ⟨⟨yD, yK⟩, mem_Gal_sup.2 ⟨y1, y2⟩⟩
    have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [e] at this
    exact this.2
  · have sK : s ∈ Gal (kp K) := Gal_anti inf_le_left hs'
    obtain ⟨-, b⟩ := h5 w wT s sK
    rw [fw] at b
    have e : s * (s⁻¹ * x * s) * s⁻¹ = x := by group
    have y := (b (s⁻¹ * x * s)).1 (by rw [e]; exact hx)
    obtain ⟨y1, y2⟩ := mem_Gal_sup.1 y.2
    have xK : x ∈ Gal K := Gal_anti (mh1.le_of_fieldTower₃ t1) hx.2
    have hr := rep.1.red
    refine ⟨?_, ?_⟩
    · have h1 := ((hN _).1 y1).2
      rw [hom_conj hr hs' xK] at h1
      have : red r x = red r s * 1 * (red r s)⁻¹ := by
        rw [← h1]; group
      simpa using this
    · rw [← e]
      exact cyc_conj s y2

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

def Zs (K : Fld) (w : Ideal Zb) : Set (Ideal Zb) := {P | ∃ g ∈ Gal (kp K), P = g • w}

theorem stage1 (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hLo : PolarisedDeformation.K.Lo) (hIm : H.ImUp)
    {m k a : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)}
    {w : Ideal Zb} (hn : n.Prime) (hm : m.Prime) (m2 : m ≠ 2) (mn : m ≤ n) (hk : k = 1 ∨ k.Prime) (ok : Odd k) (km : k ≠ m)
    (kn : k ≠ n) (a2 : a ≤ 2) (an : a = 2 → n ≠ m) (lc : ¬ l ∣ m ^ a * k) (l2 : l ≠ 2)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P)
    (residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (n * m * k) ≡ 1 [MOD l]) (fm : IsTypedIwahoriForm π (m ^ a * k) l D ∅) (att : IsAttachedIntegerExponent π ι (hf n) r)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (im : ImageBigOrPrimeToEll K (red r)) (ir : Irr (Gal K ⊓ Gal (cyc l)) (red r))
    (mw : w.IsMaximal) (wD : w ∉ D) (lw : (l : Zb) ∉ w) (Dw : Dec w ≤ Gal K) (uw : Unram K w (red r)) :
    ∃ (L M Mt L₂ : Fld) (_ : NumberField L) (_ : NumberField M) (σ : Fin (m ^ a * k) → G) (θ : G → (Ol l)ˣ)
      (W : Rep (m ^ a * k) (Ol l)) (χ : Cusp M (Fin 1)) (wt : Fin (m ^ a * k) → ℤ) (e' : ℕ) (A : Cusp L (Fin n))
      (T : Finset (Ideal Zb)), Kx l n (m ^ a * k) e' (m ^ (a - 1) * k) (m ^ min a 1) K L M Mt L₂ σ ι wt D θ W χ π r A ∧
      GreenbergWilesCohomology.Reps (kp K) T ∧ w ∈ T ∧ (∀ P ∈ T, P ∈ Sw l K D w) ∧ (∀ P ∈ Sw l K D w, ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q) ∧
      IsSplitPlaceSetAwayFromEll l L (Zs K w) ∧ (∀ P ∈ Zs K w, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal Mt ∧ ∀ x ∈ loc L P, red W x = 1) ∧
      ∀ s ∈ Gal K, ∀ x ∈ loc L (s • w), red r x = 1 ∧ x ∈ Gal (cyc l) := by
  have lp : l.Prime := Fact.out
  obtain ⟨dv, two, hq⟩ := dg
  have rg := fm.rg
  have on := rg.odd
  have n1 := rg.one
  have fdK := rg.fd
  have n0 : 0 < n := by omega
  have hU := rg.conjSelfDual₂.1
  have mo : Odd m := hm.odd_of_ne_two m2
  have oc : Odd (m ^ a * k) := mo.pow.mul ok
  obtain ⟨X, fX, gX, KX, -, -, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨K₁, T, t1, f1, d1, d2, rT, wT, tS, cT, lDl, lw1, lw2⟩ := exists_field_red_locally_trivial hFl fdK fX gX' dv mw wD lw Dw att.1 uw
  have le1 := mh1.le_of_fieldTower₃ t1
  have : NumberField K₁ := mt1.nf f1
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := ⟨dv.max, fun P h => (lDl P (.inl h)).1, dv.ne, dv.fin, fun P h g hg =>
    dv.inv P h g (Gal_anti (mh1.maximalReal_mono le1) hg)⟩
  have lk1 : ∀ P, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc K P ≤ Gal K₁ := fun P h =>
    (lDl P h).2 ▸ loc_le
  have q1 : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => mh1.residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P (.inl h))
  have dZ : IsSplitPlaceSetAwayFromEll l K₁ (Zs K w) := by
    obtain ⟨p, hp, hpw⟩ := CharactersWithLocalConditions.exists_prime_under w
    refine ⟨?_, ?_, ?_, ⟨{p}, ?_⟩, ?_⟩
    · rintro _ ⟨g, -, rfl⟩; exact smul_max g mw
    · rintro _ ⟨g, hg, rfl⟩; exact (lw1 g hg).1
    · rintro _ ⟨g, -, rfl⟩ z; exact lw (mh1.nat_mem_smul.1 z)
    · rintro _ ⟨g, -, rfl⟩ o; exact o p (by simp) hp (mh1.nat_mem_smul.2 hpw)
    · rintro _ ⟨g, hg, rfl⟩ g' hg'
      exact ⟨g' * g, mul_mem (Gal_anti (mh1.maximalReal_mono le1) hg') hg, by rw [mul_smul]⟩
  have dis : Disjoint D (Zs K w) := Set.disjoint_left.2 fun P hP ⟨g, hg, e⟩ => by
    have := dv.inv P hP g⁻¹ (inv_mem hg)
    rw [e] at this
    simp at this
    exact wD this
  obtain ⟨e', he'⟩ : ∃ e', e' = (n * (m ^ a * k) - 1) / 2 - (n - 1) / 2 := ⟨_, rfl⟩
  have hE : (n - 1) / 2 + e' = (n * (m ^ a * k) - 1) / 2 := by
    have : n ≤ n * (m ^ a * k) := Nat.le_mul_of_pos_right _ oc.pos
    omega
  obtain ⟨wt, hw⟩ : ∃ wt : Fin (m ^ a * k) → ℤ, ∀ j, wt j = e' + j - hf (m ^ a * k) := ⟨_, fun _ => rfl⟩
  obtain ⟨P₀, h0, -⟩ := id two
  have qm : ∀ P ∈ D, GaloisComparison.qq K₁ P ≡ 1 [MOD m] := fun Q h => by
    rw [q1 Q h]
    exact (hq Q h).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by omega)) 4)
  obtain ⟨L, M, Mt, L₂, iM, σ, θ, W, χ, tL, -, dj2, dj3, har, sL, zL, hD, fil, imw⟩ :=
    mt1.fillW (e := e') hF hS hFl ι hm m2 hk ok km a2 (fun z => (lc z).elim) f1
    (fd_sup fX inferInstance) (mh1.galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right)) dv1 qm kD ⟨_, h0⟩ dZ dis
    (fun P hP hl => (lDl P (.inr ⟨hP, hl⟩)).1) (mh1.w_sym oc hw)
  have fL := har.fdL
  have iL : NumberField L := mt1.nf fL
  have le2 := mh1.le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have tKL : FieldTower₃ K L := t1.trans tL
  have sK : ∀ P, (P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) → loc K P ≤ Gal L := fun P h =>
    (lDl P h).2 ▸ sL P h
  have scD : ∀ Q ∈ D, IsSupercuspidalAt₂ π Q := fun Q h => by
    obtain ⟨e, ϑ, -, -, -, it⟩ := fm.ty Q h
    exact (hLo n K π Q n0 fdK hU).2.2.2.2.2.2.2.2.1 e ϑ it
  obtain ⟨A, uA, bA⟩ := hBc n K L π P₀ n0 fdK tKL hU (scD _ h0) (sK P₀ (.inl h0))
  have d2' : LinearlyDisjointFromGalois K L X := mh1.disj_trans d2 (mh1.disj_mono dj2 le_sup_left)
  have d3 : LinearlyDisjointFromGalois K Mt X := mh1.disj_trans d2 (mh1.disj_mono dj3 le_sup_left)
  obtain ⟨-, im1, ir1⟩ := up X L le_rfl leL d2'
  obtain ⟨-, -, ir2⟩ := up X Mt le_rfl (leL.trans (mh1.harrisFields_base_le_top har)) d3
  have pw : (m ^ (a - 1) * k).Coprime n := by
    refine Nat.Coprime.mul_left ?_ ?_
    · rcases (by omega : a - 1 = 0 ∨ a = 2) with z | z
      · simp [z]
      · subst z
        simpa using (Nat.coprime_primes hm hn).2 (an rfl).symm
    · rcases hk with rfl | hk
      · simp
      · exact (Nat.coprime_primes hk hn).2 kn
  have noq' : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m ^ (a - 1) * k * n) ≡ 1 [MOD l] := fun P hP z => by
    refine residueCard_pow_not_modEq_one P hP ?_
    rcases (by omega : a - 1 = 0 ∨ a = 2) with e | e
    · rw [e] at z
      simp only [pow_zero, one_mul] at z
      have := z.pow m
      rw [← pow_mul, one_pow] at this
      have e2 : k * n * m = n * m * k := by ring
      rwa [e2] at this
    · subst e
      have e2 : m ^ (2 - 1) * k * n = n * m * k := by simp; ring
      rwa [e2] at z
  have x : Kx l n (m ^ a * k) e' (m ^ (a - 1) * k) (m ^ min a 1) K L M Mt L₂ σ ι wt D θ W χ π r A :=
    { fm := fm, att := att, ss := ss, dv := dv, two := two, twr := tKL, har := har, fil := fil, imW := imw
      locD := fun P h => sK P (.inl h), localGroupLeGaloisGroupOfMem := fun P hP hl => sK P (.inr ⟨hP, hl⟩)
      qD := fun P h => by
        rw [(hD P h).1, mh1.residueCard_eq_of_split₂ le2 (dv.max P h) (sL P (.inl h))]
      iD := fun P h => by
        rw [mh1.inertia_inf_gal_eq_of_decomposition_le le2 (sL P (.inl h))]
        exact (hD P h).2
      i0 := pow_pos hm.pos _
      iJ := by
        have a1 : m ^ min a 1 ≤ m := by
          rcases Nat.eq_zero_or_pos a with rfl | z
          · rw [Nat.zero_min, pow_zero]; exact hm.pos
          · simp [show min a 1 = 1 by omega]
        exact a1.trans (mn.trans (mt1.le_primeOrderBound n))
      cop := pw
      residueCard_pow_not_modEq_one := noq', im := im1 im, irL := ir1 ir, irM := ir2 ir, lc := lc, l2 := l2, pn := hn
      n2 := fun z => by subst z; exact absurd on (by decide)
      ell := fun P hP hl _ hg => ell P hP hl hg.1
      hE := hE, hw := hw, uA := uA, bA := bA }
  refine ⟨L, M, Mt, L₂, iL, iM, σ, θ, W, χ, wt, e', A, T, x, rT, wT, tS, cT, mt1.isSplitPlaceSetAwayFromEll_of_le f1 fL le2 dZ, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    have z := zL _ ⟨g, hg, rfl⟩
    exact ⟨fun y hy => z.1 ⟨hy.1, (lw1 g hg).2 hy⟩, z.2.1, z.2.2⟩
  · exact fun s hs y hy => lw2 s hs y (loc_mono le2 hy)

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

theorem reps_K {K L : Fld} (fK : Fd K) (fL : Fd L) (KL : K ≤ L) {T₀ T : Finset (Ideal Zb)} (r0 : GreenbergWilesCohomology.Reps (kp L) T₀)
    (h : ∀ P ∈ T₀, ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q) :
    ∃ T₁ : Finset (Ideal Zb), GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, ∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q) ∧
      (∀ P ∈ T₀, ∃ P' ∈ T₁, Same (kp L) P' P) ∧ (∀ P ∈ T₁, ∃ P' ∈ T₀, Same (kp L) P' P) ∧
      ∀ P ∈ T₀, (∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q) → P ∈ T₁ := by
  obtain ⟨c, hc⟩ := mh1.exists_conj
  have cL : c ∈ Gal (kp L) := kb.conj_mem hc
  have cK : c ∈ Gal (kp K) := kb.conj_mem hc
  have cnK : c ∉ Gal K := fK.1.cx c hc
  let f : Ideal Zb → Ideal Zb := fun P => if (∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q) then P else c • P
  have sf : ∀ P, Same (kp L) P (f P) := fun P => by
    by_cases e : ∃ Q ∈ T, ∃ s ∈ Gal K, P = s • Q
    · simp only [f, if_pos e]; exact Same.refl _ _
    · simp only [f, if_neg e]; exact ⟨c, cL, rfl⟩
  refine ⟨T₀.image f, ⟨fun P hP => ?_, fun P hP P' hP' s => ?_⟩, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun P hP e => ?_⟩
  · obtain ⟨P₀, h0, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨g, hg, e⟩ := sf P₀
    rw [e]
    exact smul_max g (r0.1 _ h0)
  · obtain ⟨P₀, h0, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨P₁, h1, rfl⟩ := Finset.mem_image.1 hP'
    rw [r0.2 _ h0 _ h1 (((sf P₀).trans s).trans (sf P₁).symm)]
  · obtain ⟨P₀, h0, rfl⟩ := Finset.mem_image.1 hP
    by_cases e : ∃ Q ∈ T, ∃ s ∈ Gal K, P₀ = s • Q
    · simp only [f, if_pos e]; exact e
    · simp only [f, if_neg e]
      obtain ⟨Q, hQ, g, hg, rfl⟩ := h P₀ h0
      have gK : g ∉ Gal K := fun z => e ⟨Q, hQ, g, z, rfl⟩
      exact ⟨Q, hQ, c * g, fK.1.two c cK g hg cnK gK, by rw [mul_smul]⟩
  · exact ⟨f P, Finset.mem_image_of_mem f hP, (sf P).symm⟩
  · obtain ⟨P₀, h0, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨P₀, h0, sf P₀⟩
  · have : f P = P := if_pos e
    rw [← this]
    exact Finset.mem_image_of_mem f hP

lemma pow_pow_injective_and_pow_eq_one {ι : Ql l ≃+* ℂ} {x : ℂˣ} {q : ℕ} (hx : orderOf x = l) (ho : orderOf (q : ZMod l) = n) :
    Function.Injective (fun j : Fin n => ι.symm ((x ^ q ^ j.val : ℂˣ) : ℂ)) ∧
      ∀ j : Fin n, (ι.symm ((x ^ q ^ j.val : ℂˣ) : ℂ)) ^ l = 1 := by
  have lp : l.Prime := Fact.out
  refine ⟨fun a b e => ?_, fun j => ?_⟩
  · have e1 : ((x ^ q ^ a.val : ℂˣ) : ℂ) = ((x ^ q ^ b.val : ℂˣ) : ℂ) := ι.symm.injective e
    have e2 := Units.ext e1
    rw [pow_eq_pow_iff_modEq, hx] at e2
    have e3 : ((q : ZMod l)) ^ a.val = (q : ZMod l) ^ b.val := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 e2
      simpa using this
    have inj := pow_injOn_Iio_orderOf (x := (q : ZMod l))
    rw [ho] at inj
    exact Fin.ext (inj a.2 b.2 e3)
  · rw [← map_pow]
    have : (x ^ q ^ j.val) ^ l = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← hx, pow_orderOf_eq_one, one_pow]
    have e : ((x ^ q ^ j.val : ℂˣ) : ℂ) ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, this]; rfl
    rw [e, map_one]

theorem ord_tau {K L : Fld} {w : Ideal Zb} {s τ : G} {θ : G → ℂˣ} (hs : s ∈ Gal K) (KL : K ≤ L)
    (lg : TameTaylorWilesSystems.GeneratesProLInertia l L (s • w) τ) (tm : Tm K w l θ) (hI : Ine (s • w) ⊓ Gal K ≤ Gal L) :
    orderOf (θ (s⁻¹ * τ * s)) = l := by
  have lp : l.Prime := Fact.out
  have mem : ∀ x ∈ Ine (s • w) ⊓ Gal L, s⁻¹ * x * s ∈ Ine w ⊓ Gal K := fun x hx =>
    ⟨mem_Ine_smul.1 hx.1, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hs) (Gal_anti KL hx.2)) hs⟩
  obtain ⟨-, hτ⟩ := id lg
  obtain ⟨N₀, fN, hN⟩ := tm.2.1
  obtain ⟨N₁, f1, b1, c1⟩ := exists_normal N₀
  have key := hτ ℂˣ (fun x => θ (s⁻¹ * x * s)) (fun a ha b hb => by
      have := tm.1 _ (mem a ha) _ (mem b hb)
      rw [← this]
      congr 1
      group)
    ⟨N₁, f1, fun g hg hN₁ => hN _ (mem g hg) (Gal_anti b1 (c1 s⁻¹ g hN₁ |> fun z => by simpa using z))⟩
    (fun g hg => ⟨1, by simpa using tm.2.2.1 _ (mem g hg)⟩)
  obtain ⟨g₁, h1, o1⟩ := tm.2.2.2
  have m1 : s * g₁ * s⁻¹ ∈ Ine (s • w) ⊓ Gal L := by
    have a : s * g₁ * s⁻¹ ∈ Ine (s • w) := mem_Ine_smul.2 (by simpa [mul_assoc] using h1.1)
    exact ⟨a, hI ⟨a, (Gal K).mul_mem ((Gal K).mul_mem hs h1.2) ((Gal K).inv_mem hs)⟩⟩
  have z := key _ m1
  have e : s⁻¹ * (s * g₁ * s⁻¹) * s = g₁ := by group
  simp only [e] at z
  refine orderOf_eq_prime (tm.2.2.1 _ (mem τ lg.1)) fun h => ?_
  rw [h] at z
  have : θ g₁ = 1 := by simpa using z
  rw [this, orderOf_one] at o1
  exact lp.one_lt.ne o1

def mkY {c : ℕ} (Yt : Finset (Ideal Zb)) (τ : Ideal Zb → G) (cc : Ideal Zb → Fin n → Ql l) : TameTypeData l (n * c) :=
  ⟨Yt, fun _ => n, fun _ _ => c, τ, cc⟩

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

theorem exists_type_character_data (hTG : TameTaylorWilesSystems.T.TameGal) {w : Ideal Zb} {T : Finset (Ideal Zb)} {θ : G → ℂˣ}
    (lw : (l : Zb) ∉ w) (wT : w ∈ T) (rT : GreenbergWilesCohomology.Reps (kp K) T)
    (dZ : IsSplitPlaceSetAwayFromEll l L (Zs K w)) (dis : Disjoint D (Zs K w))
    (zf : ∀ P ∈ Zs K w, Ine P ⊓ Gal K ≤ Gal L ∧ loc L P ≤ Gal Mt ∧ ∀ y ∈ loc L P, red W y = 1)
    (lr : ∀ s ∈ Gal K, ∀ y ∈ loc L (s • w), red r y = 1 ∧ y ∈ Gal (cyc l)) (tm : Tm K w l θ)
    (ho : orderOf (GaloisComparison.qq K w : ZMod l) = n) :
    ∃ (Yt : Finset (Ideal Zb)) (τ : Ideal Zb → G) (cc : Ideal Zb → Fin n → Ql l) (sY : Ideal Zb → G),
      (mkY Yt τ cc : TameTypeData l (n * c)).Ok L D (red (tn r W)) ∧ (mkY Yt τ cc : TameTypeData l (n * c)).U L = Zs K w ∧ w ∈ Yt ∧
      ∀ P ∈ Yt, sY P ∈ Gal K ∧ P = sY P • w ∧ τ P ∈ Ine P ⊓ Gal L ∧ orderOf (θ ((sY P)⁻¹ * τ P * sY P)) = l ∧
        ∀ j : Fin n, cc P j = ι.symm ((θ ((sY P)⁻¹ * τ P * sY P) ^ GaloisComparison.qq K w ^ j.val : ℂˣ) : ℂ) := by
  have fK := x.fK
  have fL := x.fL
  have kL := x.kL
  obtain ⟨B, hB⟩ := dZ.fin
  have wZ : w ∈ Zs K w := ⟨1, one_mem _, by simp⟩
  obtain ⟨T₀, s0, h0, p0, c0⟩ := th2.exists_representatives_superset (th2.finiteDimensional_kp₂ fL.1.fd) (· ∈ Zs K w) B (fun P hP => ⟨dZ.max P hP, hB P hP⟩) {w}
    (by simpa using wZ) (by simp)
  have r0 : GreenbergWilesCohomology.Reps (kp L) T₀ := ⟨fun P hP => dZ.max P (h0 P hP), p0⟩
  obtain ⟨Yt, rY, fY, cY, bY, aY⟩ := reps_K fK fL kL r0 (T := T) fun P hP => by
    obtain ⟨g, hg, e⟩ := h0 P hP
    exact ⟨w, wT, g, hg, e⟩
  have wY : w ∈ Yt := aY w (s0 (by simp)) ⟨w, wT, 1, one_mem _, by simp⟩
  have inZ : ∀ P ∈ Yt, P ∈ Zs K w := fun P hP => by
    obtain ⟨P', h', g, hg, rfl⟩ := bY P hP
    exact dZ.inv _ (h0 _ h') g hg
  have ex : ∀ P ∈ Yt, ∃ s ∈ Gal K, P = s • w := fun P hP => by
    obtain ⟨Q, hQ, s, hs, e⟩ := fY P hP
    obtain ⟨g, hg, e'⟩ := inZ P hP
    have sK : s ∈ Gal (kp K) := Gal_anti inf_le_left hs
    have eQ : w = Q := rT.2 w wT Q hQ ⟨s⁻¹ * g, mul_mem (inv_mem sK) hg, by
      rw [mul_smul, ← e', e, inv_smul_smul]⟩
    exact ⟨s, hs, eQ ▸ e⟩
  have sel : ∀ P, ∃ s : G, P ∈ Yt → s ∈ Gal K ∧ P = s • w := fun P => by
    by_cases h : P ∈ Yt
    · obtain ⟨s, a, b⟩ := ex P h; exact ⟨s, fun _ => ⟨a, b⟩⟩
    · exact ⟨1, fun z => (h z).elim⟩
  choose sY hsY using sel
  have lg : ∀ P, ∃ τ : G, P ∈ Yt → TameTaylorWilesSystems.GeneratesProLInertia l L P τ := fun P => by
    by_cases h : P ∈ Yt
    · obtain ⟨t, ht⟩ := (hTG l n ⊥ L P ⟨fL.1.fd, dZ.max P (inZ P h), dZ.ne P (inZ P h)⟩ inferInstance).1
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun z => (h z).elim⟩
  choose τ hτ using lg
  let cc : Ideal Zb → Fin n → Ql l := fun P j => ι.symm ((θ ((sY P)⁻¹ * τ P * sY P) ^ GaloisComparison.qq K w ^ j.val : ℂˣ) : ℂ)
  have ord : ∀ P ∈ Yt, orderOf (θ ((sY P)⁻¹ * τ P * sY P)) = l := fun P hP => by
    obtain ⟨a, e⟩ := hsY P hP
    have g := hτ P hP
    have z := (zf P (inZ P hP)).1
    rw [e] at g z
    exact ord_tau a kL (e ▸ g) tm z
  have hU : (mkY Yt τ cc : TameTypeData l (n * c)).U L = Zs K w := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dZ.inv Q (inZ Q hQ) g hg
    · intro h z
      obtain ⟨P', h', b⟩ := c0 P h
      obtain ⟨P'', h'', b'⟩ := cY P' h'
      exact z P'' h'' (b'.trans b)
  have cok := fun P hP => pow_pow_injective_and_pow_eq_one (ι := ι) (ord P hP) ho
  refine ⟨Yt, τ, cc, sY, ⟨rY, hU.symm ▸ dZ, hU.symm ▸ dis, fun P hP y hy => ?_, fun P hP y hy => ?_, fun P hP => ?_,
    fun P hP j => x.c0, fun P hP => hτ P hP, fun P hP => (cok P hP).1, fun P hP j => ?_⟩, hU, wY,
    fun P hP => ⟨(hsY P hP).1, (hsY P hP).2, (hτ P hP).1, ord P hP, fun j => rfl⟩⟩
  · obtain ⟨a, e⟩ := hsY P hP
    rw [e] at hy
    exact (lr _ a y hy).2
  · obtain ⟨a, e⟩ := hsY P hP
    have h1 := (zf P (inZ P hP)).2.2 y hy
    rw [e] at hy
    rw [mt1.red_tensor]
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ y (lr _ a y hy).1 h1
  · change ∑ _j : Fin n, c = n * c
    simp
  · have h1 := (cok P hP).2 j
    refine ⟨?_, mt1.root_norm h1⟩
    have hq : TameTaylorWilesSystems.residueFieldCard₃ L P ≡ 1 [MOD l] := th3.q_mod fL.1.fd (dZ.max P (inZ P hP)) (dZ.ne P (inZ P hP)) fun y hy => by
      obtain ⟨a, e⟩ := hsY P hP
      rw [e] at hy
      exact (lr _ a y hy).2
    change cc P j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc P j
    rw [pow_eq_pow_mod _ h1, hq, Nat.mod_eq_of_lt (Fact.out : l.Prime).one_lt, pow_one]
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

lemma conj_loc {Q : Ideal Zb} {s : G} (hs : s ∈ Gal K) : ∀ y ∈ loc L (s • Q), s⁻¹ * y * s ∈ loc K Q := fun y hy =>
  ⟨mem_Dec_smul.1 hy.1, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hs) (Gal_anti x.kL hy.2)) hs⟩

theorem S_l (hS : PolarisedDeformation.K.Sim) {Q : Ideal Zb} {s : G} (hs : s ∈ Gal K) (mP : (s • Q).IsMaximal) (hl : (l : Zb) ∈ s • Q)
    {τ : Rep n (Ol l)} (cτ : PadicHodge.D.cris n l K Q τ) (dτ : PadicHodge.D.dR n l K Q τ (hodgeTateArithProgression l n c)) (X : GL (Fin n) (Ol l)) :
    TameTaylorWilesSystems.Box (n * c) (n * c - 1) L (s • Q) (tn (cj X (cs s τ)) W) := by
  obtain ⟨-, cW, dW⟩ := x.fil.ell _ mP hl
  refine box_tensor_conj hS ⟨x.fL.1.fd, mP, hl⟩ (x.conj_loc hs) cτ dτ cW dW fun z hz => ?_
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind mP hl
  have e := mh1.ht_tile (l := l) x.on x.odd_auxiliary_degree x.hw' (by exact_mod_cast x.hE') j
  have hz' : z ∈ eta l (n * c) j := e ▸ hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz'
  have := i.2
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (by omega : i.val ≤ n * c - 1)⟩

theorem S_w {Q : Ideal Zb} {s τP : G} (hs : s ∈ Gal K) (hP : τP ∈ Ine (s • Q) ⊓ Gal L) (mP : (s • Q).IsMaximal)
    (nD : s • Q ∉ D) (hl : (l : Zb) ∉ s • Q) {τ : Rep n (Ol l)} (X : GL (Fin n) (Ol l)) (a : Fin n → Ql l)
    (ai : Function.Injective a) (aN : ∀ j, a j ^ l = 1) (hX : gen τ (s⁻¹ * τP * s) ^ l = 1)
    (ht : ∀ t : ℕ, ((gen τ (s⁻¹ * τP * s) ^ t).val).trace = ∑ j, a j ^ t) :
    TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin n => c) a (gen (tn (cj X (cs s τ)) W) τP).val :=
  S_type ((x.fil.out _ mP nD).2.2 hl τP hP) a ai x.n0 (Fact.out : l.Prime).pos aN hX ht
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

theorem degGe {K : Fld} (hK : FiniteDimensional ℚ K) {T : Finset (Ideal Zb)}
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q) :
    Module.finrank ℚ (kp K) ≤ ∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P := by
  have := th2.finiteDimensional_kp₂ hK
  have : NumberField K := ⟨⟩
  have hFK : kp K ≤ K := inf_le_left
  let S := T.filter fun P => (l : Zb) ∈ P
  let Φ : (Σ P : S, PerfectRingCohomology.Emb l K P.1) → (kp K →ₐ[ℚ] Ql l) := fun p =>
    ((p.2.1).comp (IntermediateField.inclusion hFK).toRingHom).toRatAlgHom
  have sur : Function.Surjective Φ := fun τ => by
    let _ : Algebra (kp K) (Ql l) := τ.toRingHom.toAlgebra
    let j : Qb →ₐ[kp K] Ql l := IsAlgClosed.lift
    have ej : ∀ a : kp K, j (a : Qb) = τ a := fun a => j.commutes a
    let j₀ : Qb →+* Ql l := j.toRingHom
    obtain ⟨P, hP, hl, hj⟩ := (PadicHodge.trans l).ind j₀
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cov P hP hl
    have lQ : (l : Zb) ∈ Q := mh1.nat_mem_smul.1 hl
    let j' : Qb →+* Ql l := j₀.comp (g : Qb →+* Qb)
    have ind : Induces j' Q := PadicHodge.Ind.smul hj
    refine ⟨⟨⟨Q, Finset.mem_filter.2 ⟨hQ, lQ⟩⟩, j'.comp (algebraMap K Qb), j', ind, fun a => rfl⟩, ?_⟩
    ext a
    change j₀ (g (a : Qb)) = τ a
    rw [mem_Gal.1 hg _ a.2]
    exact ej a
  have fin : ∀ P : S, Finite (PerfectRingCohomology.Emb l K P.1) := fun P => inferInstance
  have e1 : Module.finrank ℚ (kp K) = Nat.card (kp K →ₐ[ℚ] Ql l) := by
    rw [Nat.card_eq_fintype_card, AlgHom.card]
  rw [e1]
  calc Nat.card (kp K →ₐ[ℚ] Ql l) ≤ Nat.card (Σ P : S, PerfectRingCohomology.Emb l K P.1) := Nat.card_le_card_of_surjective Φ sur
    _ = ∑ P : S, Nat.card (PerfectRingCohomology.Emb l K P.1) := Nat.card_sigma
    _ = ∑ P ∈ S, PerfectRingCohomology.deg l K P := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun P _ => Nat.card_coe_set_eq _

lemma pow_eq_one_of_inertialType {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {X : Multiset (G → ℂ)} {e : ℕ}
    (h : InT ι K P R X) (hX : ∀ ξ ∈ X, ∀ g ∈ Ine P ⊓ Gal K, ξ g ^ e = 1) : ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1 := fun g hg => by
  obtain ⟨χ, Y, e1, e2⟩ := h
  have h1 : ∀ j, χ j g ^ e = 1 := fun j => hX _ (e1 ▸ Multiset.mem_map_of_mem χ (Finset.mem_univ_val j)) g hg
  have h2 : (Y * gen R g * Y⁻¹) ^ e = 1 := by
    apply Units.ext
    have e3 : ((Y * gen R g * Y⁻¹).val ^ e).map ι = (1 : Matrix (Fin n) (Fin n) (Ql l)).map ι := by
      have := map_pow (ι.toRingHom.mapMatrix) (Y * gen R g * Y⁻¹).val e
      change ((Y * gen R g * Y⁻¹).val ^ e).map ι = _ at this
      rw [this]
      have e4 : ι.toRingHom.mapMatrix (Y * gen R g * Y⁻¹).val = Matrix.diagonal fun j => χ j g := e2 g hg
      rw [e4, Matrix.diagonal_pow]
      ext i j
      by_cases z : i = j
      · subst z
        simp [h1]
      · simp [Matrix.diagonal_apply, Matrix.one_apply, z]
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact Matrix.map_injective ι.injective e3
  have h3 : gen R g ^ e = 1 := by
    have : (Y * gen R g * Y⁻¹) ^ e = Y * gen R g ^ e * Y⁻¹ := conj_pow
    rw [this] at h2
    have := congrArg (fun z => Y⁻¹ * z * Y) h2
    simpa [mul_assoc] using this
  apply th3.gen_one
  rw [map_pow]
  exact h3

def SatisfiesLocalLiftConditions (l : ℕ) [Fact l.Prime] (K : Fld) (D : Set (Ideal Zb)) (w : Ideal Zb) (c : ℕ) (r ρw : Rep n (Ol l)) (Q : Ideal Zb)
    (σ : Rep n (Ol l)) : Prop :=
  ((l : Zb) ∈ Q → PadicHodge.D.cris n l K Q σ ∧ PadicHodge.D.dR n l K Q σ (hodgeTateArithProgression l n c)) ∧
  (Q ∈ D → ∀ g ∈ Ine Q ⊓ Gal K, (gen σ g).val.trace = (gen r g).val.trace) ∧
  (Q = w → ∀ g ∈ Ine w ⊓ Gal K, gen σ g ^ l = 1 ∧ (gen σ g).val.trace = (gen ρw g).val.trace)

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

theorem htAP_eq_map_range : hodgeTateArithProgression l n c = fun _ => (Multiset.range n).map fun j : ℕ => ((c * j : ℕ) : ℤ) - ((c - 1) * ((n - 1) / 2) : ℕ) := by
  funext j
  refine Multiset.map_congr rfl fun i _ => ?_
  have := x.c0
  push_cast [Nat.cast_sub (show 1 ≤ c by omega)]
  ring

theorem locQ (hKW : TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily) (hS : PolarisedDeformation.K.Sim) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDE : PerfectRingCohomology.T.DimEq) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLo : PolarisedDeformation.K.Lo)
    (hFL : ∀ (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R)
      (Z : Set (Pt R)), At l k P → Dec P ≤ Gal k → FiniteDimensional ℚ_[l] E →
      IsUniv E (loc k P) ρb R ρ →
      Z = {y : Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box n (c * (n - 1)) k P σ} →
      Z.Nonempty → IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin n → ℕ, (∀ i, μ i ≤ c * (n - 1)) ∧ ∀ σ ∈ Lifts (loc k P) ρb,
        TameTaylorWilesSystems.Box n (c * (n - 1)) k P σ → PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {w Q : Ideal Zb} {ρw : Rep n (Ol l)} (mw : w.IsMaximal) (lw : (l : Zb) ∉ w)
    (wD : w ∉ D) (hQ : Q ∈ Sw l K D w) (ov : Over E (loc K Q) (red r)) (lar : (l : Zb) ∈ Q → Large E K Q)
    (Dl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (hZ : ∀ g ∈ Gal (kp K), Q = g • w → Q = w)
    (cr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P r ∧ PadicHodge.D.dR n l K P r (hodgeTateArithProgression l n c))
    (eE : ∀ g ∈ Gal K, (gen r g).val.trace ∈ E) (hw : ρw ∈ Lifts (loc K w) (red r))
    (iw : ∀ g ∈ Ine w ⊓ Gal K, ρw g ^ l = 1) (eW : ∀ g ∈ Ine w ⊓ Gal K, (gen ρw g).val.trace ∈ E) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep n Rv.R) (Z : Set (Pt Rv)) (e : ℕ), IsUniv E (loc K Q) (red r) Rv ρv ∧ IsGeometricallyIrreducibleSet Rv Z ∧
      (e + 1 : ℕ) ≤ quotientKrullDim Rv (van Rv Z) ∧ (n ^ 2 + if (l : Zb) ∈ Q then PerfectRingCohomology.deg l K Q * (n * (n - 1) / 2) else 0) ≤ e ∧
      ∀ y ∈ V Rv (van Rv Z), ∀ σ', IsPt (loc K Q) ρv (y : Rv.R →+* Ql l) σ' → SatisfiesLocalLiftConditions l K D w c r ρw Q σ' := by
  have fK := x.fK.1.fd
  have lp : l.Prime := Fact.out
  by_cases hl : (l : Zb) ∈ Q
  · have mQ : Q.IsMaximal := by
      rcases hQ with h | ⟨g, -, rfl⟩ | h
      · exact x.dv.max Q h
      · exact smul_max g mw
      · exact h.1
    have t : At l K Q := ⟨fK, mQ, hl⟩
    have rr : IsRep (loc K Q) r := x.att.1.mono loc_le
    obtain ⟨Rv, ρv, Z, u, G1, G2, G3⟩ := loc_ell (u := c) (b := (c - 1) * ((n - 1) / 2)) hBR hDE x.c0 hFL fE fK t (Dl Q mQ hl) (lar hl) ov
      ⟨rr, fun _ _ => rfl⟩ (cr Q mQ hl).1 (x.htAP_eq_map_range ▸ (cr Q mQ hl).2)
      fun c' θ e => ((hS l n n K Q r r t rr rr).2.2.2.2.2.1 c' θ e).1
    refine ⟨Rv, ρv, Z, _, u, G1, G2, by rw [if_pos hl], fun y hy σ' p => ⟨fun _ => ?_, fun z => (x.dv.ne Q z hl).elim,
      fun z => (lw (z ▸ hl)).elim⟩⟩
    obtain ⟨a, b⟩ := G3 y hy σ' p
    exact ⟨a, x.htAP_eq_map_range ▸ b⟩
  · rw [if_neg hl]
    rcases hQ with hD | ⟨g, hg, e⟩ | hq
    · obtain ⟨e, ϑ, pe, -, -, ty⟩ := x.fm.ty Q hD
      obtain ⟨P', h', -, f⟩ := mh1.two_far x.two (x.dv.max Q hD)
      have iT := ((hGt l n K ι π r Q P' x.fm.rg x.att (x.dv.spl _ h') (x.scD hLo _ h') (x.dv.ne _ h') f x.ss (x.dv.max Q hD) (x.dv.ne Q hD)).1 _ ty.2.2.2).1
      have i := pow_eq_one_of_inertialType (e := e) iT fun ξ hξ g hg => by
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hξ
        have := ty.1.2.2.1 g hg
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, this, one_pow]
        rfl
      obtain ⟨Rv, ρv, Z, u, G1, G2, G3⟩ := loc_away hKW fE fK (x.dv.max Q hD) (x.dv.ne Q hD) ov
        ⟨x.att.1.mono loc_le, fun _ _ => rfl⟩ pe.pos i fun g hg => eE g hg.2
      refine ⟨Rv, ρv, Z, n ^ 2, u, G1, G2, by simp, fun y hy σ' p => ⟨fun z => (hl z).elim,
        fun _ g hg => (G3 y hy σ' p g hg).2, fun z => (wD (z ▸ hD)).elim⟩⟩
    · have eQ := hZ g hg e
      subst eQ
      obtain ⟨Rv, ρv, Z, u, G1, G2, G3⟩ := loc_away hKW fE fK mw lw ov hw lp.pos iw eW
      refine ⟨Rv, ρv, Z, n ^ 2, u, G1, G2, by simp, fun y hy σ' p => ⟨fun z => (hl z).elim, fun z => (wD z).elim, fun _ g hg => G3 y hy σ' p g hg⟩⟩
    · exact (hl hq.2).elim
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open Matrix.GeneralLinearGroup (map)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

lemma S_eq {c : ℕ} {L : Fld} {D : Set (Ideal Zb)} {ρb : Rep (n * c) (kl l)} {Y : TameTypeData l (n * c)} (hY : Y.Ok L D ρb)
    (fL : FiniteDimensional ℚ L) {P : Ideal Zb} (hP : P.IsMaximal) {σ' R : Rep (n * c) (Ol l)}
    (e : ∀ g ∈ loc L P, σ' g = R g) (h : Y.S L false P R) : Y.S L false P σ' := by
  refine ⟨fun hl => ?_, fun hT => ?_⟩
  · have b := h.1 hl
    have rR : IsRep (loc L P) R := b.1.1.2.2.2
    have rσ : IsRep (loc L P) σ' := TensorProductLifting.IsRep.congr rR e
    exact th3.box_iso ⟨fL, hP, hl⟩ rR rσ ⟨1, fun g hg => by simp [gen, e g hg]⟩ b
  · have := h.2 hT
    have m := th3.mem_loc_of_mem_inertia₂ (hY.gen P hT).1
    simp only [gen, e _ m]
    exact this

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

lemma W_diag {h : G} (hh : h ∈ Gal Mt) {i j : Fin c} (hij : i ≠ j) : (W h).val i j = 0 := by
  have leL := x.leM
  rw [x.fil.ind h (leL hh) i j, if_neg]
  intro z
  have gj : σ j ∈ Gal L := by
    rcases x.har.two with ⟨e, -⟩ | ⟨s, -⟩
    · exact e ▸ (x.har.mem j).1
    · exact Gal_anti s.2.2.2.1 (x.har.mem j).1
  have gi : σ i ∈ Gal L := by
    rcases x.har.two with ⟨e, -⟩ | ⟨s, -⟩
    · exact e ▸ (x.har.mem i).1
    · exact Gal_anti s.2.2.2.1 (x.har.mem i).1
  have gK : σ j ∈ Gal (kp L) := Gal_anti inf_le_left gj
  have y := x.har.nor _ (inv_mem gK) h hh
  have yM : (σ j)⁻¹ * h * σ j ∈ Gal M := by
    have leM : Gal Mt ≤ Gal M := x.har.cap ▸ inf_le_left
    simpa using leM y
  have e1 : (σ i)⁻¹ * σ j ∈ Gal M := by
    have := mul_mem z (inv_mem yM)
    simpa [mul_assoc] using this
  obtain ⟨j₀, -, u⟩ := x.har.rep _ gj
  have a := u i e1
  have b := u j (by simp [one_mem])
  exact hij (a.trans b.symm)

lemma exists_large_coeffField_entries_mem {E₀ : Cf l} (f₀ : FiniteDimensional ℚ_[l] E₀) {ρw : Rep n (Ol l)} {w : Ideal Zb} {T : Finset (Ideal Zb)}
    (mw : w.IsMaximal) (rw : IsRep (loc K w) ρw) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ (∀ g ∈ Gal K, ∀ i j, (gen r g).val i j ∈ E) ∧
      (∀ g ∈ Gal L, ∀ i j, (gen W g).val i j ∈ E) ∧ (∀ g ∈ loc K w, ∀ i j, (gen ρw g).val i j ∈ E) ∧
      ∀ P ∈ T, (l : Zb) ∈ P → Large E K P := by
  have fK := x.fK.1.fd
  obtain ⟨E₁, f₁, h₁⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := K) (ρ := gen r) ⟨fun a ha b hb => by
    simp only [gen]; rw [x.att.1.1 a ha b hb, map_mul], x.att.1.2⟩
  obtain ⟨E₂, f₂, h₂⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := L) (ρ := gen W) ⟨fun a ha b hb => by
    simp only [gen]; rw [x.fil.rep.1 a ha b hb, map_mul], x.fil.rep.2⟩
  obtain ⟨E₃, f₃, h₃⟩ := BreuilKisin.deformationRing_hypotheses_holds.a.defFld l n (loc K w) ρw (BreuilKisin.deformationRing_hypotheses_holds.good fK mw) rw
  obtain ⟨E, le, fE, lar, -⟩ := th2.exE (((E₀ ⊔ E₁) ⊔ E₂) ⊔ E₃) (fd_sup' (fd_sup' (fd_sup' f₀ f₁) f₂) f₃)
    ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fK) ∅ (by simp)
  refine ⟨E, ((le_sup_left.trans le_sup_left).trans le_sup_left).trans le, fE, fun g hg i j => ?_, fun g hg i j => ?_,
    fun g hg i j => ?_, fun P hP hl => lar (K, P) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, hl⟩))⟩
  · exact le (((le_sup_right.trans le_sup_left).trans le_sup_left : E₁ ≤ _) (h₁ g hg i j))
  · exact le ((le_sup_right.trans le_sup_left : E₂ ≤ _) (h₂ g hg i j))
  · exact le ((le_sup_right : E₃ ≤ _) (h₃ g hg i j))
end Kx
end

end mk1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open Matrix.GeneralLinearGroup (map)

noncomputable section
namespace PolarisedDeformation
namespace mk1
variable {l n : ℕ} [Fact l.Prime]

lemma sum_ge {T : Finset (Ideal Zb)} {K : Fld} (e : T → ℕ) {a : ℕ}
    (he : ∀ P : T, (a ^ 2 + if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) ≤ e P)
    (hd : Module.finrank ℚ (kp K) ≤ ∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P) :
    a ^ 2 * T.card + Module.finrank ℚ (kp K) * (a * (a - 1) / 2) ≤ ∑ P, e P := by
  calc _ ≤ a ^ 2 * T.card + (∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P) * (a * (a - 1) / 2) := by gcongr
    _ = ∑ P ∈ T, (a ^ 2 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (a ^ 2), ← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ P : T, (a ^ 2 + if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) :=
        (Finset.sum_coe_sort T fun P => a ^ 2 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0).symm
    _ ≤ _ := Finset.sum_le_sum fun P _ => he P

section
variable {c e' k₁ i₁ : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {wt : Fin c → ℤ} {D : Set (Ideal Zb)} {θW : G → (Ol l)ˣ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {A : Cusp L (Fin n)}

namespace Kx
variable (x : Kx l n c e' k₁ i₁ K L M Mt L₂ σ ι wt D θW W χ π r A)
include x

theorem res (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hLo : PolarisedDeformation.K.Lo) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {w : Ideal Zb} {T : Finset (Ideal Zb)}
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (wT : w ∈ T) (tS : ∀ P ∈ T, P ∈ Sw l K D w)
    (cT : ∀ P ∈ Sw l K D w, ∃ Q ∈ T, ∃ g ∈ Gal (kp K), P = g • Q) (Dw : Dec w ≤ Gal K)
    (ir : Irr (Gal K ⊓ Gal (cyc l)) (red r)) (ent : ∀ g ∈ Gal K, ∀ i j, (red r g).val i j ∈ (rs E).range) :
    Res (kp K) K T E (red r) := by
  have rep := x.att.1
  have cmp := x.cmp hG hLo
  have coverT : ∀ P ∈ Sw l K D w, ¬ GreenbergWilesCohomology.Out (kp K) T P := fun P hP hO => by
    obtain ⟨Q, hQ, g, hg, e⟩ := cT P hP
    exact hO Q hQ ⟨g, hg, e⟩
  refine ⟨x.fK.1, x.on, fE, rT, ⟨w, wT⟩, fun P hP hO hl => coverT P (.inr (.inr ⟨hP, hl⟩)) hO, fun P hP => ?_,
    ⟨rep.1.red, th2.sm_red_of_isRep rep, ent⟩, th2.pol_red E cmp.1, fun P hP hO _ g hg => ?_, ir⟩
  · rcases tS P hP with h | ⟨g, hg, rfl⟩ | h
    · exact x.dv.spl P h
    · intro y hy
      have := mh1.conj_mem_gal_of_cm_kp x.fK.1 hg (Dw (mem_Dec_smul.1 hy.1))
      simpa [mul_assoc] using this
    · exact x.ell P h.1 h.2
  · have d : P ∉ D := fun z => coverT P (.inl z) hO
    have hl : (l : Zb) ∉ P := fun z => coverT P (.inr (.inr ⟨hP, z⟩)) hO
    obtain ⟨P', h', -, f⟩ := mh1.two_far x.two hP
    have oth : HasOtherSupercuspidalPlace l π P := ⟨P', x.dv.spl _ h', x.scD hLo _ h', x.dv.ne _ h', f⟩
    exact mt1.red_one ((((cmp.2 P hP oth).1 hl).1 (x.fm.sph P hP d (Set.notMem_empty _))).1 g hg)
end Kx
end

end mk1
end PolarisedDeformation
end
end
