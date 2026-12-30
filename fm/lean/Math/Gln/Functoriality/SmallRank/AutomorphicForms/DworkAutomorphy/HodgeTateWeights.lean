import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation PolarisedDeformation.mh1 PolarisedDeformation.b2
namespace LocalTypeBaseChange
variable {l m k : ℕ} [Fact l.Prime]

theorem galoisType_of_split_extension {n e : ℕ} {K L : Fld} [NumberField K] [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
    {P : Ideal Zb} (kL : K ≤ L) (loL : loc K P ≤ Gal L) (t : TyG ι K P r e) : TyG ι L P r e := by
  obtain ⟨pe, je, ne, mP, lP, ϑ, tm, cp, od, it⟩ := t
  have hq' : GaloisComparison.qq L P = GaloisComparison.qq K P := residueCard_eq_of_split₂ kL mP loL
  have ie := inertia_inf_gal_eq_of_decomposition_le kL loL
  refine ⟨pe, je, ne, mP, lP, ϑ, ?_, hq' ▸ cp, hq' ▸ od, ?_⟩
  · unfold Tm at tm ⊢
    rw [ie]
    exact tm
  · obtain ⟨x, Y, e1, e2⟩ := it
    exact ⟨x, Y, hq' ▸ e1, fun g hg => e2 g (ie ▸ hg)⟩

theorem exists_inertialType_orbit_of_galoisType {n c' e : ℕ} {K L Mt : Fld} [NumberField K] [NumberField L] {ι : Ql l ≃+* ℂ}
    {r : Rep n (Ol l)} {P : Ideal Zb} (kL : K ≤ L) (t : TyG ι K P r e) (loL : loc K P ≤ Gal L)
    (cop : c'.Coprime n) (hq : GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ c') (le : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L)
    (i0 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≠ 0) (hi : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≤ PrimeOrderBound n) :
    ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ e ≠ l ∧ Tm L P e ϑ ∧ e.Coprime (GaloisComparison.qq L P) ∧
      orderOf (GaloisComparison.qq L P : ZMod e) = n ∧ Tm Mt P e ϑ ∧ orderOf (GaloisComparison.qq Mt P : ZMod e) = n ∧
      InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
  obtain ⟨pe, je, ne, mP, lP, ϑ, tmL, cp, oL, inL⟩ := galoisType_of_split_extension kL loL t
  have tmM : Tm Mt P e ϑ := tameType_of_relIndex_lt tmL pe le i0 (lt_of_le_of_lt hi je)
  have ord : orderOf (GaloisComparison.qq Mt P : ZMod e) = n := by
    rw [hq]
    push_cast
    rw [Nat.Coprime.orderOf_pow (by rw [oL]; exact cop.symm), oL]
  exact ⟨e, ϑ, pe, ne, tmL, cp, oL, tmM, ord, inL⟩

theorem hs_G1 (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hL1 : L1r)
    {e' : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
    {ι : Ql l ≃+* ℂ} {A₀ : Cusp K (Fin m)} {ra rb : Rep m (Ol l)}
    {D : Set (Ideal Zb)} {σ : Fin (m ^ 1 * k) → G} {θt θf : G → (Ol l)ˣ} {Wt Wf : Rep (m ^ 1 * k) (Ol l)}
    {χt χf : Cusp M (Fin 1)} {T₁ : Finset (Ideal Zb)} {Q₀ : Ideal Zb} (pk : Pk m k)
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (f₀ : IsTypedIwahoriForm A₀ (m * k) l D ∅)
    (rr : IsRep (Gal K) ra) (pol : Pol (kp K) K (eps l) (gen ra))
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P ra)
    (tyA : ∀ P ∈ D, ∃ e, TyG ι K P ra e)
    (a₀ : IsAttachedIntegerExponent A₀ ι (hf m) rb) (s₀ : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (ei : Iso (Gal K) (red ra) (red rb))
    (hE : (m - 1) / 2 + e' = (m * (m ^ 1 * k) - 1) / 2)
    (tL : FieldTower₃ K L) (har : HarrisFields _ L M Mt L₂ σ) (lD : ∀ P ∈ D, loc K P ≤ Gal L)
    (hθ : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal Mt, θt g = θf g)
    (hQ₀ : Q₀ ∈ D) (two3 : Two D {P | Same (kp L) Q₀ P})
    (hD : ∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ k ∧ (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m)
    (hred : ∀ g ∈ Gal L, red Wf g = red Wt g)
    (filT : Fil L M Mt L₂ σ ι e' (centredTensorWeight m k (m * k) e') D θt Wt χt)
    (filF : Fil L M Mt L₂ σ ι e' (centredTensorWeight m k 1 e') D θf Wf χf) (imF : ImW L (red Wf))
    (r₁ : GreenbergWilesCohomology.Reps (kp L) T₁) (t₁ : ∀ P ∈ T₁, (l : Zb) ∈ P)
    (c₁ : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P)
    (sim : ∀ Q ∈ T₁, simB PadicHodge.D (m * (m ^ 1 * k)) l L Q (tn ra Wt) (tn rb Wf))
    (hiL : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ L) (imb : ImageBigOrPrimeToEll L (red rb))
    (irM : Irr (Gal Mt ⊓ Gal (cyc l)) (red rb))
    (bgb : l ∣ m ^ 1 * k → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal L ⊓ Gal (cyc l) : Subgroup G))) :
    ∃ A : Cusp L (Fin m), Rg A ∧ IsAttachedIntegerExponent A ι (hf m) ra ∧ HasArithmeticProgressionWeights A 1 ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P) ∧ ∀ P ∈ D, ¬ Same (kp L) Q₀ P → IsSupercuspidalAt₂ A P := by
  have lp : l.Prime := Fact.out
  have rg₀ := f₀.rg
  have fdF := rg₀.fd
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := inferInstance
  have leFL := le_of_fieldTower₃ tL
  have leML : Gal Mt ≤ Gal L := har.cap ▸ inf_le_left.trans (Gal_anti har.le)
  have om := rg₀.odd
  have m0 : 0 < m := pk.pm.pos
  have hU₀ := rg₀.conjSelfDual₂.1
  have dvL : IsSplitPlaceSetAwayFromEll l L D := mt1.isSplitPlaceSetAwayFromEll_of_le fdF fL leFL dv
  have sc₀ : ∀ P ∈ D, IsSupercuspidalAt₂ A₀ P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := f₀.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdF hU₀ t
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨A₁, u₁, bc₀⟩ := hBc m K L A₀ P₀ m0 fdF tL hU₀ (sc₀ _ h0) (lD _ h0)
  obtain ⟨-, cs₁, -, -, -, uA₀, uP₀⟩ := hUp m K L A₀ A₁ fdF tL hU₀ u₁ bc₀
  have a₁' : IsAttachedIntegerExponent A₁ ι (hf m) rb := ((hAt l m K ι A₀ (hf m) rb m0 hU₀ a₀).1 L A₁ leFL).1 bc₀
  have hqL : ∀ Q ∈ D, GaloisComparison.qq Mt Q = GaloisComparison.qq L Q ^ k := fun Q h => by
    rw [(hD Q h).1, residueCard_eq_of_split₂ leFL (dv.max Q h) (lD Q h)]
  have iD : ∀ Q ∈ D, (Ine Q ⊓ Gal Mt).relIndex (Ine Q ⊓ Gal L) = m := fun Q h => by
    rw [inertia_inf_gal_eq_of_decomposition_le leFL (lD Q h)]; exact (hD Q h).2
  have leI : ∀ Q, Ine Q ⊓ Gal Mt ≤ Ine Q ⊓ Gal L := fun Q => inf_le_inf_left _ leML
  have ck : k.Coprime m := (Nat.coprime_primes pk.pk pk.pm).2 pk.km
  have bJ : m ≤ PrimeOrderBound m := mt1.le_primeOrderBound m
  have tA : ∀ Q ∈ D, ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ e ≠ l ∧ Tm L Q e ϑ ∧ e.Coprime (GaloisComparison.qq L Q) ∧
      orderOf (GaloisComparison.qq L Q : ZMod e) = m ∧ Tm Mt Q e ϑ ∧ orderOf (GaloisComparison.qq Mt Q : ZMod e) = m ∧
      InT ι L Q ra (charPowerOrbit m (GaloisComparison.qq L Q) ϑ) := fun Q h => by
    obtain ⟨e₀, t⟩ := tyA Q h
    exact exists_inertialType_orbit_of_galoisType (Mt := Mt) (c' := k) leFL t (lD Q h) ck (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne')
      (by rw [iD Q h]; exact bJ)
  have tB := fun Q (h : Q ∈ D) => mt1.inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k) rg₀ tL u₁ bc₀ a₀ s₀ dv two sc₀ h
    (f₀.ty Q h) (lD Q h) ck m0 (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; exact bJ)
  have cmb : Cmp A₀ ι rb := (hG l m K ι A₀ P₀ rg₀ (dv.spl _ h0) (sc₀ _ h0) (dv.ne _ h0)).1 rb a₀ s₀
  obtain ⟨e, he⟩ : ∃ e, e = (m - 1) / 2 := ⟨_, rfl⟩
  have e1 : (e : ℤ) = hf m := by rw [he]
  have a₁ : IsAttachedIntegerExponent A₁ ι e rb := by rw [e1]; exact a₁'
  have hm2 : 2 * e = m - 1 := by
    obtain ⟨t, ht⟩ := om
    omega
  have hE' : (e + e' : ℤ) = hf (m * (m ^ 1 * k)) := by
    rw [he]; exact_mod_cast hE
  have ok : Odd k := pk.pk.odd_of_ne_two pk.k2
  have hu : ((1 : ℕ) = 1 ∧ m * k = m * k) ∨ ((1 : ℕ) = m * k ∧ m * k = 1) := .inl ⟨rfl, rfl⟩
  have tileB : ∀ φ, multisetSumset (A₁.inf φ) (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k 1 e' j : ℤ) : ℂ)) =
      apM (m * (m ^ 1 * k)) 1 := fun φ => by
    rw [(uA₀ _).1 f₀.ap φ, wf_tile om ok]
    exact tile_v hu
  have tyK : ∀ Q ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A₁ Q e₀ ϑ ∧ Tm Mt Q e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt Q : ZMod e₀) = m ∧ InT ι L Q rb (charPowerOrbit m (GaloisComparison.qq L Q) ϑ) := fun Q h => by
    obtain ⟨e₁, ϑ₁, p₁, -, l₁, y₁, a, b, -, i₁, -⟩ := tB Q h
    exact ⟨e₁, ϑ₁, fun z => l₁ ((Nat.prime_dvd_prime_iff_eq lp p₁).1 z).symm, y₁, a, b, i₁⟩
  have n1 : 1 < m := pk.pm.one_lt
  obtain ⟨B', w0, rgB, aB, cB, lB, box, -, kn⟩ := core1 (e := e) hInd hLo hG hShp har filF om n1 dvL two (cs₁ rg₀.conjSelfDual₂) a₁
    (polarisedExponent_of_le fdF.1 fL.1 leFL cmb.1 hm2) hE' tileB (fun Q h h' => (uP₀ Q).2.1 (f₀.sph Q h h' (by simp))) ell tyK
  have big : Big L (red (tn rb Wf)) := by
    obtain ⟨eb, ϑb, pb, jb, lb, yb, tmb, odb, cpb, inb, inMb⟩ := tB P₀ h0
    have mP := dv.max _ h0
    have nP := dv.ne _ h0
    exact ((hAdq l m _ L M Mt L₂ σ ι e' _ D θf Wf χf rb P₀ eb pk.pm pk.m2 hiL fLd (a₀.1.mono (Gal_anti leFL))
      ⟨pb, jb, lb, mP, nP, ϑb, yb.1, yb.2.1, yb.2.2.1, inb⟩ imb).2 har filF imF dvL h0
      ⟨pb, jb, lb, mP, nP, ϑb, tmb, cpb, odb, inMb⟩ bgb).1 irM
  have rρ : IsRep (Gal L) ra := rr.mono (Gal_anti leFL)
  have rρ' : IsRep (Gal L) rb := a₀.1.mono (Gal_anti leFL)
  have div : ∀ Q ∈ D, DivAt False L Q (tn ra Wt) (tn rb Wf) ∧ Irr (loc Mt Q) (gen ra) ∧
      Irr (loc L Q) (gen (tn ra Wt)) := fun Q h => by
    obtain ⟨e₁, ϑ₁, n₁, i₁, t₁, o₁, j₁⟩ := tyK Q h
    obtain ⟨e₂, ϑ₂, p₂, l₂, a₂, c₂, d₂, b₂, f₂, g₂⟩ := tA Q h
    exact div_two hShp har filT filF dvL h (rρ.mono loc_le) (rρ'.mono loc_le)
      (fun z => l₂ ((Nat.prime_dvd_prime_iff_eq lp p₂).1 z).symm) n₁ a₂ b₂ c₂ d₂ f₂ g₂ i₁.1 t₁ i₁.2.1 i₁.2.2.1 o₁ j₁
  have polρ := polarisedExponent_of_le fdF.1 fL.1 leFL pol hm2
  have polR : Pol (kp L) L (eps l) (gen (tn ra Wt)) := by
    have := mt1.polarisation_tensor₂ polρ filT.pol
    have h3 : 2 * e + 2 * e' = m * (m ^ 1 * k) - 1 := by
      obtain ⟨t, ht⟩ := om.mul har.odd
      rw [he]
      omega
    rwa [h3] at this
  have unrR : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram L P (tn ra Wt) := fun P hP h hl g hg => by
    have gK : g ∈ Ine P ⊓ Gal K := ⟨hg.1, Gal_anti leFL hg.2⟩
    have u1 := unr P hP h hl g gK
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ u1 ((filT.out P hP h).2.2 hl g hg)
  obtain ⟨B, ow, oa, os, ou⟩ := (hL1 l _ L ι B' _ D Q₀ T₁ (kn big.1) hQ₀ two3 big r₁ t₁ c₁).2 _
    ⟨mt1.isRep_tensor₂ rρ filT.rep, polR, iso_reduction_tensorRep (ei.mono (Gal_anti leFL))
      (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm), unrR⟩ (fun Q h => (div Q h).1) sim
  obtain ⟨A, rgA, attA, infA, lA⟩ := hUn l m _ e L M Mt L₂ σ ι e' _ D {P | Same (kp L) Q₀ P} θt Wt χt B B' A₁
    ra rb har filT om n1 dvL two3 ell hE' ow (fun P hP => by
      by_cases h : P ∈ D
      · exact .inl (dvL.spl P h)
      · exact .inr (os P hP h (by simp))) oa rρ polρ u₁ w0.1.1 a₁
    ⟨Wf, θf, χf, _, filF, aB, fun P h s hs g hg =>
      hθ _ (dv.inv P h s (Gal_anti (inf_le_left.trans leFL) hs)) g hg⟩ fun P h => by
        obtain ⟨e₀, ϑ, a, b, c, d, -⟩ := tyK P h
        exact ⟨⟨e₀, ϑ, a, b, c, d⟩, (div P h).2.1, (div P h).2.2, ou P h⟩
  have nz : (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k (m * k) e' j : ℤ) : ℂ)) ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k (m * k) e' j : ℤ) : ℂ)) = m ^ 1 * k := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact har.odd.pos.ne' (c1.symm.trans Multiset.card_zero)
  refine ⟨A, rgA, e1 ▸ attA, fun φ => ?_, fun P hP h => (lA P hP).1 h (os P hP h (by simp)),
    fun P h hx => ((lA P (dv.max _ h)).2.1 h hx).1⟩
  refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ nz ?_
  rw [infA, wf_tile om ok]
  exact (tile_v (ua := m * k) (ub := 1) (.inr ⟨rfl, rfl⟩)).symm

end LocalTypeBaseChange
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation PolarisedDeformation.mh1 PolarisedDeformation.b2
namespace LocalTypeBaseChange
variable {l m k : ℕ} [Fact l.Prime]

lemma samePlace_symm₂ {F : Fld} {P Q : Ideal Zb} (h : Same F P Q) : Same F Q P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

lemma samePlace_trans {F : Fld} {P Q R : Ideal Zb} (h : Same F P Q) (h' : Same F Q R) : Same F P R := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  exact ⟨s * g, mul_mem hs hg, by rw [smul_smul]⟩

theorem htK (hHtw : DivisionPlaceModulus.AutomorphicTwistModulus) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin m)}
    {r : Rep m (Ol l)} {D : Set (Ideal Zb)} (pk : Pk m k) (dg : T.Dg' l m K D)
    (kD : ∀ P ∈ D, (k : Zb) ∉ P) (fm : IsTypedIwahoriForm π (m * k) l D ∅) (att : IsAttachedIntegerExponent π ι (hf m) r)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hi : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) (i0 : ImageBigOrPrimeToEll K (red r)) (ir : Irr (Gal K ⊓ Gal (cyc l)) (red r))
    (bg : l ∣ 2 * (m * k) → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))) :
    PadicHodge.D.cris m l K P r ∧ PadicHodge.D.dR m l K P r (hodgeTateArithProgression l m (m * k)) := by
  have e : m ^ 1 * k = m * k := by simp
  obtain ⟨dv, two, hq⟩ := dg
  have h := hHtw l m m k 1 K ι π r D pk.pm pk.pm pk.m2 le_rfl (.inr pk.pk) (pk.pk.odd_of_ne_two pk.k2) pk.km pk.km
    (by norm_num) (by simp) (fun _ => rfl) ⟨dv, two, fun Q hQ => (hq Q hQ).of_dvd (Dvd.intro_left 4 rfl)⟩ kD
    (by rw [e]; exact fm) att ss P hP hl
  rw [e] at h
  exact ⟨h.1.1, h.2 hi i0 ir fun z => bg (z.mul_left 2)⟩

theorem coreG (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : DivisionPlaceModulus.AutomorphicTwistModulus) {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {πb : Cusp K (Fin m)} {ra rb : Rep m (Ol l)} {D : Set (Ideal Zb)} (pk : Pk m k)
    (dg : T.Dg' l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (fb : IsTypedIwahoriForm πb (m * k) l D ∅)
    (rr : IsRep (Gal K) ra) (pol : Pol (kp K) K (eps l) (gen ra))
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P ra)
    (cA : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P ra ∧ PadicHodge.D.dR m l K P ra (hodgeTateArithProgression l m 1))
    (tyA : ∀ P ∈ D, ∃ e, TyG ι K P ra e)
    (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (ei : Iso (Gal K) (red ra) (red rb))
    (imK : CyclotomicImageCondition (2 * (m * k)) K ra) (hi : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) :
    ∃ (L : Fld) (_ : NumberField L) (A : Cusp L (Fin m)), FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧
      Rg A ∧ W0 A ∧ IsAttachedIntegerExponent A ι (hf m) ra ∧ (∀ P ∈ D, IsSupercuspidalAt₂ A P) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P := by
  have lp : l.Prime := Fact.out
  obtain ⟨dv, two, hq⟩ := id dg
  have fdK := fb.rg.fd
  have m0 : 0 < m := pk.pm.pos
  obtain ⟨ima, ira, bg⟩ := imK
  have e1 : Iso (Gal K ⊓ Gal (cyc l)) (red ra) (red rb) := ei.mono inf_le_left
  have irb := ira.iso e1
  have imb := imageBigOrPrimeToEll_of_iso ei ima
  have bgb : l ∣ 2 * (m * k) → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := fun h =>
    big_image_of_iso ei inf_le_left (bg h)
  have cB := fun P hP hl => htK hHtw pk dg kD fb ab sb P hP hl hi imb irb bgb
  obtain ⟨Xa, fXa, gXa, KXa, ka, -, -⟩ := hIm l m K ra fdK rr
  obtain ⟨Xb, fXb, gXb, -, kb', -, upb⟩ := hIm l m K rb fdK ab.1
  obtain ⟨e', he'⟩ : ∃ e', e' = (m * (m ^ 1 * k) - 1) / 2 - (m - 1) / 2 := ⟨_, rfl⟩
  have hN : m ≤ m * (m ^ 1 * k) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos m0 1) pk.pk.pos)
  have hE : (m - 1) / 2 + e' = (m * (m ^ 1 * k) - 1) / 2 := by omega
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, T₁, tL, d2, d3, har, lD, hθ, rich, hD, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hsB hFl hSim hFill (e' := e') (uB := fun b => cond b (m * k) 1) (rB := fun b => cond b rb ra)
      (X := Xa ⊔ Xb) ι pk fdK dv ⟨_, two.choose_spec.1⟩
      (fun P h => (hq P h).of_dvd (Dvd.intro_left 4 rfl)) kD
      (fun b => by cases b; exacts [rr, ab.1])
      (fun b P hP hl => by
        cases b
        · exact cA P hP hl
        · exact cB P hP hl)
      (fd_sup fXa fXb) (galOver_sup₃ gXa gXb) (KXa.trans le_sup_left)
      (fun b g hg => by
        cases b
        · exact ka g (Gal_sup_le_left hg)
        · exact kb' g (Gal_sup_le_right hg))
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have : NumberField L := nf L
  have leFL := le_of_fieldTower₃ tL
  have leMt := leFL.trans (harrisFields_base_le_top har)
  obtain ⟨eb, ib, -⟩ := upb _ L le_sup_right leFL d2
  obtain ⟨-, -, itM⟩ := upb _ Mt le_sup_right leMt d3
  have run : ∀ Q ∈ D, Two D {P | Same (kp L) Q P} → ∃ A : Cusp L (Fin m), Rg A ∧ IsAttachedIntegerExponent A ι (hf m) ra ∧ HasArithmeticProgressionWeights A 1 ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P) ∧ ∀ P ∈ D, ¬ Same (kp L) Q P → IsSupercuspidalAt₂ A P := fun Q hQ t3 =>
    hs_G1 hBc hAt hUp hLo hG hGt hInd hShp hAdq hUn hL1 (e' := e') (θt := θ true) (θf := θ false)
      (Wt := W true) (Wf := W false) (χt := χ true) (χf := χ false) pk dv two fb rr pol unr tyA ab sb ei hE tL har lD
      hθ hQ t3 hD hred (hb true).1 (hb false).1 (hb false).2 r₁ t₁ c₁ ell sim (fun h z hz => leFL (hi h z hz))
      (ib imb) (itM irb) (fun h => eb ▸ bgb (by simpa using h.mul_left 2))
  obtain ⟨Q₀, hQ₀, g, hg, ns⟩ := rich
  have gD := dv.inv Q₀ hQ₀ g hg
  have g'D : g⁻¹ • g • Q₀ ∈ D := by rw [smul_smul, inv_mul_cancel, one_smul]; exact hQ₀
  have ns' : ¬ Same (kp L) (g • Q₀) (g⁻¹ • g • Q₀) := fun s => ns (by
    have := samePlace_symm₂ s
    rwa [smul_smul, inv_mul_cancel, one_smul] at this)
  obtain ⟨A, rgA, aA, apA, spA, scA⟩ := run Q₀ hQ₀ (two_same_of_not_same_smul two dv.max hQ₀ gD ns)
  obtain ⟨A₂, rg₂, a₂, -, -, sc₂⟩ := run (g • Q₀) gD (two_same_of_not_same_smul two dv.max gD g'D ns')
  have uA := rgA.conjSelfDual₂.1
  have bc : IsWeakBaseChangeOf A A₂ := ((hAt l m L ι A (hf m) ra m0 uA aA).1 L A₂ le_rfl).2 a₂
  obtain ⟨-, -, -, -, -, -, uP⟩ := hUp m L L A A₂ rgA.fd (.refl) uA rg₂.conjSelfDual₂.1 bc
  refine ⟨L, ‹_›, A, tL, lD, rgA, (hLo m L A ⊥ m0 rgA.fd uA).1.2 ⟨rgA.conjSelfDual₂, apA⟩, aA, fun P h => ?_, spA⟩
  by_cases hx : Same (kp L) Q₀ P
  · exact (uP P).2.2.2.2.2.1 (sc₂ P h fun s => ns (samePlace_trans hx (samePlace_symm₂ s)))
  · exact scA P h hx

end LocalTypeBaseChange
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

theorem hsG_of (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : DivisionPlaceModulus.AutomorphicTwistModulus) : HsG := by
  intro l m k _ K _ ι πb ra rb D pk dg kD fdK rr pol _ unr cl tyA fb ab sb ei imK
  open mh1 b2 LocalTypeBaseChange in
  have m0 : 0 < m := pk.pm.pos
  obtain ⟨dv, two, hq⟩ := id dg
  by_cases hk : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K
  · exact LocalTypeBaseChange.coreG hFl hBc hAt hUp hLo hG hGt hSim hFill hInd hShp hAdq hIm hUn hL1 hHtw pk dg kD fb rr pol unr
      (fun P hP hl => (cl P hP hl).2) tyA ab sb ei imK hk
  push Not at hk
  obtain ⟨l2, z, hz, -⟩ := hk
  have lp : l.Prime := Fact.out
  have om := fb.rg.odd
  obtain ⟨-, irK, bgK⟩ := imK
  have c2 : l ∣ 2 * (m * k) := l2 ▸ Dvd.intro _ rfl
  obtain ⟨Xk, fXk, gXk, KXk, -, -, upK⟩ := hIm l m K ra fdK rr
  have gX' : GalOver (kp K) Xk := ⟨inf_le_left.trans KXk, fun g _ h hh => gXk.2 g (Gal_bot g) h hh⟩
  obtain ⟨B₀, hB₀⟩ := dv.fin
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off (insert l B₀) P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  have inv : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, ∀ g ∈ Gal (kp K),
      g • P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro P (h | ⟨h, h'⟩) g hg
    · exact .inl (dv.inv P h g hg)
    · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩
  obtain ⟨K₁, t1, f1, -, dj1, s1⟩ := mh1.enlarge hFl fdK fXk gX' hS inv
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lk1 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (s1 P (.inl h)).2 ▸ loc_le
  obtain ⟨K₂, t2, f2, hi₂, lD1, le2, par⟩ := mh1.two_ext (D := D) f1 hz
    (fun P h h' => (s1 P (.inr ⟨h, l2 ▸ h'⟩)).1) dv.max (fun P h => l2 ▸ dv.ne P h)
    (fun P h => by
      rw [residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P h)]
      exact (hq P h).of_dvd (Dvd.intro _ rfl))
  have tw := t1.trans t2
  have le := le_of_fieldTower₃ tw
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : NumberField K₂ := nf K₂
  have lD : ∀ P ∈ D, loc K P ≤ Gal K₂ := fun P h g hg => lD1 P h (by rw [(s1 P (.inl h)).2]; exact hg)
  obtain ⟨ek, -, ik⟩ := upK _ K₁ le_rfl le1 dj1
  have hom : ∀ {N : Fld}, K ≤ N → IsHom (Gal N ⊓ Gal (cyc l)) (red ra) := fun h a ha b hb =>
    rr.1.red a (Gal_anti h ha.1) b (Gal_anti h hb.1)
  have im₂ : CyclotomicImageCondition (2 * (m * k)) K₂ ra := b2.cyclotomicImageCondition_of_degree_le_two _ l2 om (hom le1) le2 par (ik irK) (ek ▸ bgK c2)
  obtain ⟨P₀, h0, -⟩ := id two
  have sc : IsSupercuspidalAt₂ πb P₀ := by
    obtain ⟨_, _, _, _, _, t⟩ := fb.ty P₀ h0
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK fb.rg.conjSelfDual₂.1 t
  obtain ⟨πb₂, ub₂, bcb⟩ := hBc m K K₂ πb P₀ m0 fdK tw fb.rg.conjSelfDual₂.1 sc (lD _ h0)
  have ab₂ : IsAttachedIntegerExponent πb₂ ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 fb.rg.conjSelfDual₂.1 ab).1 K₂ πb₂ le).1 bcb
  have e₂ : Iso (Gal K₂) (red ra) (red rb) := ei.mono (Gal_anti le)
  have ira := im₂.2.1.mono (inf_le_left : _ ≤ Gal K₂)
  have rr₂ : IsRep (Gal K₂) ra := rr.mono (Gal_anti le)
  obtain ⟨L, _, A, tw', lD', x⟩ := LocalTypeBaseChange.coreG hFl hBc hAt hUp hLo hG hGt hSim hFill hInd hShp hAdq hIm hUn hL1 hHtw
    pk (D := D) (πb := πb₂) (ι := ι) (ra := ra) (rb := rb)
    ⟨mt1.isSplitPlaceSetAwayFromEll_of_le fdK f2 le dv, two, fun P h => by rw [residueCard_eq_of_split₂ le (dv.max P h) (lD P h)]; exact hq P h⟩ kD
    (isTypedIwahoriForm_baseChange_of_split hUp fb tw ub₂ bcb dv lD) rr₂
    (fun s hs hn g hg => pol s (Gal_anti (maximalReal_mono le) hs) (not_gal fdK.1 f2.1 le hs hn) g (Gal_anti le hg))
    (fun P hP h hl g hg => unr P hP h hl g ⟨hg.1, Gal_anti le hg.2⟩)
    (fun P hP hl => by
      have h := BreuilKisin.deformationRing_hypotheses_holds.L.res m l K K₂ P ra ra ⟨inferInstance, hP, hl⟩ ⟨inferInstance, hP, hl⟩ (loc_mono le)
        (rr.mono loc_le) (rr₂.mono loc_le) (.refl _ _)
      exact ⟨h.1 (cl P hP hl).2.1, h.2 _ (cl P hP hl).2.2⟩)
    (fun P h => by
      obtain ⟨e, t⟩ := tyA P h
      exact ⟨e, LocalTypeBaseChange.galoisType_of_split_extension le (lD P h) t⟩) ab₂
    (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (ira.iso e₂))) e₂ im₂ fun _ => hi₂
  exact ⟨L, ‹_›, A, tw.trans tw', fun P h g hg => lD' P h ⟨hg.1, lD P h hg⟩, x⟩

end T
end DworkFamily

end
end
