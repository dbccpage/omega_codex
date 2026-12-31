import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b3
open mt1
variable {l : ℕ} [Fact l.Prime] {m c : ℕ}

theorem box_tensor_of_weight_ranges (hS : K.Sim) {L : Fld} {P : Ideal Zb} {ra : Rep m (Ol l)} {W : Rep c (Ol l)}
    {h : HodgeTateWeightFamily l} {wW : Multiset ℤ} {x₀ x₁ y₀ y₁ : ℤ} (at' : LocalLiftingRing.At l L P)
    (i1 : IsRep (loc L P) ra) (i3 : IsRep (loc L P) W)
    (c1 : PadicHodge.D.cris m l L P ra) (c3 : PadicHodge.D.cris c l L P W)
    (d1 : PadicHodge.D.dR m l L P ra h) (d3 : PadicHodge.D.dR c l L P W fun _ => wW)
    (b1 : ∀ j, Induces j P → ∀ x ∈ h j, x₀ ≤ x ∧ x ≤ x₁)
    (b3 : ∀ y ∈ wW, y₀ ≤ y ∧ y ≤ y₁) (lo : 0 ≤ x₀ + y₀) (hi : x₁ + y₁ ≤ ((m * c - 1 : ℕ) : ℤ)) :
    TameTaylorWilesSystems.Box (m * c) (m * c - 1) L P (tn ra W) := by
  have s2 := hS l m c L P ra W at' i1 i3
  refine ⟨s2.1 c1 c3, _, s2.2.1 _ _ d1 d3, fun j hj a ha => ?_⟩
  obtain ⟨x, hx, a', ha', rfl⟩ : ∃ z ∈ h j, ∃ y ∈ wW, z + y = a := by
    obtain ⟨z, hz, h2⟩ := Multiset.mem_bind.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h2
    exact ⟨z, hz, y, hy, rfl⟩
  have e1 := b1 j hj x hx
  have e3 := b3 a' ha'
  constructor <;> linarith [e1.1, e1.2, e3.1, e3.2]

theorem at_place (hTG : TameTaylorWilesSystems.T.TameGal) {L : Fld} {P : Ideal Zb} {K : Fld} [NumberField K] {πa : Cusp K (Fin m)}
    {ra : Rep m (Ol l)} {W : Rep c (Ol l)} (fd : FiniteDimensional ℚ L)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (m0 : 0 < m) (c0 : 0 < c) (hN : m * c < l) (iw : HasIwahoriFixedVector πa P)
    (ty : ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (uW : Unram L P W) (cU : loc L P ≤ Gal (cyc l)) :
    ∃ (sf : ℕ) (nf : Fin (sf + 1) → ℕ) (τ : G) (cc : Fin (sf + 1) → Ql l), TameTaylorWilesSystems.GeneratesProLInertia l L P τ ∧ ∑ j, nf j = m * c ∧
      (∀ j, 0 < nf j) ∧ Function.Injective cc ∧ (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (tn ra W) τ).val ∧ TameTaylorWilesSystems.Exact nf (gen (tn ra W) τ).val := by
  have lp : l.Prime := Fact.out
  obtain ⟨τ, hτ⟩ := (hTG l 1 ⊥ L P ⟨fd, hP, hl⟩ inferInstance).1
  have t1 := ty τ hτ _ _ (parF_one_of_hasIwahoriFixedVector iw)
  have e := gen_tensor_val_of_eq_one (r := ra) (uW τ hτ.1)
  have nR : IsNilpotent (rx ((gen ra τ).val ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) - 1) := by
    obtain ⟨k, hk⟩ := isNilpotent_sub_one_of_jordanTypeEquations t1
    exact ⟨k, by rw [rx_sub_one_pow, kron_one_pow, hk]; simp⟩
  have hNp : 0 < m * c := by positivity
  obtain ⟨s, n, pos, sum, t, ex, -⟩ := exists_type hNp nR
  have hs : s + 1 ≤ l := by
    have : ∑ _j : Fin (s + 1), 1 ≤ ∑ j, n j := Finset.sum_le_sum fun j _ => pos j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨cc, ci, cr⟩ := roots (l := l) (s + 1) hs
  have hq := th3.q_mod fd hP hl cU
  refine ⟨s, n, τ, cc, hτ, sum, pos, ci, fun j => ⟨?_, (cr j).2⟩, e ▸ t, e ▸ ex⟩
  have h1 : TameTaylorWilesSystems.residueFieldCard₃ L P % l = 1 := by
    have : TameTaylorWilesSystems.residueFieldCard₃ L P % l = 1 % l := hq
    rwa [Nat.mod_eq_of_lt lp.one_lt] at this
  rw [pow_eq_pow_mod _ (cr j).1, h1, pow_one]

theorem exists_tameTypeData (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : K.Fl) {L K : Fld} [NumberField K] {πa : Cusp K (Fin m)}
    {ra : Rep m (Ol l)} {W : Rep c (Ol l)} {D U : Set (Ideal Zb)}
    {R' : Rep (m * c) (Ol l)} (fd : Fd L) (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (m0 : 0 < m) (c0 : 0 < c)
    (hN : m * c < l) (iw : ∀ P ∈ U, HasIwahoriFixedVector πa P)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (uW : ∀ P ∈ U, Unram L P W) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l)) (tR : ∀ P ∈ U, ∀ g ∈ loc L P, red R' g = 1)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box (m * c) (m * c - 1) L P (tn ra W)) :
    ∃ (T : Finset (Ideal Zb)) (sf : Ideal Zb → ℕ) (nf : ∀ P, Fin (sf P + 1) → ℕ) (τ : Ideal Zb → G)
      (cc : ∀ P, Fin (sf P + 1) → Ql l), (mkY T sf nf τ cc : TameTypeData l (m * c)).Ok L D (red R') ∧
      (mkY T sf nf τ cc : TameTypeData l (m * c)).U L = U ∧
      (∀ P : Ideal Zb, P.IsMaximal → (mkY T sf nf τ cc : TameTypeData l (m * c)).S L true P (tn ra W)) ∧
      ∀ P ∈ T, TameTaylorWilesSystems.Exact (nf P) (gen (tn ra W) (τ P)).val := by
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl (F := kp L) (S := U) (B := B) fd.1.tr.1
    (fun P hP => ⟨dU.max P hP, hB P hP⟩)
  have place : ∀ P, ∃ (sf : ℕ) (nf : Fin (sf + 1) → ℕ) (τ : G) (cc : Fin (sf + 1) → Ql l), P ∈ U → TameTaylorWilesSystems.GeneratesProLInertia l L P τ ∧
      ∑ j, nf j = m * c ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧
      (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (tn ra W) τ).val ∧ TameTaylorWilesSystems.Exact nf (gen (tn ra W) τ).val := fun P => by
    by_cases h : P ∈ U
    · obtain ⟨s, n, τ, cc, p⟩ := at_place hTG (W := W) (πa := πa) (ra := ra) fd.1.fd
        (dU.max _ h) (dU.ne _ h) m0 c0 hN (iw P h) (ty P h) (uW P h) (cU P h)
      exact ⟨s, n, τ, cc, fun _ => p⟩
    · exact ⟨0, 0, 1, 0, fun z => (h z).elim⟩
  choose sf nf τ cc hY using place
  have hU : (mkY T sf nf τ cc : TameTypeData l (m * c)).U L = U := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨T, sf, nf, τ, cc, ⟨rT, hU.symm ▸ dU, hU.symm ▸ dis, fun P hP => cU P (tT P hP), fun P hP => tR P (tT P hP),
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU,
    fun P hP => ⟨box P hP, fun h => ?_⟩, fun P hP => (hY P (tT P hP)).2.2.2.2.2.2⟩
  exact (hY P (tT P h)).2.2.2.2.2.1

theorem type_gal (hGt : K.InertialTypeCompatibility) {n c' : ℕ} {K L Mt : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb}
    (rg : Rg π) (kL : K ≤ L) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) (hP : P ∈ D) (t1 : HasLargePrimeOrderType π l P) (loL : loc K P ≤ Gal L)
    (hq' : GaloisComparison.qq L P = GaloisComparison.qq K P)
    (cop : c'.Coprime n) (n0 : 0 < n) (hq : GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ c') (le : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L)
    (i0 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≠ 0) (hi : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) ≤ PrimeOrderBound n) :
    ∃ e, TyG ι L P r e ∧ TyG ι Mt P r e := by
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := t1
  have ie := mh1.inertia_inf_gal_eq_of_decomposition_le kL loL
  have tmL : Tm L P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  obtain ⟨P', h', -, f⟩ := mh1.two_far two (dv.max _ hP)
  have inT := ((hGt l n K ι π r P P' rg att (dv.spl _ h') (sc _ h') (dv.ne _ h') f ss (dv.max _ hP) (dv.ne _ hP)).1 _ it.2.2.2).1
  have inL : InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) := by
    obtain ⟨x, Y, e1, e2⟩ := inT
    exact ⟨x, Y, hq' ▸ e1, fun g hg => e2 g (ie ▸ hg)⟩
  have tmM : Tm Mt P e ϑ := mh1.tameType_of_relIndex_lt tmL pe le i0 (lt_of_le_of_lt hi je)
  have oL : orderOf (GaloisComparison.qq L P : ZMod e) = n := by rw [hq']; exact it.2.2.1
  have ord : orderOf (GaloisComparison.qq Mt P : ZMod e) = n := by
    rw [hq]
    push_cast
    rw [Nat.Coprime.orderOf_pow (by rw [oL]; exact cop.symm), oL]
  have cL : e.Coprime (GaloisComparison.qq L P) := by rw [hq']; exact it.2.1
  have cM : e.Coprime (GaloisComparison.qq Mt P) := by
    rw [hq]
    exact Nat.Coprime.pow_right _ cL
  have iM : InT ι Mt P r (charPowerOrbit n (GaloisComparison.qq Mt P) ϑ) := by
    rw [hq]
    exact mh1.int_pow inL le (fun g hg => tmM.2.2.1 g hg) oL cop n0
  exact ⟨e, ⟨pe, je, ne, dv.max _ hP, dv.ne _ hP, ϑ, tmL, cL, oL, inL⟩, ⟨pe, je, ne, dv.max _ hP, dv.ne _ hP, ϑ, tmM, cM, ord, iM⟩⟩

end b3
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b3
open mt1

structure Cy (l m k u s e' : ℕ) [Fact l.Prime] (K F L M Mt L₂ : Fld) [NumberField K] [NumberField F] [NumberField L]
    [NumberField M] (σ : Fin (m ^ 1 * k) → G) (ι : Ql l ≃+* ℂ) (w : Fin (m ^ 1 * k) → ℤ) (D U : Set (Ideal Zb))
    (θ : G → (Ol l)ˣ) (W : Rep (m ^ 1 * k) (Ol l)) (χ : Cusp M (Fin 1)) (πa : Cusp K (Fin m)) (Ab : Cusp F (Fin m))
    (ra rb : Rep m (Ol l)) (q₁ : Cusp L (Fin m)) : Prop where
  pk : Pk m k
  dv : IsSplitPlaceSetAwayFromEll l K D
  dvF : IsSplitPlaceSetAwayFromEll l F D
  two : Two D ∅
  fa : IsTypedIwahoriForm πa u l D U
  fb : IsTypedIwahoriForm Ab u l D ∅
  aa : IsAttachedIntegerExponent πa ι (hf m) ra
  ab : IsAttachedIntegerExponent Ab ι (hf m) rb
  sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)
  sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen rb)
  eqr : ∀ g ∈ Gal K, red ra g = red rb g
  kF : K ≤ F
  twr : FieldTower₃ F L
  har : HarrisFields (m ^ 1 * k) L M Mt L₂ σ
  fil : Fil L M Mt L₂ σ ι e' w D θ W χ
  imW : ImW L (red W)
  locD : ∀ P ∈ D, loc K P ≤ Gal L
  locF : ∀ P ∈ D, loc K P ≤ Gal F
  qD : ∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ k
  iD : ∀ P ∈ D, (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) = m
  residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * k) ≡ 1 [MOD l]
  im : ImageBigOrPrimeToEll L (red ra)
  irM : Irr (Gal Mt ⊓ Gal (cyc l)) (red ra)
  lc : ¬ l ∣ m ^ 1 * k
  l2 : l ≠ 2
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P
  tile : multisetSumset (apM m u) (apM (m ^ 1 * k) s) = apM (m * (m ^ 1 * k)) 1
  hE : (m - 1) / 2 + e' = (m * (m ^ 1 * k) - 1) / 2
  hw : ∀ j, w j = e' + s * j - s * hf (m ^ 1 * k)
  uq : q₁.Unitary
  bq : IsWeakBaseChangeOf Ab q₁

section
variable {l m k u s e' : ℕ} [Fact l.Prime] {K F L M Mt L₂ : Fld} [NumberField K] [NumberField F] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa : Cusp K (Fin m)} {Ab : Cusp F (Fin m)}
  {ra rb : Rep m (Ol l)} {q₁ : Cusp L (Fin m)}

namespace Cy
variable (x : Cy l m k u s e' K F L M Mt L₂ σ ι w D U θ W χ πa Ab ra rb q₁)
include x

theorem m0 : 0 < m := x.pk.pm.pos
theorem om : Odd m := x.pk.pm.odd_of_ne_two x.pk.m2
theorem odd_pow_one_mul : Odd (m ^ 1 * k) := x.har.odd
theorem c0 : 0 < m ^ 1 * k := x.odd_pow_one_mul.pos
theorem ck : k.Coprime m := (Nat.coprime_primes x.pk.pk x.pk.pm).2 x.pk.km
theorem fK : Fd K := x.fa.rg.fd
theorem fF : Fd F := x.fb.rg.fd
theorem fL : Fd L := x.har.fdL
theorem base_le_top_field : F ≤ L := mh1.le_of_fieldTower₃ x.twr
theorem kL : K ≤ L := x.kF.trans x.base_le_top_field
theorem dvL : IsSplitPlaceSetAwayFromEll l L D := isSplitPlaceSetAwayFromEll_of_le x.fK x.fL x.kL x.dv
theorem leM : Gal Mt ≤ Gal L := by
  rw [x.har.cap]
  exact inf_le_left.trans (Gal_anti x.har.le)
theorem leI (P : Ideal Zb) : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L := inf_le_inf_left _ x.leM
theorem red_tensor_eq (g : G) (hg : g ∈ Gal L) : red (tn ra W) g = red (tn rb W) g := by
  have g' := Gal_anti x.kL hg
  rw [red_tensor, red_tensor]
  exact tensor_rep_congr (x.eqr g g') rfl
theorem qL {P : Ideal Zb} (hP : P ∈ D) : GaloisComparison.qq L P = GaloisComparison.qq K P := mh1.residueCard_eq_of_split₂ x.kL (x.dv.max _ hP) (x.locD P hP)
theorem loc_le_gal_of_mem {P : Ideal Zb} (hP : P ∈ D) : loc F P ≤ Gal L := (loc_mono x.kF).trans (x.locD P hP)

theorem scA (hLo : PolarisedDeformation.K.Lo) : ∀ P ∈ D, IsSupercuspidalAt₂ πa P := fun P hP => by
  obtain ⟨e, ϑ, -, -, -, it⟩ := x.fa.ty P hP
  exact (hLo m K πa P x.m0 x.fa.rg.fd x.fa.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it
theorem scB (hLo : PolarisedDeformation.K.Lo) : ∀ P ∈ D, IsSupercuspidalAt₂ Ab P := fun P hP => by
  obtain ⟨e, ϑ, -, -, -, it⟩ := x.fb.ty P hP
  exact (hLo m F Ab P x.m0 x.fb.rg.fd x.fb.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it
theorem cmp_first_form (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) : Cmp πa ι ra := by
  obtain ⟨P₀, h0, -⟩ := id x.two
  exact (hG l m K ι πa P₀ x.fa.rg (x.dv.spl _ h0) (x.scA hLo P₀ h0) (x.dv.ne _ h0)).1 ra x.aa x.sa
theorem cmp_second_form (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) : Cmp Ab ι rb := by
  obtain ⟨P₀, h0, -⟩ := id x.two
  exact (hG l m F ι Ab P₀ x.fb.rg (x.dvF.spl _ h0) (x.scB hLo P₀ h0) (x.dvF.ne _ h0)).1 rb x.ab x.sb
theorem polE_gen_first (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) : IsPolarisedOnTraces₂ (2 * ((m - 1) / 2)) (kp L) L (eps l) (gen ra) := by
  have e2 : 2 * ((m - 1) / 2) = m - 1 := by
    obtain ⟨t, ht⟩ := x.om
    omega
  rw [e2]
  exact polarisation_of_le x.fK.1 x.fL.1 x.kL fun s hs hn g hg => (x.cmp_first_form hLo hG).1 s hs hn g hg
theorem polE_gen_second (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) : IsPolarisedOnTraces₂ (2 * ((m - 1) / 2)) (kp L) L (eps l) (gen rb) := by
  have e2 : 2 * ((m - 1) / 2) = m - 1 := by
    obtain ⟨t, ht⟩ := x.om
    omega
  rw [e2]
  exact polarisation_of_le x.fF.1 x.fL.1 x.base_le_top_field fun s hs hn g hg => (x.cmp_second_form hLo hG).1 s hs hn g hg
theorem unram_of_notMem_of_notMem (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) {P : Ideal Zb} (hP : P.IsMaximal) (d : P ∉ D) (d' : P ∉ U)
    (hl : (l : Zb) ∉ P) : Unram L P ra := by
  obtain ⟨P', h', -, f⟩ := mh1.two_far x.two hP
  have oth : HasOtherSupercuspidalPlace l πa P := ⟨P', x.dv.spl _ h', x.scA hLo _ h', x.dv.ne _ h', f⟩
  have u1 : Unram K P ra := ((((x.cmp_first_form hLo hG).2 P hP oth).1 hl).1 (x.fa.sph P hP d d')).1
  exact fun g hg => u1 g ⟨hg.1, Gal_anti x.kL hg.2⟩

theorem known_side (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hAdq : H.TensorAdequacy) :
    ∃ B' : Cusp L (Fin (m * (m ^ 1 * k))), IsUnitaryConjSelfDual q₁ ∧ IsAttachedIntegerExponent q₁ ι (((m - 1) / 2 : ℕ) : ℤ) rb ∧
      Known L ι B' (tn rb W) D ∧ Big L (red (tn rb W)) ∧ (∀ P ∈ D, DivAt True L P (tn rb W) (tn rb W)) ∧
      ∀ P ∈ D, TyM q₁ l Mt P ∧ Irr (loc Mt P) (red rb) ∧ Irr (loc L P) (red (tn rb W)) := by
  have lp : l.Prime := Fact.out
  have m0 := x.m0
  have fL := x.fL
  have kL := x.kL
  have rb1 := x.fb.rg
  have ub := rb1.conjSelfDual₂.1
  have upb := hUp m F L Ab q₁ x.fF x.twr ub x.uq x.bq
  have conjSelfDual₂ : IsUnitaryConjSelfDual q₁ := upb.2.1 rb1.conjSelfDual₂
  have att : IsAttachedIntegerExponent q₁ ι (hf m) rb := ((hAt l m F ι Ab (hf m) rb m0 ub x.ab).1 L q₁ x.base_le_top_field).1 x.bq
  have tyB : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType q₁ P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = m ∧ InT ι L P rb (charPowerOrbit m (GaloisComparison.qq L P) ϑ) := fun P hP => by
    obtain ⟨e, ϑ, pe, -, ne, t, tm, o, -, i, -⟩ := inertialType_orbit_over_both_fields (ι := ι) (Mt := Mt) (c' := k) hUp hGt rb1 x.twr x.uq x.bq x.ab x.sb x.dvF x.two
      (x.scB hLo) hP (x.fb.ty P hP) (x.loc_le_gal_of_mem hP) x.ck m0 (x.qD P hP) (x.leI P) (by rw [x.iD P hP]; exact m0.ne')
      (by rw [x.iD P hP]; exact le_primeOrderBound m)
    exact ⟨e, ϑ, fun z => ne ((Nat.prime_dvd_prime_iff_eq lp pe).1 z).symm, t, tm, o, i⟩
  have pol := x.polE_gen_second hLo hG
  have hE : (((m - 1) / 2 : ℕ) + e' : ℤ) = hf (m * (m ^ 1 * k)) := by
    exact_mod_cast x.hE
  have tile : ∀ φ, multisetSumset (q₁.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (m * (m ^ 1 * k)) 1 := fun φ => by
    rw [(upb.2.2.2.2.2.1 u).1 x.fb.ap φ, weights_centred_eq_apM x.odd_pow_one_mul x.hw]
    exact x.tile
  have sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph q₁ P := fun P hP h =>
    (upb.2.2.2.2.2.2 P).2.1 (x.fb.sph P hP h (Set.notMem_empty _))
  have ellL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P := fun P hP h =>
    mh1.spl_mono x.fK.1 fL.1 kL (x.ell P hP h)
  obtain ⟨B', w0, rg, aB, cmp, lB, box, div, kn⟩ := mh1.core1 hInd hLo hG hShp x.har x.fil x.om x.pk.pm.one_lt x.dvL x.two conjSelfDual₂ att pol
    hE tile sph ellL tyB
  have big : Big L (red (tn rb W)) := by
    obtain ⟨P₀, h0, -⟩ := id x.two
    obtain ⟨e, tL, tM⟩ := type_gal (ι := ι) (L := L) (Mt := Mt) (c' := k) hGt x.fa.rg kL x.aa x.sa x.dv x.two (x.scA hLo) h0 (x.fa.ty P₀ h0)
      (x.locD P₀ h0) (x.qL h0) x.ck m0 (x.qD P₀ h0) (x.leI P₀) (by rw [x.iD P₀ h0]; exact m0.ne')
      (by rw [x.iD P₀ h0]; exact le_primeOrderBound m)
    have b0 := ((hAdq l m (m ^ 1 * k) L M Mt L₂ σ ι e' w D θ W χ ra P₀ e x.pk.pm x.pk.m2 (fun h => (x.l2 h).elim)
      fL.1.fd (x.aa.1.mono (Gal_anti kL)) tL x.im).2 x.har x.fil x.imW x.dvL h0 tM (fun z => (x.lc z).elim)).1 x.irM
    exact big_congr x.red_tensor_eq b0
  have sh : ∀ P ∈ D, DivAt True L P (tn rb W) (tn rb W) ∧ TyM q₁ l Mt P ∧
      Irr (loc Mt P) (red rb) ∧ Irr (loc L P) (red (tn rb W)) := fun P hP => by
    obtain ⟨e₀, ϑ, a, b, c, d, f⟩ := tyB P hP
    obtain ⟨i1, i2, k', S, -, qk, p, hp, pP, z⟩ := hShp l m (m ^ 1 * k) e₀ L M Mt L₂ σ ι e' w D θ W χ rb P ϑ
      x.har x.fil x.dvL hP (att.1.mono loc_le) a b.1 c b.2.1 b.2.2.1 d f
    refine ⟨⟨k', S, fun _ => ?_, e₀ * p, ?_, fun g hg => ⟨z g hg, z g hg⟩⟩, ⟨e₀, ϑ, a, b, c, d⟩, i1, i2⟩
    · rw [qk, x.qD P hP, x.qL hP, ← pow_mul, mul_comm k]
      exact x.residueCard_pow_not_modEq_one P hP
    · rw [lp.dvd_mul]
      rintro (y | y)
      · exact a y
      · rw [Nat.prime_dvd_prime_iff_eq lp hp] at y
        subst y
        exact x.dv.ne _ hP pP
  exact ⟨B', conjSelfDual₂, att, kn big.1, big, fun P hP => (sh P hP).1, fun P hP => (sh P hP).2⟩

theorem last (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl)
    {C : ℕ} (hC : L2a (m * (m ^ 1 * k)) C) (lrg : Lrg C l L) (hN : m * (m ^ 1 * k) < l)
    (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l))
    (rU : ∀ P ∈ U, ∀ g ∈ loc L P, red ra g = 1)
    (WU : ∀ P ∈ U, ∀ g ∈ loc L P, red W g = 1)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box (m * (m ^ 1 * k)) (m * (m ^ 1 * k) - 1) L P (tn ra W)) :
    ∃ A₁ : Cusp L (Fin m), Rg A₁ ∧ IsAttachedIntegerExponent A₁ ι (((m - 1) / 2 : ℕ) : ℤ) ra ∧
      (∀ φ, multisetSumset (A₁.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (m * (m ^ 1 * k)) 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A₁ P) ∧ ∀ P ∈ D, IsSupercuspidalAt₂ A₁ P ∧ ∃ Y, IsPotentiallyPrincipalSeries A₁ P Y := by
  have m0 := x.m0
  have c0 := x.c0
  have fL := x.fL
  have kL := x.kL
  have dvL := x.dvL
  obtain ⟨B', conjSelfDual₂, attA, kn, big, div, tyD⟩ := x.known_side hInd hLo hG hShp hUp hAt hGt hAdq
  have notD : ∀ P ∈ U, P ∉ D := fun P hP z => Set.disjoint_left.1 dis z hP
  obtain ⟨T, sf, nf, τ, cc, ok, eU, hS, ex⟩ := exists_tameTypeData (W := W) (R' := tn rb W) (πa := πa)
    (ra := ra) (D := D) hTG hFl fL dU dis m0 c0 hN x.fa.iwa ty
    (fun P hP => (x.fil.out P (dU.max _ hP) (notD P hP)).2.2 (dU.ne _ hP)) cU
    (fun P hP g hg => by
      rw [← x.red_tensor_eq g hg.2, red_tensor]
      exact tensor_eq_one_of_eq_one₂ _ _ g (rU P hP g hg) (WU P hP g hg)) box
  have n1 : 1 < m := x.pk.pm.one_lt
  have oN : Odd (m * (m ^ 1 * k)) := x.om.mul x.odd_pow_one_mul
  have isρ : IsRep (Gal L) ra := x.aa.1.mono (Gal_anti kL)
  have polρ := x.polE_gen_first hLo hG
  have e3 : 2 * ((m - 1) / 2) + 2 * e' = m * (m ^ 1 * k) - 1 := by
    have := x.hE
    obtain ⟨t, ht⟩ := oN
    omega
  have pol : Pol (kp L) L (eps l) (gen (tn ra W)) := fun s hs hn g hg => by
    have := polarisation_tensor₂ polρ x.fil.pol s hs hn g hg
    rwa [e3] at this
  have tgt : Tgt L (tn ra W) (tn rb W) (D ∪ (mkY T sf nf τ cc : TameTypeData l (m * (m ^ 1 * k))).U L) := by
    refine ⟨isRep_tensor₂ isρ x.fil.rep, pol, ⟨1, fun g hg => ?_⟩, fun P hP h hl g hg => ?_⟩
    · rw [← x.red_tensor_eq g hg]; simp
    · rw [eU] at h
      have d : P ∉ D := fun z => h (.inl z)
      have d' : P ∉ U := fun z => h (.inr z)
      exact tensor_eq_one_of_eq_one₂ _ _ g (x.unram_of_notMem_of_notMem hLo hG hP d d' hl g hg) ((x.fil.out P hP d).2.2 hl g hg)
  obtain ⟨B, ⟨w0, aB, sB, ut⟩, lev⟩ := hC l L ι B' (tn rb W) D (mkY T sf nf τ cc) kn x.two lrg ok big div true _ tgt hS
    (fun _ => ex)
  rw [eU] at sB
  have hE : (((m - 1) / 2 : ℕ) + e' : ℤ) = hf (m * (m ^ 1 * k)) := by
    exact_mod_cast x.hE
  have ellL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P := fun P hP h =>
    mh1.spl_mono x.fK.1 fL.1 kL (x.ell P hP h)
  have gd : Gd B := fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (dvL.spl P h)
    · by_cases h' : P ∈ U
      · exact .inl (dU.spl P h')
      · exact .inr (sB P hP h h')
  obtain ⟨A₁, rgA, attA₁, infA, lA⟩ := hUn l m (m ^ 1 * k) ((m - 1) / 2) L M Mt L₂ σ ι e' w D ∅ θ W χ B B' q₁
    ra rb x.har x.fil x.om n1 dvL x.two ellL hE w0 gd aB isρ polρ conjSelfDual₂.1 kn.w0.1.1 attA
    ⟨W, θ, χ, w, x.fil, kn.att, fun _ _ _ _ _ _ => rfl⟩ (fun P hP => by
      obtain ⟨t, i1, i2⟩ := tyD P hP
      refine ⟨t, TensorProductLifting.irr_gen (irr_congr (fun g hg => (x.eqr g (Gal_anti kL (x.leM hg.2))).symm) i1),
        TensorProductLifting.irr_gen (irr_congr (fun g hg => (x.red_tensor_eq g hg.2).symm) i2), fun _ => ut P hP (Set.notMem_empty _)⟩)
  exact ⟨A₁, rgA, attA₁, infA, fun P hP d d' => (lA P hP).1 d (sB P hP d d'),
    fun P hP => (lA P (dvL.max _ hP)).2.1 hP (Set.notMem_empty _)⟩

end Cy
end

end b3
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b3
open mt1

theorem isSplitPlaceSetAwayFromEll_one_of {l₀ : ℕ} {K : Fld} {D : Set (Ideal Zb)} (d : IsSplitPlaceSetAwayFromEll l₀ K D) : IsSplitPlaceSetAwayFromEll 1 K D :=
  ⟨d.max, d.spl, fun P h z => (d.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using z) isUnit_one),
    d.fin, d.inv⟩

theorem empty_isSplitPlaceSetAwayFromEll_one (K : Fld) : IsSplitPlaceSetAwayFromEll 1 K (∅ : Set (Ideal Zb)) :=
  ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩

theorem isTypedIwahoriForm_one {K : Fld} [NumberField K] {n u l₀ : ℕ} {π : Cusp K (Fin n)} {D U : Set (Ideal Zb)} (f : IsTypedIwahoriForm π u l₀ D U) :
    IsTypedIwahoriForm π u 1 D U :=
  ⟨f.rg, f.ap, fun P h => by
    obtain ⟨e, ϑ, pe, je, -, it⟩ := f.ty P h
    exact ⟨e, ϑ, pe, je, pe.ne_one, it⟩, f.sph, f.iwa⟩

variable {l : ℕ} [Fact l.Prime]

theorem pre (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hIm : H.ImUp) {m k a₀ k₀ C₁ : ℕ} (pk : Pk m k)
    (g1 : G4a (m * (m ^ a₀ * k₀)) C₁) {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {πa : Cusp K (Fin m)} {ra : Rep m (Ol l)} {D U : Set (Ideal Zb)}
    (hk : k₀ = 1 ∨ k₀.Prime) (ok : Odd k₀) (km : k₀ ≠ m) (a2 : a₀ ≤ 2) (cop : (m ^ (a₀ - 1) * k₀).Coprime m)
    (jb : m ^ min a₀ 1 ≤ PrimeOrderBound m) (lr1 : Lrg C₁ l K) (hl1 : ¬ l ∣ m ^ a₀ * k₀)
    (dg : IsDivisionPlaceSet l m K D) (kD₀ : ∀ P ∈ D, (k₀ : Zb) ∉ P) (dU : IsSplitPlaceSetAwayFromEll l K U) (dis : Disjoint D U)
    (fa : IsTypedIwahoriForm πa (m ^ a₀ * k₀) l D U) (aa : IsAttachedIntegerExponent πa ι (hf m) ra)
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (X₀ : Fld) (fX₀ : FiniteDimensional ℚ X₀)
    (gX₀ : GalOver ⊥ X₀) (hX₀ : K ≤ X₀) (cX₀ : cyc l ≤ X₀) (rX : ∀ g ∈ Gal X₀, red ra g = 1) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X₀ ∧ (∀ P ∈ D, loc K P ≤ Gal K₁) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁) ∧ IsSplitPlaceSetAwayFromEll l K₁ U ∧ (∀ P ∈ U, loc K₁ P ≤ Gal X₀) ∧
      (∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l K₁ P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P ra ∧ ∃ h : HodgeTateWeightFamily l, PadicHodge.D.dR m l K P ra h ∧
        ∀ j, Induces j P → ∀ x ∈ h j, hf m - (m ^ a₀ * k₀ : ℕ) * hf m ≤ x ∧ x ≤ hf m + (m ^ a₀ * k₀ : ℕ) * hf m) := by
  have lp : l.Prime := Fact.out
  have fK := fa.rg.fd
  have dv := dg.1
  have two := dg.2.1
  have qD : ∀ P ∈ D, GaloisComparison.qq K P ≡ 1 [MOD m] := fun P hP =>
    (dg.2.2 P hP).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by norm_num)) 4)
  obtain ⟨B₁, hB₁⟩ := dv.fin
  obtain ⟨B₂, hB₂⟩ := dU.fin
  have noff : ∀ {B B' : Finset ℕ} {P : Ideal Zb}, B ⊆ B' → ¬ Off B P → ¬ Off B' P := fun {B B' P} h n z =>
    n fun p hp => z p (h hp)
  let S : Set (Ideal Zb) := {P | P ∈ D ∨ P ∈ U ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)}
  obtain ⟨K₁, t1, f1, -, dk, eq, kil⟩ := shrink hFl (S := S) (U := U) (B := B₁ ∪ B₂ ∪ {l}) fK fX₀ (galOver_kp_of_galOver_bot gX₀ hX₀) fX₀ gX₀
    (fun P hP => by
      rcases hP with h | h | h
      · exact ⟨dv.max P h, noff (by intro x; simp; tauto) (hB₁ P h)⟩
      · exact ⟨dU.max P h, noff (by intro x; simp; tauto) (hB₂ P h)⟩
      · exact ⟨h.1, fun z => z l (by simp) lp h.2⟩)
    (fun P hP g hg => by
      rcases hP with h | h | h
      · exact .inl (dv.inv P h g hg)
      · exact .inr (.inl (dU.inv P h g hg))
      · exact .inr (.inr ⟨LocalLiftingRing.smul_max g h.1, mh1.nat_mem_smul.2 h.2⟩))
    dU.inv (fun P h => .inr (.inl h))
  have k1 := mh1.le_of_fieldTower₃ t1
  have locS : ∀ P ∈ S, P ∉ U → loc K P ≤ Gal K₁ := fun P h n => by
    rw [← eq P h n]
    exact loc_le
  have lD : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P hP => locS P (.inl hP) (fun z => Set.disjoint_left.1 dis hP z)
  have lL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁ := fun P hP hl =>
    locS P (.inr (.inr ⟨hP, hl⟩)) (fun z => dU.ne _ z hl)
  have dU1 := isSplitPlaceSetAwayFromEll_of_le fK f1 k1 dU
  have cU : ∀ P ∈ U, loc K₁ P ≤ Gal (cyc l) := fun P hP => (kil P hP).trans (Gal_anti cX₀)
  have om : Odd m := pk.pm.odd_of_ne_two pk.m2
  have s1 := single hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm g1 lr1 pk.pm pk.m2 hk ok km a2 hl1 om pk.pm.one_lt cop jb dv two qD kD₀
    fa aa sa t1 f1 lD lL dU1 dis cU (fun P hP g hg => rX g (kil P hP hg))
  exact ⟨K₁, t1, f1, dk, lD, lL, dU1, kil, s1.1, s1.2⟩

end b3
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b3
open mt1
variable {l : ℕ} [Fact l.Prime]

theorem transfer_aux_eq (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind)
    (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hTI : PolarisedDeformation.K.TypeIrreducibleModEll) (hTw : B.Tw) (hTy : B.TypesTransfer) (hDe : B.TowerDescent₃)
    {m k a₀ k₀ s C₁ C₃ : ℕ} (pk : Pk m k) (g1 : G4a (m * (m ^ a₀ * k₀)) C₁) (g3 : L2a (m * (m ^ 1 * k)) C₃)
    {K F : Fld} [NumberField K] [NumberField F] {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {ra rb : Rep m (Ol l)}
    {D U : Set (Ideal Zb)}
    (hk : k₀ = 1 ∨ k₀.Prime) (ok : Odd k₀) (km : k₀ ≠ m) (a2 : a₀ ≤ 2) (cop : (m ^ (a₀ - 1) * k₀).Coprime m)
    (jb : m ^ min a₀ 1 ≤ PrimeOrderBound m) (lr1 : Lrg C₁ l F) (lr3 : Lrg C₃ l F) (hl1 : ¬ l ∣ m ^ a₀ * k₀)
    (hN : m * (m ^ 1 * k) < l)
    (tile : multisetSumset (apM m (m ^ a₀ * k₀)) (apM (m ^ 1 * k) s) = apM (m * (m ^ 1 * k)) 1)
    (hwid : ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m + (s : ℤ) * hf (m ^ 1 * k) = hf (m * (m ^ 1 * k)))
    (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (kD₀ : ∀ P ∈ D, (k₀ : Zb) ∉ P) (ov : IsSplitChainField K F D)
    (residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * k) ≡ 1 [MOD l]) (dU : IsSplitPlaceSetAwayFromEll l K U) (dis : Disjoint D U)
    (fa : IsTypedIwahoriForm πa (m ^ a₀ * k₀) l D U) (fb : IsTypedIwahoriForm πb (m ^ a₀ * k₀) l D ∅) (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb)
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (eqr : ∀ g ∈ Gal K, red ra g = red rb g)
    (im1 : CyclotomicImageCondition 1 F ra) (bx : HasTypedTransfer F πb D) :
    ∃ A : Cusp F (Fin m), BXa πa A ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P) ∧
      ∀ P ∈ D, IsSupercuspidalAt₂ A P ∧ ∃ Y, IsPotentiallyPrincipalSeries A P Y := by
  have lp : l.Prime := Fact.out
  obtain ⟨fdF, kF, locF⟩ := id ov
  have fK := fa.rg.fd
  have dv := dg.1
  have two := dg.2.1
  have m0 := pk.pm.pos
  have om : Odd m := pk.pm.odd_of_ne_two pk.m2
  have ok' : Odd k := pk.pk.odd_of_ne_two pk.k2
  have oc : Odd (m ^ 1 * k) := by simpa using om.mul ok'
  have c0 : 0 < m ^ 1 * k := oc.pos
  have oN : Odd (m * (m ^ 1 * k)) := om.mul oc
  have u0 : 0 < m ^ a₀ * k₀ := Nat.mul_pos (pow_pos m0 _) ok.pos
  have lrK : Lrg C₁ l K := ⟨lr1.1, fun P hP hl => (lr1.2 P hP hl).trans (Gal_anti kF)⟩
  obtain ⟨Ab, bxa, sphA, scD⟩ := bx
  obtain ⟨rgA, apA, tyA⟩ := hTy m _ K F πb Ab D (isSplitPlaceSetAwayFromEll_one_of dv) two ov fb.rg fb.ap (isTypedIwahoriForm_one fb).ty u0 bxa
    (fun P s' _ => sphA P s') scD
  have fA : IsTypedIwahoriForm Ab (m ^ a₀ * k₀) l D ∅ := ⟨rgA, apA, fun P hP => by
    obtain ⟨e, ϑ, pe, je, ne, it⟩ := fb.ty P hP
    exact ⟨e, ϑ, pe, je, ne, tyA P hP e ϑ it⟩, fun P hP h _ => sphA P (fb.sph P hP h (Set.notMem_empty _)), fun P h => h.elim⟩
  have aA : IsAttachedIntegerExponent Ab ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 fb.rg.conjSelfDual₂.1 ab).1 F Ab kF).1 bxa.2.1
  obtain ⟨P₀, h0, -⟩ := id two
  have scb : ∀ P ∈ D, IsSupercuspidalAt₂ πb P := fun P hP => by
    obtain ⟨e, ϑ, -, -, -, it⟩ := fb.ty P hP
    exact (hLo m K πb P m0 fK fb.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it
  obtain ⟨e₀, ϑ₀, -, -, -, t₀⟩ := fb.ty P₀ h0
  have sA : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen rb) := mt2.semisimple_of_decomposition_le_gal hLo hGt hTI fb.rg ab sb dv two scb h0 t₀ (locF _ h0)
  have isF : IsRep (Gal F) ra := aa.1.mono (Gal_anti kF)
  obtain ⟨X₁, f₁, g₁, k₁, t₁, c₁, u₁⟩ := hIm l m F ra fdF isF
  obtain ⟨K₁, tw, f1, dk, lD, lL, dU1, kil, ty, cr⟩ := pre hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm pk g1 hk ok km a2 cop jb lrK hl1
    dg kD₀ dU dis fa aa sa X₁ f₁ g₁ (kF.trans k₁) c₁ t₁
  obtain ⟨tF, fF1, dF⟩ := hTw K K₁ F fK fdF kF tw
  have dFF : LinearlyDisjointFromGalois F (K₁ ⊔ F) X₁ := dF X₁ k₁ f₁ ⟨kF.trans k₁, fun x _ y hy => g₁.2 x (Gal_bot x) y hy⟩ dk
  have := nf fF1
  have k1F : K₁ ≤ K₁ ⊔ F := le_sup_left
  have FF : F ≤ K₁ ⊔ F := le_sup_right
  have kF1 := kF.trans FF
  obtain ⟨X₄, f₄, g₄, k₄, -⟩ := hIm l m (K₁ ⊔ F) ra fF1 (isF.mono (Gal_anti FF))
  have hle : (m - 1) / 2 ≤ (m * (m ^ 1 * k) - 1) / 2 := by
    have a2' : m ≤ m * (m ^ 1 * k) := Nat.le_mul_of_pos_right _ c0
    omega
  let e' := (m * (m ^ 1 * k) - 1) / 2 - (m - 1) / 2
  have hE : (m - 1) / 2 + e' = (m * (m ^ 1 * k) - 1) / 2 := Nat.add_sub_of_le hle
  let w : Fin (m ^ 1 * k) → ℤ := fun j => e' + s * j - s * hf (m ^ 1 * k)
  have locF1 : ∀ P ∈ D, loc K P ≤ Gal (K₁ ⊔ F) := fun P hP g hg => mem_Gal_sup.2 ⟨lD P hP hg, locF P hP hg⟩
  have qD1 : ∀ P ∈ D, GaloisComparison.qq (K₁ ⊔ F) P ≡ 1 [MOD m] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ kF1 (dv.max _ hP) (locF1 P hP)]
    exact (dg.2.2 P hP).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by norm_num)) 4)
  have nD : D.Nonempty := ⟨P₀, h0⟩
  obtain ⟨L, M, Mt, L₂, iM, σ, θ, W, χ, h1, -, h3, h4, har, h6, h7, h8, fil, imW⟩ :=
    fillW (a := 1) (e := e') (w₀ := w) (X := X₁ ⊔ X₄) hF hS hFl ι (Z := U) pk.pm pk.m2 (.inr pk.pk) ok' pk.km (by norm_num)
      (fun _ => rfl) fF1 inferInstance (galOver_kp_of_galOver_bot (galOver_bot_sup g₁ g₄) (k₄.trans le_sup_right))
      (isSplitPlaceSetAwayFromEll_of_le fK fF1 kF1 dv) qD1 kD nD (isSplitPlaceSetAwayFromEll_of_le f1 fF1 k1F dU1) dis
      (fun P hP hl' => mh1.spl_mono fK.1 fF1.1 kF1 (ell_of lrK P hP hl')) (weights_reflect_eq_self oc fun _ => rfl)
  have tL : FieldTower₃ F L := tF.trans h1
  have FL := mh1.le_of_fieldTower₃ tL
  have kL := kF.trans FL
  have F1L := mh1.le_of_fieldTower₃ h1
  have fL := har.fdL
  have := nf fL
  have locD : ∀ P ∈ D, loc K P ≤ Gal L := fun P hP g hg => h6 P (.inl hP) ⟨hg.1, locF1 P hP hg⟩
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal L := fun P hP hl' g hg =>
    h6 P (.inr ⟨hP, hl'⟩) ⟨hg.1, mem_Gal_sup.2 ⟨lL P hP hl' ⟨hg.1, Gal_anti kF hg.2⟩, hg.2⟩⟩
  have locK : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L := fun P hP hl' g hg =>
    locl P hP hl' ⟨hg.1, lr1.2 P hP hl' hg.1⟩
  have dLd : LinearlyDisjointFromGalois F L X₁ := disj_tr dFF h3 le_sup_left
  have dMd : LinearlyDisjointFromGalois F Mt X₁ := disj_tr dFF h4 le_sup_left
  have FM : F ≤ Mt := FL.trans (le_of_harrisFields har)
  have locFD : ∀ P ∈ D, loc F P ≤ Gal L := fun P hP => (loc_mono kF).trans (locD P hP)
  have scA : IsSupercuspidalAt₂ Ab P₀ := (scD P₀ h0).1
  obtain ⟨q₁, uq, bq⟩ := hBc m F L Ab P₀ m0 fdF tL rgA.conjSelfDual₂.1 scA (locFD _ h0)
  have cN : m ^ 1 * k ≤ m * (m ^ 1 * k) := Nat.le_mul_of_pos_left _ m0
  have x : Cy l m k (m ^ a₀ * k₀) s e' K F L M Mt L₂ σ ι w D U θ W χ πa Ab ra rb q₁ :=
    { pk := pk, dv := dv, dvF := isSplitPlaceSetAwayFromEll_of_le fK fdF kF dv, two := two, fa := fa, fb := fA, aa := aa, ab := aA, sa := sa, sb := sA,
      eqr := eqr, kF := kF, twr := tL, har := har, fil := fil, imW := imW, locD := locD, locF := locF,
      qD := fun P hP => by
        rw [mh1.residueCard_eq_of_split₂ F1L (dv.max _ hP) (h6 P (.inl hP))]
        simpa using (h8 P hP).1
      iD := fun P hP => by
        rw [mh1.inertia_inf_gal_eq_of_decomposition_le F1L (h6 P (.inl hP))]
        simpa using (h8 P hP).2
      residueCard_pow_not_modEq_one := residueCard_pow_not_modEq_one, im := (u₁ X₁ L le_rfl FL dLd).2.1 im1.1, irM := (u₁ X₁ Mt le_rfl FM dMd).2.2 im1.2.1,
      lc := fun z => by
        have := Nat.le_of_dvd c0 z
        omega
      l2 := fun z => by
        have : m ≤ m * (m ^ 1 * k) := Nat.le_mul_of_pos_right _ c0
        have := pk.pm.two_le
        omega
      ell := ell_of lrK, tile := tile, hE := hE, hw := fun _ => rfl, uq := uq, bq := bq }
  have k1L : K₁ ≤ L := k1F.trans F1L
  have ie : ∀ P ∈ U, Ine P ⊓ Gal K₁ = Ine P ⊓ Gal L := fun P hP =>
    le_antisymm (fun g hg => ⟨hg.1, (h7 P hP).1 ⟨hg.1, mem_Gal_sup.2 ⟨hg.2,
      Gal_anti k₁ (kil P hP ⟨Ine_le_Dec P hg.1, hg.2⟩)⟩⟩⟩) (inf_le_inf_left _ (Gal_anti k1L))
  have locU : ∀ P ∈ U, loc L P ≤ Gal X₁ := fun P hP => (loc_mono k1L).trans (kil P hP)
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * (m ^ 1 * k)) (m * (m ^ 1 * k) - 1) L P (tn ra W) := fun P hP hl => by
    obtain ⟨c1, h, d1, b1⟩ := cr P hP hl
    have eL : loc K P = loc L P := (mh1.loc_eq kL (locK P hP hl)).symm
    obtain ⟨-, crW, dRW⟩ := fil.ell P hP hl
    have hc := mh1.hf2 oc
    have hNn := mh1.hf2 oN
    have hE' : (hf m + (e' : ℤ)) = hf (m * (m ^ 1 * k)) := by exact_mod_cast hE
    have hpos : 0 < m * (m ^ 1 * k) := oN.pos
    refine box_tensor_of_weight_ranges hS (x₀ := hf m - ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m) (x₁ := hf m + ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m)
      (y₀ := e' - s * hf (m ^ 1 * k)) (y₁ := e' + s * hf (m ^ 1 * k)) ⟨fL.1.fd, hP, hl⟩
      ((aa.1.mono (Gal_anti kL)).mono loc_le) (fil.rep.mono loc_le)
      (cris_loc eL inferInstance c1) crW (deRham_of_loc_eq₂ eL inferInstance d1) dRW b1 ?_ ?_ ?_
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
      have j0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
      have j1 : ((j : ℕ) : ℤ) ≤ (((m ^ 1 * k : ℕ)) : ℤ) - 1 := by
        have := j.2
        omega
      have s0 : (0 : ℤ) ≤ (s : ℤ) := by positivity
      have q1 := mul_nonneg s0 j0
      have q2 := mul_le_mul_of_nonneg_left j1 s0
      rw [← hc] at q2
      simp only [w]
      constructor <;> linarith
    · linarith
    · rw [Nat.cast_pred hpos]
      linarith
  obtain ⟨A₁, rgA₁, attA₁, infA, sphA₁, dA⟩ := x.last hInd hLo hG hShp hUp hAt hGt hAdq hUn hTG hFl g3 (lrg_of_loc_le lr3 locl) hN
    (isSplitPlaceSetAwayFromEll_of_le f1 fL k1L dU1) dis (fun P hP => (locU P hP).trans (Gal_anti c₁))
    (fun P hP g hg => t₁ g (locU P hP hg)) (fun P hP => (h7 P hP).2.2)
    (fun P hP τ g s b pf => ty P hP τ (lgen_of_inertia_eq (ie P hP).symm g) s b pf) box
  have bxa' : BXa πa A₁ := ⟨rgA₁.conjSelfDual₂, ((hAt l m K ι πa (hf m) ra m0 fa.rg.conjSelfDual₂.1 aa).1 L A₁ kL).2 attA₁, fun φ => by
    refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) (fun h => ?_) ?_
    · have := congrArg Multiset.card h
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.card_zero] at this
      omega
    · rw [infA, fa.ap, weights_centred_eq_apM oc fun _ => rfl]
      exact tile.symm⟩
  obtain ⟨A, bA, -, sA', dA'⟩ := hDe m _ K F L πa A₁ D ∅ (isSplitPlaceSetAwayFromEll_one_of dv) two (empty_isSplitPlaceSetAwayFromEll_one K)
    (by rw [Set.union_empty]; exact ov) fa.rg fa.ap (by rw [Set.union_empty]; exact (isTypedIwahoriForm_one fa).ty) u0 tL locFD bxa'
    (fun P hP => ⟨1, one_mem _, by simpa using dA P hP⟩) (fun P h => h.elim)
    (fun P s' n => sphA₁ P s'.1 (fun h => n ((isSplitPlaceSetAwayFromEll_of_le fK fdF kF dv).spl P h))
      (fun h => n (mh1.spl_mono fK.1 fdF.1 kF (dU.spl P h))))
  exact ⟨A, bA, fun P hP d d' => sA' P (fa.sph P hP d d') (sphA₁ P hP d d'), fun P hP => dA' P (.inl hP)⟩

end b3
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation

theorem B.single_factor_transfer (hF : H.Fill) (hS : K.Sim) (hFl : K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hGt : K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing)
    (hTG : TameTaylorWilesSystems.T.TameGal) (hTI : K.TypeIrreducibleModEll) (hTw : B.Tw) (hTy : B.TypesTransfer) (hDe : B.TowerDescent₃) (hG4 : G4) (hL2 : L2) : B.Trn := by
  intro m k pk
  obtain ⟨Ca, ga⟩ : ∃ C, mt1.G4a (m * (m ^ 0 * 1)) C := hG4 _
  obtain ⟨Cb, gb⟩ : ∃ C, mt1.G4a (m * (m ^ 1 * k)) C := hG4 _
  obtain ⟨C3, g3⟩ := mt1.l2a hL2 (m * (m ^ 1 * k))
  refine ⟨Ca + Cb + C3 + m * (m ^ 1 * k) + m + 1,
    fun l u _ K F _ _ ι πa πb ra rb D U hu lrg dg kD ov residueCard_pow_not_modEq_one dU dis fa fb aa ab sa sb iso im pt => ?_⟩
  have lp : l.Prime := Fact.out
  obtain ⟨r₂, a₂, s₂, e₂⟩ := mt1.same_red ab sb iso
  have hl0 := lrg.1
  have kp0 : 0 < k := pk.pk.pos
  have m0 := pk.pm.pos
  have hN : m * (m ^ 1 * k) < l := by omega
  have lr : ∀ {C' : ℕ}, C' ≤ Ca + Cb + C3 + m * (m ^ 1 * k) + m + 1 → Lrg C' l F := fun h => ⟨by omega, lrg.2⟩
  have om : Odd m := pk.pm.odd_of_ne_two pk.m2
  have ha := mh1.hf2 om
  have oc : Odd (m ^ 1 * k) := by simpa using om.mul (pk.pk.odd_of_ne_two pk.k2)
  have hc := mh1.hf2 oc
  have hd := mh1.hf2 (om.mul oc)
  have c1 : ((m ^ 1 * k : ℕ) : ℤ) = (m : ℤ) * k := by push_cast; ring
  have c2 : ((m * (m ^ 1 * k) : ℕ) : ℤ) = (m : ℤ) * (m * k) := by push_cast; ring
  rw [c1] at hc
  rw [c2] at hd
  rcases hu with rfl | rfl
  · have e : m ^ 0 * 1 = 1 := by simp
    have fa0 : IsTypedIwahoriForm πa (m ^ 0 * 1) l D U := by rw [e]; exact fa
    have fb0 : IsTypedIwahoriForm πb (m ^ 0 * 1) l D ∅ := by rw [e]; exact fb
    refine b3.transfer_aux_eq hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hAdq hUn hTG hTI hTw hTy hDe (a₀ := 0) (k₀ := 1) (s := m) pk ga g3
      (.inl rfl) odd_one (fun z => by have := pk.pm.one_lt; omega) (by norm_num) (by simp)
      (by simpa using Nat.succ_le_of_lt (m0.trans_le (mt1.le_primeOrderBound m))) (lr (by omega)) (lr (by omega))
      (by rw [e]; exact fun z => lp.one_lt.ne' (Nat.dvd_one.1 z)) hN ?_ ?_ dg kD
      (fun P hP => by simpa using (Ideal.ne_top_iff_one _).1 (dg.1.max P hP).ne_top) ov residueCard_pow_not_modEq_one dU dis fa0 fb0 aa a₂ sa s₂ e₂ im pt
    · rw [e]
      have := PolarisedDeformation.K.monomialIrreducibility_statement.2.2.1 m (m ^ 1 * k) 1
      rwa [one_mul] at this
    · rw [e, Nat.cast_one, one_mul]
      have : 2 * (hf m + (m : ℤ) * hf (m ^ 1 * k)) = 2 * hf (m * (m ^ 1 * k)) := by
        linear_combination ha + (m : ℤ) * hc - hd
      exact mul_left_cancel₀ two_ne_zero this
  · have e : m ^ 1 * k = m * k := by simp
    have fa0 : IsTypedIwahoriForm πa (m ^ 1 * k) l D U := by rw [e]; exact fa
    have fb0 : IsTypedIwahoriForm πb (m ^ 1 * k) l D ∅ := by rw [e]; exact fb
    refine b3.transfer_aux_eq hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hAdq hUn hTG hTI hTw hTy hDe (a₀ := 1) (k₀ := k) (s := 1) pk gb g3
      (.inr pk.pk) (pk.pk.odd_of_ne_two pk.k2) pk.km (by norm_num)
      (by simpa using (Nat.coprime_primes pk.pk pk.pm).2 pk.km)
      (by simpa using mt1.le_primeOrderBound m) (lr (by omega)) (lr (by omega))
      (fun z => by
        have := Nat.le_of_dvd (by positivity) z
        have : m ^ 1 * k ≤ m * (m ^ 1 * k) := Nat.le_mul_of_pos_left _ m0
        omega) hN ?_ ?_ dg kD kD ov residueCard_pow_not_modEq_one dU dis fa0 fb0 aa a₂ sa s₂ e₂ im pt
    · have a1 := PolarisedDeformation.K.monomialIrreducibility_statement.2.2.1 (m ^ 1 * k) m 1
      rw [one_mul] at a1
      rw [(PolarisedDeformation.K.monomialIrreducibility_statement.2.2.2 (0 : Multiset ℂ) _ _).1, a1, mul_comm]
    · rw [c1, Nat.cast_one, one_mul]
      have : 2 * ((m : ℤ) * k * hf m + hf (m ^ 1 * k)) = 2 * hf (m * (m ^ 1 * k)) := by
        linear_combination (m : ℤ) * k * ha + hc - hd
      exact mul_left_cancel₀ two_ne_zero this

end PolarisedDeformation
end
end
