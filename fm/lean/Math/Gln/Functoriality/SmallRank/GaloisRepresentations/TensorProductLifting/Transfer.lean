import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt1
variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

theorem box_R (hS : K.Sim) {L : Fld} {P : Ideal Zb} {ra : Rep m (Ol l)} {ra' : Rep m' (Ol l)} {W : Rep c (Ol l)}
    {h h' : HodgeTateWeightFamily l} {wW : Multiset ℤ} {x₀ x₁ x₀' x₁' y₀ y₁ : ℤ} (at' : LocalLiftingRing.At l L P)
    (i1 : IsRep (loc L P) ra) (i2 : IsRep (loc L P) ra') (i3 : IsRep (loc L P) W)
    (c1 : PadicHodge.D.cris m l L P ra) (c2 : PadicHodge.D.cris m' l L P ra') (c3 : PadicHodge.D.cris c l L P W)
    (d1 : PadicHodge.D.dR m l L P ra h) (d2 : PadicHodge.D.dR m' l L P ra' h') (d3 : PadicHodge.D.dR c l L P W fun _ => wW)
    (b1 : ∀ j, Induces j P → ∀ x ∈ h j, x₀ ≤ x ∧ x ≤ x₁) (b2 : ∀ j, Induces j P → ∀ x ∈ h' j, x₀' ≤ x ∧ x ≤ x₁')
    (b3 : ∀ y ∈ wW, y₀ ≤ y ∧ y ≤ y₁) (lo : 0 ≤ x₀ + x₀' + y₀) (hi : x₁ + x₁' + y₁ ≤ ((m * m' * c - 1 : ℕ) : ℤ)) :
    TameTaylorWilesSystems.Box (m * m' * c) (m * m' * c - 1) L P (tn (tn ra ra') W) := by
  have s1 := hS l m m' L P ra ra' at' i1 i2
  have s2 := hS l (m * m') c L P (tn ra ra') W at' (isRep_tensor₂ i1 i2) i3
  refine ⟨s2.1 (s1.1 c1 c2) c3, _, s2.2.1 _ _ (s1.2.1 h h' d1 d2) d3, fun j hj a ha => ?_⟩
  obtain ⟨z, hz, a', ha', rfl⟩ : ∃ z ∈ multisetSumset (h j) (h' j), ∃ y ∈ wW, z + y = a := by
    obtain ⟨z, hz, h2⟩ := Multiset.mem_bind.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h2
    exact ⟨z, hz, y, hy, rfl⟩
  obtain ⟨x, hx, x', hx', rfl⟩ : ∃ x ∈ h j, ∃ y ∈ h' j, x + y = z := by
    obtain ⟨z', hz', h2⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h2
    exact ⟨z', hz', y, hy, rfl⟩
  have e1 := b1 j hj x hx
  have e2 := b2 j hj x' hx'
  have e3 := b3 a' ha'
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

def dis (n : ℕ) : SymplecticTransfer.Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩

theorem parF_one_of_hasIwahoriFixedVector {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {P : Ideal Zb} (h : HasIwahoriFixedVector π P) :
    HasParahoricFixedVector π P (fun _ : Fin n => 1) := by
  obtain ⟨hP, f⟩ := h
  refine ⟨hP, dis n, rfl, fun j => ?_, f⟩
  have : (Finset.univ.filter fun a : Fin n => ((dis n).blk a : ℕ) = j) = {j} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => Fin.ext h.2, fun h => ⟨Finset.mem_univ _, by subst h; rfl⟩⟩
  simp only [AutomorphicTensorProduct.sz]
  rw [this]
  simp

theorem isNilpotent_sub_one_of_jordanTypeEquations {n s : ℕ} {A : Matrix (Fin n) (Fin n) (Ql l)} {b : Fin s → ℕ}
    (h : TameTaylorWilesSystems.JordanTypeEquations b (fun _ => (1 : Ql l)) A) : IsNilpotent (A - 1) := by
  obtain ⟨h1, -⟩ := (jordanTypeEquations_iff _ _).1 h
  rw [sum_eq h1] at h1
  exact ⟨_, nil_of_charpoly h1⟩

theorem at_place (hTG : TameTaylorWilesSystems.T.TameGal) {L : Fld} {P : Ideal Zb} {K : Fld} [NumberField K] {πa : Cusp K (Fin m)}
    {πa' : Cusp K (Fin m')} {ra : Rep m (Ol l)} {ra' : Rep m' (Ol l)} {W : Rep c (Ol l)} (fd : FiniteDimensional ℚ L)
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c) (hN : m * m' * c < l)
    (iw : HasIwahoriFixedVector πa P) (iw' : HasIwahoriFixedVector πa' P)
    (ty : ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (uW : Unram L P W) (cU : loc L P ≤ Gal (cyc l)) :
    ∃ (sf : ℕ) (nf : Fin (sf + 1) → ℕ) (τ : G) (cc : Fin (sf + 1) → Ql l), TameTaylorWilesSystems.GeneratesProLInertia l L P τ ∧ ∑ j, nf j = m * m' * c ∧
      (∀ j, 0 < nf j) ∧ Function.Injective cc ∧ (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (tn (tn ra ra') W) τ).val ∧ TameTaylorWilesSystems.Exact nf (gen (tn (tn ra ra') W) τ).val ∧
      ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        c * ∑ i ∈ Finset.range m, xt b i * xt b' i ≤ nf 0 := by
  have lp : l.Prime := Fact.out
  obtain ⟨τ, hτ⟩ := (hTG l 1 ⊥ L P ⟨fd, hP, hl⟩ inferInstance).1
  have t1 := ty τ hτ _ _ (parF_one_of_hasIwahoriFixedVector iw)
  have t2 := ty' τ hτ _ _ (parF_one_of_hasIwahoriFixedVector iw')
  have e : (gen (tn (tn ra ra') W) τ).val = rx (rx ((gen ra τ).val ⊗ₖ (gen ra' τ).val) ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) := by
    rw [gen_tensor_val_of_eq_one (uW τ hτ.1), gen_tensor_val]
  obtain ⟨s, n, pos, sum, t, ex, hk⟩ := place_num (c := c) (isNilpotent_sub_one_of_jordanTypeEquations t1) (isNilpotent_sub_one_of_jordanTypeEquations t2) m0 m0' c0
  have hs : s + 1 ≤ l := by
    have : ∑ _j : Fin (s + 1), 1 ≤ ∑ j, n j := Finset.sum_le_sum fun j _ => pos j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨cc, ci, cr⟩ := roots (l := l) (s + 1) hs
  have hq := th3.q_mod fd hP hl cU
  refine ⟨s, n, τ, cc, hτ, sum, pos, ci, fun j => ⟨?_, (cr j).2⟩, e ▸ t, e ▸ ex,
    fun s₁ s₂ b b' p p' a a' => hk s₁ s₂ b b' (ty τ hτ _ _ p) (ty' τ hτ _ _ p') a a'⟩
  have h1 : TameTaylorWilesSystems.residueFieldCard₃ L P % l = 1 := by
    have : TameTaylorWilesSystems.residueFieldCard₃ L P % l = 1 % l := hq
    rwa [Nat.mod_eq_of_lt lp.one_lt] at this
  rw [pow_eq_pow_mod _ (cr j).1, h1, pow_one]

end mt1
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
namespace mt1
variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

def mkY {a : ℕ} (T : Finset (Ideal Zb)) (sf : Ideal Zb → ℕ) (nf : ∀ P, Fin (sf P + 1) → ℕ) (τ : Ideal Zb → G)
    (cc : ∀ P, Fin (sf P + 1) → Ql l) : TameTypeData l a := ⟨T, fun P => sf P + 1, nf, τ, cc⟩

theorem exists_local_transfer_data (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : K.Fl) {L K : Fld} [NumberField K] {πa : Cusp K (Fin m)}
    {πa' : Cusp K (Fin m')} {ra : Rep m (Ol l)} {ra' : Rep m' (Ol l)} {W : Rep c (Ol l)} {D U : Set (Ideal Zb)}
    {R' : Rep (m * m' * c) (Ol l)} (fd : Fd L) (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c)
    (hN : m * m' * c < l) (iw : ∀ P ∈ U, HasIwahoriFixedVector πa P) (iw' : ∀ P ∈ U, HasIwahoriFixedVector πa' P)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (uW : ∀ P ∈ U, Unram L P W) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l)) (tR : ∀ P ∈ U, ∀ g ∈ loc L P, red R' g = 1)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * c) (m * m' * c - 1) L P (tn (tn ra ra') W)) :
    ∃ (T : Finset (Ideal Zb)) (sf : Ideal Zb → ℕ) (nf : ∀ P, Fin (sf P + 1) → ℕ) (τ : Ideal Zb → G)
      (cc : ∀ P, Fin (sf P + 1) → Ql l), (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).Ok L D (red R') ∧
      (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).U L = U ∧ (∀ P ∈ T, P ∈ U) ∧
      (∀ P ∈ U, ∃ Q ∈ T, ∃ g ∈ Gal (kp L), P = g • Q) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).S L true P (tn (tn ra ra') W)) ∧
      (∀ P ∈ T, TameTaylorWilesSystems.Exact (nf P) (gen (tn (tn ra ra') W) (τ P)).val) ∧
      ∀ P ∈ T, ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        c * ∑ i ∈ Finset.range m, xt b i * xt b' i ≤ nf P 0 := by
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl (F := kp L) (S := U) (B := B) fd.1.tr.1
    (fun P hP => ⟨dU.max P hP, hB P hP⟩)
  have place : ∀ P, ∃ (sf : ℕ) (nf : Fin (sf + 1) → ℕ) (τ : G) (cc : Fin (sf + 1) → Ql l), P ∈ U → TameTaylorWilesSystems.GeneratesProLInertia l L P τ ∧
      ∑ j, nf j = m * m' * c ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧
      (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ L P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (tn (tn ra ra') W) τ).val ∧ TameTaylorWilesSystems.Exact nf (gen (tn (tn ra ra') W) τ).val ∧
      ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        c * ∑ i ∈ Finset.range m, xt b i * xt b' i ≤ nf 0 := fun P => by
    by_cases h : P ∈ U
    · obtain ⟨s, n, τ, cc, p⟩ := at_place hTG (W := W) (πa := πa) (πa' := πa') (ra := ra) (ra' := ra') fd.1.fd
        (dU.max _ h) (dU.ne _ h) m0 m0' c0 hN (iw P h) (iw' P h) (ty P h) (ty' P h) (uW P h) (cU P h)
      exact ⟨s, n, τ, cc, fun _ => p⟩
    · exact ⟨0, 0, 1, 0, fun z => (h z).elim⟩
  choose sf nf τ cc hY using place
  have hU : (mkY T sf nf τ cc : TameTypeData l (m * m' * c)).U L = U := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨T, sf, nf, τ, cc, ⟨rT, hU.symm ▸ dU, hU.symm ▸ dis, fun P hP => cU P (tT P hP), fun P hP => tR P (tT P hP),
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU, tT,
    fun P hP => mh1.not_out (cT P hP), fun P hP => ⟨box P hP, fun h => ?_⟩,
    fun P hP => (hY P (tT P hP)).2.2.2.2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.2.2.2⟩
  exact (hY P (tT P h)).2.2.2.2.2.1

end mt1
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
namespace mt1

theorem le_primeOrderBound (n : ℕ) : n ≤ PrimeOrderBound n := by
  have h1 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have h2 : n ^ 2 < 23 ^ n ^ 2 := Nat.lt_pow_self (by norm_num)
  exact (h1.trans h2.le).trans (le_max_right _ _)

structure Cx (l m m' k u s e' : ℕ) [Fact l.Prime] (K L M Mt L₂ : Fld) [NumberField K] [NumberField L] [NumberField M]
    (σ : Fin (m ^ 1 * k) → G) (ι : Ql l ≃+* ℂ) (w : Fin (m ^ 1 * k) → ℤ) (D U : Set (Ideal Zb)) (θ : G → (Ol l)ˣ)
    (W : Rep (m ^ 1 * k) (Ol l)) (χ : Cusp M (Fin 1)) (πa πb : Cusp K (Fin m)) (πa' πb' : Cusp K (Fin m'))
    (ra rb : Rep m (Ol l)) (ra' rb' : Rep m' (Ol l)) (p₁ q₁ : Cusp L (Fin m)) (p₁' q₁' : Cusp L (Fin m')) : Prop where
  pm : PrimeRankParameters m m' k
  dv : IsSplitPlaceSetAwayFromEll l K D
  two : Two D ∅
  fa : IsTypedIwahoriForm πa u l D U
  fb : IsTypedIwahoriForm πb u l D ∅
  fa' : IsTypedIwahoriForm πa' (m ^ 2 * k) l D U
  fb' : IsTypedIwahoriForm πb' (m ^ 2 * k) l D ∅
  aa : IsAttachedIntegerExponent πa ι (hf m) ra
  ab : IsAttachedIntegerExponent πb ι (hf m) rb
  aa' : IsAttachedIntegerExponent πa' ι (hf m') ra'
  ab' : IsAttachedIntegerExponent πb' ι (hf m') rb'
  sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)
  sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)
  sa' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra')
  sb' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb')
  eqr : ∀ g ∈ Gal K, red ra g = red rb g
  red_eq_second : ∀ g ∈ Gal K, red ra' g = red rb' g
  pt : PT πb πb'
  twr : FieldTower₃ K L
  har : HarrisFields (m ^ 1 * k) L M Mt L₂ σ
  fil : Fil L M Mt L₂ σ ι e' w D θ W χ
  imW : ImW L (red W)
  locD : ∀ P ∈ D, loc K P ≤ Gal L
  localGroupLeGaloisGroup : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L
  qD : ∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq L P ^ k
  iD : ∀ P ∈ D, (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) = m
  residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]
  im : ImageBigOrPrimeToEll L (red ra)
  im' : ImageBigOrPrimeToEll L (red ra')
  irL : Irr (Gal L ⊓ Gal (cyc l)) (red (tn ra ra'))
  irM : Irr (Gal Mt ⊓ Gal (cyc l)) (red (tn ra ra'))
  lc : ¬ l ∣ m ^ 1 * k
  l2 : l ≠ 2
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P
  tile : multisetSumset (multisetSumset (apM m u) (apM m' (m ^ 2 * k))) (apM (m ^ 1 * k) s) = apM (m * m' * (m ^ 1 * k)) 1
  hE : (m - 1) / 2 + (m' - 1) / 2 + e' = (m * m' * (m ^ 1 * k) - 1) / 2
  hw : ∀ j, w j = e' + s * j - s * hf (m ^ 1 * k)
  up : p₁.Unitary
  uq : q₁.Unitary
  up' : p₁'.Unitary
  uq' : q₁'.Unitary
  bp : IsWeakBaseChangeOf πa p₁
  bq : IsWeakBaseChangeOf πb q₁
  bp' : IsWeakBaseChangeOf πa' p₁'
  bq' : IsWeakBaseChangeOf πb' q₁'

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

namespace Cx
variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem m0 : 0 < m := x.pm.pm.pos
theorem m0' : 0 < m' := x.pm.pm'.pos
theorem om : Odd m := x.pm.pm.odd_of_ne_two x.pm.m2
theorem om' : Odd m' := x.pm.pm'.odd_of_ne_two (fun z => by have := x.pm.lt; have := x.pm.pm.two_le; omega)
theorem odd_pow_one_mul_of_setting : Odd (m ^ 1 * k) := x.har.odd
theorem c0 : 0 < m ^ 1 * k := x.odd_pow_one_mul_of_setting.pos
theorem cm : m.Coprime m' := (Nat.coprime_primes x.pm.pm x.pm.pm').2 x.pm.lt.ne
theorem ck : k.Coprime m := (Nat.coprime_primes x.pm.pk x.pm.pm).2 x.pm.km
theorem ck' : k.Coprime m' := (Nat.coprime_primes x.pm.pk x.pm.pm').2 x.pm.km'
theorem fK : Fd K := x.fa.rg.fd
theorem fL : Fd L := x.har.fdL
theorem kL : K ≤ L := mh1.le_of_fieldTower₃ x.twr
theorem dvL : IsSplitPlaceSetAwayFromEll l L D := isSplitPlaceSetAwayFromEll_of_le x.fK x.fL x.kL x.dv
theorem leM : Gal Mt ≤ Gal L := by
  rw [x.har.cap]
  exact inf_le_left.trans (Gal_anti x.har.le)
theorem leI (P : Ideal Zb) : Ine P ⊓ Gal Mt ≤ Ine P ⊓ Gal L := inf_le_inf_left _ x.leM

theorem irreducible_red_tensor : Irr (Gal Mt ⊓ Gal (cyc l)) (red (tn ra ra')) := x.irM

theorem red_tensor_eq₂ (g : G) (hg : g ∈ Gal L) : red (tn (tn ra ra') W) g = red (tn (tn rb rb') W) g := by
  have g' := Gal_anti x.kL hg
  rw [red_tensor, red_tensor]
  refine tensor_rep_congr ?_ rfl
  rw [red_tensor, red_tensor]
  exact tensor_rep_congr (x.eqr g g') (x.red_eq_second g g')
theorem red_tensor_eq_tensor (g : G) (hg : g ∈ Gal K) : red (tn ra ra') g = red (tn rb rb') g := by
  rw [red_tensor, red_tensor]
  exact tensor_rep_congr (x.eqr g hg) (x.red_eq_second g hg)

end Cx
end

end mt1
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
namespace mt1

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

namespace Cx
variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem sc_of (hLo : PolarisedDeformation.K.Lo) {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)} (h : IsTypedIwahoriForm π uu l D U') (n0 : 0 < n) :
    ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P hP => by
  obtain ⟨e, ϑ, -, -, -, it⟩ := h.ty P hP
  exact (hLo n K π P n0 h.rg.fd h.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it

theorem exact_inertial_type_transfer (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)}
    {A : Cusp L (Fin n)} {r : Rep n (Ol l)} (h : IsTypedIwahoriForm π uu l D U') (uA : A.Unitary) (bc : IsWeakBaseChangeOf π A)
    (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (n0 : 0 < n) (cop : k.Coprime n) (hn : m ≤ PrimeOrderBound n) {P : Ideal Zb}
    (hP : P ∈ D) : ∃ (e : ℕ) (ϑ : G → ℂˣ), e.Prime ∧ PrimeOrderBound n < e ∧ e ≠ l ∧ IsDepthZeroSupercuspidalType A P e ϑ ∧ Tm Mt P e ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e) = n ∧ e.Coprime (GaloisComparison.qq Mt P) ∧ InT ι L P r (charPowerOrbit n (GaloisComparison.qq L P) ϑ) ∧
      InT ι Mt P r (charPowerOrbit n (GaloisComparison.qq Mt P) ϑ) :=
  inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k) h.rg x.twr uA bc att ss x.dv x.two (x.sc_of hLo h n0) hP
      (h.ty P hP) (x.locD P hP) cop n0 (x.qD P hP) (x.leI P) (by rw [x.iD P hP]; exact x.m0.ne') (by rw [x.iD P hP]; exact hn)

theorem known_side (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences) (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) :
    ∃ (A : Cusp L (Fin (m * m'))) (B' : Cusp L (Fin (m * m' * (m ^ 1 * k)))), IsUnitaryConjSelfDual A ∧
      IsAttachedIntegerExponent A ι (((m - 1) / 2 + (m' - 1) / 2 : ℕ) : ℤ) (tn rb rb') ∧ Known L ι B' (tn (tn rb rb') W) D ∧
      Big L (red (tn (tn rb rb') W)) ∧ (∀ P ∈ D, DivAt True L P (tn (tn rb rb') W) (tn (tn rb rb') W)) ∧
      ∀ P ∈ D, TyM A l Mt P ∧ Irr (loc Mt P) (red (tn rb rb')) ∧ Irr (loc L P) (red (tn (tn rb rb') W)) := by
  have lp : l.Prime := Fact.out
  have m0 := x.m0
  have m0' := x.m0'
  have fK := x.fK
  have fL := x.fL
  have kL := x.kL
  have rb1 := x.fb.rg
  have rb2 := x.fb'.rg
  have ub := rb1.conjSelfDual₂.1
  have ub' := rb2.conjSelfDual₂.1
  have upb := hUp m K L πb q₁ fK x.twr ub x.uq x.bq
  have upb' := hUp m' K L πb' q₁' fK x.twr ub' x.uq' x.bq'
  have aq : IsAttachedIntegerExponent q₁ ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 ub x.ab).1 L q₁ kL).1 x.bq
  have aq' : IsAttachedIntegerExponent q₁' ι (hf m') rb' := ((hAt l m' K ι πb' (hf m') rb' m0' ub' x.ab').1 L q₁' kL).1 x.bq'
  have irb : Irr (Gal L ⊓ Gal (cyc l)) (red (tn rb rb')) :=
    irr_congr (fun g hg => x.red_tensor_eq_tensor g (Gal_anti kL hg.1)) x.irL
  have irG : Irr (Gal L) (gen (tn rb rb')) := (TensorProductLifting.irr_gen irb).mono inf_le_left
  have hsph : ∀ P, Sph q₁ P → Sph q₁' P → (Sph πb P ∧ Sph πb' P) ∨ IsTemperedSpherical q₁ P ∨ IsTemperedSpherical q₁' P := fun P s1 s2 => by
    refine .inl ?_
    obtain ⟨hP, -⟩ := id s1
    by_cases h : P ∈ D
    · exact ⟨((upb.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (x.locD P h)).1 s1,
        ((upb'.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (x.locD P h)).1 s2⟩
    · exact ⟨x.fb.sph P hP h (Set.notMem_empty _), x.fb'.sph P hP h (Set.notMem_empty _)⟩
  obtain ⟨A, ⟨conjSelfDual₂, wt, inf⟩, sphA⟩ := (hPbc l m m' K L ι πb πb' q₁ q₁' (hf m) (hf m') rb rb' fK x.twr ub ub' x.uq x.uq'
    x.bq x.bq' x.ab x.ab' irG).2 x.pt hsph
  have uA := conjSelfDual₂.1
  have att := ((hAt l m L ι q₁ (hf m) rb m0 x.uq aq).2.1 m' q₁' (hf m') rb' A m0' aq').1 wt
  have att' : IsAttachedIntegerExponent A ι (((m - 1) / 2 + (m' - 1) / 2 : ℕ) : ℤ) (tn rb rb') := by
    push_cast
    exact att
  have ty : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = m * m' ∧ InT ι L P (tn rb rb') (charPowerOrbit (m * m') (GaloisComparison.qq L P) ϑ) := fun P hP => by
    obtain ⟨e, ϑ, p1, j1, n1, t1, -, -, -, i1, -⟩ := x.exact_inertial_type_transfer hUp hLo hGt x.fb x.uq x.bq x.ab x.sb m0 x.ck (le_primeOrderBound m) hP
    obtain ⟨e₂, ϑ₂, p2, j2, n2, t2, -, -, -, i2, -⟩ := x.exact_inertial_type_transfer hUp hLo hGt x.fb' x.uq' x.bq' x.ab' x.sb' m0' x.ck'
      (x.pm.lt.le.trans (le_primeOrderBound m')) hP
    have r1 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) < e := by
      rw [x.iD P hP]; exact lt_of_le_of_lt (le_primeOrderBound m) j1
    have r2 : (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal L) < e₂ := by
      rw [x.iD P hP]; exact lt_of_le_of_lt (x.pm.lt.le.trans (le_primeOrderBound m')) j2
    obtain ⟨a, b, c, d, f⟩ := inertialType_tensor_orbit hLg (K' := K) (Mt := Mt) (c' := k) fL x.uq x.uq' uA wt x.cm m0 m0' x.pm.lt.ne p1 p2 n1 n2 t1 t2 i1 i2
      (Nat.Coprime.mul_right x.ck x.ck') (x.qD P hP) (x.leI P) (by rw [x.iD P hP]; exact m0.ne') r1 r2
    exact ⟨e * e₂, ϑ * ϑ₂, a, b, c, d, f⟩
  have onm : Odd (m * m') := x.om.mul x.om'
  have n1 : 1 < m * m' := by
    have := x.pm.pm.one_lt
    nlinarith [x.pm.lt]
  have pol0 : ∀ {n : ℕ} {uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)}, IsTypedIwahoriForm π uu l D U' → 0 < n → Odd n →
      IsAttachedIntegerExponent π ι (hf n) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) → IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen r) := fun {n uu U' π r} h n0 on a ss => by
    obtain ⟨P₀, h0, -⟩ := id x.two
    have cmp : Cmp π ι r := (hG l n K ι π P₀ h.rg (x.dv.spl _ h0) (x.sc_of hLo h n0 P₀ h0) (x.dv.ne _ h0)).1 r a ss
    exact polarisation_of_le h.rg.fd.1 fL.1 kL fun s hs hn g hg => cmp.1 s hs hn g hg
  have pol : IsPolarisedOnTraces₂ (2 * ((m - 1) / 2 + (m' - 1) / 2)) (kp L) L (eps l) (gen (tn rb rb')) := by
    have e2 : 2 * ((m - 1) / 2 + (m' - 1) / 2) = (m - 1) + (m' - 1) := by
      obtain ⟨t, ht⟩ := x.om
      obtain ⟨t', ht'⟩ := x.om'
      omega
    rw [e2]
    exact polarisation_tensor₂ (pol0 x.fb m0 x.om x.ab x.sb) (pol0 x.fb' m0' x.om' x.ab' x.sb')
  have hE : (((m - 1) / 2 + (m' - 1) / 2 : ℕ) + e' : ℤ) = hf (m * m' * (m ^ 1 * k)) := by
    exact_mod_cast x.hE
  have tile : ∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (m * m' * (m ^ 1 * k)) 1 := fun φ => by
    rw [inf φ, (upb.2.2.2.2.2.1 u).1 x.fb.ap φ, (upb'.2.2.2.2.2.1 _).1 x.fb'.ap φ, weights_centred_eq_apM x.odd_pow_one_mul_of_setting x.hw]
    exact x.tile
  have sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P := fun P hP h =>
    sphA P ((upb.2.2.2.2.2.2 P).2.1 (x.fb.sph P hP h (Set.notMem_empty _)))
      ((upb'.2.2.2.2.2.2 P).2.1 (x.fb'.sph P hP h (Set.notMem_empty _)))
  have ellL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P := fun P hP h =>
    mh1.spl_mono fK.1 fL.1 kL (x.ell P hP h)
  obtain ⟨B', w0, rg, aB, cmp, lB, box, div, kn⟩ := mh1.core1 hInd hLo hG hShp x.har x.fil onm n1 x.dvL x.two conjSelfDual₂ att' pol hE tile sph
    ellL ty
  have big : Big L (red (tn (tn rb rb') W)) := by
    obtain ⟨P₀, h0, -⟩ := id x.two
    have hm := x.dv.max _ h0
    have hn := x.dv.ne _ h0
    obtain ⟨ea, ϑa, pa, ja, na, ta, tMa, oMa, cMa, iLa, iMa⟩ :=
      x.exact_inertial_type_transfer hUp hLo hGt x.fa x.up x.bp x.aa x.sa m0 x.ck (le_primeOrderBound m) h0
    obtain ⟨eb, ϑb, pb, jb, nb, tb, tMb, oMb, cMb, iLb, iMb⟩ :=
      x.exact_inertial_type_transfer hUp hLo hGt x.fa' x.up' x.bp' x.aa' x.sa' m0' x.ck' (x.pm.lt.le.trans (le_primeOrderBound m')) h0
    have m2' : m' ≠ 2 := fun z => by have := x.pm.lt; have := x.pm.pm.two_le; omega
    have b0 := ((hAdq l m (m ^ 1 * k) L M Mt L₂ σ ι e' w D θ W χ ra P₀ ea x.pm.pm x.pm.m2 (fun h => (x.l2 h).elim)
      fL.1.fd (x.aa.1.mono (Gal_anti kL)) ⟨pa, ja, na, hm, hn, ϑa, ta.1, ta.2.1, ta.2.2.1, iLa⟩ x.im).2 x.har x.fil x.imW
      x.dvL h0 ⟨pa, ja, na, hm, hn, ϑa, tMa, cMa, oMa, iMa⟩ (fun z => (x.lc z).elim)).2 m' eb ra' x.pm.pm' m2' x.pm.lt.ne
      (x.aa'.1.mono (Gal_anti kL)) ⟨pb, jb, nb, hm, hn, ϑb, tb.1, tb.2.1, tb.2.2.1, iLb⟩
      ⟨pb, jb, nb, hm, hn, ϑb, tMb, cMb, oMb, iMb⟩ x.im' (fun z => (x.lc z).elim) x.irM
    exact big_congr x.red_tensor_eq₂ b0
  have sh : ∀ P ∈ D, DivAt True L P (tn (tn rb rb') W) (tn (tn rb rb') W) ∧ TyM A l Mt P ∧
      Irr (loc Mt P) (red (tn rb rb')) ∧ Irr (loc L P) (red (tn (tn rb rb') W)) := fun P hP => by
    obtain ⟨e₀, ϑ, a, b, c, d, f⟩ := ty P hP
    obtain ⟨i1, i2, k', S, -, qk, p, hp, pP, z⟩ := hShp l (m * m') (m ^ 1 * k) e₀ L M Mt L₂ σ ι e' w D θ W χ (tn rb rb') P ϑ
      x.har x.fil x.dvL hP (att'.1.mono loc_le) a b.1 c b.2.1 b.2.2.1 d f
    refine ⟨⟨k', S, fun _ => ?_, e₀ * p, ?_, fun g hg => ⟨z g hg, z g hg⟩⟩, ⟨e₀, ϑ, a, b, c, d⟩, i1, i2⟩
    · rw [qk, x.qD P hP, mh1.residueCard_eq_of_split₂ kL (x.dv.max _ hP) (x.locD P hP), ← pow_mul, mul_comm k]
      exact x.residueCard_pow_not_modEq_one P hP
    · rw [lp.dvd_mul]
      rintro (y | y)
      · exact a y
      · rw [Nat.prime_dvd_prime_iff_eq lp hp] at y
        subst y
        exact x.dv.ne _ hP pP
  exact ⟨A, B', conjSelfDual₂, att', kn big.1, big, fun P hP => (sh P hP).1, fun P hP => (sh P hP).2⟩

end Cx
end

end mt1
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
namespace mt1

section blocks
variable {n n' s : ℕ}

theorem xt_eq_sz {β : SymplecticTransfer.Blocks n} {b : Fin s → ℕ} (hs : β.r = s) (hb : ∀ j : Fin s, AutomorphicTensorProduct.sz β j = b j) (i : ℕ) :
    xt b i = AutomorphicTensorProduct.sz β i := by
  unfold xt
  split_ifs with h
  · exact (hb ⟨i, h⟩).symm
  · symm
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ z => h ?_)
    have := (β.blk a).2
    omega

theorem sz_pos (β : SymplecticTransfer.Blocks n) (n0 : 0 < n) : 0 < AutomorphicTensorProduct.sz β 0 := by
  have hr : 0 < β.r := by
    have := (β.blk ⟨0, n0⟩).2
    omega
  obtain ⟨a, ha⟩ := β.surj ⟨0, hr⟩
  refine Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ha]⟩⟩

theorem sz_sum (β : SymplecticTransfer.Blocks n) (t : ℕ) : ∑ i ∈ Finset.range t, AutomorphicTensorProduct.sz β i ≤ n := by
  have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) (Finset.range t) (fun a => (β.blk a : ℕ))
  simp only [AutomorphicTensorProduct.sz]
  rw [this]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem d_pos (β : SymplecticTransfer.Blocks n) (β' : SymplecticTransfer.Blocks n') (n0 : 0 < n) (n0' : 0 < n') :
    0 < ∑ i ∈ Finset.range n, AutomorphicTensorProduct.sz β i * AutomorphicTensorProduct.sz β' i := by
  have h := Finset.single_le_sum (f := fun i => AutomorphicTensorProduct.sz β i * AutomorphicTensorProduct.sz β' i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.2 n0)
  exact lt_of_lt_of_le (Nat.mul_pos (sz_pos β n0) (sz_pos β' n0')) h

theorem d_le (β : SymplecticTransfer.Blocks n) (β' : SymplecticTransfer.Blocks n') :
    ∑ i ∈ Finset.range n, AutomorphicTensorProduct.sz β i * AutomorphicTensorProduct.sz β' i ≤ n * n' := by
  calc _ ≤ ∑ i ∈ Finset.range n, AutomorphicTensorProduct.sz β i * n' :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (kb.sz_le β' i)
    _ = (∑ i ∈ Finset.range n, AutomorphicTensorProduct.sz β i) * n' := by rw [Finset.sum_mul]
    _ ≤ n * n' := Nat.mul_le_mul_right _ (sz_sum β n)

theorem anti_b {β : SymplecticTransfer.Blocks n} {b : Fin s → ℕ} (hb : ∀ j : Fin s, AutomorphicTensorProduct.sz β j = b j) (h : Antitone (AutomorphicTensorProduct.sz β)) : Antitone b :=
  fun i j hij => by
    rw [← hb, ← hb]
    exact h hij
end blocks

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

namespace Cx
variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem cmp_of (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)}
    (h : IsTypedIwahoriForm π uu l D U') (n0 : 0 < n) (a : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) : Cmp π ι r := by
  obtain ⟨P₀, h0, -⟩ := id x.two
  exact (hG l n K ι π P₀ h.rg (x.dv.spl _ h0) (x.sc_of hLo h n0 P₀ h0) (x.dv.ne _ h0)).1 r a ss

theorem pol_of (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)}
    (h : IsTypedIwahoriForm π uu l D U') (n0 : 0 < n) (a : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) :
    IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen r) :=
  polarisation_of_le h.rg.fd.1 x.fL.1 x.kL fun s hs hn g hg => (x.cmp_of hLo hG h n0 a ss).1 s hs hn g hg

theorem polarised_gen_tensor (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) : IsPolarisedOnTraces₂ (2 * ((m - 1) / 2 + (m' - 1) / 2)) (kp L) L (eps l) (gen (tn ra ra')) := by
  have e2 : 2 * ((m - 1) / 2 + (m' - 1) / 2) = (m - 1) + (m' - 1) := by
    obtain ⟨t, ht⟩ := x.om
    obtain ⟨t', ht'⟩ := x.om'
    omega
  rw [e2]
  exact polarisation_tensor₂ (x.pol_of hLo hG x.fa x.m0 x.aa x.sa) (x.pol_of hLo hG x.fa' x.m0' x.aa' x.sa')

theorem unr_of (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)} {r : Rep n (Ol l)}
    (h : IsTypedIwahoriForm π uu l D U') (n0 : 0 < n) (a : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) {P : Ideal Zb}
    (hP : P.IsMaximal) (d : P ∉ D) (d' : P ∉ U') (hl : (l : Zb) ∉ P) : Unram L P r := by
  have cmp := x.cmp_of hLo hG h n0 a ss
  obtain ⟨P', h', -, f⟩ := mh1.two_far x.two hP
  have oth : HasOtherSupercuspidalPlace l π P := ⟨P', x.dv.spl _ h', x.sc_of hLo h n0 _ h', x.dv.ne _ h', f⟩
  have u1 : Unram K P r := (((cmp.2 P hP oth).1 hl).1 (h.sph P hP d d')).1
  exact fun g hg => u1 g ⟨hg.1, Gal_anti x.kL hg.2⟩

end Cx
end

end mt1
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
namespace mt1

def L2a (a C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' D (Y : TameTypeData l a), Known K ι π' R' D → Two D ∅ → Lrg C l K →
  Y.Ok K D (red R') → Big K (red R') → (∀ P ∈ D, DivAt True K P R' R') →
  ∀ (b : Bool) R, Tgt K R R' (D ∪ Y.U K) →
    (∀ P : Ideal Zb, P.IsMaximal → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) →
    ∃ π, Out ι π' π R D (Y.U K) ∅ ∧ Y.Lev ι b π

theorem l2a (h : L2) (a : ℕ) : ∃ C, L2a a C := by
  obtain ⟨C, hC⟩ := h a
  exact ⟨C, fun l _ K _ ι π' R' D Y k t g o b d => (hC l K ι π' R' D Y k t g o b d).1⟩

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

namespace Cx
variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem last₁ (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences) (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl)
    {C : ℕ} (hC : L2a (m * m' * (m ^ 1 * k)) C) (lrg : Lrg C l L) (hN : m * m' * (m ^ 1 * k) < l)
    (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l))
    (rU : ∀ P ∈ U, ∀ g ∈ loc L P, red ra g = 1) (rU' : ∀ P ∈ U, ∀ g ∈ loc L P, red ra' g = 1)
    (WU : ∀ P ∈ U, loc L P ≤ Gal Mt ∧ ∀ g ∈ loc L P, red W g = 1)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * (m ^ 1 * k)) (m * m' * (m ^ 1 * k) - 1) L P (tn (tn ra ra') W)) :
    ∃ (A₁ : Cusp L (Fin (m * m'))) (T : Finset (Ideal Zb)) (sf : Ideal Zb → ℕ) (nf : ∀ P, Fin (sf P + 1) → ℕ),
      Rg A₁ ∧ IsAttachedIntegerExponent A₁ ι (((m - 1) / 2 + (m' - 1) / 2 : ℕ) : ℤ) (tn ra ra') ∧
      (∀ φ, multisetSumset (A₁.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (m * m' * (m ^ 1 * k)) 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A₁ P) ∧
      (∀ P ∈ T, P ∈ U) ∧ (∀ P ∈ U, ∃ Q ∈ T, ∃ g ∈ Gal (kp L), P = g • Q) ∧
      ∀ P ∈ T, ∀ (s₁ s₂ : ℕ) (b : Fin s₁ → ℕ) (b' : Fin s₂ → ℕ), HasParahoricFixedVector πa P b → HasParahoricFixedVector πa' P b' → Antitone b → Antitone b' →
        0 < ∑ i ∈ Finset.range m, xt b i * xt b' i → HasHookParahoricFixedVector A₁ P (∑ i ∈ Finset.range m, xt b i * xt b' i) := by
  have m0 := x.m0
  have m0' := x.m0'
  have c0 := x.c0
  have fL := x.fL
  have kL := x.kL
  have dvL := x.dvL
  obtain ⟨A, B', conjSelfDual₂, attA, kn, big, div, tyD⟩ := x.known_side hInd hLo hG hShp hUp hAt hGt hLg hPbc hAdq
  have notD : ∀ P ∈ U, P ∉ D := fun P hP z => Set.disjoint_left.1 dis z hP
  obtain ⟨T, sf, nf, τ, cc, ok, eU, tT, cT, hS, ex, hk⟩ := exists_local_transfer_data (W := W) (R' := tn (tn rb rb') W) (πa := πa) (πa' := πa')
    (ra := ra) (ra' := ra') (D := D) hTG hFl fL dU dis m0 m0' c0 hN x.fa.iwa x.fa'.iwa ty ty'
    (fun P hP => (x.fil.out P (dU.max _ hP) (notD P hP)).2.2 (dU.ne _ hP)) cU
    (fun P hP g hg => by
      rw [← x.red_tensor_eq₂ g hg.2, red_tensor]
      exact tensor_eq_one_of_eq_one₂ _ _ g (by rw [red_tensor]; exact tensor_eq_one_of_eq_one₂ _ _ g (rU P hP g hg) (rU' P hP g hg)) ((WU P hP).2 g hg)) box
  have onm : Odd (m * m') := x.om.mul x.om'
  have n1 : 1 < m * m' := by
    have := x.pm.pm.one_lt
    nlinarith [x.pm.lt]
  have oN : Odd (m * m' * (m ^ 1 * k)) := onm.mul x.odd_pow_one_mul_of_setting
  have isρ : IsRep (Gal L) (tn ra ra') := isRep_tensor₂ (x.aa.1.mono (Gal_anti kL)) (x.aa'.1.mono (Gal_anti kL))
  have polρ := x.polarised_gen_tensor hLo hG
  have e3 : 2 * ((m - 1) / 2 + (m' - 1) / 2) + 2 * e' = m * m' * (m ^ 1 * k) - 1 := by
    have := x.hE
    obtain ⟨t, ht⟩ := oN
    omega
  have pol : Pol (kp L) L (eps l) (gen (tn (tn ra ra') W)) := fun s hs hn g hg => by
    have := polarisation_tensor₂ polρ x.fil.pol s hs hn g hg
    rwa [e3] at this
  have tgt : Tgt L (tn (tn ra ra') W) (tn (tn rb rb') W) (D ∪ (mkY T sf nf τ cc : TameTypeData l (m * m' * (m ^ 1 * k))).U L) := by
    refine ⟨isRep_tensor₂ isρ x.fil.rep, pol, ⟨1, fun g hg => ?_⟩, fun P hP h hl g hg => ?_⟩
    · rw [← x.red_tensor_eq₂ g hg]; simp
    · rw [eU] at h
      have d : P ∉ D := fun z => h (.inl z)
      have d' : P ∉ U := fun z => h (.inr z)
      refine tensor_eq_one_of_eq_one₂ _ _ g (tensor_eq_one_of_eq_one₂ _ _ g (x.unr_of hLo hG x.fa m0 x.aa x.sa hP d d' hl g hg)
        (x.unr_of hLo hG x.fa' m0' x.aa' x.sa' hP d d' hl g hg)) ((x.fil.out P hP d).2.2 hl g hg)
  obtain ⟨B, ⟨w0, aB, sB, ut⟩, lev⟩ := hC l L ι B' (tn (tn rb rb') W) D (mkY T sf nf τ cc) kn x.two lrg ok big div true _ tgt hS
    (fun _ => ex)
  rw [eU] at sB
  have hE : (((m - 1) / 2 + (m' - 1) / 2 : ℕ) + e' : ℤ) = hf (m * m' * (m ^ 1 * k)) := by
    exact_mod_cast x.hE
  have ellL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P := fun P hP h =>
    mh1.spl_mono x.fK.1 fL.1 kL (x.ell P hP h)
  have gd : Gd B := fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (dvL.spl P h)
    · by_cases h' : P ∈ U
      · exact .inl (dU.spl P h')
      · exact .inr (sB P hP h h')
  obtain ⟨A₁, rgA, attA₁, infA, lA⟩ := hUn l (m * m') (m ^ 1 * k) ((m - 1) / 2 + (m' - 1) / 2) L M Mt L₂ σ ι e' w D ∅ θ W χ B B' A
    (tn ra ra') (tn rb rb') x.har x.fil onm n1 dvL x.two ellL hE w0 gd aB isρ polρ conjSelfDual₂.1 kn.w0.1.1 attA
    ⟨W, θ, χ, w, x.fil, kn.att, fun _ _ _ _ _ _ => rfl⟩ (fun P hP => by
      obtain ⟨t, i1, i2⟩ := tyD P hP
      refine ⟨t, TensorProductLifting.irr_gen (irr_congr (fun g hg => (x.red_tensor_eq_tensor g (Gal_anti kL (x.leM hg.2))).symm) i1),
        TensorProductLifting.irr_gen (irr_congr (fun g hg => (x.red_tensor_eq₂ g hg.2).symm) i2), fun _ => ut P hP (Set.notMem_empty _)⟩)
  refine ⟨A₁, T, sf, nf, rgA, attA₁, infA, fun P hP d d' => (lA P hP).1 d (sB P hP d d'), tT, cT,
    fun P hP s₁ s₂ b b' pa pa' a a' dp => ?_⟩
  have hU := tT P hP
  have lv : HasParahoricFixedVector B P (nf P) := by
    have := lev P hP
    rwa [if_pos rfl] at this
  exact ((lA P (dU.max _ hU)).2.2 (notD P hU) (WU P hU).1).2 (sf P) (nf P) _ lv dp (hk P hP s₁ s₂ b b' pa pa' a a')

end Cx
end

end mt1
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
namespace mt1

section
variable {l m m' k u s e' : ℕ} [Fact l.Prime] {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
  {σ : Fin (m ^ 1 * k) → G} {ι : Ql l ≃+* ℂ} {w : Fin (m ^ 1 * k) → ℤ} {D U : Set (Ideal Zb)} {θ : G → (Ol l)ˣ}
  {W : Rep (m ^ 1 * k) (Ol l)} {χ : Cusp M (Fin 1)} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')}
  {ra rb : Rep m (Ol l)} {ra' rb' : Rep m' (Ol l)} {p₁ q₁ : Cusp L (Fin m)} {p₁' q₁' : Cusp L (Fin m')}

namespace Cx
variable (x : Cx l m m' k u s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁')
include x

theorem last₂ (hInd : H.Ind) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces) (hUp : PolarisedDeformation.K.Up) (hAt : PolarisedDeformation.K.At)
    (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences) (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hFl : PolarisedDeformation.K.Fl)
    {C : ℕ} (hC : L2a (m * m' * (m ^ 1 * k)) C) (lrg : Lrg C l L) (hN : m * m' * (m ^ 1 * k) < l)
    (dU : IsSplitPlaceSetAwayFromEll l L U) (dis : Disjoint D U) (cU : ∀ P ∈ U, loc L P ≤ Gal (cyc l))
    (rU : ∀ P ∈ U, ∀ g ∈ loc L P, red ra g = 1) (rU' : ∀ P ∈ U, ∀ g ∈ loc L P, red ra' g = 1)
    (WU : ∀ P ∈ U, loc L P ≤ Gal Mt ∧ ∀ g ∈ loc L P, red W g = 1)
    (ty : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val)
    (ty' : ∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l L P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * (m ^ 1 * k)) (m * m' * (m ^ 1 * k) - 1) L P (tn (tn ra ra') W)) :
    ∃ A₁ : Cusp L (Fin (m * m')), PTa p₁ p₁' A₁ ∧ ∀ P hP, P ∉ D → (P ∉ U → Sph A₁ P) ∧
      AutomorphicTensorProduct.ParCl (PolarisedDeformation.pt L P hP).v (p₁.loc _) (p₁'.loc _) (A₁.loc _) := by
  have m0 := x.m0
  have m0' := x.m0'
  have c0 := x.c0
  have fL := x.fL
  have fK := x.fK
  have kL := x.kL
  obtain ⟨A₁, T, sf, nf, rgA, attA, infA, sphA, tT, cT, hk⟩ := x.last₁ hInd hLo hG hShp hUp hAt hGt hLg hPbc hAdq hUn hTG hFl hC lrg hN
    dU dis cU rU rU' WU ty ty' box
  have ua := x.fa.rg.conjSelfDual₂.1
  have ua' := x.fa'.rg.conjSelfDual₂.1
  have upa := hUp m K L πa p₁ fK x.twr ua x.up x.bp
  have upa' := hUp m' K L πa' p₁' fK x.twr ua' x.up' x.bp'
  have ap : IsAttachedIntegerExponent p₁ ι (hf m) ra := ((hAt l m K ι πa (hf m) ra m0 ua x.aa).1 L p₁ kL).1 x.bp
  have ap' : IsAttachedIntegerExponent p₁' ι (hf m') ra' := ((hAt l m' K ι πa' (hf m') ra' m0' ua' x.aa').1 L p₁' kL).1 x.bp'
  have wt : IsWeakTensorProduct₃ p₁ p₁' A₁ := ((hAt l m L ι p₁ (hf m) ra m0 x.up ap).2.1 m' p₁' (hf m') ra' A₁ m0' ap').2 (by
    push_cast at attA
    exact attA)
  have csdA := rgA.conjSelfDual₂
  have uA := csdA.1
  have csd1 : IsUnitaryConjSelfDual p₁ := upa.2.1 x.fa.rg.conjSelfDual₂
  have csd1' : IsUnitaryConjSelfDual p₁' := upa'.2.1 x.fa'.rg.conjSelfDual₂
  have inf : ∀ φ, A₁.inf φ = multisetSumset (p₁.inf φ) (p₁'.inf φ) := fun φ => by
    refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) (fun h => ?_) ?_
    · have := congrArg Multiset.card h
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.card_zero] at this
      omega
    · rw [infA φ, (upa.2.2.2.2.2.1 u).1 x.fa.ap φ, (upa'.2.2.2.2.2.1 _).1 x.fa'.ap φ, weights_centred_eq_apM x.odd_pow_one_mul_of_setting x.hw]
      exact x.tile.symm
  refine ⟨A₁, ⟨csdA, wt, inf⟩, fun P hP hD => ⟨fun hU => sphA P hP hD hU, ?_⟩⟩
  by_cases hU : P ∈ U
  · have iw := (upa.2.2.2.2.2.2 P).2.2.1 (x.fa.iwa P hU)
    have iw' := (upa'.2.2.2.2.2.2 P).2.2.1 (x.fa'.iwa P hU)
    have iA := (hLg m m' L p₁ p₁' A₁ P fL x.up x.up' uA wt).2.1 iw iw'
    obtain ⟨_, f1⟩ := iw
    obtain ⟨_, f2⟩ := iw'
    obtain ⟨_, f3⟩ := iA
    refine ⟨f1, f2, f3, fun β β' a a' f f' => ?_⟩
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cT P hU
    have hQU := tT Q hQ
    have hg' := inv_mem hg
    have conj := fun {n : ℕ} (π : Cusp L (Fin n)) (n0 : 0 < n) (c : IsUnitaryConjSelfDual π) =>
      (hLo n L π (g • Q) n0 fL c.1).2.2.2.2.2.2.2.2.2.2 g⁻¹ hg' c
    have conjA := (hLo (m * m') L A₁ Q (Nat.mul_pos m0 m0') fL uA).2.2.2.2.2.2.2.2.2.2 g hg csdA
    have b1 : HasParahoricFixedVector p₁ Q (fun j : Fin β.r => AutomorphicTensorProduct.sz β j) := by
      have := (conj p₁ m0 csd1).2.2.2.2.2.2.1 β.r _ ⟨hP, β, rfl, fun _ => rfl, f⟩ (anti_b (fun _ => rfl) a)
      simpa using this
    have b2 : HasParahoricFixedVector p₁' Q (fun j : Fin β'.r => AutomorphicTensorProduct.sz β' j) := by
      have := (conj p₁' m0' csd1').2.2.2.2.2.2.1 β'.r _ ⟨hP, β', rfl, fun _ => rfl, f'⟩ (anti_b (fun _ => rfl) a')
      simpa using this
    have c1 : HasParahoricFixedVector πa Q (fun j : Fin β.r => AutomorphicTensorProduct.sz β j) :=
      (((upa.2.2.2.2.2.2 Q).2.2.2.2.1 (x.fa.iwa Q hQU)).1 _ _).2 b1
    have c2 : HasParahoricFixedVector πa' Q (fun j : Fin β'.r => AutomorphicTensorProduct.sz β' j) :=
      (((upa'.2.2.2.2.2.2 Q).2.2.2.2.1 (x.fa'.iwa Q hQU)).1 _ _).2 b2
    have es : ∑ i ∈ Finset.range m, xt (fun j : Fin β.r => AutomorphicTensorProduct.sz β j) i * xt (fun j : Fin β'.r => AutomorphicTensorProduct.sz β' j) i =
        ∑ i ∈ Finset.range m, AutomorphicTensorProduct.sz β i * AutomorphicTensorProduct.sz β' i :=
      Finset.sum_congr rfl fun i _ => by rw [xt_eq_sz rfl (fun _ => rfl), xt_eq_sz rfl (fun _ => rfl)]
    have hq := hk Q hQ _ _ _ _ c1 c2 (anti_b (fun _ => rfl) a) (anti_b (fun _ => rfl) a') (by rw [es]; exact d_pos β β' m0 m0')
    rw [es] at hq
    obtain ⟨hP', β'', h1, h2⟩ := conjA.2.2.2.2.1 _ hq
    exact ⟨β'', h1, h2⟩
  · have s1 := (upa.2.2.2.2.2.2 P).2.1 (x.fa.sph P hP hD hU)
    have s2 := (upa'.2.2.2.2.2.2 P).2.1 (x.fa'.sph P hP hD hU)
    obtain ⟨_, f1⟩ := kb.iwa_of_sph₂ s1
    obtain ⟨_, f2⟩ := kb.iwa_of_sph₂ s2
    obtain ⟨_, f3⟩ := kb.iwa_of_sph₂ (sphA P hP hD hU)
    refine ⟨f1, f2, f3, fun β β' _ _ _ _ => ?_⟩
    obtain ⟨_, h⟩ := sphA P hP hD hU
    refine ⟨kb.hk (m * m') _ (d_pos β β' m0 m0') (d_le β β'), kb.hook_hk _ _ _ _, kb.fixes_mono ?_ h⟩
    exact (Subgroup.closure_le _).2 fun _ hg => hg.1

end Cx
end

end mt1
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
namespace mt1

lemma galOver_bot_sup {A B : Fld} (a : GalOver ⊥ A) (b : GalOver ⊥ B) : GalOver ⊥ (A ⊔ B) :=
  ⟨bot_le, fun g hg h hh => mem_Gal_sup.2 ⟨a.2 g hg h (mem_Gal_sup.1 hh).1, b.2 g hg h (mem_Gal_sup.1 hh).2⟩⟩

lemma galOver_kp_of_galOver_bot {F X : Fld} (g : GalOver ⊥ X) (h : F ≤ X) : GalOver (kp F) X :=
  ⟨inf_le_left.trans h, fun x _ y hy => g.2 x (Gal_bot x) y hy⟩

lemma disj_tr {K K₁ L X X' : Fld} (a : LinearlyDisjointFromGalois K K₁ X) (b : LinearlyDisjointFromGalois K₁ L X') (h : X ≤ X') : LinearlyDisjointFromGalois K L X := fun g hg => by
  obtain ⟨x, hx, hxg⟩ := a g hg
  obtain ⟨y, hy, hyx⟩ := b x hx
  refine ⟨y, hy, ?_⟩
  have := mul_mem (Gal_anti h hyx) hxg
  simpa [mul_assoc] using this

variable {l : ℕ} [Fact l.Prime]

theorem pre (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hIm : H.ImUp) {m m' k a₀ k₀ C₁ C₂ : ℕ} (pm : PrimeRankParameters m m' k)
    (g1 : G4a (m * (m ^ a₀ * k₀)) C₁) (g2 : G4a (m' * (m ^ 2 * k)) C₂) {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {πa : Cusp K (Fin m)} {πa' : Cusp K (Fin m')} {ra : Rep m (Ol l)} {ra' : Rep m' (Ol l)} {D U : Set (Ideal Zb)}
    (pk : k₀ = 1 ∨ k₀.Prime) (ok : Odd k₀) (km : k₀ ≠ m) (a2 : a₀ ≤ 2) (cop : (m ^ (a₀ - 1) * k₀).Coprime m)
    (jb : m ^ min a₀ 1 ≤ PrimeOrderBound m) (lr1 : Lrg C₁ l K) (lr2 : Lrg C₂ l K) (hl1 : ¬ l ∣ m ^ a₀ * k₀) (hl2 : ¬ l ∣ m ^ 2 * k)
    (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (kD₀ : ∀ P ∈ D, (k₀ : Zb) ∉ P) (dU : IsSplitPlaceSetAwayFromEll l K U) (dis : Disjoint D U)
    (fa : IsTypedIwahoriForm πa (m ^ a₀ * k₀) l D U) (fa' : IsTypedIwahoriForm πa' (m ^ 2 * k) l D U) (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (aa' : IsAttachedIntegerExponent πa' ι (hf m') ra')
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sa' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra')) (X₀ : Fld) (fX₀ : FiniteDimensional ℚ X₀)
    (gX₀ : GalOver ⊥ X₀) (hX₀ : K ≤ X₀) (cX₀ : cyc l ≤ X₀) (rX : ∀ g ∈ Gal X₀, red ra g = 1) (rX' : ∀ g ∈ Gal X₀, red ra' g = 1) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X₀ ∧ (∀ P ∈ D, loc K P ≤ Gal K₁) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁) ∧ IsSplitPlaceSetAwayFromEll l K₁ U ∧ (∀ P ∈ U, loc K₁ P ≤ Gal X₀) ∧
      (∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l K₁ P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra τ).val) ∧
      (∀ P ∈ U, ∀ τ, TameTaylorWilesSystems.GeneratesProLInertia l K₁ P τ → ∀ (s : ℕ) (b : Fin s → ℕ), HasParahoricFixedVector πa' P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen ra' τ).val) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P ra ∧ ∃ h : HodgeTateWeightFamily l, PadicHodge.D.dR m l K P ra h ∧
        ∀ j, Induces j P → ∀ x ∈ h j, hf m - (m ^ a₀ * k₀ : ℕ) * hf m ≤ x ∧ x ≤ hf m + (m ^ a₀ * k₀ : ℕ) * hf m) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m' l K P ra' ∧ ∃ h : HodgeTateWeightFamily l, PadicHodge.D.dR m' l K P ra' h ∧
        ∀ j, Induces j P → ∀ x ∈ h j, hf m' - (m ^ 2 * k : ℕ) * hf m' ≤ x ∧ x ≤ hf m' + (m ^ 2 * k : ℕ) * hf m') := by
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
  have om : Odd m := pm.pm.odd_of_ne_two pm.m2
  have m2' : m' ≠ 2 := fun z => by have := pm.lt; have := pm.pm.two_le; omega
  have om' : Odd m' := pm.pm'.odd_of_ne_two m2'
  have n1 : 1 < m := pm.pm.one_lt
  have n1' : 1 < m' := pm.pm'.one_lt
  have s1 := single hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm g1 lr1 pm.pm pm.m2 pk ok km a2 hl1 om n1 cop jb dv two qD kD₀
    fa aa sa t1 f1 lD lL dU1 dis cU (fun P hP g hg => rX g (kil P hP hg))
  have ck' : k.Coprime m' := (Nat.coprime_primes pm.pk pm.pm').2 pm.km'
  have cm : m.Coprime m' := (Nat.coprime_primes pm.pm pm.pm').2 pm.lt.ne
  have s2 := single hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm g2 lr2 pm.pm pm.m2 (.inr pm.pk)
    (pm.pk.odd_of_ne_two pm.k2) pm.km le_rfl hl2 om' n1' (by simpa using Nat.Coprime.mul_left cm ck')
    (by simpa using pm.lt.le.trans (le_primeOrderBound m')) dv two qD kD
    fa' aa' sa' t1 f1 lD lL dU1 dis cU (fun P hP g hg => rX' g (kil P hP hg))
  exact ⟨K₁, t1, f1, dk, lD, lL, dU1, kil, s1.1, s2.1, s1.2, s2.2⟩

end mt1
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
namespace mt1
variable {l : ℕ} [Fact l.Prime]

lemma le_of_harrisFields {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} (h : HarrisFields c L M Mt L₂ σ) : L ≤ Mt := by
  have a : L ≤ L₂ := by
    rcases h.two with ⟨rfl, -⟩ | ⟨s, -⟩
    · exact le_rfl
    · exact s.2.2.2.1
  have key : ∀ {a b : Fld}, Relation.ReflTransGen (fun a b => ∃ d, Odd d ∧ Step d a b) a b → a ≤ b := fun r => by
    induction r with
    | refl => exact le_rfl
    | tail _ s ih =>
      obtain ⟨d, -, s⟩ := s
      exact ih.trans s.2.2.2.1
  exact a.trans (key h.twr)

theorem transfer_aux_eq (hF : H.Fill) (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : PolarisedDeformation.K.Lo) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind) (hLg : PolarisedDeformation.K.WeakTensorLocalConsequences)
    (hPbc : PolarisedDeformation.M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal)
    {m m' k a₀ k₀ s C₁ C₂ C₃ : ℕ} (pm : PrimeRankParameters m m' k)
    (g1 : G4a (m * (m ^ a₀ * k₀)) C₁) (g2 : G4a (m' * (m ^ 2 * k)) C₂) (g3 : L2a (m * m' * (m ^ 1 * k)) C₃)
    {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {πa' πb' : Cusp K (Fin m')} {ra rb : Rep m (Ol l)}
    {ra' rb' : Rep m' (Ol l)} {D U : Set (Ideal Zb)}
    (pk : k₀ = 1 ∨ k₀.Prime) (ok : Odd k₀) (km : k₀ ≠ m) (a2 : a₀ ≤ 2) (cop : (m ^ (a₀ - 1) * k₀).Coprime m)
    (jb : m ^ min a₀ 1 ≤ PrimeOrderBound m) (lr1 : Lrg C₁ l K) (lr2 : Lrg C₂ l K) (lr3 : Lrg C₃ l K) (hl1 : ¬ l ∣ m ^ a₀ * k₀)
    (hl2 : ¬ l ∣ m ^ 2 * k) (hN : m * m' * (m ^ 1 * k) < l)
    (tile : multisetSumset (multisetSumset (apM m (m ^ a₀ * k₀)) (apM m' (m ^ 2 * k))) (apM (m ^ 1 * k) s) = apM (m * m' * (m ^ 1 * k)) 1)
    (hwid : ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m + ((m ^ 2 * k : ℕ) : ℤ) * hf m' + (s : ℤ) * hf (m ^ 1 * k) = hf (m * m' * (m ^ 1 * k)))
    (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (kD₀ : ∀ P ∈ D, (k₀ : Zb) ∉ P)
    (residueCard_pow_not_modEq_one : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * m' * k) ≡ 1 [MOD l]) (dU : IsSplitPlaceSetAwayFromEll l K U) (dis : Disjoint D U)
    (fa : IsTypedIwahoriForm πa (m ^ a₀ * k₀) l D U) (fb : IsTypedIwahoriForm πb (m ^ a₀ * k₀) l D ∅) (fa' : IsTypedIwahoriForm πa' (m ^ 2 * k) l D U)
    (fb' : IsTypedIwahoriForm πb' (m ^ 2 * k) l D ∅) (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (aa' : IsAttachedIntegerExponent πa' ι (hf m') ra')
    (ab' : IsAttachedIntegerExponent πb' ι (hf m') rb') (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb))
    (sa' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra')) (sb' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb')) (eqr : ∀ g ∈ Gal K, red ra g = red rb g)
    (red_eq_second : ∀ g ∈ Gal K, red ra' g = red rb' g) (ims : Ims 1 K ra ra') (pt' : PT πb πb') :
    ∃ (L : Fld) (_ : NumberField L) (π₁ : Cusp L (Fin m)) (π₁' : Cusp L (Fin m')) (A₁ : Cusp L (Fin (m * m'))),
      FieldTower₃ K L ∧ (∀ P ∈ D, loc K P ≤ Gal L) ∧ π₁.Unitary ∧ π₁'.Unitary ∧ IsWeakBaseChangeOf πa π₁ ∧ IsWeakBaseChangeOf πa' π₁' ∧
      PTa π₁ π₁' A₁ ∧ ∀ P hP, P ∉ D → (P ∉ U → Sph A₁ P) ∧
        AutomorphicTensorProduct.ParCl (pt L P hP).v (π₁.loc _) (π₁'.loc _) (A₁.loc _) := by
  have lp : l.Prime := Fact.out
  have fK := fa.rg.fd
  have dv := dg.1
  have two := dg.2.1
  have m0 := pm.pm.pos
  have m0' := pm.pm'.pos
  have om : Odd m := pm.pm.odd_of_ne_two pm.m2
  have om' : Odd m' := pm.pm'.odd_of_ne_two fun z => by have := pm.lt; have := pm.pm.two_le; omega
  have ok' : Odd k := pm.pk.odd_of_ne_two pm.k2
  have oc : Odd (m ^ 1 * k) := by simpa using om.mul ok'
  have c0 : 0 < m ^ 1 * k := oc.pos
  have oN : Odd (m * m' * (m ^ 1 * k)) := (om.mul om').mul oc
  have i1 : IsRep (Gal K) ra := aa.1
  have i2 : IsRep (Gal K) ra' := aa'.1
  obtain ⟨X₁, f₁, g₁, k₁, t₁, c₁, u₁⟩ := hIm l m K ra fK i1
  obtain ⟨X₂, f₂, g₂, k₂, t₂, c₂, u₂⟩ := hIm l m' K ra' fK i2
  obtain ⟨X₃, f₃, g₃, k₃, t₃, c₃, u₃⟩ := hIm l (m * m') K (tn ra ra') fK (isRep_tensor₂ i1 i2)
  have l1 : X₁ ≤ X₁ ⊔ X₂ ⊔ X₃ := le_sup_left.trans le_sup_left
  have l2 : X₂ ≤ X₁ ⊔ X₂ ⊔ X₃ := le_sup_right.trans le_sup_left
  have l3 : X₃ ≤ X₁ ⊔ X₂ ⊔ X₃ := le_sup_right
  obtain ⟨K₁, tw, f1, dk, lD, lL, dU1, kil, ty, ty', cr, cr'⟩ := pre hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm pm g1 g2 pk ok km a2 cop
    jb lr1 lr2 hl1 hl2 dg kD kD₀ dU dis fa fa' aa aa' sa sa' (X₁ ⊔ X₂ ⊔ X₃) inferInstance
    (galOver_bot_sup (galOver_bot_sup g₁ g₂) g₃) (k₁.trans l1) (c₁.trans l1) (fun g hg => t₁ g (Gal_anti l1 hg))
    (fun g hg => t₂ g (Gal_anti l2 hg))
  have k1 := mh1.le_of_fieldTower₃ tw
  have := nf f1
  obtain ⟨X₄, f₄, g₄, k₄, -⟩ := hIm l m K₁ ra f1 (i1.mono (Gal_anti k1))
  have hle : (m - 1) / 2 + (m' - 1) / 2 ≤ (m * m' * (m ^ 1 * k) - 1) / 2 := by
    have a1 : m + m' ≤ m * m' + 1 := by nlinarith [pm.pm.one_lt, pm.pm'.one_lt]
    have a2' : m * m' ≤ m * m' * (m ^ 1 * k) := Nat.le_mul_of_pos_right _ c0
    omega
  let e' := (m * m' * (m ^ 1 * k) - 1) / 2 - ((m - 1) / 2 + (m' - 1) / 2)
  have hE : (m - 1) / 2 + (m' - 1) / 2 + e' = (m * m' * (m ^ 1 * k) - 1) / 2 := Nat.add_sub_of_le hle
  let w : Fin (m ^ 1 * k) → ℤ := fun j => e' + s * j - s * hf (m ^ 1 * k)
  have qD1 : ∀ P ∈ D, GaloisComparison.qq K₁ P ≡ 1 [MOD m] := fun P hP => by
    rw [mh1.residueCard_eq_of_split₂ k1 (dv.max _ hP) (lD P hP)]
    exact (dg.2.2 P hP).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by norm_num)) 4)
  have dv1 := isSplitPlaceSetAwayFromEll_of_le fK f1 k1 dv
  have nD : D.Nonempty := by
    obtain ⟨P, h, -⟩ := two
    exact ⟨P, h⟩
  obtain ⟨L, M, Mt, L₂, iM, σ, θ, W, χ, h1, -, h3, h4, har, h6, h7, h8, fil, imW⟩ :=
    fillW (a := 1) (e := e') (w₀ := w) (X := (X₁ ⊔ X₂ ⊔ X₃) ⊔ X₄) hF hS hFl ι (Z := U) pm.pm pm.m2 (.inr pm.pk) ok' pm.km (by norm_num)
      (fun _ => rfl) f1 inferInstance (galOver_kp_of_galOver_bot (galOver_bot_sup (galOver_bot_sup (galOver_bot_sup g₁ g₂) g₃) g₄) (k₄.trans le_sup_right))
      dv1 qD1 kD nD dU1 dis (fun P hP hl' => mh1.spl_mono fK.1 f1.1 k1 (ell_of lr1 P hP hl')) (weights_reflect_eq_self oc fun _ => rfl)
  have tL : FieldTower₃ K L := tw.trans h1
  have kL := mh1.le_of_fieldTower₃ tL
  have k1L := mh1.le_of_fieldTower₃ h1
  have fL := har.fdL
  have := nf fL
  have locD : ∀ P ∈ D, loc K P ≤ Gal L := fun P hP g hg => h6 P (.inl hP) ⟨hg.1, lD P hP hg⟩
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L := fun P hP hl' g hg =>
    h6 P (.inr ⟨hP, hl'⟩) ⟨hg.1, lL P hP hl' hg⟩
  have dLd : LinearlyDisjointFromGalois K L (X₁ ⊔ X₂ ⊔ X₃) := disj_tr dk h3 le_sup_left
  have dMd : LinearlyDisjointFromGalois K Mt (X₁ ⊔ X₂ ⊔ X₃) := disj_tr dk h4 le_sup_left
  have kM : K ≤ Mt := kL.trans (le_of_harrisFields har)
  have sc : ∀ {n uu : ℕ} {U' : Set (Ideal Zb)} {π : Cusp K (Fin n)}, IsTypedIwahoriForm π uu l D U' → 0 < n → ∀ P ∈ D, IsSupercuspidalAt₂ π P :=
    fun {n uu U' π} h n0 P hP => by
      obtain ⟨e, ϑ, -, -, -, it⟩ := h.ty P hP
      exact (hLo n K π P n0 h.rg.fd h.rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ it
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨p₁, up, bp⟩ := hBc m K L πa P₀ m0 fK tL fa.rg.conjSelfDual₂.1 (sc fa m0 _ h0) (locD _ h0)
  obtain ⟨q₁, uq, bq⟩ := hBc m K L πb P₀ m0 fK tL fb.rg.conjSelfDual₂.1 (sc fb m0 _ h0) (locD _ h0)
  obtain ⟨p₁', up', bp'⟩ := hBc m' K L πa' P₀ m0' fK tL fa'.rg.conjSelfDual₂.1 (sc fa' m0' _ h0) (locD _ h0)
  obtain ⟨q₁', uq', bq'⟩ := hBc m' K L πb' P₀ m0' fK tL fb'.rg.conjSelfDual₂.1 (sc fb' m0' _ h0) (locD _ h0)
  have cN : m ^ 1 * k ≤ m * m' * (m ^ 1 * k) := Nat.le_mul_of_pos_left _ (Nat.mul_pos m0 m0')
  have x : Cx l m m' k (m ^ a₀ * k₀) s e' K L M Mt L₂ σ ι w D U θ W χ πa πb πa' πb' ra rb ra' rb' p₁ q₁ p₁' q₁' :=
    { pm := pm, dv := dv, two := two, fa := fa, fb := fb, fa' := fa', fb' := fb', aa := aa, ab := ab, aa' := aa', ab' := ab',
      sa := sa, sb := sb, sa' := sa', sb' := sb', eqr := eqr, red_eq_second := red_eq_second, pt := pt', twr := tL, har := har, fil := fil,
      imW := imW, locD := locD, localGroupLeGaloisGroup := locl,
      qD := fun P hP => by
        rw [mh1.residueCard_eq_of_split₂ k1L (dv.max _ hP) (h6 P (.inl hP))]
        simpa using (h8 P hP).1
      iD := fun P hP => by
        rw [mh1.inertia_inf_gal_eq_of_decomposition_le k1L (h6 P (.inl hP))]
        simpa using (h8 P hP).2
      residueCard_pow_not_modEq_one := residueCard_pow_not_modEq_one, im := (u₁ _ L l1 kL dLd).2.1 ims.1, im' := (u₂ _ L l2 kL dLd).2.1 ims.2.1,
      irL := (u₃ _ L l3 kL dLd).2.2 ims.2.2.1, irM := (u₃ _ Mt l3 kM dMd).2.2 ims.2.2.1,
      lc := fun z => by
        have := Nat.le_of_dvd c0 z
        omega
      l2 := fun z => by
        have : m ≤ m * m' * (m ^ 1 * k) := by
          calc m ≤ m * (m' * (m ^ 1 * k)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos m0' c0)
            _ = _ := by ring
        have := pm.pm.two_le
        omega
      ell := ell_of lr1, tile := tile, hE := hE, hw := fun _ => rfl, up := up, uq := uq, up' := up', uq' := uq',
      bp := bp, bq := bq, bp' := bp', bq' := bq' }
  have ie : ∀ P ∈ U, Ine P ⊓ Gal K₁ = Ine P ⊓ Gal L := fun P hP =>
    le_antisymm (fun g hg => ⟨hg.1, (h7 P hP).1 hg⟩) (inf_le_inf_left _ (Gal_anti k1L))
  have locU : ∀ P ∈ U, loc L P ≤ Gal (X₁ ⊔ X₂ ⊔ X₃) := fun P hP => (loc_mono k1L).trans (kil P hP)
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box (m * m' * (m ^ 1 * k)) (m * m' * (m ^ 1 * k) - 1) L P (tn (tn ra ra') W) := fun P hP hl => by
    obtain ⟨c1, h, d1, b1⟩ := cr P hP hl
    obtain ⟨c2, h', d2, b2⟩ := cr' P hP hl
    have eL : loc K P = loc L P := (mh1.loc_eq kL (locl P hP hl)).symm
    obtain ⟨-, crW, dRW⟩ := fil.ell P hP hl
    have hc := mh1.hf2 oc
    have hNn := mh1.hf2 oN
    have hE' : (hf m + hf m' + (e' : ℤ)) = hf (m * m' * (m ^ 1 * k)) := by exact_mod_cast hE
    have hpos : 0 < m * m' * (m ^ 1 * k) := oN.pos
    refine box_R hS (x₀ := hf m - ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m) (x₁ := hf m + ((m ^ a₀ * k₀ : ℕ) : ℤ) * hf m)
      (x₀' := hf m' - ((m ^ 2 * k : ℕ) : ℤ) * hf m') (x₁' := hf m' + ((m ^ 2 * k : ℕ) : ℤ) * hf m')
      (y₀ := e' - s * hf (m ^ 1 * k)) (y₁ := e' + s * hf (m ^ 1 * k)) ⟨fL.1.fd, hP, hl⟩
      ((i1.mono (Gal_anti kL)).mono loc_le) ((i2.mono (Gal_anti kL)).mono loc_le) (fil.rep.mono loc_le)
      (cris_loc eL inferInstance c1) (cris_loc eL inferInstance c2) crW
      (deRham_of_loc_eq₂ eL inferInstance d1) (deRham_of_loc_eq₂ eL inferInstance d2) dRW b1 b2 ?_ ?_ ?_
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
  obtain ⟨A₁, pta, fin⟩ := x.last₂ hInd hLo hG hShp hUp hAt hGt hLg hPbc hAdq hUn hTG hFl g3 (lrg_of_loc_le lr3 locl) hN
    (isSplitPlaceSetAwayFromEll_of_le f1 fL k1L dU1) dis (fun P hP => (locU P hP).trans (Gal_anti (c₁.trans l1)))
    (fun P hP g hg => t₁ g (Gal_anti l1 (locU P hP hg))) (fun P hP g hg => t₂ g (Gal_anti l2 (locU P hP hg)))
    (fun P hP => ⟨(h7 P hP).2.1, (h7 P hP).2.2⟩)
    (fun P hP τ g s b pf => ty P hP τ (lgen_of_inertia_eq (ie P hP).symm g) s b pf)
    (fun P hP τ g s b pf => ty' P hP τ (lgen_of_inertia_eq (ie P hP).symm g) s b pf) box
  exact ⟨L, inferInstance, p₁, p₁', A₁, tL, locD, up, up', bp, bp', pta, fin⟩

end mt1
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
namespace mt1
variable {l : ℕ} [Fact l.Prime]

theorem semisimple_of_conj {n : ℕ} (X : GL (Fin n) (Ql l)) {H : Subgroup G} {r r' : Rep n (Ql l)}
    (h : ∀ g ∈ H, r' g = X * r g * X⁻¹) (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r' := by
  intro V hV
  let e : (Fin n → Ql l) ≃ₗ[Ql l] (Fin n → Ql l) := LinearEquiv.ofLinearMap (Matrix.toLin' X.val) (Matrix.toLin' X⁻¹.val)
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel]; simp)
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel]; simp)
  have e1 : ∀ v, e v = X.val *ᵥ v := fun _ => rfl
  have e2 : ∀ v, e.symm v = X⁻¹.val *ᵥ v := fun _ => rfl
  obtain ⟨V', h1, h2⟩ := s (V.map e.symm.toLinearMap) (fun g hg v hv => by
    obtain ⟨y, hy, rfl⟩ := hv
    refine ⟨(r' g).val *ᵥ y, hV g hg y hy, ?_⟩
    simp only [LinearEquiv.coe_coe, e2, h g hg, Units.val_mul, Matrix.mulVec_mulVec]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
  refine ⟨V'.map e.toLinearMap, fun g hg v hv => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hv
    refine ⟨(r g).val *ᵥ y, h1 g hg y hy, ?_⟩
    simp only [LinearEquiv.coe_coe, e1, h g hg, Units.val_mul, Matrix.mulVec_mulVec]
    congr 1
    have z : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [mul_assoc, mul_assoc, z, mul_one]
  · have := (Submodule.orderIsoMapComap e).isCompl h2
    have e3 : (Submodule.orderIsoMapComap e) (V.map e.symm.toLinearMap) = V := by
      ext v
      simp [Submodule.orderIsoMapComap]
    rw [e3] at this
    exact this

theorem same_red {n : ℕ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {ra rb : Rep n (Ol l)}
    (ab : IsAttachedIntegerExponent π ι e rb) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (i : Iso (Gal K) (red ra) (red rb)) :
    ∃ r₂ : Rep n (Ol l), IsAttachedIntegerExponent π ι e r₂ ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r₂) ∧ ∀ g ∈ Gal K, red ra g = red r₂ g := by
  obtain ⟨X, hX⟩ := i
  obtain ⟨Y, rfl⟩ := LocalLiftingRing.LiftingRingHypotheses.lift_gl X
  have ig : ∀ g, gen (cj Y⁻¹ rb) g = Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Y⁻¹ * gen rb g *
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Y⁻¹)⁻¹ := fun g => by
    simp [gen, cj]
  refine ⟨cj Y⁻¹ rb, IsAttachedIntegerExponent.iso ab (isRep_conjRep₂ ab.1 _) ⟨_, fun g _ => ig g⟩, semisimple_of_conj _ (fun g _ => ig g) sb, fun g hg => ?_⟩
  rw [LocalLiftingRing.red_conjRep₂]
  simp only [cj, hX g hg, map_inv]
  group

end mt1

theorem M.tensor_product_transfer (hF : H.Fill) (hS : K.Sim) (hFl : K.Fl) (hIU : H.InductionIwahoriLevel) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hGt : K.InertialTypeCompatibility) (hIm : H.ImUp) (hInd : H.Ind) (hLg : K.WeakTensorLocalConsequences)
    (hPbc : M.Pbc) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hTG : TameTaylorWilesSystems.T.TameGal) (hG4 : G4) (hL2 : L2) : M.Trn := by
  intro m m' k pm
  obtain ⟨Ca, ga⟩ : ∃ C, mt1.G4a (m * (m ^ 0 * 1)) C := hG4 _
  obtain ⟨Cb, gb⟩ : ∃ C, mt1.G4a (m * (m ^ 1 * k)) C := hG4 _
  obtain ⟨C2, g2⟩ : ∃ C, mt1.G4a (m' * (m ^ 2 * k)) C := hG4 _
  obtain ⟨C3, g3⟩ := mt1.l2a hL2 (m * m' * (m ^ 1 * k))
  refine ⟨Ca + Cb + C2 + C3 + m * m' * (m ^ 1 * k) + m ^ 2 * k + m + 1,
    fun l u _ K _ ι πa πb πa' πb' ra rb ra' rb' D U hu lrg dg kD residueCard_pow_not_modEq_one dU dis fa fb fa' fb' aa ab aa' ab' sa sb sa' sb' isoa isoa' ims pt => ?_⟩
  have lp : l.Prime := Fact.out
  obtain ⟨r₂, a₂, s₂, e₂⟩ := mt1.same_red ab sb isoa
  obtain ⟨r₂', a₂', s₂', e₂'⟩ := mt1.same_red ab' sb' isoa'
  have hl0 := lrg.1
  have kp0 : 0 < k := pm.pk.pos
  have m0 := pm.pm.pos
  have m0' := pm.pm'.pos
  have hN : m * m' * (m ^ 1 * k) < l := by omega
  have nd2 : ¬ l ∣ m ^ 2 * k := fun z => by
    have := Nat.le_of_dvd (by positivity) z
    omega
  have lr : ∀ {C' : ℕ}, C' ≤ Ca + Cb + C2 + C3 + m * m' * (m ^ 1 * k) + m ^ 2 * k + m + 1 → Lrg C' l K := fun h => ⟨by omega, lrg.2⟩
  have ha := mh1.hf2 (pm.pm.odd_of_ne_two pm.m2)
  have hb := mh1.hf2 (pm.pm'.odd_of_ne_two fun z => by have := pm.lt; have := pm.pm.two_le; omega)
  have oc : Odd (m ^ 1 * k) := by simpa using (pm.pm.odd_of_ne_two pm.m2).mul (pm.pk.odd_of_ne_two pm.k2)
  have hc := mh1.hf2 oc
  have hd := mh1.hf2 (((pm.pm.odd_of_ne_two pm.m2).mul (pm.pm'.odd_of_ne_two fun z => by have := pm.lt; have := pm.pm.two_le; omega)).mul oc)
  have c1 : ((m ^ 1 * k : ℕ) : ℤ) = (m : ℤ) * k := by push_cast; ring
  have c2 : ((m * m' * (m ^ 1 * k) : ℕ) : ℤ) = (m : ℤ) * m' * (m * k) := by push_cast; ring
  have c3 : ((m ^ 2 * k : ℕ) : ℤ) = (m : ℤ) ^ 2 * k := by push_cast; ring
  rw [c1] at hc
  rw [c2] at hd
  rcases hu with rfl | rfl
  · have e : m ^ 0 * 1 = 1 := by simp
    have fa0 : IsTypedIwahoriForm πa (m ^ 0 * 1) l D U := by rw [e]; exact fa
    have fb0 : IsTypedIwahoriForm πb (m ^ 0 * 1) l D ∅ := by rw [e]; exact fb
    refine mt1.transfer_aux_eq hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hLg hPbc hAdq hUn hTG (a₀ := 0) (k₀ := 1) (s := m) pm ga g2 g3
      (.inl rfl) odd_one (fun z => by have := pm.pm.one_lt; omega) (by norm_num) (by simp)
      (by simpa using Nat.succ_le_of_lt (m0.trans_le (mt1.le_primeOrderBound m))) (lr (by omega)) (lr (by omega)) (lr (by omega))
      (by rw [e]; exact fun z => lp.one_lt.ne' (Nat.dvd_one.1 z)) nd2 hN (by rw [e]; exact mt1.sumM_apM_one_tiling m m' k) ?_ dg kD
      (fun P hP => by simpa using (Ideal.ne_top_iff_one _).1 (dg.1.max P hP).ne_top) residueCard_pow_not_modEq_one dU dis fa0 fb0 fa' fb' aa a₂ aa' a₂' sa s₂ sa' s₂' e₂ e₂' ims pt
    rw [e, c3]
    have : 2 * ((1 : ℕ) * hf m + (m : ℤ) ^ 2 * k * hf m' + (m : ℤ) * hf (m ^ 1 * k)) = 2 * hf (m * m' * (m ^ 1 * k)) := by
      linear_combination ha + (m : ℤ) ^ 2 * k * hb + (m : ℤ) * hc - hd
    exact mul_left_cancel₀ two_ne_zero this
  · have e : m ^ 1 * k = m * k := by simp
    have fa0 : IsTypedIwahoriForm πa (m ^ 1 * k) l D U := by rw [e]; exact fa
    have fb0 : IsTypedIwahoriForm πb (m ^ 1 * k) l D ∅ := by rw [e]; exact fb
    refine mt1.transfer_aux_eq hF hS hFl hIU hLo hG hShp hUp hBc hAt hGt hIm hInd hLg hPbc hAdq hUn hTG (a₀ := 1) (k₀ := k) (s := 1) pm gb g2 g3
      (.inr pm.pk) (pm.pk.odd_of_ne_two pm.k2) pm.km (by norm_num)
      (by simpa using (Nat.coprime_primes pm.pk pm.pm).2 pm.km)
      (by simpa using mt1.le_primeOrderBound m) (lr (by omega)) (lr (by omega)) (lr (by omega))
      (fun z => by
        have := Nat.le_of_dvd (by positivity) z
        have : m ^ 1 * k ≤ m * m' * (m ^ 1 * k) := Nat.le_mul_of_pos_left _ (Nat.mul_pos m0 m0')
        omega) nd2 hN (by have := mt1.sumM_apM_mul_tiling m m' k; rwa [← e] at this) ?_ dg kD kD residueCard_pow_not_modEq_one dU dis fa0 fb0 fa' fb' aa a₂ aa' a₂' sa s₂ sa' s₂' e₂ e₂' ims pt
    rw [c1, c3, Nat.cast_one, one_mul]
    have : 2 * ((m : ℤ) * k * hf m + (m : ℤ) ^ 2 * k * hf m' + hf (m ^ 1 * k)) = 2 * hf (m * m' * (m ^ 1 * k)) := by
      linear_combination (m : ℤ) * k * ha + (m : ℤ) ^ 2 * k * hb + hc - hd
    exact mul_left_cancel₀ two_ne_zero this

end PolarisedDeformation
end
end
