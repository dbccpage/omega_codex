import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.QuadraticRoot
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace DworkFamily.CharacterTwistImage
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma chainField_of_tower {K K' : Fld} (t : FieldTower₃ K K') (h : Fd K') : Fd K := by
  rcases Relation.ReflTransGen.cases_head t with e | ⟨c, ⟨d, s⟩, -⟩
  · exact e ▸ h
  · exact s.1

def teichmullerUnitLift (l : ℕ) [Fact l.Prime] : (kl l)ˣ →* (Ol l)ˣ := (TensorProductLifting.teich l).choose
lemma residueUnit_teichmullerUnitLift (x : (kl l)ˣ) : residueUnit₃ l (teichmullerUnitLift l x) = x := Units.ext ((TensorProductLifting.teich l).choose_spec x)

lemma hom_inv {Q : Type} [Group Q] {H : Subgroup G} {θ : G → Q} (h : IsHom H θ) {g : G} (hg : g ∈ H) :
    θ g⁻¹ = (θ g)⁻¹ := by
  have e1 : θ 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have := h g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, e1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma isConjDualFiniteOrderChar_mono {A : Type} [CommRing A] {L K : Fld} (hL : Fd L) (hK : Fd K) (le : L ≤ K) {η : G → Aˣ} (h : IsConjDualFiniteOrderChar L η) :
    IsConjDualFiniteOrderChar K η := by
  obtain ⟨N, fN, hN⟩ := h.sm
  exact ⟨fun a ha b hb => h.hom a (Gal_anti le ha) b (Gal_anti le hb), ⟨N, fN, fun g hg => hN g (Gal_anti le hg)⟩,
    fun s hs sn g hg => h.cd s (Gal_anti (mh1.maximalReal_mono le) hs) (fun m => sn (BrauerDescentCMFields.cm_key hL hK le ⟨hs, m⟩)) g (Gal_anti le hg)⟩

lemma cd_teichmullerUnitLift {K : Fld} {η : G → (kl l)ˣ} (h : IsConjDualFiniteOrderChar K η) : IsConjDualFiniteOrderChar K fun g => teichmullerUnitLift l (η g) := by
  obtain ⟨N, fN, hN⟩ := h.sm
  refine ⟨fun a ha b hb => by simp only [h.hom a ha b hb, map_mul], ⟨N, fN, fun g hg m => by
    simp only [hN g hg m, map_one]⟩, fun s hs sn g hg => ?_⟩
  rw [← map_mul, h.cd s hs sn g hg, map_one]

lemma isConjDualFiniteOrderChar_inv {A : Type} [CommRing A] {K : Fld} {θ : G → Aˣ} (h : IsConjDualFiniteOrderChar K θ) : IsConjDualFiniteOrderChar K fun g => (θ g)⁻¹ := by
  obtain ⟨N, fN, hN⟩ := h.sm
  refine ⟨fun a ha b hb => ?_, ⟨N, fN, fun g hg m => by simp only [hN g hg m, inv_one]⟩, fun s hs sn g hg => ?_⟩
  · simp only [h.hom a ha b hb, mul_inv]
  · rw [← mul_inv, h.cd s hs sn g hg, inv_one]

lemma pol_tw {K : Fld} {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (h : IsConjDualFiniteOrderChar K θ) (hp : Pol (kp K) K (eps l) (gen R)) :
    Pol (kp K) K (eps l) (gen (TensorProductLifting.tw R θ)) := by
  intro s hs sn g hg
  have e2 : θ (s * g * s⁻¹) = θ g⁻¹ := by
    rw [hom_inv h.hom hg]
    exact eq_inv_of_mul_eq_one_left (h.cd s hs sn g hg)
  rw [AutomorphicRepresentationsGL.gen_tw, AutomorphicRepresentationsGL.gen_tw, Matrix.trace_smul, Matrix.trace_smul, e2, ← hp s hs sn g hg]
  simp only [smul_eq_mul]
  ring

lemma tw_one {A : Type} [CommRing A] {θ : G → Aˣ} {g : G} (h : θ g = 1) (R : Rep n A) : TensorProductLifting.tw R θ g = R g :=
  Units.ext (by rw [tw_val, h]; simp)

lemma gen_tw_one {θ : G → (Ol l)ˣ} {g : G} (h : θ g = 1) (R : Rep n (Ol l)) : gen (TensorProductLifting.tw R θ) g = gen R g := by
  show Matrix.GeneralLinearGroup.map _ (TensorProductLifting.tw R θ g) = Matrix.GeneralLinearGroup.map _ (R g)
  rw [tw_one h]

lemma galoisType_twist_of_split_extension {L K : Fld} [NumberField L] [NumberField K] {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {R : Rep n (Ol l)}
    {θ : G → (Ol l)ˣ} {e : ℕ} (le : L ≤ K) (s : loc L P ≤ Gal K) (u : ∀ g ∈ Ine P ⊓ Gal K, θ g = 1)
    (h : TyG ι L P R e) : TyG ι K P (TensorProductLifting.tw R θ) e := by
  obtain ⟨pe, J, el, mx, nl, ϑ, t, cp, od, χ, Y, hχ, hd⟩ := h
  have q := mh1.residueCard_eq_of_split₂ le mx s
  have ei : (Ine P ⊓ Gal L : Subgroup G) = Ine P ⊓ Gal K := le_antisymm
    (fun g hg => ⟨hg.1, s ⟨Ine_le_Dec P hg.1, hg.2⟩⟩) (fun g hg => ⟨hg.1, Gal_anti le hg.2⟩)
  refine ⟨pe, J, el, mx, nl, ϑ, ?_, q ▸ cp, q ▸ od, χ, Y, q ▸ hχ, fun g hg => ?_⟩
  · unfold Tm at t ⊢
    rwa [← ei]
  · rw [gen_tw_one (u g hg)]
    exact hd g (ei ▸ hg)

lemma divisionPlaces_of_le {D : Set (Ideal Zb)} {L K : Fld} (hL : Fd L) (hK : Fd K) (le : L ≤ K) (d : IsSplitPlaceSetAwayFromEll l L D) : IsSplitPlaceSetAwayFromEll l K D :=
  ⟨d.max, fun P hP => mh1.spl_mono hL.1 hK.1 le (d.spl P hP), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (mh1.maximalReal_mono le) hg)⟩

lemma diagonalisable_up' {D : Set (Ideal Zb)} {m : ℕ} {L K : Fld} [NumberField L] [NumberField K] (hL : Fd L) (hK : Fd K)
    (le : L ≤ K) (s : ∀ P ∈ D, loc L P ≤ Gal K) (d : T.Dg' l m L D) : T.Dg' l m K D := by
  refine ⟨divisionPlaces_of_le hL hK le d.1, d.2.1, fun P hP => ?_⟩
  rw [mh1.residueCard_eq_of_split₂ le (d.1.max P hP) (s P hP)]
  exact d.2.2 P hP

lemma prime_mem {P : Ideal Zb} (hP : P.IsMaximal) (a : ℕ) :
    0 < a → (a : Zb) ∈ P → ∃ q, q.Prime ∧ q ∣ a ∧ (q : Zb) ∈ P := by
  induction a using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro _ h; exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using h)) hP.ne_top
  | prime q hq => intro _ h; exact ⟨q, hq, dvd_rfl, h⟩
  | mul a b iha ihb =>
    intro h m
    rw [Nat.cast_mul] at m
    rcases hP.isPrime.mem_or_mem m with m | m
    · obtain ⟨q, a1, a2, a3⟩ := iha (by
        rcases Nat.eq_zero_or_pos a with e | e
        · subst e; simp at h
        · exact e) m
      exact ⟨q, a1, a2.mul_right b, a3⟩
    · obtain ⟨q, a1, a2, a3⟩ := ihb (by
        rcases Nat.eq_zero_or_pos b with e | e
        · subst e; simp at h
        · exact e) m
      exact ⟨q, a1, a2.mul_left a, a3⟩

lemma ram_B {N : Fld} (fN : FiniteDimensional ℚ N) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal N := by
  haveI : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := fN }
  obtain ⟨A, A0, hA⟩ := TotallyRealFunctoriality.V4.exists_A N
  refine ⟨A.primeFactors, fun P hP o => hA P hP fun m => ?_⟩
  obtain ⟨q, a1, a2, a3⟩ := prime_mem hP A A0 m
  exact o q (Nat.mem_primeFactors.2 ⟨a1, a2, A0.ne'⟩) a1 a3

lemma prime_le_residueCard₂ {K : Fld} [NumberField K] {P : Ideal Zb} {p : ℕ} (pp : p.Prime) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    p ≤ GaloisComparison.qq K P := by
  haveI : P.IsMaximal := hP
  have hq : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  show p ≤ Nat.card (𝓞 K ⧸ P.under (𝓞 K))
  have hq' : 1 < Nat.card (𝓞 K ⧸ P.under (𝓞 K)) := hq
  haveI : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  letI := Ideal.Quotient.field (P.under (𝓞 K))
  have hf : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fintype.ofFinite (𝓞 K ⧸ P.under (𝓞 K))
  haveI : Fact p.Prime := ⟨pp⟩
  haveI : CharP (𝓞 K ⧸ P.under (𝓞 K)) p := (CharP.charP_iff_prime_eq_zero pp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 K))), Ideal.Quotient.eq_zero_iff_mem]
    simpa [Ideal.under, Ideal.mem_comap] using hp)
  obtain ⟨m, -, e⟩ := FiniteField.card (𝓞 K ⧸ P.under (𝓞 K)) p
  rw [Nat.card_eq_fintype_card, e]
  exact Nat.le_self_pow m.pos.ne' p

theorem step (hFl : K.Fl) (hKill : K.Kill) (hBc : K.BaseChangeSupercuspidalSplit) {K : Fld} [NumberField K] {π₁ : Cusp K (Fin n)}
    {D W Z : Set (Ideal Zb)} {B : Finset ℕ} {N : Fld} {P₀ : Ideal Zb} (n0 : 0 < n) (fd : Fd K) (u : π₁.Unitary)
    (dv : IsSplitPlaceSetAwayFromEll l K D) (h0 : P₀ ∈ D) (sc : IsSupercuspidalAt₂ π₁ P₀) (hW : ∀ P ∈ W, ¬ Off B P) (WZ : W ⊆ Z)
    (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P) (ZD : ∀ P ∈ Z, P ∉ D) (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) :
    ∃ (K₁ : Fld) (_ : NumberField K₁) (σ : Cusp K₁ (Fin n)), FieldTower₃ K K₁ ∧ Fd K₁ ∧ (∀ P ∈ D, loc K P ≤ Gal K₁) ∧
      (∀ P ∈ Z, loc K₁ P ≤ Gal N) ∧ σ.Unitary ∧ IsWeakBaseChangeOf π₁ σ ∧ ∀ P ∈ W, (∃ X, IsUnlinkedPrincipalSeries π₁ P X) → Sph σ P := by
  obtain ⟨N₁, fN₁, gN₁, k1⟩ := hKill n K π₁ W B fd u hW
  obtain ⟨Bs, hBs⟩ := dv.fin
  haveI := fN
  haveI := fN₁
  have gK : GalOver (kp K) K := ⟨inf_le_left, fun g hg x hx => mh1.conj_mem_gal_of_cm_kp fd.1 hg hx⟩
  obtain ⟨K₁, t, fd1, -, -, kS, kZ⟩ := mm1.enlarge2 hFl fd fd.1.fd gK (N := N ⊔ N₁) inferInstance
    (mm1.galOver_sup gN gN₁) (S := D) (Z := Z) (B := Bs ∪ B)
    (fun P hP => ⟨dv.max P hP, mm1.not_off_mono Finset.subset_union_left (hBs P hP)⟩)
    (fun P hP => ⟨(hZ P hP).1, mm1.not_off_mono Finset.subset_union_right (hZ P hP).2⟩)
    (fun P hP g hg => dv.inv P hP g hg)
  haveI : NumberField K₁ := mt1.nf fd1
  have keep : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P hP => by rw [← (kS P hP).2]; exact inf_le_right
  obtain ⟨σ, v, bc⟩ := hBc n K K₁ π₁ P₀ n0 fd t u sc (keep P₀ h0)
  refine ⟨K₁, inferInstance, σ, t, fd1, keep, fun P hP => (kZ P hP (ZD P hP)).trans (Gal_anti le_sup_left), v, bc,
    fun P hP => (k1 K₁ σ t v bc P hP ((kZ P (WZ hP) (ZD P (WZ hP))).trans (Gal_anti le_sup_right))).1⟩
end DworkFamily.CharacterTwistImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace DworkFamily.CharacterTwistImage
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma semis_of_irr {H : Subgroup G} {R : Rep n (Ql l)} (h : Irr H R) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R := by
  intro V hV
  rcases h V hV with e | e
  · exact ⟨⊤, fun g _ v _ => Submodule.mem_top, e ▸ isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by
      rw [(Submodule.mem_bot _).1 hv]; simp, e ▸ isCompl_top_bot⟩

lemma exists_attached_irreducible_of_type (hG : K.GaloisCompatibilityAwayFromEll) (hLo : K.Lo) {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)}
    {D : Set (Ideal Zb)} (rg : Rg π) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ Irr (Gal K) (gen R) := by
  obtain ⟨P₁, h1, P₂, h2, far, -, -⟩ := two
  obtain ⟨e, ϑ, -, -, -, t⟩ := ty P₂ h2
  obtain ⟨R, a, i⟩ := (hG l n K ι π P₁ rg (dv.spl P₁ h1) (mm1.lo_sc hLo rg (ty P₁ h1)) (dv.ne P₁ h1)).2 P₂ e ϑ far
    (dv.spl P₂ h2) (dv.ne P₂ h2) t
  exact ⟨R, a, mm1.irr_mono inf_le_right i⟩

lemma type_of_unramified_twist (hLo : K.Lo) {K : Fld} [NumberField K] {π π₁ : Cusp K (Fin n)} {P : Ideal Zb} (n0 : 0 < n) (fd : Fd K)
    (u : π.Unitary) (c : π₁.Unitary) (ut : IsUnramifiedTwistAt π₁ π P) (h : HasLargePrimeOrderType π l P) : HasLargePrimeOrderType π₁ l P := by
  obtain ⟨e, ϑ, a, b, d, t⟩ := h
  exact ⟨e, ϑ, a, b, d, ((hLo n K π₁ P n0 fd c).2.2.2.2.2.2.2.2.2.1 π u ut).2.2 e ϑ t⟩

theorem chain (cg : T.AutomorphicCongruenceSplitPlaces) (hW : T.W2') (hFl : K.Fl) (hKill : K.Kill) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up)
    (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) {p k : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ)
    {π : Cusp K (Fin n)} {D U : Set (Ideal Zb)} {V : Rep n (Ol p)} {N : Fld} {B : Finset ℕ}
    (hC : Classical.choose (cg n 1) < p) (np : n < p) (k0 : 0 < k) (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N)
    (rg : Rg π) (w0 : W0 π) (att : IsAttachedIntegerExponent π ι (hf n) V) (ty : ∀ P ∈ D, HasLargePrimeOrderType π p P) (dv : IsSplitPlaceSetAwayFromEll p K D) (two : Two D ∅)
    (pD : ∃ P ∈ D, n < orderOf (GaloisComparison.qq K P : ZMod p))
    (pl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K P ∧ HasIwahoriFixedVector π P)
    (dvU : IsSplitPlaceSetAwayFromEll p K U) (dj : Disjoint D U) (iwU : ∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc p))
    (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → (p : Zb) ∉ P → Sph π P)
    (hI : ∀ M : Fld, K ≤ M → FiniteDimensional ℚ M → (∀ P ∈ D, loc K P ≤ Gal M) → Irr (Gal M) (red V)) :
    ∃ (K₂ : Fld) (_ : NumberField K₂) (π' : Cusp K₂ (Fin n)) (rb : Rep n (Ol p)), FieldTower₃ K K₂ ∧ Fd K₂ ∧
      (∀ P ∈ D, loc K P ≤ Gal K₂) ∧
      (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → P ∉ D → loc K₂ P ≤ Gal N) ∧ IsTypedIwahoriForm π' (n * k) p D ∅ ∧
      IsAttachedIntegerExponent π' ι (hf n) rb ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₂) (gen rb) ∧ Iso (Gal K₂) (red V) (red rb) := by
  have n0 : 0 < n := rg.odd.pos
  have fd := rg.fd
  have dm := dv.max
  have ne : D.Nonempty := by obtain ⟨P, h, -⟩ := two; exact ⟨P, h⟩
  obtain ⟨P₀, h₀⟩ := ne
  have ap : HasArithmeticProgressionWeights π 1 := (((hLo n K π ⊥ n0 fd w0.1.1).1).1 w0).2
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P hP => mm1.lo_sc hLo rg (ty P hP)
  have fK : FiniteDimensional ℚ K := fd.1.fd
  obtain ⟨BU, hBU⟩ := dvU.fin
  obtain ⟨π₁, c1, ap1, cg1, ut1, ps1, iw1, sp1⟩ := Classical.choose_spec (cg n 1) p K ι π D U rg ap hC pD pl dv dvU
    ⟨P₀, h₀⟩ dj sc iwU sph
  have gd1 : Gd π₁ := fun P hP => by
    by_cases hD : P ∈ D
    · exact Or.inl (dv.spl P hD)
    by_cases hU : P ∈ U
    · exact Or.inl (dvU.spl P hU)
    by_cases hp : (p : Zb) ∈ P
    · exact Or.inl (pl P hP hp).1
    · exact Or.inr (sp1 P hP hD hU hp)
  have rg1 : Rg π₁ := mm1.inDefiniteUnitaryRangeOdd_of_ap hLo fd c1 ap1 one_pos rg.odd rg.one gd1
  have ty1 : ∀ P ∈ D, HasLargePrimeOrderType π₁ p P := fun P hP => type_of_unramified_twist hLo n0 fd rg.conjSelfDual₂.1 c1.1 (ut1 P hP) (ty P hP)
  obtain ⟨R₁, a1, -⟩ := exists_attached_irreducible_of_type hG hLo ι rg1 ty1 dv two
  have i1 : Iso (Gal K) (red V) (red R₁) := ((hAt p n K ι π _ V n0 rg.conjSelfDual₂.1 att).2.2.2.2.2.2.1 π₁ R₁ fd rfl a1 cg1).2
    (hI K le_rfl fK fun P _ => inf_le_right)
  obtain ⟨K₁, _, σ₁, t1, fd1, keep1, kZ1, v1, bc1, kS1⟩ := step hFl hKill hBc (W := U)
    (Z := U ∪ {P | P.IsMaximal ∧ ¬ Off B P ∧ P ∉ D}) (B := BU ∪ B) (N := N) n0 fd c1.1 dv h₀
    (mm1.lo_sc hLo rg1 (ty1 P₀ h₀)) (fun P hP => mm1.not_off_mono Finset.subset_union_left (hBU P hP))
    Set.subset_union_left (fun P hP => hP.elim (fun h => ⟨dvU.max P h, mm1.not_off_mono Finset.subset_union_left (hBU P h)⟩)
      fun h => ⟨h.1, mm1.not_off_mono Finset.subset_union_right h.2.1⟩)
    (fun P hP => hP.elim (fun h hD => Set.disjoint_left.1 dj hD h) fun h => h.2.2) fN gN
  have le1 := mh1.le_of_fieldTower₃ t1
  have u1 := hUp n K K₁ π₁ σ₁ fd t1 c1.1 v1 bc1
  have rgσ : Rg σ₁ := u1.2.2.2.2.1 rg1
  have apσ : HasArithmeticProgressionWeights σ₁ 1 := (u1.2.2.2.2.2.1 1).1 ap1
  have aσ : IsAttachedIntegerExponent σ₁ ι (hf n) R₁ := ((hAt p n K ι π₁ _ R₁ n0 c1.1 a1).1 K₁ σ₁ le1).1 bc1
  have tyσ : ∀ P ∈ D, HasLargePrimeOrderType σ₁ p P := fun P hP => mm1.ty1_up hUp fd t1 c1.1 v1 bc1 (dm P hP) (keep1 P hP) (ty1 P hP)
  have dv1 : IsSplitPlaceSetAwayFromEll p K₁ D := divisionPlaces_of_le fd fd1 le1 dv
  have spσ : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (p : Zb) ∉ P → Sph σ₁ P := fun P hP hD hp => by
    by_cases hU : P ∈ U
    · exact kS1 P hU (ps1 P hU)
    · exact mm1.sph_up hUp fd t1 c1.1 v1 bc1 (sp1 P hP hD hU hp)
  have spl1 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K₁ P := fun P hP hp =>
    mh1.spl_mono fd.1 fd1.1 le1 (pl P hP hp).1
  obtain ⟨π₃, c3, ap3, cg3, ut3, sp3⟩ := hW p n 1 (n * k) K₁ ι σ₁ D rgσ apσ (by positivity) dv1 ⟨P₀, h₀⟩
    (fun P hP => mm1.lo_sc hLo rgσ (tyσ P hP))
    (fun P hP hp => ⟨spl1 P hP hp, np.le.trans (prime_le_residueCard₂ Fact.out hP hp), (u1.2.2.2.2.2.2 P).2.2.1 (iw1 P hP hp)⟩) spσ
  have gd3 : Gd π₃ := fun P hP => by
    by_cases hD : P ∈ D
    · exact Or.inl (dv1.spl P hD)
    by_cases hp : (p : Zb) ∈ P
    · exact Or.inl (spl1 P hP hp)
    · exact Or.inr ((sp3 P hP hD).1 hp)
  have rg3 : Rg π₃ := mm1.inDefiniteUnitaryRangeOdd_of_ap hLo fd1 c3 ap3 (by positivity) rg.odd rg.one gd3
  have ty3 : ∀ P ∈ D, HasLargePrimeOrderType π₃ p P := fun P hP => type_of_unramified_twist hLo n0 fd1 v1 c3.1 (ut3 P hP) (tyσ P hP)
  obtain ⟨R₃, a3, -⟩ := exists_attached_irreducible_of_type hG hLo ι rg3 ty3 dv1 two
  have fK₁ : FiniteDimensional ℚ K₁ := fd1.1.fd
  have i2 : Iso (Gal K₁) (red R₁) (red R₃) := ((hAt p n K₁ ι σ₁ _ R₁ n0 v1 aσ).2.2.2.2.2.2.1 π₃ R₃ fd1 rfl a3 cg3).2
    (mm1.irr_iso (mm1.iso_mono (Gal_anti le1) i1) (hI K₁ le1 fK₁ keep1))
  obtain ⟨K₂, _, π', t2, fd2, keep2, -, v2, bc2, kS2⟩ := step hFl hKill hBc (W := {P | P.IsMaximal ∧ (p : Zb) ∈ P})
    (Z := {P | P.IsMaximal ∧ (p : Zb) ∈ P}) (B := {p}) (N := N) n0 fd1 c3.1 dv1 h₀
    (mm1.lo_sc hLo rg3 (ty3 P₀ h₀)) (fun P hP o => o p (by simp) Fact.out hP.2) subset_rfl
    (fun P hP => ⟨hP.1, fun o => o p (by simp) Fact.out hP.2⟩) (fun P hP hD => dv.ne P hD hP.2) fN gN
  have le2 := mh1.le_of_fieldTower₃ t2
  have u2 := hUp n K₁ K₂ π₃ π' fd1 t2 c3.1 v2 bc2
  have fm : IsTypedIwahoriForm π' (n * k) p D ∅ := ⟨u2.2.2.2.2.1 rg3, (u2.2.2.2.2.2.1 _).1 ap3,
    fun P hP => mm1.ty1_up hUp fd1 t2 c3.1 v2 bc2 (dm P hP) (keep2 P hP) (ty3 P hP),
    fun P hP hD _ => by
      by_cases hp : (p : Zb) ∈ P
      · exact kS2 P ⟨hP, hp⟩ ((sp3 P hP hD).2 hp)
      · exact mm1.sph_up hUp fd1 t2 c3.1 v2 bc2 ((sp3 P hP hD).1 hp),
    fun P hP => absurd hP (Set.notMem_empty P)⟩
  have dv2 : IsSplitPlaceSetAwayFromEll p K₂ D := divisionPlaces_of_le fd1 fd2 le2 dv1
  obtain ⟨rb, ab, ib⟩ := exists_attached_irreducible_of_type hG hLo ι fm.rg fm.ty dv2 two
  have a3' : IsAttachedIntegerExponent π' ι (hf n) R₃ := ((hAt p n K₁ ι π₃ _ R₃ n0 c3.1 a3).1 K₂ π' le2).1 bc2
  have le12 := le1.trans le2
  have keep12 : ∀ P ∈ D, loc K P ≤ Gal K₂ := fun P hP => mm1.keep_tr le1 (keep1 P hP) (keep2 P hP)
  have fK₂ : FiniteDimensional ℚ K₂ := fd2.1.fd
  have i12 : Iso (Gal K₂) (red V) (red R₃) :=
    mm1.iso_trans (mm1.iso_mono (Gal_anti le12) i1) (mm1.iso_mono (Gal_anti le2) i2)
  obtain ⟨X, hX⟩ := ((hAt p n K₂ ι π' _ R₃ n0 v2 a3').2.2.2.1 rb ab).2.2 (mm1.irr_iso i12 (hI K₂ le12 fK₂ keep12))
  refine ⟨K₂, inferInstance, π', rb, t1.trans t2, fd2, keep12, fun P hP o hD g hg => ?_, fm, ab, semis_of_irr ib,
    mm1.iso_trans i12 (mm1.iso_red hX)⟩
  exact kZ1 P (Or.inr ⟨hP, o, hD⟩) ⟨hg.1, Gal_anti le2 hg.2⟩
end DworkFamily.CharacterTwistImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section
namespace DworkFamily
namespace CharacterTwistImage
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma red_hom {H : Subgroup G} {R : Rep n (Ol l)} (h : IsHom H R) : IsHom H (red R) := fun a ha b hb => by
  show Matrix.GeneralLinearGroup.map _ (R (a * b)) = _
  rw [h a ha b hb, map_mul]
  rfl

lemma c1_one {A : Type} [CommRing A] {χ : G → Aˣ} {g : G} (h : χ g = 1) : c1 χ g = 1 :=
  Units.ext (by
    rw [TensorProductLifting.diagonalCharacters_val₂]
    ext i j
    rw [Subsingleton.elim i j]
    simp [h])

lemma red_iso {H : Subgroup G} {r Rc : Rep n (Ol l)} {ψ : G → (Ol l)ˣ} {η : G → (kl l)ˣ}
    (i : Iso H (TensorProductLifting.tw (red (TensorProductLifting.tw r ψ)) η) (red Rc)) :
    Iso H (red (TensorProductLifting.tw r fun g => teichmullerUnitLift l (η g))) (red (TensorProductLifting.tw Rc fun g => (ψ g)⁻¹)) := by
  have a := iso_tw (fun g => residueUnit₃ l ((ψ g)⁻¹)) i
  rw [red_tw r ψ, tw_tw, tw_tw] at a
  rw [red_tw, red_tw]
  have e : (fun g => residueUnit₃ l (ψ g) * (η g * residueUnit₃ l ((ψ g)⁻¹))) = fun g => residueUnit₃ l (teichmullerUnitLift l (η g)) := by
    funext g
    rw [residueUnit_teichmullerUnitLift, map_inv, mul_left_comm, mul_inv_cancel, mul_one]
  rwa [e] at a

lemma eta_ht (p n : ℕ) [Fact p.Prime] : hodgeTateArithProgression p n 1 = eta p n := by
  funext j
  have e1 : hodgeTateArithProgression p n 1 j = (Multiset.range n).map fun j : ℕ => (j : ℤ) := by
    simp [hodgeTateArithProgression]
  have e2 : (Finset.univ : Finset (Fin n)).val.map (fun i => i.val) = Multiset.range n := by
    have := congrArg Finset.val (Fin.map_valEmbedding_univ (n := n))
    rw [Finset.map_val] at this
    simpa [Nat.Iio_eq_range] using this
  rw [e1, ← e2, Multiset.map_map]
  rfl

lemma tw_inv {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) : TensorProductLifting.tw (TensorProductLifting.tw r θ) (fun g => (θ g)⁻¹) = r := by
  rw [tw_tw]
  funext g
  exact tw_one (mul_inv_cancel _) r

abbrev teichmullerLiftCharacter (η : G → (kl l)ˣ) : G → (Ol l)ˣ := fun g => teichmullerUnitLift l (η g)

lemma isChar_of_isConjDualFiniteOrderChar {K : Fld} {θ : G → (Ol l)ˣ} (h : IsConjDualFiniteOrderChar K θ) : TensorProductLifting.IsCh (Gal K) θ := isCh_of_isHom_of_sm h.hom h.sm
end CharacterTwistImage

namespace T
open PolarisedDeformation CharacterTwistImage

theorem primeSwitchAtP_of_hypotheses (hCg : AutomorphicCongruenceSplitPlaces) (hW : W2') (hHs : HsG) (hTw : WeightZeroCharTwist) (hFl : K.Fl) (hKill : K.Kill) (hBc : K.BaseChangeSupercuspidalSplit)
    (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) : PrimeSwitchAtP := by
  intro N n
  refine ⟨Classical.choose (hCg n 1) + n + 2, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c D r ψp ψl Lp τ η η' K _ π U sw ro s8
  have lp : p.Prime := Fact.out
  have hCp : Classical.choose (hCg n 1) < p := by have := sw.boundLtPrime; omega
  have np : n < p := by have := sw.boundLtPrime; omega
  have p2 : 2 < p := by have := sw.boundLtPrime; omega
  have nP := sw.par.np
  have n2 := sw.par.n2
  have fdL := sw.fd
  have fdK := s8.rg.fd
  have fdL' : Fd (Lp ⊔ L) := chainField_of_tower s8.twr fdK
  have leLL' : L ≤ Lp ⊔ L := le_sup_right
  have leL'K := mh1.le_of_fieldTower₃ s8.twr
  have leLK := leLL'.trans leL'K
  have keepL' : ∀ P ∈ D, loc L P ≤ Gal (Lp ⊔ L) := fun P hP g hg =>
    mem_Gal_sup.2 ⟨ro.splD P hP ⟨hg.1, Gal_anti inf_le_left hg.2⟩, hg.2⟩
  have keepK : ∀ P ∈ D, loc L P ≤ Gal K := fun P hP g hg => s8.splD P hP ⟨hg.1, keepL' P hP hg⟩
  have dvL := sw.dgp.1
  have dm := dvL.max
  have dv : IsSplitPlaceSetAwayFromEll p K D := divisionPlaces_of_le fdL fdK leLK dvL
  have two := sw.dgp.2.1
  have cdE : IsConjDualFiniteOrderChar (Lp ⊔ L) (teichmullerLiftCharacter η) := cd_teichmullerUnitLift ro.cdP
  have et1 : ∀ g, η g = 1 → teichmullerLiftCharacter η g = 1 := fun g h => by simp only [teichmullerLiftCharacter, h, map_one]
  obtain ⟨N₀, fN₀, hN₀⟩ := ro.cdP.sm
  haveI := fN₀
  obtain ⟨Nη, leN, fN, gN⟩ := kb.gal_closure N₀
  obtain ⟨B₀, hB₀⟩ := ram_B fN
  obtain ⟨Bd, hBd⟩ := dvL.fin
  obtain ⟨k, hk1, pk⟩ := Nat.exists_infinite_primes (n + p + 3 + Bd.sup id)
  have hkD : ∀ P ∈ D, (k : Zb) ∉ P := fun P hP => mm1.not_mem_of_big (dm P hP) (hBd P hP) pk (by omega)
  have Pnk : Pk n k := ⟨nP, pk, n2, by omega, by omega⟩
  have iV : Iso (Gal (Lp ⊔ L)) (red (TensorProductLifting.tw r (teichmullerLiftCharacter η))) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := red_iso ro.isoP
  have hI : ∀ M : Fld, K ≤ M → FiniteDimensional ℚ M → (∀ P ∈ D, loc K P ≤ Gal M) →
      Irr (Gal M) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := by
    intro M le fM keep
    have a := (sw.im M (leLK.trans le) fM fun P hP g hg => keep P hP ⟨hg.1, keepK P hP hg⟩).2
    have b : Irr (Gal M) (red (TensorProductLifting.tw r (teichmullerLiftCharacter η))) := by
      rw [red_tw]; exact irr_tw _ (mm1.irr_mono inf_le_left a)
    exact mm1.irr_iso (mm1.iso_mono (Gal_anti (leL'K.trans le)) iV) b
  have pDK : ∃ P ∈ D, n < orderOf (GaloisComparison.qq K P : ZMod p) := by
    obtain ⟨P, hP, h⟩ := sw.pD
    exact ⟨P, hP, by rw [mh1.residueCard_eq_of_split₂ leLK (dm P hP) (keepK P hP)]; exact h⟩
  obtain ⟨K₂, _, π', rb, t2, fd2, keep2, kZ, fm, ab, sb, ib⟩ := chain hCg hW hFl hKill hBc hAt hUp hLo hG (k := k)
    (N := Nη) (B := insert p B₀) ιp hCp np pk.pos fN gN s8.rg s8.w0 s8.att s8.ty dv two pDK s8.pl s8.dvU s8.dj s8.iwU
    s8.sph hI
  have le2 := mh1.le_of_fieldTower₃ t2
  have leL'2 := leL'K.trans le2
  have leL2 := leLK.trans le2
  have keepL2 : ∀ P ∈ D, loc L P ≤ Gal K₂ := fun P hP g hg => keep2 P hP ⟨hg.1, keepK P hP hg⟩
  have ram : ∀ M : Fld, K₂ ≤ M → ∀ P : Ideal Zb, P.IsMaximal → ∀ g ∈ Ine P ⊓ Gal M, teichmullerLiftCharacter η g = 1 := by
    intro M le P hP g hg
    by_cases hD : P ∈ D
    · exact et1 g (ro.unrP P hD g ⟨hg.1, Gal_anti (leL'2.trans le) hg.2⟩)
    have gL' : g ∈ Gal (Lp ⊔ L) := Gal_anti (leL'2.trans le) hg.2
    by_cases o : Off (insert p B₀) P
    · have : g ∈ Gal N₀ := Gal_anti leN (hB₀ P hP (fun q hq => o q (Finset.mem_insert_of_mem hq)) hg.1)
      exact et1 g (hN₀ g gL' this)
    · exact et1 g (hN₀ g gL' (Gal_anti leN (kZ P hP o hD ⟨Ine_le_Dec P hg.1, Gal_anti le hg.2⟩)))
  have overP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ loc K₂ P, teichmullerLiftCharacter η g = 1 := fun P hP hp g hg =>
    et1 g (hN₀ g (Gal_anti leL'2 hg.2) (Gal_anti leN
      (kZ P hP (fun o => o p (Finset.mem_insert_self _ _) lp hp) (fun hD => dv.ne P hD hp) hg)))
  have cd2 : IsConjDualFiniteOrderChar K₂ (teichmullerLiftCharacter η) := isConjDualFiniteOrderChar_mono fdL' fd2 leL'2 cdE
  have rep : IsRep (Gal K₂) (TensorProductLifting.tw r (teichmullerLiftCharacter η)) := AutomorphicRepresentationsGL.rep_tw (BrauerDescentCMFields.isRep_mono (Gal_anti leL2) sw.rep) (isChar_of_isConjDualFiniteOrderChar cd2)
  have tyD : ∀ P ∈ D, TyG ιp K₂ P (TensorProductLifting.tw r (teichmullerLiftCharacter η)) N := fun P hP =>
    galoisType_twist_of_split_extension leL2 (keepL2 P hP) (ram K₂ le_rfl P (dm P hP)) (sw.localType_at_primes P hP)
  have fK₂ : FiniteDimensional ℚ K₂ := fd2.1.fd
  have semis : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₂) (gen (TensorProductLifting.tw r (teichmullerLiftCharacter η))) := by
    obtain ⟨P₀, h₀, -⟩ := two
    obtain ⟨-, -, -, mx, -, ϑ, tm, cp, od, it⟩ := tyD P₀ h₀
    exact semis_of_irr (mm1.irr_mono inf_le_right (PolarisedDeformation.K.tyIrr p n N K₂ ιp _ P₀ ϑ fK₂ mx
      (BrauerDescentCMFields.isRep_mono inf_le_right rep) tm cp od it).1)
  have unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (p : Zb) ∉ P → Unram K₂ P (TensorProductLifting.tw r (teichmullerLiftCharacter η)) :=
    fun P hP hD hp g hg => by
      rw [tw_one (ram K₂ le_rfl P hP g hg)]
      exact sw.unr P hP hD hp g ⟨hg.1, Gal_anti leL2 hg.2⟩
  have ovP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl K₂ P ∧ PadicHodge.D.cris n p K₂ P (TensorProductLifting.tw r (teichmullerLiftCharacter η)) ∧
      PadicHodge.D.dR n p K₂ P (TensorProductLifting.tw r (teichmullerLiftCharacter η)) (hodgeTateArithProgression p n 1) := fun P hP hp => by
    have iso : Iso (loc K₂ P) (gen r) (gen (TensorProductLifting.tw r (teichmullerLiftCharacter η))) := ⟨1, fun h hh => by
      rw [gen_tw_one (overP P hP hp h hh)]; simp⟩
    have ll : loc K₂ P ≤ loc L P := fun g hg => ⟨hg.1, Gal_anti leL2 hg.2⟩
    refine ⟨mh1.spl_mono fdK.1 fd2.1 le2 (s8.pl P hP hp).1, PadicHodge.cris_res (PadicHodge.local_admissibility_laws p) fK₂ ll iso (sw.cris P hP hp).1, ?_⟩
    rw [eta_ht]
    exact PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws p) fK₂ ll iso (sw.cris P hP hp).2
  have isoR : Iso (Gal K₂) (red (TensorProductLifting.tw r (teichmullerLiftCharacter η))) (red rb) := mm1.iso_trans (mm1.iso_mono (Gal_anti leL'2) iV) ib
  have nd : ¬ p ∣ 2 * (n * k) := fun d => by
    rcases (Nat.Prime.dvd_mul lp).1 d with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    rcases (Nat.Prime.dvd_mul lp).1 h with h | h
    · have := Nat.le_of_dvd nP.pos h; omega
    · have := (Nat.prime_dvd_prime_iff_eq lp pk).1 h; omega
  have im1 : CyclotomicImageCondition (2 * (n * k)) K₂ (TensorProductLifting.tw r (teichmullerLiftCharacter η)) := by
    have hζ : IsHom (Gal K₂) fun g => residueUnit₃ p (teichmullerLiftCharacter η g) := fun a ha b hb => by
      show residueUnit₃ p (teichmullerLiftCharacter η (a * b)) = _
      rw [cd2.hom a ha b hb, map_mul]
    have sζ : Sm (Gal K₂) fun g => residueUnit₃ p (teichmullerLiftCharacter η g) := by
      obtain ⟨N', f', h'⟩ := cd2.sm
      exact ⟨N', f', fun g hg m => by
        show residueUnit₃ p (teichmullerLiftCharacter η g) = 1
        rw [h' g hg m, map_one]⟩
    obtain ⟨i0, ir⟩ := sw.im K₂ leL2 fK₂ keepL2
    refine ⟨?_, ?_, fun d => absurd d nd⟩
    · rw [red_tw]
      exact im0_tw (red_hom fun a ha b hb => sw.rep.1 a (Gal_anti leL2 ha) b (Gal_anti leL2 hb)) hζ
        (fin_img fK₂ hζ sζ) i0
    · rw [red_tw]
      exact irr_tw _ ir
  obtain ⟨K₃, _, A, t3, keep3, rgA, w0A, aA, scA, spA⟩ := hHs p n k K₂ ιp π' (TensorProductLifting.tw r (teichmullerLiftCharacter η)) rb D Pnk
    (diagonalisable_up' fdL fd2 leL2 keepL2 sw.dgp) hkD fd2 rep (pol_tw cd2 (BrauerDescentCMFields.pol_mono fdL fd2 leL2 sw.pol)) semis unr ovP
    (fun P hP => ⟨N, tyD P hP⟩) fm ab sb isoR im1
  have le3 := mh1.le_of_fieldTower₃ t3
  have fd3 := rgA.fd
  have cdχ : IsConjDualFiniteOrderChar K₃ fun g => (teichmullerLiftCharacter η g)⁻¹ := isConjDualFiniteOrderChar_mono fdL' fd3 (leL'2.trans le3) (isConjDualFiniteOrderChar_inv cdE)
  have un : ∀ P : Ideal Zb, P.IsMaximal → Unram K₃ P (c1 fun g => (teichmullerLiftCharacter η g)⁻¹) := fun P hP g hg =>
    c1_one (by rw [ram K₃ le3 P hP g hg, inv_one])
  have dv3 : IsSplitPlaceSetAwayFromEll p K₃ D := divisionPlaces_of_le fdK fd3 (le2.trans le3) dv
  obtain ⟨P₁, h₁, -⟩ := two
  obtain ⟨A', rg', wt', at', lc⟩ := hTw p n K₃ ιp A (fun g => (teichmullerLiftCharacter η g)⁻¹) rgA w0A.2
    ⟨P₁, dv3.spl P₁ h₁, scA P₁ h₁, dv3.ne P₁ h₁, un P₁ (dm P₁ h₁)⟩ (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => isChar_of_isConjDualFiniteOrderChar cdχ) cdχ.sm cdχ.cd
    (fun P hP => Or.inr (un P hP))
  have aA' := at' _ _ aA
  rw [tw_inv] at aA'
  exact ⟨K₃, inferInstance, A', t2.trans t3, fun P hP => mm1.keep_tr le2 (keep2 P hP) (keep3 P hP), rg',
    ⟨rg'.conjSelfDual₂, wt'⟩, aA', fun P hP => (lc P (dm P hP) (un P (dm P hP))).2.1 (scA P hP),
    fun P hP hD => (lc P hP (un P hP)).1 (spA P hP hD)⟩

end T
end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime]

lemma exists_finset_notMem_maximal_of_ne_zero {y : Zb} (hy : y ≠ 0) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → y ∉ P := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) (I := Ideal.span {y}) hy (Ideal.subset_span rfl)
    (Algebra.IsIntegral.isIntegral y)
  obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hm' : ((m.natAbs : ℕ) : Zb) ∈ Ideal.span {y} := by
    have : (algebraMap ℤ Zb m) ∈ Ideal.span {y} := hm
    rcases Int.natAbs_eq m with e | e
    · rw [e] at this; simpa using this
    · rw [e] at this; simpa using this
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hm'
  refine ⟨m.natAbs.primeFactors, fun P hP o hyP => ?_⟩
  have : ((m.natAbs : ℕ) : Zb) ∈ P := hz ▸ P.mul_mem_left z hyP
  obtain ⟨q, a1, a2, a3⟩ := CharacterTwistImage.prime_mem hP m.natAbs (Int.natAbs_pos.2 m0) this
  exact o q (Nat.mem_primeFactors.2 ⟨a1, a2, (Int.natAbs_pos.2 m0).ne'⟩) a1 a3

lemma den_ex (lp : l.Prime) {x : Qb} (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P x) :
    ∃ (m : ℕ) (y : Zb), 0 < m ∧ ¬ l ∣ m ∧ (y : Qb) = m * x := by
  let I : Ideal Zb :=
    { carrier := {s | ∃ y : Zb, algebraMap Zb Qb y = algebraMap Zb Qb s * x}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y + z, by rw [map_add, map_add, hy, hz]; ring⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨y, hy⟩
        exact ⟨c * y, by simp only [smul_eq_mul]; rw [map_mul, map_mul, hy]; ring⟩ }
  have key : ∃ m : ℤ, m ∈ I.comap (algebraMap ℤ Zb) ∧ ¬ (l : ℤ) ∣ m := by
    by_contra hc
    push Not at hc
    have le : I.comap (algebraMap ℤ Zb) ≤ Ideal.span {(l : ℤ)} := fun m hm =>
      Ideal.mem_span_singleton.2 (hc m hm)
    have pr : (Ideal.span {(l : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast lp.ne_zero)).2 (Nat.prime_iff_prime_int.1 lp)
    obtain ⟨Q, hQ, qp, qc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(l : ℤ)}) I le
    have lQ : (l : Zb) ∈ Q := by
      have : (l : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := qc ▸ Ideal.subset_span rfl
      simpa using this
    have mx : (Ideal.span {(l : ℤ)}).IsMaximal := pr.isMaximal (by
      simpa using (by exact_mod_cast lp.ne_zero : (l : ℤ) ≠ 0))
    have qm : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (qc ▸ mx)
    obtain ⟨a, b, bQ, e⟩ := h Q qm lQ
    exact bQ (hQ ⟨a, by rw [mul_comm]; exact e.symm⟩)
  obtain ⟨m, ⟨y, hy⟩, hl⟩ := key
  have m0 : m ≠ 0 := fun e => hl (e ▸ dvd_zero _)
  refine ⟨m.natAbs, if 0 ≤ m then y else -y, Int.natAbs_pos.2 m0, fun d => hl (Int.natCast_dvd.2 d), ?_⟩
  have hy' : algebraMap Zb Qb y = (m : Qb) * x := by simpa using hy
  show algebraMap Zb Qb _ = _
  by_cases s : 0 ≤ m
  · rw [if_pos s, hy']
    have : ((m.natAbs : ℕ) : Qb) = (m : Qb) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg s]
    rw [this]
  · rw [if_neg s, map_neg, hy']
    have : ((m.natAbs : ℕ) : Qb) = -(m : Qb) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega)]; simp
    rw [this]; ring

lemma not_mem_of_unit {P : Ideal Zb} {y : Zb} (h : UnitAt P (y : Qb)) : y ∉ P := fun m => by
  obtain ⟨y0, -, a, b, bP, e⟩ := h
  have e' : algebraMap Zb Qb y ≠ 0 := y0
  have e2 : (algebraMap Zb Qb y)⁻¹ * algebraMap Zb Qb b = algebraMap Zb Qb a := e
  have : b = y * a := by
    apply RingOfIntegers.coe_injective (K := Qb)
    show algebraMap Zb Qb b = algebraMap Zb Qb (y * a)
    rw [map_mul, ← e2]
    field_simp
  exact bP (this ▸ P.mul_mem_right a m)

theorem scale_ex (lp : l.Prime) (N : ℕ) (N0 : 0 < N) {c τ : Qb}
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P c)
    (hτ : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IntAt P τ) :
    ∃ (m : ℕ) (c₁ τ₁ : Zb), 0 < m ∧ ¬ l ∣ m ∧ (c₁ : Qb) = c * (m : Qb) ^ N ∧ (τ₁ : Qb) = τ * m := by
  obtain ⟨a, y, a0, al, ey⟩ := den_ex lp hc
  obtain ⟨b, z, b0, bl, ez⟩ := den_ex lp hτ
  refine ⟨a * b, y * (b : Zb) * ((a * b : ℕ) : Zb) ^ (N - 1), z * a, by positivity,
    fun d => (lp.dvd_mul.1 d).elim al bl, ?_, ?_⟩
  · show algebraMap Zb Qb _ = _
    have ey' : algebraMap Zb Qb y = a * c := ey
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [map_mul, map_pow, map_natCast, ey', Nat.add_sub_cancel]
    push_cast
    ring
  · show algebraMap Zb Qb _ = _
    have ez' : algebraMap Zb Qb z = b * τ := ez
    simp only [map_mul, map_natCast, ez']
    push_cast
    ring

theorem good_off (N : ℕ) {c₁ τ₁ : Zb} (h0 : c₁ ≠ 0) (h1 : τ₁ ^ N - c₁ ≠ 0) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P := by
  obtain ⟨B₀, h₀⟩ := exists_finset_notMem_maximal_of_ne_zero h0
  obtain ⟨B₁, h₁⟩ := exists_finset_notMem_maximal_of_ne_zero h1
  exact ⟨B₀ ∪ B₁, fun P hP o => ⟨h₀ P hP fun p hp => o p (Finset.mem_union_left _ hp),
    h₁ P hP fun p hp => o p (Finset.mem_union_right _ hp)⟩⟩

lemma good_mk {N : ℕ} {P : Ideal Zb} {c₁ τ₁ : Zb} (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) :
    Good N P (c₁ : Qb) (τ₁ : Qb) (Ideal.Quotient.mk P c₁) (Ideal.Quotient.mk P τ₁) :=
  ⟨c₁, τ₁, rfl, rfl, h0, h1, rfl, rfl⟩

lemma pred_cast {A : Type} [CommRing A] {m : ℕ} (e : m = n) (f : ∀ a : ℕ, Rep a A → Prop) {ρ : Rep m A} {ρ' : Rep n A}
    (h : ∀ g i j, (ρ g).val i j = (ρ' g).val (Fin.cast e i) (Fin.cast e j)) (hp : f m ρ) : f n ρ' := by
  subst e
  have : ρ = ρ' := by
    funext g
    exact Units.ext (Matrix.ext fun i j => h g i j)
  exact this ▸ hp

lemma tensor_char_entry_eq_twist {A : Type} [CommRing A] (R : Rep n A) (θ : G → Aˣ) (g : G) (i j : Fin (n * 1)) :
    (tn R (c1 θ) g).val i j =
      (TensorProductLifting.tw R θ g).val (Fin.cast (Nat.mul_one n) i) (Fin.cast (Nat.mul_one n) j) := by
  have key : ∀ i : Fin (n * 1), finProdFinEquiv.symm i = (Fin.cast (Nat.mul_one n) i, (0 : Fin 1)) := fun i => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [finProdFinEquiv])
  rw [CharacterTwistImage.tw_val, mt1.tensor_val_eq_reindex_kronecker]
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, key]
  simp [Matrix.kroneckerMap_apply, TensorProductLifting.dg, mul_comm]

variable {k : Fld} {P : Ideal Zb}

lemma cris_tw (hS : PolarisedDeformation.K.Sim) {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (t : LocalLiftingRing.At l k P) (i1 : IsRep (loc k P) R)
    (i2 : IsRep (loc k P) (c1 θ)) (c₁ : PadicHodge.D.cris n l k P R) (c₂ : PadicHodge.D.cris 1 l k P (c1 θ)) :
    PadicHodge.D.cris n l k P (TensorProductLifting.tw R θ) :=
  pred_cast (Nat.mul_one n) (fun a ρ => PadicHodge.D.cris a l k P ρ) (tensor_char_entry_eq_twist R θ)
    ((hS l n 1 k P R (c1 θ) t i1 i2).1 c₁ c₂)

lemma deRham_twist_weights_sum (hS : PolarisedDeformation.K.Sim) {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {h h' : HodgeTateWeightFamily l} (t : LocalLiftingRing.At l k P)
    (i1 : IsRep (loc k P) R) (i2 : IsRep (loc k P) (c1 θ)) (d₁ : PadicHodge.D.dR n l k P R h)
    (d₂ : PadicHodge.D.dR 1 l k P (c1 θ) h') : PadicHodge.D.dR n l k P (TensorProductLifting.tw R θ) fun j => multisetSumset (h j) (h' j) :=
  pred_cast (Nat.mul_one n) (fun a ρ => PadicHodge.D.dR a l k P ρ fun j => multisetSumset (h j) (h' j)) (tensor_char_entry_eq_twist R θ)
    ((hS l n 1 k P R (c1 θ) t i1 i2).2.1 _ _ d₁ d₂)

lemma cris_inv (hS : PolarisedDeformation.K.Sim) {θ : G → (Ol l)ˣ} (t : LocalLiftingRing.At l k P) (i1 : IsRep (loc k P) (c1 θ))
    (i2 : IsRep (loc k P) (c1 fun g => (θ g)⁻¹)) (c₁ : PadicHodge.D.cris 1 l k P (c1 θ)) :
    PadicHodge.D.cris 1 l k P (c1 fun g => (θ g)⁻¹) := by
  have s := hS l 1 1 k P (c1 fun g => (θ g)⁻¹) (c1 θ) t i2 i1
  have one := (s.2.2.2.2.2.1 0 (fun _ => 1) (fun g => by simp)).2.1
  have tr : PadicHodge.D.cris (1 * 1) l k P (tn (c1 fun g => (θ g)⁻¹) (c1 θ)) :=
    pred_cast (Nat.mul_one 1).symm (fun a ρ => PadicHodge.D.cris a l k P ρ) (fun g i j => by
      rw [show (tn (c1 fun g => (θ g)⁻¹) (c1 θ) g).val _ _ = _ from tensor_char_entry_eq_twist _ θ g _ _, CharacterTwistImage.tw_val]
      have : i = j := Subsingleton.elim _ _
      subst this
      simp [TensorProductLifting.dg]) one
  exact (s.2.2.1 tr).1 one_pos c₁

theorem box_tw (hS : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D) {R R₀ : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {h : HodgeTateWeightFamily l}
    (t : LocalLiftingRing.At l k P) (i1 : IsRep (loc k P) R) (i0 : IsRep (loc k P) R₀) (i2 : IsRep (loc k P) (c1 θ))
    (c₁ : PadicHodge.D.cris n l k P R) (c₂ : PadicHodge.D.cris 1 l k P (c1 θ)) (d₁ : PadicHodge.D.dR n l k P R h)
    (d₀ : PadicHodge.D.dR n l k P R₀ h) (dη : PadicHodge.D.dR n l k P (TensorProductLifting.tw R₀ θ) (eta l n))
    (iw : IsRep (loc k P) (TensorProductLifting.tw R θ)) (iw0 : IsRep (loc k P) (TensorProductLifting.tw R₀ θ)) :
    TameTaylorWilesSystems.Box n (n - 1) k P (TensorProductLifting.tw R θ) := by
  obtain ⟨h', d₂⟩ := hLw.ex 1 l k P (c1 θ) t i2 c₂
  have e0 := deRham_twist_weights_sum hS t i0 i2 d₀ d₂
  have e1 := deRham_twist_weights_sum hS t i1 i2 d₁ d₂
  have u := (hLw.uniq n l k P (TensorProductLifting.tw R₀ θ) _ _ t iw0 e0).1 dη
  have d := (hLw.uniq n l k P (TensorProductLifting.tw R θ) _ (eta l n) t iw e1).2 u
  refine ⟨cris_tw hS t i1 i2 c₁ c₂, eta l n, d, fun j _ a ha => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  have := i.2
  constructor <;> omega

end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime]

theorem tower (hFl : PolarisedDeformation.K.Fl) {K N₀ : Fld} {S Z : Set (Ideal Zb)} {B : Finset ℕ} (hK : Fd K)
    (fN : FiniteDimensional ℚ N₀) (gN : GalOver ⊥ N₀)
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P)
    (iS : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ (∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      ∀ P ∈ Z, P ∉ S → Spl K₁ P ∧ loc K₁ P ≤ Gal N₀ := by
  obtain ⟨T, r, t, c⟩ := mh1.reps_of hFl hK.1.tr.1 (S := S ∪ Z) (B := B) (by
    rintro P (h | h)
    · exact hS P h
    · exact hZ P h)
  obtain ⟨N, hN⟩ : ∃ N : Ideal Zb → Fld, ∀ Q, (Q ∈ S → N Q = ⊥) ∧ (Q ∉ S → N Q = N₀) :=
    ⟨fun Q => if Q ∈ S then ⊥ else N₀, fun Q => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  have gX : GalOver (kp K) (kp K) := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  obtain ⟨K₁, h1, h2, -, -, h5⟩ := hFl.1 K (kp K) T N hK hK.1.tr.1 gX r
    (fun P _ => by
      by_cases h : P ∈ S
      · rw [(hN P).1 h]; exact ⟨inferInstance, fun g _ h _ => Gal_bot _⟩
      · rw [(hN P).2 h]; exact ⟨fN, fun g _ h hh => gN.2 g (Gal_bot _) h hh.2⟩)
  refine ⟨K₁, h1, h2, fun P hP => ?_, fun P hP hn => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c _ (.inl hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQS : Q ∈ S := by
      have := iS _ hP g⁻¹ (inv_mem hg)
      rwa [inv_smul_smul] at this
    rw [(hN Q).1 hQS] at b
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [mh1.loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c _ (.inr hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQS : Q ∉ S := fun z => hn (iS Q z g hg)
    rw [(hN Q).2 hQS] at b
    refine ⟨a, fun x hx => ?_⟩
    have := ((b (g⁻¹ * x * g)).1 (by rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]; exact hx)).2
    have e := gN.2 g (Gal_bot _) _ this
    simpa [mul_assoc] using e

lemma nil_conj {R : Rep n (Ol l)} {K : Fld} (r : IsRep (Gal K) R) {g y : G} (hg : g ∈ Gal K) (hy : y ∈ Gal K)
    (h : IsNilpotent ((gen R y).val - 1)) : IsNilpotent ((gen R (g * y * g⁻¹)).val - 1) := by
  have e : gen R (g * y * g⁻¹) = gen R g * gen R y * (gen R g)⁻¹ := by
    have h1 := r.1 (g * y) (mul_mem hg hy) g⁻¹ (inv_mem hg)
    have h2 := r.1 g hg y hy
    have h3 : R g⁻¹ = (R g)⁻¹ := CharacterTwistImage.hom_inv r.1 hg
    simp only [gen, h1, h2, h3, map_mul, map_inv]
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  set u : (Matrix (Fin n) (Fin n) (Ql l))ˣ := gen R g
  have e2 : (gen R (g * y * g⁻¹)).val - 1 = (u : Matrix (Fin n) (Fin n) (Ql l)) * ((gen R y).val - 1) * (u⁻¹ : _ˣ) := by
    rw [e]
    simp [mul_sub, sub_mul, u]
  rw [e2, Units.conj_pow, hk]
  simp

theorem exists_field_inertia_unipotent_uniform (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) {K : Fld} (fK : FiniteDimensional ℚ K) {R : Rep n (Ol l)}
    (r : IsRep (Gal K) R) {Z : Set (Ideal Zb)} {B : Finset ℕ}
    (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ P ∈ Z, ∀ x ∈ Ine P ⊓ Gal K ⊓ Gal N,
      IsNilpotent ((gen R x).val - 1) := by
  obtain ⟨T, -, tT, cT⟩ := mh1.reps_of hFl fK (S := Z) (B := B) fun P h => ⟨(hZ P h).1, (hZ P h).2.1⟩
  have ex : ∀ T' : Finset (Ideal Zb), (∀ Q ∈ T', Q ∈ Z) → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧
      ∀ Q ∈ T', ∀ x ∈ Ine Q ⊓ Gal K ⊓ Gal N, IsNilpotent ((gen R x).val - 1) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨⊥, inferInstance, ⟨bot_le, fun g _ h _ => Gal_bot _⟩, fun Q h => by simp at h⟩
    | insert Q T' _ ih =>
      intro hq
      obtain ⟨N₂, f2, g2, k2⟩ := ih fun P h => hq P (Finset.mem_insert_of_mem h)
      have hQ := hZ Q (hq Q (Finset.mem_insert_self _ _))
      obtain ⟨N₁, f1, g1, k1⟩ := hQU l n K Q R fK hQ.1 hQ.2.2 (r.mono loc_le)
      refine ⟨N₁ ⊔ N₂, fd_sup f1 f2, mm1.galOver_sup g1 g2, fun P hP x hx => ?_⟩
      rcases Finset.mem_insert.1 hP with rfl | h
      · exact k1 x ⟨hx.1, Gal_sup_le_left hx.2⟩
      · exact k2 P h x ⟨hx.1, Gal_sup_le_right hx.2⟩
  obtain ⟨N, f, gN, k⟩ := ex T tT
  refine ⟨N, f, gN, fun P hP x hx => ?_⟩
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (cT P hP)
  have y1 : g⁻¹ * x * g ∈ Gal K := mul_mem (mul_mem (inv_mem hg) hx.1.2) hg
  have y2 : g⁻¹ * x * g ∈ Gal N := by
    have := gN.2 g⁻¹ (Gal_bot _) x hx.2
    simpa using this
  have := nil_conj r hg y1 (k Q hQ _ ⟨⟨mem_Ine_smul.1 hx.1.1, y1⟩, y2⟩)
  simpa [mul_assoc] using this

theorem one_of_diag {ρ ρ' : Rep n (Ol l)} {H : Subgroup G} (iso : Iso H ρ' ρ) {x : G} (hx : x ∈ H)
    (d : ∀ i j, i ≠ j → (ρ' x).val i j = 0) (nil : IsNilpotent ((gen ρ x).val - 1)) : ρ x = 1 := by
  obtain ⟨X, hX⟩ := iso
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)).mapMatrix (α := Matrix (Fin n) (Fin n) (Ol l)) :=
    Matrix.map_injective (FaithfulSMul.algebraMap_injective _ _)
  have n1 : IsNilpotent ((ρ x).val - 1) := by
    rw [← IsNilpotent.map_iff inj]
    have : (algebraMap (Ol l) (Ql l)).mapMatrix ((ρ x).val - 1) = (gen ρ x).val - 1 := by
      rw [map_sub, map_one]; rfl
    rw [this]; exact nil
  obtain ⟨k, hk⟩ := n1
  set M : Matrix (Fin n) (Fin n) (Ol l) := (ρ' x).val with hM
  have e1 : (ρ x).val - 1 = (X : Matrix (Fin n) (Fin n) (Ol l)) * (M - 1) * (X⁻¹ : _ˣ) := by
    rw [hX x hx]
    simp [mul_sub, sub_mul, hM]
  have hd : M - 1 = Matrix.diagonal fun i => M i i - 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.sub_apply, d i j h]; simp [h]
  have e2 : (M - 1) ^ k = 0 := by
    rw [e1, Units.conj_pow] at hk
    have := congrArg (fun Y => ((X⁻¹ : _ˣ) : Matrix (Fin n) (Fin n) (Ol l)) * Y * (X : Matrix (Fin n) (Fin n) (Ol l))) hk
    simpa [mul_assoc] using this
  have e3 : M = 1 := by
    rw [hd, Matrix.diagonal_pow] at e2
    have z : ∀ i, M i i - 1 = 0 := fun i => by
      have := congrFun (congrFun e2 i) i
      simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at this
      exact IsNilpotent.eq_zero ⟨k, this⟩
    have : M - 1 = 0 := by
      rw [hd]
      ext i j
      by_cases h : i = j
      · subst h; simp [z i]
      · simp [h]
    exact sub_eq_zero.1 this
  apply Units.ext
  rw [hX x hx, Units.val_mul, Units.val_mul, ← hM, e3]
  simp

theorem fermatFibre_conj_diagonal_on_cyclotomic {N u : ℕ} {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {k : Fld} {c : Qb} {P : Ideal Zb}
    (par : Par N n u) (hN : N.Prime) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (c0 : c ≠ 0)
    [P.IsPrime] (NP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) (od : orderOf (GaloisComparison.qq k P : ZMod N) = n) :
    ∃ W : Rep n (Ol l), Iso (Gal k) W (F.R c 0) ∧ ∀ g ∈ Gal k ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  obtain ⟨θ, b, e, -, -, -, -, ind⟩ := F.fer k c fk k0 ck c0
  obtain ⟨σ, hσ⟩ := FrobeniusMonomialShape.exists_sig (u := u) hN par.np.pos NP hφ par.ord od
  obtain ⟨W, I, iso⟩ := ind σ hσ
  exact ⟨W, iso, fun g hg a b' h => FrobeniusMonomialShape.diag_cyc Gal_sup_le_right
    (fun i j m => FrobeniusMonomialShape.sig_inj hN par.ord (fun i => (hσ i).2) m) I hg.1 hg.2 a b' h⟩

end ClearedFamilyPolarisation
end DworkFamily
end
end
