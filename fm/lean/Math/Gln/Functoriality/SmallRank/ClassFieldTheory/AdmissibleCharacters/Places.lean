import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.UnramifiedExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ComplexConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.PowerSumsPositiveCharacteristic
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence
set_option linter.unusedSectionVars false
variable {F : Fld} [NumberField F] [IsCMField F]

theorem natCast_mem_conjugatePlace₃ (w : Pl F) (p : ℕ) : (p : 𝓞 F) ∈ (cP (E := F) w).asIdeal ↔ (p : 𝓞 F) ∈ w.asIdeal := by
  show (p : 𝓞 F) ∈ Ideal.comap (IsCMField.ringOfIntegersComplexConj F).toRingEquiv.toRingHom w.asIdeal ↔ _
  rw [Ideal.mem_comap, map_natCast]

theorem residueCard_mem_asIdeal (w : Pl F) : (qw w : 𝓞 F) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal

theorem dvd_residueCard {w : Pl F} {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 F) ∈ w.asIdeal) : p ∣ qw w := by
  letI := Ideal.Quotient.field w.asIdeal
  haveI := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  letI := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  have h0 : ((p : ℕ) : 𝓞 F ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
  have hc : ringChar (𝓞 F ⧸ w.asIdeal) = p := by
    rcases hp.eq_one_or_self_of_dvd _ (ringChar.dvd h0) with e | e
    · exact absurd e CharP.ringChar_ne_one
    · exact e
  haveI : CharP (𝓞 F ⧸ w.asIdeal) p := hc ▸ ringChar.charP _
  obtain ⟨n, -, e⟩ := FiniteField.card (𝓞 F ⧸ w.asIdeal) p
  rw [qw, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, e]
  exact dvd_pow_self p n.ne_zero

theorem residueCard_pos₆ (w : Pl F) : 0 < qw w :=
  Nat.pos_of_ne_zero fun e0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e0)

theorem mem_B {S : Finset (Pl F)} {w : Pl F} (hw : w ∈ S) {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 F) ∈ w.asIdeal) :
    p ∈ (S.image fun w => qw w).biUnion Nat.primeFactors :=
  Finset.mem_biUnion.2 ⟨qw w, Finset.mem_image_of_mem _ hw, Nat.mem_primeFactors.2 ⟨hp, dvd_residueCard hp h, (residueCard_pos₆ w).ne'⟩⟩

theorem v_one {w : Pl F} {y : Fv w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have := Valuation.map_one_add_of_lt Valued.v h
  simpa using this

theorem ram_fin {A : Type} [CommRing A] (θ : RC F A) : ∃ S : Finset (Pl F), ∀ w ∉ S, θ.Unr w := by
  obtain ⟨S, hS⟩ := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.near1U (K := F) (U := (θ.η.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) θ.op (one_mem _)
  refine ⟨S, fun w hw y hy => ?_⟩
  have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
  unfold RC.loc
  rw [dif_neg y0]
  refine hS _ (AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun v => ?_) fun v hv => ?_
  · by_cases e : v = w
    · subst e
      simp only [AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self, Units.val_mk0]
      exact (UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff y0).2 hy
    · simp [AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne e]
  · have e : v ≠ w := fun e => hw (e ▸ hv)
    simp [AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne e]

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]

theorem pow_zmod (n : ℕ) [NeZero n] (x : Multiplicative (ZMod n)) : x ^ n = 1 := by
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

theorem chr_step (hchr : T.Chr) (n : ℕ) (hn : n.Prime) (hn2 : n ≠ 2) {ζ : (OE E')ˣ} (hζ : IsPrimitiveRoot ζ n)
    (Zn : Finset (Pl F)) (B : Finset ℕ) (ψ : ∀ w : Pl F, (Fv w)ˣ →* Multiplicative (ZMod n))
    (hψ : ∀ w ∈ Zn, ∀ y : (Fv w)ˣ, Valued.v ((y : Fv w) - 1) < 1 → ψ w y = 1) :
    ∃ θ : RC F (OE E'), (∀ a, θ.η a ^ n = 1) ∧ (∀ w ∈ Zn, ∀ y : (Fv w)ˣ, θ.loc w y = iota hζ (ψ w y)) ∧
      (∀ w y, Valued.v (y - 1) < 1 → θ.loc w y = 1) ∧
      ∀ w ∉ Zn, ¬ θ.Unr w → (qw w).Prime ∧ qw w ∉ B ∧
        ∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F := by
  haveI : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨t, top, ttriv, tZ, tN⟩ := hchr F n Zn ψ B hn hn2 hψ
  let θ : RC F (OE E') :=
    { η := (iota hζ).comp t
      op := Subgroup.isOpen_mono (fun a (h : a ∈ t.ker) => by
        rw [MonoidHom.mem_ker] at h ⊢
        rw [MonoidHom.comp_apply, h, map_one]) top
      triv := fun a => by rw [MonoidHom.comp_apply, ttriv a, map_one] }
  have hloc : ∀ (w : Pl F) (y : (Fv w)ˣ), θ.loc w y = iota hζ (t (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2) := fun w y => by
    unfold RC.loc
    rw [dif_neg y.ne_zero, Units.mk0_val]
    rfl
  have h2 : ∀ w ∈ Zn, ∀ y : (Fv w)ˣ, θ.loc w y = iota hζ (ψ w y) := fun w hw y => by
    rw [hloc, tZ w hw]
  refine ⟨θ, fun a => ?_, h2, fun w y hy => ?_, fun w hw hr => ?_⟩
  · show (iota hζ (t a)) ^ n = 1
    rw [← map_pow, pow_zmod, map_one]
  · have hv := v_one hy
    have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hv; exact zero_ne_one hv
    by_cases hw : w ∈ Zn
    · have := h2 w hw (Units.mk0 y y0)
      rw [Units.val_mk0] at this
      rw [this, hψ w hw _ (by simpa using hy), map_one]
    · have := hloc w (Units.mk0 y y0)
      rw [Units.val_mk0] at this
      rw [this]
      by_cases h1 : t (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y y0)).2 = 1
      · rw [h1, map_one]
      · obtain ⟨r, -, -, -, -, h5, -⟩ := tN w hw _ h1 (by simpa using hv)
        exact absurd (h5 _ (by simpa using hy)) h1
  · unfold RC.Unr at hr
    push Not at hr
    obtain ⟨y, hv, hne⟩ := hr
    have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hv; exact zero_ne_one hv
    have e := hloc w (Units.mk0 y y0)
    rw [Units.val_mk0] at e
    have h1 : t (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y y0)).2 ≠ 1 := fun h => hne (by rw [e, h, map_one])
    obtain ⟨r, hr, hB, hq, hI, -, -⟩ := tN w hw _ h1 (by simpa using hv)
    rw [hq]
    exact ⟨hr, hB, hI⟩

def zeta (E' : Cf l) (n : ℕ) : (OE E')ˣ := if h : ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ n then h.choose else 1

theorem zeta_prim {n : ℕ} (h : ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ n) : IsPrimitiveRoot (zeta E' n) n := by
  unfold zeta
  rw [dif_pos h]
  exact h.choose_spec

def HasPrimeOrderComponent (χ : ∀ w : Pl F, Fv w → (OE E')ˣ) (w : Pl F) (n : ℕ) : Prop :=
  n.Prime ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧ ∃ y, y ≠ 0 ∧ χ w y ≠ 1

theorem prim_ex {χ : ∀ w : Pl F, Fv w → (OE E')ˣ} {w : Pl F} {n : ℕ} (h : HasPrimeOrderComponent χ w n) :
    ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ n := by
  obtain ⟨hn, hp, -, y, -, hy⟩ := h
  exact ⟨χ w y, prim_of hn (hp y) hy⟩

def discreteLogPartOfOrder (χ : ∀ w : Pl F, Fv w → (OE E')ˣ) (Z : Finset (Pl F)) (nw : Pl F → ℕ) (n : ℕ) (w : Pl F) :
    (Fv w)ˣ →* Multiplicative (ZMod n) :=
  if hw : w ∈ Z ∧ nw w = n ∧ HasPrimeOrderComponent χ w n then
    haveI : NeZero n := ⟨hw.2.2.1.ne_zero⟩
    dlog (zeta_prim (prim_ex hw.2.2)) (homOf (χ w) hw.2.2.2.2.1)
      (fun y => mem_zpowers_of_pow_eq_one (zeta_prim (prim_ex hw.2.2)) (hw.2.2.2.1 y))
  else 1

theorem discreteLogPartOfOrder_spec {χ : ∀ w : Pl F, Fv w → (OE E')ˣ} {Z : Finset (Pl F)} {nw : Pl F → ℕ} {n : ℕ} {w : Pl F}
    (hw : w ∈ Z ∧ nw w = n ∧ HasPrimeOrderComponent χ w n) (h : IsPrimitiveRoot (zeta E' n) n) (y : (Fv w)ˣ) :
    iota h (discreteLogPartOfOrder χ Z nw n w y) = χ w y := by
  unfold discreteLogPartOfOrder
  rw [dif_pos hw]
  exact iota_dlog _ _ _ y

theorem discreteLogPartOfOrder_off {χ : ∀ w : Pl F, Fv w → (OE E')ˣ} {Z : Finset (Pl F)} {nw : Pl F → ℕ} {n : ℕ} {w : Pl F}
    (hw : ¬ (w ∈ Z ∧ nw w = n ∧ HasPrimeOrderComponent χ w n)) : discreteLogPartOfOrder χ Z nw n w = 1 := by
  unfold discreteLogPartOfOrder
  rw [dif_neg hw]

theorem discreteLogPartOfOrder_tame {χ : ∀ w : Pl F, Fv w → (OE E')ˣ} {Z : Finset (Pl F)} {nw : Pl F → ℕ} {n : ℕ} {w : Pl F}
    (h : ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) (y : (Fv w)ˣ) (hy : Valued.v ((y : Fv w) - 1) < 1) :
    discreteLogPartOfOrder χ Z nw n w y = 1 := by
  by_cases hw : w ∈ Z ∧ nw w = n ∧ HasPrimeOrderComponent χ w n
  · have hz := zeta_prim (prim_ex hw.2.2)
    apply iota_inj hz
    rw [discreteLogPartOfOrder_spec hw hz, h _ hy, map_one]
  · rw [discreteLogPartOfOrder_off hw]; rfl

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {l : ℕ} [Fact l.Prime] {E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]

def rcOne (F : Fld) [NumberField F] (A : Type) [CommRing A] : RC F A where
  η := 1
  op := by
    have e : ((1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Aˣ).ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) = Set.univ := by
      ext a; simp [MonoidHom.mem_ker]
    rw [e]; exact isOpen_univ
  triv _ := rfl

theorem places_fin (r : ℕ) (hr : r ≠ 0) : {w : Pl F | (r : 𝓞 F) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(r : 𝓞 F)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hr
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem unr_prod {s : Finset ℕ} {θs : ℕ → RC F (OE E')} {w : Pl F} (h : ∀ n ∈ s, (θs n).Unr w) :
    (rcProd s θs).Unr w := fun y hy => by
  rw [loc_prod]
  exact Finset.prod_eq_one fun n hn => h n hn y hy

def at1 (q : Pl F) {n : ℕ} (f : (Fv q)ˣ →* Multiplicative (ZMod n)) (w : Pl F) : (Fv w)ˣ →* Multiplicative (ZMod n) :=
  if h : w = q then by subst h; exact f else 1

theorem singlePlaceCharacter_self (q : Pl F) {n : ℕ} (f : (Fv q)ˣ →* Multiplicative (ZMod n)) : at1 q f q = f := by
  unfold at1
  rw [dif_pos rfl]

theorem singlePlaceCharacter_of_ne {q w : Pl F} {n : ℕ} (f : (Fv q)ˣ →* Multiplicative (ZMod n)) (h : w ≠ q) : at1 q f w = 1 := by
  unfold at1
  rw [dif_neg h]

def PrimeOrderCharacterProperties (χ : ∀ w : Pl F, Fv w → (OE E')ˣ) (Z Pr : Finset (Pl F)) (B : Finset ℕ) (nw : Pl F → ℕ) (q : Pl F) (n : ℕ)
    (T : RC F (OE E')) : Prop :=
  (∀ a, T.η a ^ n = 1) ∧
  (∀ w ∈ Z, ∀ y : (Fv w)ˣ, T.loc w y = if nw w = n ∧ HasPrimeOrderComponent χ w n then χ w y else 1) ∧
  (∀ w ∈ Pr, ∀ y : (Fv w)ˣ, (w ≠ q ∨ n ≠ 53) → T.loc w y = 1) ∧
  (∀ w y, Valued.v (y - 1) < 1 → T.loc w y = 1) ∧
  ∀ w ∉ Z ∪ Pr, ¬ T.Unr w → (qw w).Prime ∧ qw w ∉ B ∧
    ∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F

theorem exists_primeOrderCharacterProperties (hchr : T.Chr) (n : ℕ) (hn : n.Prime) (hn2 : n ≠ 2) (h : IsPrimitiveRoot (zeta E' n) n)
    (χ : ∀ w : Pl F, Fv w → (OE E')ˣ) (Z Pr : Finset (Pl F)) (B : Finset ℕ) (nw : Pl F → ℕ) (q : Pl F)
    (hdis : ∀ w ∈ Z, w ∉ Pr) (hqP : q ∈ Pr) (htame : ∀ w ∈ Z, ∀ y, Valued.v (y - 1) < 1 → χ w y = 1)
    (g : ∀ w : Pl F, (Fv w)ˣ →* Multiplicative (ZMod n)) (hg1 : ∀ w ∈ Z ∪ Pr, (w ≠ q ∨ n ≠ 53) → g w = 1)
    (hgt : ∀ w ∈ Z ∪ Pr, ∀ y : (Fv w)ˣ, Valued.v ((y : Fv w) - 1) < 1 → g w y = 1) :
    ∃ T : RC F (OE E'), PrimeOrderCharacterProperties χ Z Pr B nw q n T ∧ ∀ y : (Fv q)ˣ, T.loc q y = iota h (g q y) := by
  have hoff : ∀ w, w ∉ Z → discreteLogPartOfOrder χ Z nw n w = 1 := fun w hw => discreteLogPartOfOrder_off fun e => hw e.1
  obtain ⟨T, h1, h2, h3, h4⟩ := chr_step hchr n hn hn2 h (Z ∪ Pr) B (fun w => discreteLogPartOfOrder χ Z nw n w * g w) (fun w hw y hy => by
    have e1 : discreteLogPartOfOrder χ Z nw n w y = 1 := by
      by_cases hz : w ∈ Z
      · exact discreteLogPartOfOrder_tame (htame w hz) y hy
      · rw [hoff w hz]; rfl
    rw [MonoidHom.mul_apply, e1, hgt w hw y hy, one_mul])
  have hqZ : q ∉ Z := fun e => hdis q e hqP
  refine ⟨T, ⟨h1, fun w hw y => ?_, fun w hw y ho => ?_, h3, h4⟩, fun y => ?_⟩
  · have hne : w ≠ q := fun e => hqZ (e ▸ hw)
    rw [h2 w (Finset.mem_union_left _ hw), MonoidHom.mul_apply, hg1 w (Finset.mem_union_left _ hw) (Or.inl hne)]
    by_cases hc : nw w = n ∧ HasPrimeOrderComponent χ w n
    · rw [if_pos hc]
      simpa using discreteLogPartOfOrder_spec ⟨hw, hc.1, hc.2⟩ h y
    · rw [if_neg hc, discreteLogPartOfOrder_off fun e => hc e.2]
      simp
  · have hz : w ∉ Z := fun e => hdis w e hw
    rw [h2 w (Finset.mem_union_right _ hw), MonoidHom.mul_apply, hg1 w (Finset.mem_union_right _ hw) ho, hoff w hz]
    simp
  · rw [h2 q (Finset.mem_union_right _ hqP), MonoidHom.mul_apply, hoff q hqZ]
    simp

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

set_option maxHeartbeats 1600000 in
theorem thetaEx_of_chr_of_splitDeg1_of_primeEx (hchr : T.Chr) (hsd : SplitDeg1) (hpe : PrimeEx) (hl53 : TameCharacterOrder53) : ThetaEx := by
  intro l _ ι E E' F _ _ D ρb c w₀ X Z Av χ hP hZX hZl hZc hχ
  choose! nw hnw using hχ
  let S₀ : Finset (Pl F) := Av ∪ X ∪ Z
  let B : Finset ℕ := ((S₀.image fun w => qw w).biUnion Nat.primeFactors) ∪ {l, 53}
  have hlB : l ∈ B := Finset.mem_union_right _ (by simp)
  have h53B : 53 ∈ B := Finset.mem_union_right _ (by simp)
  have hmB : ∀ {w : Pl F} {p : ℕ}, w ∈ S₀ → p.Prime → (p : 𝓞 F) ∈ w.asIdeal → p ∈ B :=
    fun hw hp h => Finset.mem_union_left _ (mem_B hw hp h)
  have hAv : ∀ {w}, w ∈ Av → w ∈ S₀ := fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hXS : ∀ {w}, w ∈ X → w ∈ S₀ := fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hZS : ∀ {w}, w ∈ Z → w ∈ S₀ := fun h => Finset.mem_union_right _ h
  obtain ⟨r, q, hr, hrB, hr53, hq, hrI⟩ := hpe l E F ρb hP.res B
  have hqr : (r : 𝓞 F) ∈ q.asIdeal := hq ▸ residueCard_mem_asIdeal q
  have hqP : (qw q).Prime := hq ▸ hr
  obtain ⟨χ5, χ5t, u, hu1, hu5⟩ := hl53 F q hqP (hq ▸ hr53)
  let Pr : Finset (Pl F) := (places_fin r hr.ne_zero).toFinset
  have hPr : ∀ w, w ∈ Pr ↔ (r : 𝓞 F) ∈ w.asIdeal := fun w => by simp [Pr]
  have hqPr : q ∈ Pr := (hPr q).2 hqr
  have hrS : ∀ w ∈ S₀, (r : 𝓞 F) ∉ w.asIdeal := fun w hw h => hrB (hmB hw hr h)
  have hZPr : ∀ w ∈ Z, w ∉ Pr := fun w hw h => hrS w (hZS hw) ((hPr w).1 h)
  have h53p : Nat.Prime 53 := by norm_num
  have hl60 : 60 < l := hP.big
  let Ns0 : Finset ℕ := (Z.filter fun w => HasPrimeOrderComponent χ w (nw w)).image nw
  let Ns : Finset ℕ := insert 53 Ns0
  have hz53 : ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ 53 := by
    obtain ⟨ζ, hζ⟩ := hP.ζ
    exact ⟨(hζ.isUnit (by norm_num)).unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using hζ)⟩
  have hNs : ∀ n ∈ Ns, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ ∃ ζ : (OE E')ˣ, IsPrimitiveRoot ζ n := fun n hn => by
    rcases Finset.mem_insert.1 hn with e | hn
    · subst e
      exact ⟨h53p, by norm_num, by omega, hz53⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨hw, hg⟩ := Finset.mem_filter.1 hw
      exact ⟨(hnw w hw).1, (hnw w hw).2.1, (hnw w hw).2.2.1, prim_ex hg⟩
  have htame : ∀ w ∈ Z, ∀ y, Valued.v (y - 1) < 1 → χ w y = 1 := fun w hw => (hnw w hw).2.2.2.2.2
  have hex : ∀ n, ∃ T : RC F (OE E'), n ∈ Ns → PrimeOrderCharacterProperties χ Z Pr B nw q n T ∧
      (n = 53 → ∃ x : (OE E')ˣ, (∀ k : ℕ, x ^ k = 1 → 53 ∣ k) ∧ T.loc q u = x) := fun n => by
    by_cases hn : n ∈ Ns
    · obtain ⟨p1, p2, -, p4⟩ := hNs n hn
      by_cases h53 : n = 53
      · subst h53
        obtain ⟨T, hT, hTq⟩ := exists_primeOrderCharacterProperties hchr 53 p1 p2 (zeta_prim p4) χ Z Pr B nw q hZPr hqPr htame (at1 q χ5)
          (fun w _ ho => singlePlaceCharacter_of_ne χ5 (ho.resolve_right (by simp))) (fun w _ y hy => by
            by_cases e : w = q
            · subst e
              rw [singlePlaceCharacter_self]; exact χ5t y hy
            · rw [singlePlaceCharacter_of_ne χ5 e]; rfl)
        refine ⟨T, fun _ => ⟨hT, fun _ => ⟨iota (zeta_prim p4) (χ5 u), fun k hk => ?_, ?_⟩⟩⟩
        · rw [← map_pow] at hk
          have h1 : χ5 u ^ k = 1 := iota_inj (zeta_prim p4) (by rw [hk, map_one])
          have h2 : orderOf (χ5 u) = 53 := by
            haveI : NeZero 53 := ⟨by norm_num⟩
            rcases h53p.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (pow_zmod 53 (χ5 u))) with e | e
            · exact absurd (orderOf_eq_one_iff.1 e) hu5
            · exact e
          exact h2 ▸ orderOf_dvd_of_pow_eq_one h1
        · rw [hTq, singlePlaceCharacter_self]
      · obtain ⟨T, hT, -⟩ := exists_primeOrderCharacterProperties hchr n p1 p2 (zeta_prim p4) χ Z Pr B nw q hZPr hqPr htame (fun _ => 1)
          (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        exact ⟨T, fun _ => ⟨hT, fun e => absurd e h53⟩⟩
    · exact ⟨rcOne F _, fun e => absurd e hn⟩
  choose Ts hTs using hex
  let θ : RC F (OE E') := rcProd Ns Ts
  have h53N : 53 ∈ Ns := Finset.mem_insert_self _ _
  have hθZ : ∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y := fun w hw y y0 => by
    have e : ∀ n ∈ Ns, (Ts n).loc w y = if nw w = n ∧ HasPrimeOrderComponent χ w n then χ w y else 1 := fun n hn => by
      simpa using (hTs n hn).1.2.1 w hw (Units.mk0 y y0)
    rw [show θ.loc w y = _ from loc_prod Ns Ts w y, Finset.prod_congr rfl e]
    by_cases hG : HasPrimeOrderComponent χ w (nw w)
    · have hm : nw w ∈ Ns := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, hG⟩))
      rw [Finset.prod_eq_single (nw w) (fun b _ hb => if_neg fun h => hb h.1.symm)
        (fun h => absurd hm h), if_pos ⟨rfl, hG⟩]
    · have h1 : χ w y = 1 := by
        by_contra hne
        exact hG ⟨(hnw w hw).1, (hnw w hw).2.2.2.1, (hnw w hw).2.2.2.2.1, y, y0, hne⟩
      rw [h1]
      exact Finset.prod_eq_one fun n _ => by
        split_ifs with hc
        · rfl
        · rfl
  have hθP : ∀ w ∈ Pr, w ≠ q → θ.Unr w := fun w hw hne =>
    unr_prod fun n hn y hy => by
      have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
      simpa using (hTs n hn).1.2.2.1 w hw (Units.mk0 y y0) (Or.inl hne)
  obtain ⟨x, hx, hx'⟩ := (hTs 53 h53N).2 rfl
  have hθq : θ.loc q u = x := by
    rw [show θ.loc q u = _ from loc_prod Ns Ts q u, Finset.prod_eq_single 53 (fun b hb hne => ?_)
      (fun h => absurd h53N h), hx']
    exact (hTs b hb).1.2.2.1 q hqPr u (Or.inr hne)
  have hx1 : x ≠ 1 := fun e => by
    have := hx 1 (by rw [pow_one, e])
    omega
  have hnq : ¬ θ.Unr q := fun h => hx1 (by rw [← hθq]; exact h u hu1)
  have hnew : ∀ w ∉ Z ∪ Pr, ¬ θ.Unr w → (qw w).Prime ∧ qw w ∉ B ∧
      ∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F := fun w hw hn => by
    by_contra hc
    exact hn (unr_prod fun n hm => by
      by_contra hu
      exact hc ((hTs n hm).1.2.2.2.2 w hw hu))
  have hθt : ∀ w y, Valued.v (y - 1) < 1 → θ.loc w y = 1 := fun w y hy => by
    rw [show θ.loc w y = _ from loc_prod Ns Ts w y]
    exact Finset.prod_eq_one fun n hn => (hTs n hn).1.2.2.2.1 w y hy
  obtain ⟨S, hS⟩ := ram_fin θ
  let R0 : Finset (Pl F) := S.filter fun w => ¬ θ.Unr w
  let R : Finset (Pl F) := Z ∪ Z.image (fun w => cP (E := F) w) ∪ R0 ∪ R0.image (fun w => cP (E := F) w)
  have hR0 : ∀ w, ¬ θ.Unr w → w ∈ R0 := fun w h =>
    Finset.mem_filter.2 ⟨by_contra fun e => h (hS w e), h⟩
  have hcc : ∀ w : Pl F, cP (E := F) (cP (E := F) w) = w := fun w => AutomorphyLiftingStatement.cPl_cPl w
  let Gp : Pl F → Prop := fun w => cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l ∧ w ∉ X
  have hGc : ∀ w, Gp w → Gp (cP (E := F) w) := fun w ⟨h1, h2, h3⟩ =>
    ⟨by rw [hcc]; exact h1.symm, fun e => h2 ((natCast_mem_conjugatePlace₃ w l).1 e),
      fun e => h3 (by simpa [hcc] using hP.xc _ e)⟩
  have hGZ : ∀ w ∈ Z, Gp w := fun w hw =>
    ⟨hZc w hw, hZl w hw, fun e => Finset.disjoint_left.1 hZX hw e⟩
  have hlr : (l : 𝓞 F) ∉ q.asIdeal := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hqP).1 (dvd_residueCard Fact.out e)
    exact hrB (by rw [← hq, ← this]; exact hlB)
  have hGq : Gp q := ⟨hsd F q hqP (fun P hm h => (hrI P hm (by rwa [hq] at h)).1), hlr,
    fun e => hrS q (hXS e) hqr⟩
  have hGn : ∀ w, (qw w).Prime → qw w ∉ B → (∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F) →
      Gp w ∧ w ∉ S₀ := fun w h1 h2 h3 => by
    have hS' : w ∉ S₀ := fun e => h2 (hmB e h1 (residueCard_mem_asIdeal w))
    refine ⟨⟨hsd F w h1 h3, fun e => ?_, fun e => hS' (hXS e)⟩, hS'⟩
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) h1).1 (dvd_residueCard Fact.out e)
    exact h2 (this ▸ hlB)
  have hcl : ∀ w ∈ R0, w ∈ Z ∨ w = q ∨ (Gp w ∧ w ∉ S₀ ∧ cP (E := F) w ∉ S₀) := fun w hw => by
    have hn := (Finset.mem_filter.1 hw).2
    by_cases hz : w ∈ Z
    · exact Or.inl hz
    by_cases hp : w ∈ Pr
    · by_cases e : w = q
      · exact Or.inr (Or.inl e)
      · exact absurd (hθP w hp e) hn
    · obtain ⟨h1, h2, h3⟩ := hnew w (by simp [hz, hp]) hn
      obtain ⟨g1, g2⟩ := hGn w h1 h2 h3
      exact Or.inr (Or.inr ⟨g1, g2, fun e => h2 (hmB e h1 ((natCast_mem_conjugatePlace₃ w _).2 (residueCard_mem_asIdeal w)))⟩)
  have hGR : ∀ w ∈ R0, Gp w := fun w hw => by
    rcases hcl w hw with h | h | h
    · exact hGZ w h
    · exact h ▸ hGq
    · exact h.1
  have hRcases : ∀ w ∈ R, w ∈ Z ∨ (∃ z ∈ Z, cP (E := F) z = w) ∨ w ∈ R0 ∨ ∃ z ∈ R0, cP (E := F) z = w := fun w hw => by
    simp only [R, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hcR : ∀ w ∈ R, cP (E := F) w ∈ R := fun w hw => by
    simp only [R, Finset.mem_union, Finset.mem_image]
    rcases hRcases w hw with h | ⟨z, hz, rfl⟩ | h | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨w, h, rfl⟩))
    · rw [hcc]; exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inr ⟨w, h, rfl⟩
    · rw [hcc]; exact Or.inl (Or.inr hz)
  have hqR0 : q ∈ R0 := hR0 q hnq
  have hqR : q ∈ R := by
    simp only [R, Finset.mem_union]
    exact Or.inl (Or.inr hqR0)
  have hqAv : ∀ w, (r : 𝓞 F) ∈ w.asIdeal → w ∉ S₀ := fun w h e => hrS w e h
  refine ⟨θ, R, q, hθZ, fun w hw hA => ?_, hqR, fun e => hqAv q hqr (hAv e), hnq,
    hθP _ ((hPr _).2 ((natCast_mem_conjugatePlace₃ q r).2 hqr)) hGq.1, ⟨?_, hθt, fun w hw => ?_, fun w hw => ?_⟩, ?_⟩
  · rcases hRcases w hw with h | ⟨z, hz, rfl⟩ | h | ⟨z, hz, rfl⟩
    · exact Or.inl h
    · rw [hcc]; exact Or.inr hz
    · rcases hcl w h with h' | h' | h'
      · exact Or.inl h'
      · exact absurd (hAv hA) (hqAv w (h' ▸ hqr))
      · exact absurd (hAv hA) h'.2.1
    · rcases hcl z hz with h' | h' | h'
      · rw [hcc]; exact Or.inr h'
      · subst h'
        exact absurd (hAv hA) (hqAv _ ((natCast_mem_conjugatePlace₃ _ r).2 hqr))
      · exact absurd (hAv hA) h'.2.2
  · refine ⟨∏ n ∈ Ns, n, fun hd => ?_, fun a => ?_⟩
    · obtain ⟨n, hn, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime Fact.out) _).1 hd
      exact (hNs n hn).2.2.1 ((Nat.prime_dvd_prime_iff_eq Fact.out (hNs n hn).1).1 hd).symm
    · show (∏ n ∈ Ns, (Ts n).η) a ^ _ = 1
      rw [MonoidHom.finsetProd_apply, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun n hn => ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun n : ℕ => n) hn
      rw [hk, pow_mul, (hTs n hn).1.1 a, one_pow]
  · by_contra hu
    have := hR0 w hu
    exact hw (by simp only [R, Finset.mem_union]; exact Or.inl (Or.inr this))
  · refine ⟨hcR w hw, ?_⟩
    rcases hRcases w hw with h | ⟨z, hz, rfl⟩ | h | ⟨z, hz, rfl⟩
    · exact hGZ w h
    · exact hGc z (hGZ z hz)
    · exact hGR w h
    · exact hGc z (hGR z hz)
  · refine ⟨r, q, hr, fun e => hrB (e ▸ hlB), fun e => hrB (e ▸ h53B), hq, hqR, fun P hm h => hrI P hm h,
      fun w hw => ⟨fun e => hqAv w hw (hXS e), fun hne => hθP w ((hPr w).2 hw) hne⟩, u, hu1, fun k hk => ?_⟩
    rw [hθq] at hk
    exact hx k hk

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime]

theorem exS (F : Fld) (h : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) : ∃ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F := by
  obtain ⟨c, hc⟩ := DworkFamily.ResidualMatchingAllRanks.exists_conj
  refine ⟨c, ?_, h.cx c hc⟩
  show c ∈ (PolarisedDeformation.kp F).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hx2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c}) := hx.2
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx2 c (Subgroup.subset_closure hc)

theorem epsO_one (E : Cf l) : PolarisedDeformation.integralCyclotomicChar E 1 = 1 := Subtype.ext (GaloisComparison.eps_one l)

theorem isUnit_epsO (E : Cf l) (g : G) : IsUnit (PolarisedDeformation.integralCyclotomicChar E g) := by
  have h : PolarisedDeformation.integralCyclotomicChar E g * PolarisedDeformation.integralCyclotomicChar E g⁻¹ = 1 := by rw [← PolarisedDeformation.df3.integralCyclotomicChar_mul, mul_inv_cancel, epsO_one]
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

def em2 (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] (g : G) : Aˣ :=
  (Units.map (algebraMap (OE E) A).toMonoidHom (isUnit_epsO E g).unit)⁻¹ ^ 2

theorem em2_hom (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] {F : Fld} : IsHom (Gal F) (em2 E A) := by
  intro a _ b _
  have h : (isUnit_epsO E (a * b)).unit = (isUnit_epsO E a).unit * (isUnit_epsO E b).unit :=
    Units.ext (PolarisedDeformation.df3.integralCyclotomicChar_mul a b)
  rw [em2, em2, em2, h, map_mul, mul_inv, mul_pow]

theorem em2_spec (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] : IsInvSqCyclotomic E (em2 E A) := by
  intro g
  let u : Aˣ := Units.map (algebraMap (OE E) A).toMonoidHom (isUnit_epsO E g).unit
  change ((u⁻¹ ^ 2 : Aˣ) : A) * (u : A) ^ 2 = 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem std (hP : PieceHypotheses ι ρb c w₀ X) : Std F c.T :=
  ⟨inferInstance, hP.fd, hP.pc.fin, by have := hP.big; omega⟩

structure GaloisFamilyData (ι : Ql l ≃+* ℂ) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (ρ : Rep 2 c.T.R) (Z Av : Finset (Pl F))
    (χ : ∀ w : Pl F, Fv w → (OE E')ˣ) : Type 1 where
  θ : RC F (OE E')
  R : Finset (Pl F)
  Θ : G → c.T.Rˣ
  J : Type
  r : J → Rep 4 (Ol l)
  σ : J → D.S →+* Ol l
  t : G → c.T.R
  s : G
  e : G → c.T.Rˣ
  pres : ∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y
  av : ∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z
  adm : Adm c X θ R
  gf : GaloisFamily ι c w₀ X θ R Θ r σ t
  blk : Blk (Gal F) c.T t (twistAux₂ Θ ρ) (conjugateTwistBlock s Θ e ρ)
  quo : Quo (Gal F) c.T (fun z : D.S => c.ev (D.s z)) r (fun j => σ j) (twistAux₂ Θ ρ)
  one : ∀ g ∈ Gal F, (∀ j, r j g = 1) → twistAux₂ Θ ρ g = 1
  sk : s ∈ Gal (PolarisedDeformation.kp F)
  sF : s ∉ Gal F

theorem run (hadm : AdmEx) (hgf : GaloisFamilyExists) (hq : QuoOf) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : PieceHypotheses ι ρb c w₀ X) (hco : CoreOut ι ρb c w₀ X ρ Zc) (Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ)
    (hZX : Disjoint Z X) (hZl : ∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) (hZc : ∀ w ∈ Z, cP (E := F) w ≠ w)
    (hχ : ∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧
      (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧ ∀ y, Valued.v (y - 1) < 1 → χ w y = 1)
    (hAv : Zc ⊆ Av) (hYAv : D.Y ⊆ Av) (hZZ : ∀ w ∈ Zc, w ∉ Z ∧ cP (E := F) w ∉ Z) : Nonempty (GaloisFamilyData ι c w₀ X ρ Z Av χ) := by
  obtain ⟨θ, R, q, hθZ, hRAv, hqR, hqAv, hqu, hqu', hadm1, -⟩ :=
    hadm l ι E E' F D ρb c w₀ X Z Av χ hP hZX hZl hZc hχ
  obtain ⟨Θ, J, r, σ, t, hg⟩ := hgf l ι E E' F D ρb c w₀ X θ R hP (hP.lft θ R hadm1)
  obtain ⟨s, hs, hs'⟩ := exS F hP.res.bs.2.2
  have hdis : Disjoint R Zc := by
    rw [Finset.disjoint_left]; intro w hR hZ
    rcases hRAv w hR (hAv hZ) with h | h
    · exact (hZZ w hZ).1 h
    · exact (hZZ w hZ).2 h
  have hb := hco.blk θ R hadm1 hdis ⟨q, hqR, hqu, hqu', Or.inl fun h => hqAv (hYAv h)⟩ Θ J r σ t hg s (em2 E' c.T.R) hs hs'
    (em2_hom E' c.T.R) (em2_spec E' c.T.R)
  obtain ⟨h1, -, h3⟩ := hq l E' F c.T 4 D.S J (fun z => c.ev (D.s z)) t r (fun j => σ j) _ _ (std hP) hg.fam hb
  exact ⟨⟨θ, R, Θ, J, r, σ, t, s, em2 E' c.T.R, hθZ, hRAv, hadm1, hg, hb, h1, fun g hgF hr => (h3 g hgF hr).1, hs, hs'⟩⟩

theorem v_ne {w : Pl F} {y : Fv w} (h : Valued.v y = 1) : y ≠ 0 := by
  rintro rfl; simp at h

theorem eq_one_on_inertia_of_unramified_via_artin {A : Type} [CommRing A] {Θ : G → Aˣ} {η₁ : ∀ w : Pl F, Fv w → Aˣ} (ha : IsArtinGaloisCharacter F Θ η₁)
    {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hη : ∀ y, Valued.v y = 1 → η₁ w y = 1) :
    ∀ g ∈ Ine P ⊓ Gal F, Θ g = 1 := by
  intro g hg
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  have hl : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  rw [ha.2.2 w P g hO hl (v_ne hv)]; exact hη _ hv

theorem eta_one {c : Pc D E'} {θ : RC F (OE E')} {w : Pl F} (h1 : c.ψ.Unr w) (h2 : θ.Unr w) :
    ∀ y, Valued.v y = 1 → c.eta θ w y = 1 := by
  intro y hy; simp [Pc.eta, h1 y hy, h2 y hy]

theorem eq_one_of_twist_eq_one {A : Type} [CommRing A] {n : ℕ} {Θ : G → Aˣ} {ρ : Rep n A} {g : G} (h : twistAux₂ Θ ρ g = 1)
    (hΘ : Θ g = 1) : ρ g = 1 := by
  simpa [twistAux₂, hΘ] using h

theorem ne_w0 (hP : PieceHypotheses ι ρb c w₀ X) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F l) : w ≠ w₀ ∧ w ≠ cP (E := F) w₀ :=
  ⟨fun h => hw (h ▸ hP.w0), fun h => hw (h ▸ UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hP.w0)⟩

theorem unr (hadm : AdmEx) (hgf : GaloisFamilyExists) (hq : QuoOf) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : PieceHypotheses ι ρb c w₀ X) (hco : CoreOut ι ρb c w₀ X ρ Zc) :
    ∀ w ∉ D.Y ∪ X, w ∉ UnitaryTraceFormula.ovP F l → ∀ P, TameTaylorWilesSystems.Ov w P → Unram F P ρ := by
  intro w hw hwl P hO
  obtain ⟨d⟩ := run hadm hgf hq hP hco ∅ (insert w (Zc ∪ D.Y)) (fun _ _ => 1) (by simp) (by simp) (by simp) (by simp)
    (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) (by simp)
  have hwR : w ∉ d.R := fun h => by simpa using d.av w h (Finset.mem_insert_self _ _)
  have hΘ := eq_one_on_inertia_of_unramified_via_artin d.gf.art hO (eta_one (hP.pc.unr w (fun h => hw (by simp [h])) hwl) (d.adm.unr w hwR))
  intro g hg
  refine eq_one_of_twist_eq_one (d.one g hg.2 fun j => ?_) (hΘ g hg)
  obtain ⟨Pi, -, -, hsph, -, -, -, -, hfr⟩ := d.gf.pi j
  have hs := hsph w (by simp only [Finset.mem_union, not_or] at hw ⊢; exact ⟨hw, hwR⟩) (ne_w0 hP hwl).1 (ne_w0 hP hwl).2
  exact (hfr w ⟨P, hO.1, hO.2.symm⟩ hwl hs).1 g hg

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem cov_congr {H : Subgroup G} {ρb : Rep n (kl l)} {S : Rep n (Ol l) → Prop} {A : CompleteNoetherianLocalAlgebra E} {ρ ρ' : Rep n A.R}
    (h : ∀ g ∈ H, ρ g = ρ' g) (hc : Cov H ρb S A ρ) : Cov H ρb S A ρ' := by
  obtain ⟨C, f, σ, h1, h2, h3, h4, h5, h6⟩ := hc
  exact ⟨C, f, σ, h1, h2, h3, fun g hg => (h4 g hg).trans (h g hg), h5, h6⟩

theorem isLift_mono {H H' : Subgroup G} (hle : H' ≤ H) {ρb : Rep n (kl l)} {A : Type} [CommRing A]
    [Algebra (OE E) A] {𝔞 : Ideal A} {ρ : Rep n A} (h : IsLift E H ρb 𝔞 ρ) : IsLift E H' ρb 𝔞 ρ :=
  ⟨fun a ha b hb => h.hom a (hle ha) b (hle hb), fun N => by
    obtain ⟨U, hU, h'⟩ := h.cont N; exact ⟨U, hU, fun g hg hgH => h' g hg (hle hgH)⟩,
    fun g hg => h.red g (hle hg)⟩

theorem isRep_mono {H H' : Subgroup G} (hle : H' ≤ H) {r : Rep n (Ol l)} (h : IsRep H r) : IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono hle⟩

theorem unit_hom_one {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem val_twist_eq_smul₂ {A : Type} [CommRing A] (θ : G → Aˣ) (ρ : Rep n A) (g : G) :
    (twistAux₂ θ ρ g).val = (θ g : A) • (ρ g).val := rfl

theorem isLift_twist {H : Subgroup G} {A : CompleteNoetherianLocalAlgebra E} {ρb : Rep n (kl l)} {ρ : Rep n A.R} {Θ : G → A.Rˣ}
    (ψ : G → (OE E)ˣ) (hl : IsLift E H ρb (maximalIdeal A.R) ρ) (hΘ : IsHom H Θ) (hlc : LcOn H Θ)
    (hψ : ∀ g ∈ H, (Θ g : A.R) = algebraMap _ _ (ψ g : OE E)) :
    IsLift E H (twistAux₂ (fun g => Units.map (rs E).toMonoidHom (ψ g)) ρb) (maximalIdeal A.R) (twistAux₂ Θ ρ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, fun N => ?_, fun g hg i j => ?_⟩
  · rw [Units.val_mul, val_twist_eq_smul₂, val_twist_eq_smul₂, val_twist_eq_smul₂, hΘ a ha b hb, hl.hom a ha b hb, Units.val_mul, Units.val_mul,
      smul_mul_smul_comm]
  · obtain ⟨U, hU, h'⟩ := hl.cont N
    obtain ⟨M, hM, hM'⟩ := hlc
    refine ⟨U ∩ Gal M, Filter.inter_mem hU (LocalLiftingRing.Gal_nhds M hM), fun g hg hgH i j => ?_⟩
    have h1 : Θ g = 1 := by
      have := hM' 1 H.one_mem g hgH hg.2
      rw [one_mul, unit_hom_one hΘ] at this; exact this
    rw [val_twist_eq_smul₂, h1, Units.val_one, one_smul]; exact h' g hg.1 hgH i j
  · obtain ⟨o, ho, hrs⟩ := hl.red g hg i j
    refine ⟨ψ g * o, ?_, ?_⟩
    · rw [val_twist_eq_smul₂, Matrix.smul_apply, smul_eq_mul, hψ g hg, map_mul, ← mul_sub]
      exact Ideal.mul_mem_left _ _ ho
    · rw [map_mul, hrs, val_twist_eq_smul₂, Matrix.smul_apply, smul_eq_mul]; rfl

theorem quo_empty {H H' : Subgroup G} (hle : H' ≤ H) {T : CompleteNoetherianLocalAlgebra E} {a : ℕ} {X J : Type} {x : X → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} {ρ : Rep a T.R} (hq : Quo H T x r val ρ) :
    Quo H' T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ := by
  intro B _ u v hc y hy hj
  have e1 : ∀ (f : X → Ol l) (Q : MvPolynomial Empty (Ol l)),
      MvPolynomial.eval f (MvPolynomial.rename Empty.elim Q) = MvPolynomial.eval Empty.elim Q := fun f Q => by
    rw [MvPolynomial.eval_rename]
    have : (f ∘ Empty.elim : Empty → Ol l) = Empty.elim := funext fun e => e.elim
    rw [this]
  have e2 : ∀ Q : MvPolynomial Empty (Ol l), MvPolynomial.eval₂ u (fun b => v (x b)) (MvPolynomial.rename Empty.elim Q) =
      MvPolynomial.eval₂ u (fun b => v ((Empty.elim : Empty → T.R) b)) Q := fun Q => by
    rw [MvPolynomial.eval₂_rename]
    have : ((fun b => v (x b)) ∘ Empty.elim : Empty → B) = fun b => v ((Empty.elim : Empty → T.R) b) :=
      funext fun e => e.elim
    rw [this]
  have key := hq B u v hc (Finsupp.mapRange (MvPolynomial.rename Empty.elim) (map_zero _) y)
    (fun g hg => hle (hy g (Finsupp.support_mapRange hg))) (fun j => by
      rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
      simpa only [e1] using hj j)
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)] at key
  simpa only [e2] using key

theorem box_of_boxW {F : Fld} [NumberField F] [IsCMField F] {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {r : Rep 4 (Ol l)}
    (h : Crystallinity.IsCrystallineInWeightRange (n := 3) ι (0 : (F →+* ℂ) → Fin 4 → ℤ) P r) : TameTaylorWilesSystems.Box 4 3 F P r := by
  obtain ⟨hc, M, hd, hb⟩ := h
  exact ⟨hc, M, hd, fun j hj a ha => by have := hb j hj a ha; simp at this; omega⟩

theorem racsdc_of {F : Fld} [NumberField F] [IsCMField F] {Pi : Cusp F (Fin 4)} (h : UnitaryTraceFormula.Coh 0 Pi) : Pi.IsRegularAlgebraicConjSelfDual :=
  ⟨⟨0, h.2.2⟩, h.2.1⟩

theorem mem_placesOver_of_liesOver {F : Fld} [NumberField F] {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hl : (l : Zb) ∈ P) :
    w ∈ UnitaryTraceFormula.ovP F l := by
  show (l : 𝓞 F) ∈ w.asIdeal
  rw [← hO.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hl

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

def FLw (C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (P : Ideal Zb)
  (ρb ρb' : Rep 2 (kl l)) (ρ : Rep 2 T.R) (ψ : G → (OE E)ˣ) (ψ₁ : Rep 1 (Ol l)), C < l → Std k T → At l k P →
  Dec P ≤ Gal k → IsRep (loc k P) ψ₁ → (∀ g, (gen ψ₁ g).val 0 0 = ((ψ g : OE E) : Ql l)) → TameTaylorWilesSystems.Box 1 2 k P ψ₁ →
  IsLift E (loc k P) ρb (maximalIdeal T.R) ρ → (∀ g, (ρb' g).val = rs E (ψ g) • (ρb g).val) →
  (∃ s ∈ Lifts (loc k P) ρb, TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {0, 1}) →
  Cov (loc k P) ρb' (TameTaylorWilesSystems.Box 2 3 k P) T (twistAux₂ (fun g => Units.map (algebraMap (OE E) T.R).toMonoidHom (ψ g)) ρ) →
  Cov (loc k P) ρb (fun s => TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.D.dR 2 l k P s fun _ => {0, 1}) T ρ

theorem lc_mono {H H' : Subgroup G} (hle : H' ≤ H) {A : Type} {f : G → A} (h : LcOn H f) : LcOn H' f := by
  obtain ⟨N, hN, h'⟩ := h
  exact ⟨N, hN, fun g hg u hu => h' g (hle hg) u (hle hu)⟩

theorem fl (hadm : AdmEx) (hgf : GaloisFamilyExists) (hq : QuoOf) (hflt : FLt) (hpsi : LocalTwistIsCrystalline) (hcrw : Crystallinity.CrW) {C : ℕ} (hC : FLw C)
    {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)} (hL : PolarisedDeformation.Lrg C l F) (hP : PieceHypotheses ι ρb c w₀ X)
    (hco : CoreOut ι ρb c w₀ X ρ Zc) (hXB : Disjoint X D.B) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (∀ w, TameTaylorWilesSystems.Ov w P → w ≠ w₀ ∧ w ≠ cP (E := F) w₀) →
      Cov (loc F P) ρb (fun s => TameTaylorWilesSystems.Box 2 1 F P s ∧ PadicHodge.D.dR 2 l F P s fun _ => {0, 1}) c.T ρ := by
  intro P hPm hlP hw
  obtain ⟨w, hO⟩ : ∃ w : Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hPm⟩
  have hwl := mem_placesOver_of_liesOver (l := l) hO hlP
  obtain ⟨hw0, hw0'⟩ := hw w hO
  obtain ⟨d⟩ := run hadm hgf hq hP hco ∅ (Zc ∪ D.Y) (fun _ _ => 1) (by simp) (by simp) (by simp) (by simp)
    Finset.subset_union_left Finset.subset_union_right (by simp)
  have hok := hP.ok
  have hwX : w ∉ X := fun h => Finset.disjoint_left.1 hXB h (hok.sub.2.2 hwl)
  have hwY : w ∉ D.Y := fun h => (hok.cj.2 w h).2.2 hwl
  have hwR : w ∉ d.R := fun h => (d.adm.cj w h).2.2.1 hwl
  have hwall : w ∉ D.Y ∪ X ∪ d.R := by simp [hwY, hwX, hwR]
  have hdec : Dec P ≤ Gal F := hL.2 P hPm hlP
  have hat : At l F P := ⟨inferInstance, hPm, hlP⟩
  have hstd := std hP
  have hle : loc F P ≤ Gal F := inf_le_right
  have hbox : ∀ j, IsRep (loc F P) (d.r j) ∧ TameTaylorWilesSystems.Box 4 3 F P (d.r j) := fun j => by
    obtain ⟨Pi, hcoh, -, hsph, -, -, hss, -, hfr⟩ := d.gf.pi j
    refine ⟨isRep_mono hle (d.gf.fam.rep j), ?_⟩
    have hcof : ∀ᶠ v in Filter.cofinite, ∀ o : UnitarySimilitudeShimura.Over F v,
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P (d.r j) (UnitaryTraceFormula.NormalizedHeckePolynomial (3 + 1) v (AutomorphicTensorProduct.sat (Pi.loc v))) := by
      rw [Filter.eventually_cofinite]
      refine Set.Finite.subset ((UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := F) (p := l)).union
        (Finset.finite_toSet (D.Y ∪ X ∪ d.R ∪ {w₀, cP (E := F) w₀}))) ?_
      intro v hv
      by_contra hcon
      apply hv
      intro o
      simp only [Set.mem_union, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hcon
      obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5, h6⟩ := hcon
      exact hfr v o h1 (hsph v (by simp [h2, h3, h4]) h5 h6)
    exact box_of_boxW (hcrw F l ι 3 Pi 0 (d.r j) (by norm_num) (racsdc_of hcoh) hcoh.2.2 (d.gf.fam.rep j) hss
      (residually_multiplicity_free_of_blocks hstd d.gf.fam d.blk j) hcof w ⟨P, hPm, hO.2.symm⟩ hwl (hsph w hwall hw0 hw0'))
  obtain ⟨k, hk2, hk⟩ := hP.pc.ell w hwl hw0 hw0'
  obtain ⟨ψ, ψ₁, hψr, hψg, hψb, hΘ⟩ := hpsi l E' F c.T c.ψ d.θ d.Θ w P k hP.fd hP.pc.fin hO hlP hdec hk2
    (d.adm.unr w hwR) hP.pc.val hk d.gf.art
  have hlift : IsLift E' (loc F P) ρb (maximalIdeal c.T.R) ρ := isLift_mono hle hco.lift
  have hlt := isLift_twist ψ hlift (fun a ha b hb => d.gf.art.1 a (hle ha) b (hle hb)) (lc_mono hle d.gf.art.2.1) hΘ
  have := d.gf.fam.fin
  have hcov := hflt l E' F c.T 4 2 3 d.J d.r P _ (twistAux₂ d.Θ ρ) hstd (by have := hP.big; omega) hat hdec hbox hlt
    (quo_empty hle d.quo)
  refine hC l E' F c.T P ρb _ ρ ψ ψ₁ (hL.1) hstd hat hdec hψr hψg hψb hlift (fun g => rfl) (hP.res.fl P hPm hlP)
    (cov_congr (fun g hg => Units.ext ?_) hcov)
  rw [val_twist_eq_smul₂, val_twist_eq_smul₂, hΘ g hg]; rfl

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F]

theorem loc_nz {A : Type} [CommRing A] (η : RC F A) (w : Pl F) {y : Fv w} (h : y ≠ 0) :
    η.loc w y = η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y h)).2 := dif_neg h

theorem loc_mul {A : Type} [CommRing A] (η : RC F A) (w : Pl F) {y z : Fv w} (hy : y ≠ 0) (hz : z ≠ 0) :
    η.loc w (y * z) = η.loc w y * η.loc w z := by
  rw [loc_nz η w (mul_ne_zero hy hz), loc_nz η w hy, loc_nz η w hz, ← map_mul]
  have : Units.mk0 (y * z) (mul_ne_zero hy hz) = Units.mk0 y hy * Units.mk0 z hz := Units.ext rfl
  rw [this, AutomorphicRepresentationsGL.localIdeleInclusion_mul]; rfl

theorem loc_one {A : Type} [CommRing A] (η : RC F A) (w : Pl F) : η.loc w 1 = 1 := by
  have h := loc_mul η w (one_ne_zero (α := Fv w)) one_ne_zero
  rw [mul_one] at h
  exact left_eq_mul.1 h

theorem v_unit {w : Pl F} {y : Fv w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have h1 : Valued.v (1 : Fv w) = 1 := map_one _
  have e : y = 1 + (y - 1) := by ring
  rw [e]
  exact (Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h)).trans h1

theorem v_ne' {w : Pl F} {y : Fv w} (h : Valued.v y = 1) : y ≠ 0 := by
  rintro rfl; simp at h

theorem tame_loc {θ : RC F (OE E')} {w : Pl F} (ht : ∀ y, Valued.v (y - 1) < 1 → θ.loc w y = 1) :
    TameTaylorWilesSystems.IsTameChar w (fun y => (((θ.loc w y : (OE E')ˣ) : OE E') : Ql l)) :=
  ⟨by simp [loc_one], fun x y hx hy => by simp [loc_mul θ w (v_ne' hx) (v_ne' hy)],
    fun x hx => by simp [ht x hx]⟩

theorem tame_map {A B : Type} [CommRing A] [CommRing B] {w : Pl F} {f : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w f) (σ : A →+* B) :
    TameTaylorWilesSystems.IsTameChar w (fun y => σ (f y)) :=
  ⟨by simp [h.1], fun x y hx hy => by simp [h.2.1 x y hx hy], fun x hx => by simp [h.2.2 x hx]⟩

theorem tame_mul {A : Type} [CommRing A] {w : Pl F} {f g : Fv w → A} (hf : TameTaylorWilesSystems.IsTameChar w f) (hg : TameTaylorWilesSystems.IsTameChar w g) :
    TameTaylorWilesSystems.IsTameChar w (fun y => f y * g y) :=
  ⟨by simp [hf.1, hg.1], fun x y hx hy => by dsimp only; rw [hf.2.1 x y hx hy, hg.2.1 x y hx hy]; ring,
    fun x hx => by simp [hf.2.2 x hx, hg.2.2 x hx]⟩

theorem tame_inv {A : Type} [Field A] {w : Pl F} {f : Fv w → A} (hf : TameTaylorWilesSystems.IsTameChar w f) :
    TameTaylorWilesSystems.IsTameChar w (fun y => (f y)⁻¹) :=
  ⟨by simp [hf.1], fun x y hx hy => by dsimp only; rw [hf.2.1 x y hx hy, mul_inv],
    fun x hx => by simp [hf.2.2 x hx]⟩

theorem tame_comp {A : Type} [CommRing A] {w w' : Pl F} {f : Fv w' → A} (hf : TameTaylorWilesSystems.IsTameChar w' f) (κ : Fv w ≃+* Fv w')
    (hκ : ∀ z, Valued.v (κ z) = Valued.v z) : TameTaylorWilesSystems.IsTameChar w (fun y => f (κ y)) :=
  ⟨by simp [hf.1], fun x y hx hy => by
      dsimp only; rw [map_mul, hf.2.1 _ _ (by rw [hκ, hx]) (by rw [hκ, hy])],
    fun x hx => hf.2.2 _ (by rw [← map_one κ, ← map_sub, hκ]; exact hx)⟩

theorem hk0 {v : Pl F} {a : ℕ} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ (TameTaylorWilesSystems.Gv v a) Y) {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar v (χ j)) {y : Y}
    (hy : y ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (TameTaylorWilesSystems.chB v (fun i => i.val) χ)) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (TameTaylorWilesSystems.chB v (fun i => i.val) χ) 1 y = y := by
  have hI := TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx F v a (fun i => i.val) (fun i => i.val) 1
  have hc := hI.2.2 ℂ a χ hχ
  have hψ : TameTaylorWilesSystems.IwahoriCharacters.ChI (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) (TameTaylorWilesSystems.chB v (fun i => i.val) χ) := ⟨hc.1, hc.2.1⟩
  have hX : TameTaylorWilesSystems.IwahoriCharacters.Reps (TameTaylorWilesSystems.IwahoriSubgroup₃ v a) 1 {1} := ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact (TameTaylorWilesSystems.IwahoriSubgroup₃ v a).one_mem,
    fun u hu => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using hu⟩,
      fun y hy => Finset.mem_singleton.1 hy.1⟩⟩
  rw [TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps ρ hψ (fun u _ _ => by simp) hX hy]
  simp [hc.1]

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
