import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
section
example : TotallyRealFunctoriality.V4 := TotallyRealFunctoriality.v4
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
namespace ImaginaryQuadraticFields
open TotallyRealFunctoriality.V4

theorem gal_anti {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun g hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem splitImaginaryQuadraticExists_of_primes (hC : Cmp) : SplitImaginaryQuadraticExists₂ := by
  intro N _ R
  obtain ⟨A, hA0, hA⟩ := exists_A N
  have hT0 : 0 < A * ∏ v ∈ R, Ideal.absNorm v.asIdeal :=
    Nat.mul_pos hA0 (Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  obtain ⟨T, hT⟩ : ∃ T, T = A * ∏ v ∈ R, Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
  rw [← hT] at hT0
  have hTB : ∀ v ∈ R, (T : 𝓞 Q0) ∈ v.asIdeal := fun v hv => by
    obtain ⟨c, hc⟩ : Ideal.absNorm v.asIdeal ∣ T := hT ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hv) _
    rw [hc]; push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  obtain ⟨q, t, -, pq, e, d, z, -⟩ := ex_q T 0 hT0
  obtain ⟨X, hX⟩ := exists_root t
  obtain ⟨P, hP, a⟩ := ex_P pq
  haveI := hP
  have b : (T : Zb) ∉ P := fun h => q_notMem e d h a
  obtain ⟨g, i, n⟩ := exists_mem_Ine_not_mem_Gal_Qf hX e pq a
  have gN : g ∈ Gal N := hA P hP (fun h => b (nat_dvd_mem ⟨_, hT⟩ h)) i
  have f₁ : g ∈ Gal Q0 := gal_anti (rationals_le N) gN
  obtain ⟨E, hE⟩ : ∃ E : Fld, E = Q0 ⊔ RootQuadraticField X := ⟨_, rfl⟩
  have fE : FiniteDimensional ℚ E := hE ▸ inferInstance
  have nE := nf E
  have lE : Q0 ≤ E := rationals_le E
  have GE : Gal E = Gal Q0 ⊓ Gal (RootQuadraticField X) := by rw [hE, Gal_sup]
  have i1 : (Gal E).relIndex (Gal Q0) = 2 := by
    rw [GE, Subgroup.inf_relIndex_left]; exact relIndex_gal_rootQuadraticField_eq_two hX f₁ n
  obtain ⟨s, σ, χ, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) lE i1
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have GE₁ : Gal E ≤ Gal (RootQuadraticField X) := by rw [GE]; exact inf_le_right
  have tr : IsTotallyReal Q0 := IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
  have gE : Good E := hE ▸ (good_F Q0 (Or.inl tr)).sup (good_Q hX z)
  have cE : IsCMField E := cm_of_good E gE hc fun m => complexConj_notMem_gal_rootQuadraticField hc hX z (GE₁ m)
  refine ⟨E, nE, s, σ, χ, cE, C, fun r hr => (triv_iff C r).2 (spl_of C.le GE.ge hX d r (hTB r hr)), fun K _ hK => ?_⟩
  have gK : g ∈ Gal K := gal_anti hK gN
  have nEK : ¬ E ≤ K := fun h => n (GE₁ (gal_anti h gK))
  refine ⟨nEK, placeUnderMaximalIdeal₃ K P, ?_, ?_⟩
  · have e1 : und (rationals_le K) (placeUnderMaximalIdeal₃ K P) = placeUnderMaximalIdeal₃ Q0 P := CMBaseChange.und_eq_of_under_eq (rationals_le K) P _ _ rfl rfl
    rw [e1]
    exact fun h => b ((nat_mem_under Q0 P T).1 (hTB _ h))
  · have fK : FiniteDimensional ℚ (K ⊔ E : Fld) := inferInstance
    have nK := nf (K ⊔ E : Fld)
    rcases hC Q0 E 2 s σ χ C Nat.prime_two K (K ⊔ E) (rationals_le K) rfl with h | ⟨t', τ, -, D⟩
    · exact absurd h nEK
    · exact not_unr D ((gal_anti le_sup_right).trans GE₁) i gK n
end ImaginaryQuadraticFields
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
namespace ImaginaryQuadraticFields
open TotallyRealFunctoriality.V4 (ex_P two_notMem)

theorem gal_q0 (g : G) : g ∈ Gal Q0 := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem ex_ord {n : ℕ} (n0 : 0 < n) : ∃ z : ℂˣ, orderOf z = n := by
  have hp := Complex.isPrimitiveRoot_exp n n0.ne'
  refine ⟨Units.mk0 _ (hp.ne_zero n0.ne'), ?_⟩
  rw [← orderOf_units]; exact hp.eq_orderOf.symm

theorem ex_other (r : AutomorphicTensorProduct.Pl Q0) : ∃ u : AutomorphicTensorProduct.Pl Q0, u ≠ r := by
  obtain ⟨P₂, h₂, a₂⟩ := ex_P Nat.prime_two
  obtain ⟨P₃, h₃, a₃⟩ := ex_P Nat.prime_three
  haveI := h₂
  haveI := h₃
  by_contra! H
  have e : placeUnderMaximalIdeal₃ Q0 P₃ = placeUnderMaximalIdeal₃ Q0 P₂ := (H _).trans (H _).symm
  have m : ((2 : ℕ) : 𝓞 Q0) ∈ (placeUnderMaximalIdeal₃ Q0 P₃).asIdeal := e ▸ (nat_mem_under Q0 P₂ 2).2 a₂
  exact two_notMem Nat.prime_two Nat.prime_three (by norm_num) ((nat_mem_under Q0 P₃ 2).1 m) a₃

theorem tr_of {X : Fld} [NumberField X] (χ : Gal Q0 →* ℂˣ) (hR : RealTrivial χ) (hX : ∀ g : Gal Q0, (g : G) ∈ Gal X ↔ χ g = 1) :
    IsTotallyReal X := ⟨fun v => by
  obtain ⟨ψ, hψ⟩ := CharactersWithLocalConditions.exists_ext X v.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj ψ
  have cX : c ∈ Gal X := (hX ⟨c, gal_q0 c⟩).2 (hR ψ ⟨c, gal_q0 c⟩ hc)
  refine InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))
  show (starRingEnd ℂ) (v.embedding x) = v.embedding x
  rw [← hψ, ← hc, mem_Gal.1 cX x x.2]⟩

theorem chi_ex (hG : GaloisCharactersWithGivenValues) (hT : TwF) {d : ℕ} (hd : d.Prime) (a : ℕ) (r : AutomorphicTensorProduct.Pl Q0) :
    ∃ (X : Fld) (_ : NumberField X) (χ : Gal Q0 →* ℂˣ) (c : ℕ) (z : ℂˣ), SolStep Q0 X ∧ IsTotallyReal X ∧ orderOf z = d ^ (a + 1) ∧
      (∀ g : Gal Q0, (g : G) ∈ Gal X ↔ χ g = 1) ∧ (∀ g, χ g ^ d ^ c = 1) ∧
      ∀ P hP, (PolarisedDeformation.pt Q0 P hP).v = r → ∀ g : Gal Q0, (g : G) ∈ WW Q0 P → χ g = z ^ (-deg Q0 P g) := by
  obtain ⟨z, hz⟩ := ex_ord (pow_pos hd.pos (a + 1))
  obtain ⟨u, hu⟩ := ex_other r
  have zf : IsOfFinOrder z := orderOf_pos_iff.1 (hz ▸ pow_pos hd.pos _)
  obtain ⟨χ₀, ⟨N, fN, hN⟩, hR, hv, -⟩ := hG Q0 {r} (fun _ => z) u 1 (fun _ _ => zf) (by simpa using hu) one_pos (one_dvd _)
  obtain ⟨R, R0, hRn⟩ := AutomorphicRepresentationsGL.finOrd fN hN
  obtain ⟨c, R', hnd, hRe⟩ := Nat.exists_eq_pow_mul_and_not_dvd R0.ne' d hd.ne_one
  have cop : Nat.Coprime R' (d ^ (a + 1)) := ((Nat.Prime.coprime_iff_not_dvd hd).2 hnd).symm.pow_right _
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop (Nat.one_lt_pow (by omega) hd.one_lt)
  have zm : z ^ (R' * t) = z := by
    rw [← Nat.div_add_mod (R' * t) (d ^ (a + 1)), ht, pow_add, pow_mul, ← hz, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
  obtain ⟨χ, hχ⟩ : ∃ χ : Gal Q0 →* ℂˣ, ∀ g, χ g = χ₀ g ^ (R' * t) := ⟨χ₀ ^ (R' * t), fun g => rfl⟩
  have hF : HasFiniteLevel₅ χ := ⟨N, fN, fun g hg => by rw [hχ, hN g hg, one_pow]⟩
  have hR' : RealTrivial χ := fun φ c' h => by rw [hχ, hR φ c' h, one_pow]
  obtain ⟨X, hS, hX⟩ := hT.2.2.2.2.1 Q0 χ hF
  have nX : NumberField X := { to_finiteDimensional := hS.2.1 }
  refine ⟨X, nX, χ, c, z, hS, tr_of χ hR' hX, hz, hX, fun g => ?_, fun P hP e g hg => ?_⟩
  · rw [hχ, ← pow_mul, show R' * t * d ^ c = R * t by rw [hRe]; ring, pow_mul, hRn, one_pow]
  · rw [hχ, hv P hP (by simpa using e) g hg, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zm]

theorem dec_pow {k L : Fld} [NumberField k] [FiniteDimensional ℚ L] (h : k ≤ L) {P : Ideal Zb} [P.IsMaximal] (φ : Gal k)
    (hφ : IsFrob k P φ) (hI : Ine P ⊓ Gal k ≤ Gal L) (g : Gal k) (hD : (g : G) ∈ Dec P) :
    ∃ j : ℕ, ∀ (A : Type) [Group A] (θ : Gal k →* A), (∀ t : Gal k, (t : G) ∈ Gal L → θ t = 1) → θ g = θ φ ^ j := by
  obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc L h hφ g.2 hD
  refine ⟨j, fun A _ θ hθ => ?_⟩
  have e' : g = φ ^ j * ⟨i, hi.2⟩ * ⟨n, Gal_anti h hn⟩ := Subtype.ext e
  rw [e', map_mul, map_mul, hθ ⟨i, hi.2⟩ (hI hi), hθ ⟨n, Gal_anti h hn⟩ hn, mul_one, mul_one, map_pow]

section
variable {k K X L : Fld} [NumberField k] [FiniteDimensional ℚ L]

theorem loc_good {A B : Type} [Group A] [Group B] (h : k ≤ L) (hL : Gal L = Gal K ⊓ Gal X) (ξ : Gal k →* A) (ch : Gal k →* B)
    (hξ : ∀ g, ξ g = 1 ↔ (g : G) ∈ Gal K) (hc : ∀ g, ch g = 1 ↔ (g : G) ∈ Gal X) {P : Ideal Zb} [P.IsMaximal] (φ : Gal k)
    (hφ : IsFrob k P φ) (hI : Ine P ⊓ Gal k ≤ Gal L) {d : ℕ} (oe : orderOf (ξ φ) = d) (oa : orderOf (ch φ) = d) (g : Gal k)
    (hD : (g : G) ∈ Dec P) : ξ g = 1 ↔ ch g = 1 := by
  obtain ⟨j, hj⟩ := dec_pow h φ hφ hI g hD
  have e1 := hj A ξ fun t ht => (hξ t).2 (by rw [hL] at ht; exact ht.1)
  have e2 := hj B ch fun t ht => (hc t).2 (by rw [hL] at ht; exact ht.2)
  rw [e1, e2, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, oe, oa]

theorem cof_good (h : k ≤ L) {P : Ideal Zb} [P.IsMaximal] (φ : Gal k) (hφ : IsFrob k P φ) (hI : Ine P ⊓ Gal k ≤ Gal L)
    {F D : ℕ} (hF : ((φ : G) ^ F) ∈ Gal L) (hD : ((φ : G) ^ D) ∈ Gal L) (cop : Nat.Coprime F D) (hk : GalOver k L) :
    Dec P ⊓ Gal k ≤ Gal L := by
  have hφL : (φ : G) ∈ Gal L := by
    have e := Nat.gcd_eq_gcd_ab F D
    rw [cop, Nat.cast_one] at e
    have : (φ : G) = ((φ : G) ^ F) ^ (Nat.gcdA F D) * ((φ : G) ^ D) ^ (Nat.gcdB F D) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e, zpow_one]
    rw [this]
    exact mul_mem (zpow_mem hF _) (zpow_mem hD _)
  intro g ⟨gD, gk⟩
  obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc L h hφ gk gD
  rw [e]
  exact mul_mem (mul_mem (pow_mem hφL _) (hI hi)) hn
end

theorem gal_ker {k L : Fld} {A : Type} [Group A] (h : k ≤ L) (ξ : Gal k →* A) (hξ : ∀ g, ξ g = 1 ↔ (g : G) ∈ Gal L) : GalOver k L :=
  ⟨h, fun g hg t ht => by
    have e := (hξ ⟨t, Gal_anti h ht⟩).2 ht
    have := (hξ (⟨g, hg⟩ * ⟨t, Gal_anti h ht⟩ * ⟨g, hg⟩⁻¹)).1 (by rw [map_mul, map_mul, e, mul_one, map_inv, mul_inv_cancel])
    exact this⟩

theorem residueCard_eq_pow_inertiaDeg {E E' : Fld} [NumberField E] [NumberField E'] (h : E ≤ E') (P : Ideal Zb) [P.IsMaximal] (v : AutomorphicTensorProduct.Pl E) (w : AutomorphicTensorProduct.Pl E')
    (hv : P.under (𝓞 E) = v.asIdeal) (hw : P.under (𝓞 E') = w.asIdeal) : GaloisComparison.qq E' P = GaloisComparison.qq E P ^ fd h w := by
  obtain ⟨f, f0, e⟩ := exists_residueCard_eq_pow₃ h P
  have e1 : und h w = v := CMBaseChange.und_eq_of_under_eq h P v w hv hw
  have a1 : Ideal.absNorm v.asIdeal = GaloisComparison.qq E P := by rw [AutomorphicTensorProduct.absNorm_eq_card, ← hv]; rfl
  have a2 : Ideal.absNorm w.asIdeal = GaloisComparison.qq E' P := by rw [AutomorphicTensorProduct.absNorm_eq_card, ← hw]; rfl
  have q1 : 1 < GaloisComparison.qq E P := ClassFieldsTheory.LT.two_le (PolarisedDeformation.pt E P inferInstance)
  rw [fd, e1, a1, a2, e, Nat.log_pow q1]
end ImaginaryQuadraticFields
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
namespace ImaginaryQuadraticFields

theorem mz {d : ℕ} (y : Multiplicative (ZMod d)) : y ^ d = 1 := by
  have : y ^ d = Multiplicative.ofAdd (d • y.toAdd) := rfl
  rw [this, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

theorem ord_d {d a f' : ℕ} (hd : d.Prime) (hn : ¬ d ∣ f') {z : ℂˣ} (oz : orderOf z = d ^ (a + 1)) {t : ℂˣ}
    (ht : t = z ^ (-(((d ^ a * f' : ℕ) : ℤ) * 1))) : orderOf t = d := by
  have f0 : d ^ a * f' ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hd.ne_zero) fun e => hn (e ▸ dvd_zero d)
  have g : Nat.gcd (d ^ (a + 1)) (d ^ a * f') = d ^ a := by
    rw [pow_succ, Nat.gcd_mul_left, ((Nat.Prime.coprime_iff_not_dvd hd).2 hn), mul_one]
  rw [ht, mul_one, zpow_neg, zpow_natCast, orderOf_inv, orderOf_pow' _ f0, oz, g, pow_succ]
  exact Nat.mul_div_cancel_left _ (pow_pos hd.pos a)

theorem aux2 (hG : GaloisCharactersWithGivenValues) (hT : TwF) : AuxiliaryFieldAtInertPlace := by
  intro k K _ _ d s σ η C hd w hU hS
  haveI : Fact d.Prime := ⟨hd⟩
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have gK : GalOver k K := gal_ker C.le ξ hξ
  obtain ⟨P, hP, hw⟩ : ∃ (P : Ideal Zb) (hP : P.IsMaximal), P.under (𝓞 K) = w.asIdeal := ⟨(ptV K w).P, (ptV K w).max, (ptV K w).ov⟩
  haveI := hP
  have hv : P.under (𝓞 k) = (und C.le w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hw
  have hr : P.under (𝓞 Q0) = (und (rationals_le K) w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hw
  obtain ⟨f, f0, ef⟩ := exists_residueCard_eq_pow₃ (rationals_le k) P
  obtain ⟨a, f', hnd, hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd f0.ne' d hd.ne_one
  obtain ⟨X, nX, χ, c, z, hS', trX, oz, hX, hc, hχ⟩ := chi_ex hG hT hd a (und (rationals_le K) w)
  obtain ⟨K', eK⟩ : ∃ K' : Fld, K' = K ⊔ X := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : Fld, M = k ⊔ X := ⟨_, rfl⟩
  have fK : FiniteDimensional ℚ K' := eK ▸ inferInstance
  have fM : FiniteDimensional ℚ M := eM ▸ inferInstance
  have nK := nf K'
  have nM := nf M
  have a' : K ≤ K' := eK ▸ le_sup_left
  have b' : M ≤ K' := by rw [eK, eM]; exact sup_le_sup_right C.le _
  have hkK : k ≤ K' := C.le.trans a'
  have GK : Gal K' = Gal K ⊓ Gal X := by rw [eK, Gal_sup]
  have GM : Gal M = Gal k ⊓ Gal X := by rw [eM, Gal_sup]
  obtain ⟨n, tw⟩ : ∃ n, PrimeCyclicTowerLe n K K' := by
    have h1 := (hT.2.2.2.1 Q0 X K inferInstance (rationals_le K) hS').1
    rw [sup_comm, ← eK] at h1
    exact hT.2.1 K K' inferInstance h1
  obtain ⟨ch, hcv⟩ : ∃ ch : Gal k →* ℂˣ, ∀ g : Gal k, ch g = χ ⟨g, gal_q0 _⟩ :=
    ⟨χ.comp (Subgroup.inclusion (Gal_anti (rationals_le k))), fun g => rfl⟩
  have hch : ∀ g : Gal k, ch g = 1 ↔ (g : G) ∈ Gal X := fun g => by rw [hcv]; exact (hX _).symm
  have gK' : GalOver k K' := gal_ker hkK (ξ.prod ch) fun g => by
    rw [MonoidHom.prod_apply, Prod.mk_eq_one, hξ, hch, GK]; rfl
  have GMk : Gal M ≤ Gal k := GM ▸ inf_le_left
  have gM : GalOver M K' := ⟨b', fun g hg t ht => gK'.2 g (GMk hg) t ht⟩
  have hIX : ∀ P hP, (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w → Ine P ≤ Gal X := fun P hP e i hi => by
    have m : i ∈ LocalInertiaGroup Q0 P := ⟨hi, gal_q0 i⟩
    refine (hX ⟨i, gal_q0 i⟩).2 ?_
    rw [hχ P hP e ⟨i, gal_q0 i⟩ (localInertiaGroup_le_weilGroup m), (isDeg_zero.2 m).deg_eq, neg_zero, zpow_zero]
  have rP : (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w := IsDedekindDomain.HeightOneSpectrum.ext hr
  obtain ⟨φ₀, hφ₀⟩ := exists_frob k P
  obtain ⟨φ, eφ⟩ : ∃ φ : Gal k, (φ : G) = φ₀ := ⟨⟨φ₀, hφ₀.1⟩, rfl⟩
  subst eφ
  have hI : Ine P ⊓ Gal k ≤ Gal K' := by
    rw [GK]
    exact le_inf ((CMBaseChange.unramifiedIn_iff_inertia_inf_le gK C.le P hP _ hv).1 hU) (inf_le_left.trans (hIX P hP rP))
  have kξ : ∀ t : Gal k, (t : G) ∈ Gal K' → ξ t = 1 := fun t ht => (hξ t).2 (by rw [GK] at ht; exact ht.1)
  have oe : orderOf (ξ φ) = d := by
    refine orderOf_eq_prime (mz _) fun e => hS ?_
    refine (CMBaseChange.splitIn_iff_decomposition_inf_le gK C.le P hP _ hv).2 fun g ⟨gD, gk⟩ => ?_
    obtain ⟨j, hj⟩ := dec_pow hkK φ hφ₀ hI ⟨g, gk⟩ gD
    exact (hξ ⟨g, gk⟩).1 (by rw [hj _ ξ kξ, e, one_pow])
  have oa : orderOf (ch φ) = d := by
    have h1 : IsDeg Q0 P φ ((f : ℤ) * 1) := isDeg_sub (rationals_le k) ef (frob_iff.1 hφ₀)
    have h2 := hχ P hP rP ⟨φ, gal_q0 _⟩ (mem_weilGroup_iff_exists_isDeg.2 ⟨_, h1⟩)
    rw [h1.deg_eq, hf] at h2
    exact ord_d hd hnd oz ((hcv φ).trans h2)
  have Lc := loc_good hkK GK ξ ch hξ hch φ hφ₀ hI oe oa
  have d1 : Dec P ⊓ Gal K ≤ Gal K' := fun g ⟨gD, gk⟩ => by
    have gk' := Gal_anti C.le gk
    rw [GK]
    exact ⟨gk, (hch ⟨g, gk'⟩).1 ((Lc ⟨g, gk'⟩ gD).1 ((hξ ⟨g, gk'⟩).2 gk))⟩
  have d2 : Dec P ⊓ Gal M ≤ Gal K' := fun g ⟨gD, gm⟩ => by
    rw [GM] at gm
    rw [GK]
    exact ⟨(hξ ⟨g, gm.1⟩).1 ((Lc ⟨g, gm.1⟩ gD).2 ((hch ⟨g, gm.1⟩).2 gm.2)), gm.2⟩
  refine ⟨X, M, K', nX, nM, nK, n, a', b', eM, eK, trX, tw, hIX, ⟨placeUnderMaximalIdeal₃ K' P, ?_, ?_, ?_⟩, ?_⟩
  · exact CMBaseChange.und_eq_of_under_eq a' P w (placeUnderMaximalIdeal₃ K' P) hw rfl
  · exact CMBaseChange.inertiaDeg_eq_one_of_decomposition_le a' P hP _ rfl d1
  · exact (CMBaseChange.splitIn_iff_decomposition_inf_le gM b' P hP _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under rfl)).2 d2
  · have ev : ∀ᶠ x in cofinite, UnrIn hkK (und hkK x) := BaseChangeAndInduction.eventually_placeUnder (CMBaseChange.eventually_unramifiedIn hkK)
    filter_upwards [ev] with x hx nd
    obtain ⟨Q, hQ, eQ⟩ : ∃ (Q : Ideal Zb) (hQ : Q.IsMaximal), Q.under (𝓞 K') = x.asIdeal :=
      ⟨(ptV K' x).P, (ptV K' x).max, (ptV K' x).ov⟩
    haveI := hQ
    have uk : Q.under (𝓞 k) = (und hkK x).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ
    have hIQ := (CMBaseChange.unramifiedIn_iff_inertia_inf_le gK' hkK Q hQ _ uk).1 hx
    obtain ⟨φ₁, hφ₁⟩ := exists_frob k Q
    obtain ⟨φ₂, hφ₂⟩ := exists_frob K' Q
    obtain ⟨ψ, eψ⟩ : ∃ ψ : Gal k, (ψ : G) = φ₁ := ⟨⟨φ₁, hφ₁.1⟩, rfl⟩
    subst eψ
    have qF := residueCard_eq_pow_inertiaDeg hkK Q _ x uk eQ
    have hdeg : IsDeg k Q φ₂ ((fd hkK x : ℤ) * 1) := isDeg_sub hkK qF (frob_iff.1 hφ₂)
    have m1 := ((isDeg_iff hφ₁).1 hdeg)
    have hF : (ψ : G) ^ fd hkK x ∈ Gal K' := by
      have m2 := hIQ m1
      have e : (ψ : G) ^ fd hkK x = φ₂ * (((ψ : G) ^ ((fd hkK x : ℤ) * 1))⁻¹ * φ₂)⁻¹ := by
        rw [mul_one, zpow_natCast]; group
      rw [e]
      exact mul_mem hφ₂.1 (inv_mem m2)
    have hD : (ψ : G) ^ (d ^ (c + 1)) ∈ Gal K' := by
      rw [GK]
      refine ⟨?_, ?_⟩
      · have := (hξ (ψ ^ (d ^ (c + 1)))).1 (by rw [map_pow, pow_succ', pow_mul, mz, one_pow])
        simpa using this
      · have := (hch (ψ ^ (d ^ (c + 1)))).1 (by rw [map_pow, pow_succ, pow_mul, hcv, hc, one_pow])
        simpa using this
    have nd' : ¬ d ∣ fd hkK x := fun h => nd (by
      have e : fQ x = fd (rationals_le k) (und hkK x) * fd hkK x := BaseChangeAndInduction.fd_trans (rationals_le k) hkK x
      rw [e]
      exact h.mul_left _)
    have cop : Nat.Coprime (fd hkK x) (d ^ (c + 1)) := ((Nat.Prime.coprime_iff_not_dvd hd).2 nd').symm.pow_right _
    have hDec := cof_good hkK ψ hφ₁ hIQ hF hD cop gK'
    refine ⟨?_, ?_, ?_⟩
    · exact (CMBaseChange.splitIn_iff_decomposition_inf_le gK C.le Q hQ _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under (AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ))).2 (hDec.trans (Gal_anti a'))
    · exact CMBaseChange.inertiaDeg_eq_one_of_decomposition_le a' Q hQ x eQ ((inf_le_inf_left _ (Gal_anti C.le)).trans hDec)
    · exact (CMBaseChange.splitIn_iff_decomposition_inf_le gM b' Q hQ _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ)).2 ((inf_le_inf_left _ GMk).trans hDec)
end ImaginaryQuadraticFields
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem splitImaginaryQuadraticExists_of_artinReciprocity (hX : FiniteOrderCharactersWithComponents) (hG : GaloisCharactersWithGivenValues) (hA : ArtinReciprocityForCharacters) (hT : TwF) (hC : Cmp) : SplitImaginaryQuadraticExists₂ := ImaginaryQuadraticFields.splitImaginaryQuadraticExists_of_primes hC
theorem mark (hX : FiniteOrderCharactersWithComponents) (hG : GaloisCharactersWithGivenValues) (hA : ArtinReciprocityForCharacters) (hT : TwF) (hC : Cmp) : Mark := ImaginaryQuadraticFields.mark hX
theorem aux2 (hX : FiniteOrderCharactersWithComponents) (hG : GaloisCharactersWithGivenValues) (hA : ArtinReciprocityForCharacters) (hT : TwF) (hC : Cmp) : AuxiliaryFieldAtInertPlace := ImaginaryQuadraticFields.aux2 hG hT
end SolubleTowers
end
end
