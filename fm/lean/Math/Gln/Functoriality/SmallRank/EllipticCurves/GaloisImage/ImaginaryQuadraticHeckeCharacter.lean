import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdeleInclusion
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.AuxiliaryCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A WithZero
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {k : Type} [Field k] [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
structure Q (r : ℕ) (δ : k) (σ : k ≃ₐ[ℚ] k) : Prop where
  le : Module.finrank ℚ k ≤ 2
  sq : δ ^ 2 = -r
  sg : σ δ = -δ
  lt : 3 < r
  md : r % 4 = 3
lemma Q.nm (q : Q r δ σ) (x : k) : ((Algebra.norm ℚ x : ℚ) : k) = x * σ x :=
  norm_two q.le σ (by
    rintro rfl
    have h : δ = -δ := q.sg
    have h2 := q.sq
    rw [self_eq_neg.1 h] at h2
    exact (Fact.out : r.Prime).ne_zero (by simpa using h2)) x
lemma Q.nz (q : Q r δ σ) (x : 𝓞 k) : ((Algebra.norm ℤ x : ℤ) : k) = x * σ x := by
  rw [← q.nm, ← Algebra.coe_norm_int]; simp
lemma Q.unit (q : Q r δ σ) {x : 𝓞 k} (h : IsUnit x) : (x : k) = 1 ∨ (x : k) = -1 := by
  have hn := Int.isUnit_iff.1 (h.map (Algebra.norm ℤ))
  have e1 := q.nz x
  have e2 := q.nz (x + 1)
  have e3 := q.nm ((x - σ x) * δ)
  have e4 := q.nm ((x - σ x) * δ + 1)
  have ss : σ (σ x) = x := by
    have x0 : σ x ≠ 0 := by simpa using h.ne_zero
    have := congrArg σ e1
    rw [map_intCast, e1, map_mul, mul_comm] at this
    exact (mul_left_cancel₀ x0 this).symm
  generalize Algebra.norm ℤ x = n at *
  generalize Algebra.norm ℤ (x + 1) = m at *
  generalize Algebra.norm ℚ ((x - σ x) * δ) = a at *
  generalize Algebra.norm ℚ ((x - σ x) * δ + 1) = b at *
  simp only [map_add, map_mul, map_sub, map_one, q.sg, ss] at e2 e3 e4
  have e : (((r : ℤ) * (4 * n - (m - n - 1) ^ 2) : ℤ) : ℚ) = ((b - a - 1) / 2) * ((b - a - 1) / 2) := by
    apply (algebraMap ℚ k).injective
    simp only [eq_ratCast]; push_cast at e2 ⊢
    rw [e1, e2, e3, e4, show (r : k) = -δ ^ 2 by rw [q.sq, neg_neg]]; ring
  obtain ⟨c, hc⟩ := Rat.isSquare_intCast_iff.1 ⟨_, e⟩
  have p := Nat.prime_iff_prime_int.1 (Fact.out : r.Prime)
  obtain ⟨d, rfl⟩ : (r : ℤ) ∣ c := (p.dvd_or_dvd ⟨_, hc.symm⟩).elim id id
  have h1 : 4 * n - (m - n - 1) ^ 2 = r * (d * d) := mul_left_cancel₀ p.ne_zero (by rw [hc]; ring)
  have h4 : (4 : ℤ) < r := by have := q.lt; have := q.md; omega
  have d0 : d = 0 := by
    by_contra d0
    have := mul_self_pos.2 d0
    rcases hn with rfl | rfl <;> nlinarith [sq_nonneg (m - 1 - 1), sq_nonneg (m - -1 - 1)]
  have n1 : n = 1 := hn.resolve_right fun e => by subst e d0; nlinarith [sq_nonneg (m - -1 - 1)]
  subst d0 n1
  have h2 := congrArg (Int.cast : ℤ → k) h1
  push_cast at h2 e1 e2
  have : ((x : k) - σ x) ^ 2 = 0 := by rw [e2] at h2; linear_combination -h2 + (3 + x * σ x + 2 * (x + σ x)) * e1
  rw [← sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at e1
  exact mul_self_eq_one_iff.1 e1.symm
lemma Q.int (q : Q r δ σ) : ∃ d : 𝓞 k, (d : k) = δ ∧ d ^ 2 = -r :=
  ⟨⟨δ, IsIntegral.of_pow two_pos (q.sq ▸ (isIntegral_natCast r).neg)⟩, rfl, RingOfIntegers.ext (by simpa using (by exact q.sq))⟩
lemma Q.rho (q : Q r δ σ) : ∃ ρ : HeightOneSpectrum (𝓞 k), Ideal.absNorm ρ.asIdeal = r ∧ (r : 𝓞 k) ∈ ρ.asIdeal := by
  obtain ⟨d, e, h⟩ := q.int
  have p : r.Prime := Fact.out
  have n : Algebra.norm ℤ d = r := Int.cast_injective (α := k) (by
    rw [q.nz, e, q.sg, Int.cast_natCast]; linear_combination -q.sq)
  obtain ⟨I, hI, le⟩ := Ideal.exists_le_maximal (Ideal.span {d}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun u => (Nat.prime_iff_prime_int.1 p).not_isUnit (n ▸ u.map (Algebra.norm ℤ)))
  have m := (Ideal.span_singleton_le_iff_mem _).1 le
  refine ⟨⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField k)⟩, ?_,
    by simpa [h] using I.neg_mem (I.pow_mem_of_mem m 2 two_pos)⟩
  have := Ideal.absNorm_dvd_norm_of_mem m
  rw [n, Int.natCast_dvd_natCast] at this
  exact ((Nat.dvd_prime p).1 this).resolve_left fun e => hI.ne_top (Ideal.absNorm_eq_one_iff.1 e)
lemma Q.qr (q : Q r δ σ) {v : HeightOneSpectrum (𝓞 k)} (h : (r : 𝓞 k) ∉ v.asIdeal) (h2 : ((2 : ℕ) : 𝓞 k) ∉ v.asIdeal) :
    quadraticChar (ZMod r) (Ideal.absNorm v.asIdeal : ℕ) = 1 := by
  obtain ⟨d, -, e⟩ := q.int
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have c : ∀ n : ℕ, (n : 𝓞 k) ∉ v.asIdeal → (n : 𝓞 k ⧸ v.asIdeal) ≠ 0 := fun n h e =>
    h (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using e))
  have c2 : ringChar (𝓞 k ⧸ v.asIdeal) ≠ 2 := fun e => c 2 h2 (e ▸ ringChar.Nat.cast_ringChar)
  have h1 : quadraticChar (𝓞 k ⧸ v.asIdeal) (-1 * r) = 1 := (quadraticChar_one_iff_isSquare (by simpa using c r h)).2
    ⟨Ideal.Quotient.mk _ d, by rw [← map_mul, ← _root_.sq, e]; simp⟩
  have m := q.md
  rw [map_mul, quadraticChar_neg_one c2, quadraticChar_odd_prime c2 (by omega)
    (fun e : _ = r => c r h (e ▸ ringChar.Nat.cast_ringChar)), map_mul, ← mul_assoc] at h1
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, ← h1, eq_comm]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  have n1 : quadraticChar (ZMod r) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; omega), ZMod.card, ZMod.χ₄_nat_three_mod_four m]
  rcases Nat.odd_mod_four_iff.1 (FiniteField.odd_card_of_char_ne_two c2) with e | e
  · simp [ZMod.χ₄_nat_one_mod_four e]
  · simp [ZMod.χ₄_nat_three_mod_four e, n1]
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
theorem ext_hom {A B : Type} [CommGroup A] [CommGroup B] (f : B →* A) (g : B →* Qbˣ) (h : f.ker ≤ g.ker) :
    ∃ χ : A →* Qbˣ, ∀ b, χ (f b) = g b := by
  let _ : DivisibleBy (Additive Qbˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : Qb) (Nat.pos_of_ne_zero hn)
    have : z ≠ 0 := by rintro rfl; exact a.toMul.ne_zero (by rw [← hz, zero_pow hn])
    exact ⟨Additive.ofMul (Units.mk0 z this), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive Qbˣ)
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible (Additive Qbˣ)).extension_property_addMonoidHom
    (QuotientGroup.kerLift f).toAdditive (QuotientGroup.kerLift_injective f)
    (QuotientGroup.lift f.ker g h).toAdditive
  exact ⟨χ.toMultiplicativeRight.comp (MonoidHom.id _) , fun b => DFunLike.congr_fun e (Additive.ofMul (b : B ⧸ f.ker))⟩
variable {k : Type} [Field k] [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
lemma valued_evI_prin_eq_valuation (w : HeightOneSpectrum (𝓞 k)) (x : kˣ) : Valued.v (evI w (principalIdele₄ k x) : FinitePlaceCompletion w) = w.valuation k x := val_alg w _
lemma Q.pm (q : Q r δ σ) {x : kˣ} (h : principalIdele₄ k x ∈ IdelesUnitOutside₂ ∅) : x = 1 ∨ x = -1 := by
  have a : ∀ x : kˣ, principalIdele₄ k x ∈ IdelesUnitOutside₂ ∅ → ∃ y : 𝓞 k, (y : k) = x := fun x h =>
    HeightOneSpectrum.mem_integers_of_valuation_le_one k _ fun w => ((valued_evI_prin_eq_valuation w x).symm.trans (mem_idelesUnitOutside₂.1 h w id)).le
  obtain ⟨y, e⟩ := a x h
  obtain ⟨z, e'⟩ := a x⁻¹ (by rw [map_inv]; exact inv_mem h)
  have := q.unit (IsUnit.of_mul_eq_one z (RingOfIntegers.ext (by simp [e, e'])) : IsUnit y)
  rw [e] at this
  exact this.imp Units.ext Units.ext
structure IsQuadraticSymbolIdeleCharacter (r : ℕ) [Fact r.Prime] (i : k →+* Qb) (ρ : HeightOneSpectrum (𝓞 k)) (μ : IdeleGroup₄ k →* Qbˣ) : Prop where
  mem : (r : 𝓞 k) ∈ ρ.asIdeal
  pr : ∀ x, (μ (principalIdele₄ k x) : Qb) = i x
  pm : ∀ u ∈ IdelesUnitOutside₂ ∅, (μ u : Qb) ^ 2 = 1
  un : ∀ u ∈ IdelesUnitOutside₂ ∅, ∀ m : ℤ, Valued.v ((evI ρ u : FinitePlaceCompletion ρ) - m) < 1 → (μ u : Qb) = quadraticChar (ZMod r) m
lemma Q.mu (q : Q r δ σ) (i : k →+* Qb) : ∃ ρ μ, IsQuadraticSymbolIdeleCharacter r i ρ μ := by
  obtain ⟨ρ, h1, h2⟩ := q.rho
  have p : r.Prime := Fact.out
  have c := (card_res ρ).trans h1
  have := Nat.finite_of_card_ne_zero (c.trans_ne p.ne_zero)
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (ρ.adicCompletionIntegers k))
  let φ := (ZMod.ringEquivOfPrime _ p (Nat.card_eq_fintype_card.symm.trans c)).symm.toRingHom.comp
    (IsLocalRing.residue (ρ.adicCompletionIntegers k))
  let t : IdelesUnitOutside₂ (k := k) ∅ →* ρ.adicCompletionIntegers k :=
    ⟨⟨fun u => ⟨evI ρ u.1, (mem_idelesUnitOutside₂.1 u.2 ρ id).le⟩, Subtype.ext (by simp)⟩, fun _ _ => Subtype.ext (by simp)⟩
  let κ : IdelesUnitOutside₂ (k := k) ∅ →* Qbˣ := ((((Int.castRingHom Qb).toMonoidHom.comp
    (quadraticChar (ZMod r)).toMonoidHom).comp φ.toMonoidHom).comp t).toHomUnits
  have k1 : ∀ u, (κ u : Qb) = quadraticChar (ZMod r) (φ (t u)) := fun _ => rfl
  have k2 : ∀ u (m : ℤ), Valued.v ((evI ρ u.1 : FinitePlaceCompletion ρ) - m) < 1 → (κ u : Qb) = quadraticChar (ZMod r) m := fun u m h => by
    have : φ (t u - m) = 0 := by
      rw [RingHom.comp_apply, (nonunit_iff ρ _).2 (by simpa using (by exact h)), map_zero]
    rw [k1, sub_eq_zero.1 (by simpa using this : φ (t u) - m = 0)]
  clear_value κ
  obtain ⟨μ, e⟩ := ext_hom ((principalIdele₄ k).coprod (IdelesUnitOutside₂ ∅).subtype) ((Units.map i.toMonoidHom).coprod κ) (by
    rintro ⟨x, u⟩ (h : principalIdele₄ k x * u = 1)
    have h' := eq_inv_of_mul_eq_one_right h
    show _ * κ u = 1
    ext
    rcases q.pm (eq_inv_of_mul_eq_one_left h ▸ inv_mem u.2) with rfl | rfl
    · simp [k2 u 1 (by simp [h'])]
    · have m := q.md
      rw [Units.val_mul, k2 u (-1) (by simp [h', ideleComponent_principalIdele₂]), Int.cast_neg, Int.cast_one, quadraticChar_neg_one
        (by rw [ZMod.ringChar_zmod_n]; omega), ZMod.card, ZMod.χ₄_nat_three_mod_four m]
      simp)
  have e2 : ∀ u hu, μ u = κ ⟨u, hu⟩ := fun u hu => by simpa using e (1, ⟨u, hu⟩)
  refine ⟨ρ, μ, h2, fun x => congrArg Units.val (by simpa using e (x, 1) : μ _ = Units.map i.toMonoidHom x),
    fun u hu => ?_, fun u hu m h => (congrArg Units.val (e2 u hu)).trans (k2 ⟨u, hu⟩ m h)⟩
  rw [e2 u hu, k1]
  exact_mod_cast quadraticChar_sq_one ((Group.isUnit _).map (φ.toMonoidHom.comp t)).ne_zero
lemma IsQuadraticSymbolIdeleCharacter.one {i : k →+* Qb} {ρ μ} (h : IsQuadraticSymbolIdeleCharacter r i ρ μ) {u} (hu : u ∈ IdelesUnitOutside₂ ∅) (e : evI ρ u = 1) : μ u = 1 :=
  Units.ext (by simpa using h.un u hu 1 (by simp [e]))
lemma atF_mem_US_empty {v : HeightOneSpectrum (𝓞 k)} {b : (FinitePlaceCompletion v)ˣ} (h : Valued.v (b : FinitePlaceCompletion v) = 1) : atF v b ∈ IdelesUnitOutside₂ ∅ :=
  mem_idelesUnitOutside₂.2 fun w _ => by
    by_cases e : w = v
    · subst e; rwa [(localIdele_spec w b).self]
    · simp [(localIdele_spec v b).ne e]
lemma IsQuadraticSymbolIdeleCharacter.at {i : k →+* Qb} {ρ μ} (h : IsQuadraticSymbolIdeleCharacter r i ρ μ) {v} (hv : (r : 𝓞 k) ∉ v.asIdeal) {b : (FinitePlaceCompletion v)ˣ}
    (hb : Valued.v (b : FinitePlaceCompletion v) = 1) : μ (atF v b) = 1 :=
  h.one (atF_mem_US_empty hb) ((localIdele_spec v b).ne fun e => hv (e ▸ h.mem))
lemma at_pow {v : HeightOneSpectrum (𝓞 k)} {b : (FinitePlaceCompletion v)ˣ} (h : Valued.v (b : FinitePlaceCompletion v) = exp (1 : ℤ)) {n : ℕ} {π : kˣ}
    (h1 : v.valuation k π = exp (-(n : ℤ))) (h2 : ∀ w : HeightOneSpectrum (𝓞 k), w ≠ v → w.valuation k π = 1) :
    atF v b ^ n * principalIdele₄ k π ∈ IdelesUnitOutside₂ ∅ := mem_idelesUnitOutside₂.2 fun w _ => by
  rw [map_mul, Units.val_mul, map_mul, valued_evI_prin_eq_valuation, map_pow, Units.val_pow_eq_pow_val, map_pow]
  by_cases e : w = v
  · subst e; rw [(localIdele_spec w b).self, h, h1, ← WithZero.exp_nsmul, ← exp_add]; simp
  · simp [(localIdele_spec v b).ne e, h2 w e]
lemma valuation_apply_of_over {v w : HeightOneSpectrum (𝓞 k)} (h : PlaceLiesOverAlong₂ σ.toRingEquiv.toRingHom v w) (x : k) :
    w.valuation k (σ x) = v.valuation k x := by
  obtain ⟨F, hF⟩ := PlaceLiesOverAlong₂.equiv h
  have := val_eq hF h F.surjective (algebraMap k _ x)
  rwa [hF.2, val_alg, val_alg] at this
lemma mem_US_empty_of_pow_mem {a : IdeleGroup₄ k} {n : ℕ} (h0 : n ≠ 0) (h : a ^ n ∈ IdelesUnitOutside₂ ∅) : a ∈ IdelesUnitOutside₂ ∅ := mem_idelesUnitOutside₂.2 fun w hw =>
  (pow_eq_one_iff_left h0).1 (by simpa using mem_idelesUnitOutside₂.1 h w hw)
lemma Q.frob (q : Q r δ σ) {i : k →+* Qb} {ρ μ} (h : IsQuadraticSymbolIdeleCharacter r i ρ μ) {v w : HeightOneSpectrum (𝓞 k)}
    (o : PlaceLiesOverAlong₂ σ.toRingEquiv.toRingHom v w) (hv : (r : 𝓞 k) ∉ v.asIdeal) (h2 : ((2 : ℕ) : 𝓞 k) ∉ v.asIdeal)
    {b : (FinitePlaceCompletion v)ˣ} {c : (FinitePlaceCompletion w)ˣ} (hb : Valued.v (b : FinitePlaceCompletion v) = exp (1 : ℤ)) (hc : Valued.v (c : FinitePlaceCompletion w) = exp (1 : ℤ)) :
    (μ (atF v b) : Qb) * μ (atF w c) * Ideal.absNorm v.asIdeal = 1 := by
  obtain ⟨n, n0, H⟩ := exists_gen (k := k)
  obtain ⟨π, p1, p2, p3⟩ := H v
  simp only [valued_evI_prin_eq_valuation] at p1 p2
  let N : kˣ := Units.mk0 (Ideal.absNorm v.asIdeal : ℕ) (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  let π' := Units.map σ.toRingEquiv.toRingHom.toMonoidHom π
  have a2 := at_pow hc (π := π') ((valuation_apply_of_over o π).trans p1) fun u hu => (valuation_apply_of_over (liesOver_placeBelow₂ _ u) π).trans (p2 _ fun e =>
    hu (HeightOneSpectrum.ext (Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective
      (((liesOver_placeBelow₂ _ u).trans (congrArg HeightOneSpectrum.asIdeal e)).trans o.symm))))
  have e : (π * π') ^ 2 = N ^ (2 * n) := Units.ext (by
    have := congrArg (Rat.cast : ℚ → k) p3
    rw [Rat.cast_pow, q.nm] at this
    simpa [N, π'] using this)
  have a : atF v b * atF w c * principalIdele₄ k N ∈ IdelesUnitOutside₂ ∅ := mem_US_empty_of_pow_mem (n := 2 * n) (by omega) (by
    convert pow_mem (mul_mem (at_pow hb p1 p2) a2) 2 using 1
    rw [mul_pow, ← map_pow, ← e, mul_mul_mul_comm, ← map_mul, ← mul_pow, mul_pow (_ ^ _), ← pow_mul', map_pow])
  have := h.un _ a (Ideal.absNorm v.asIdeal : ℕ) (by
    have hw : (r : 𝓞 k) ∉ w.asIdeal := fun m => hv (by rw [← o]; simpa [Ideal.mem_comap] using m)
    simp [(localIdele_spec v b).ne (w := ρ) fun e => hv (e ▸ h.mem), (localIdele_spec w c).ne (w := ρ) fun e => hw (e ▸ h.mem),
      ideleComponent_principalIdele₂, N])
  simpa [h.pr, N, q.qr hv h2] using this
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.ResidualFullImage

theorem lucas0 (a p : ℤ) (hp : Prime p) (ha : ¬ p ∣ a) (n : ℕ) : ∃ U V : ℤ, ¬ p ∣ U ∧ p ∣ V ∧
    V ^ 2 + a * U * V + p * U ^ 2 = p ^ (n + 1) ∧
    ∀ (R : Type) [CommRing R] (x : R), x ^ 2 - a * x + p = 0 → x ^ (n + 1) = U * x + V := by
  induction n with
  | zero => exact ⟨1, 0, hp.not_dvd_one, dvd_zero _, by ring, fun R _ x _ => by simp⟩
  | succ n ih =>
    obtain ⟨U, V, h1, h2, h3, h4⟩ := ih
    refine ⟨a * U + V, -p * U, fun h => ?_, ⟨-U, by ring⟩, by rw [pow_succ p, ← h3]; ring,
      fun R _ x hx => ?_⟩
    · have : p ∣ a * U := (dvd_add_left h2).1 h
      exact (hp.dvd_or_dvd this).elim ha h1
    · rw [pow_succ x, h4 R x hx]; push_cast; linear_combination (U : R) * hx

theorem lucas (a p : ℤ) (hp : Prime p) (ha : ¬ p ∣ a) (h : a ^ 2 < 4 * p) (m : ℕ) (hm : 0 < m) :
    ∃ s : ℤ, s ^ 2 < 4 * p ^ m ∧ ∀ (R : Type) [CommRing R] (x : R), x ^ 2 - a * x + p = 0 →
      (x ^ m) ^ 2 - s * x ^ m + (p : R) ^ m = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨U, V, h1, -, h3, h4⟩ := lucas0 a p hp ha n
  have hU : U ≠ 0 := fun e => h1 (e ▸ dvd_zero _)
  have hU2 : 0 < U ^ 2 := by positivity
  refine ⟨a * U + 2 * V, ?_, fun R _ x hx => ?_⟩
  · rw [← h3]; nlinarith
  · have e : ((p : R)) ^ (n + 1) = V ^ 2 + a * U * V + p * U ^ 2 := by
      have := congrArg (Int.cast : ℤ → R) h3; push_cast at this; exact this.symm
    rw [h4 R x hx, e]; push_cast; linear_combination (U : R) ^ 2 * hx

theorem avoid (k : Fld) (hk : TR k) (π : 𝓞 k) (M : ℕ) (s q : ℤ) (h : s ^ 2 < 4 * q) :
    ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → ∀ (T : Finset (k →+* ℚ_[l]))
      (u : (k →+* ℚ_[l]) → ℤ_[l]), (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) →
      (PadicInt.toZMod (∏ τ ∈ T, u τ ^ M)) ^ 2 - s * PadicInt.toZMod (∏ τ ∈ T, u τ ^ M) + q ≠ 0 := by
  have : FiniteDimensional ℚ k := hk.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk.1 }
  have : NumberField.IsTotallyReal k := hk.2
  let y : Finset (k →+* ℂ) → ℂ := fun S => ∏ σ ∈ S, σ π ^ M
  let w : Finset (k →+* ℂ) → ℂ := fun S => y S ^ 2 - s * y S + q
  have hw : ∀ S, w S ≠ 0 := fun S => by
    have : (starRingEnd ℂ) (y S) = y S := by
      simp only [y, map_prod, map_pow]
      refine Finset.prod_congr rfl fun σ _ => ?_
      have := NumberField.IsTotallyReal.complexEmbedding_isReal σ
      rw [NumberField.ComplexEmbedding.isReal_iff] at this
      exact congrArg (· ^ M) (RingHom.congr_fun this (π : k))
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 this
    intro e
    have e' : t ^ 2 - s * t + q = 0 := by
      have : ((t ^ 2 - s * t + q : ℝ) : ℂ) = 0 := by push_cast; rw [← ht]; exact e
      exact_mod_cast this
    have h' : (s : ℝ) ^ 2 < 4 * q := by exact_mod_cast h
    nlinarith [sq_nonneg (2 * t - s)]
  have hi : ∀ S, IsIntegral ℤ (w S) := fun S => by
    have h1 : IsIntegral ℤ (y S) := IsIntegral.prod _ fun σ _ =>
      ((NumberField.RingOfIntegers.isIntegral_coe π).map σ.toIntAlgHom).pow M
    have h2 : ∀ n : ℤ, IsIntegral ℤ (n : ℂ) := fun n => by
      simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n)
    exact ((h1.pow 2).sub ((h2 s).mul h1)).add (h2 q)
  have hf : ∀ S, ∃ f : ℤ[X], f.coeff 0 ≠ 0 ∧ aeval (w S) f = 0 := fun S =>
    (hi S).isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero (hw S))
  choose f f0 f1 using hf
  refine ⟨Finset.univ.sup fun S => (f S).coeff 0 |>.natAbs, fun l _ hl T u hu e => ?_⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  let j : ℚ_[l] →+* ℂ := ι.toRingHom.comp (algebraMap ℚ_[l] (Ql l))
  let J : ℤ_[l] →+* ℂ := j.comp PadicInt.Coe.ringHom
  have Ji : Function.Injective J := fun a b e' => by
    have := j.injective (show j (a : ℚ_[l]) = j b from e')
    exact Subtype.ext this
  let S := T.image fun τ => j.comp τ
  have jinj : Function.Injective fun τ : k →+* ℚ_[l] => j.comp τ := fun a b e' =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun e' x)
  let y0 := ∏ τ ∈ T, u τ ^ M
  have hy : J y0 = y S := by
    simp only [y0, y, S, map_prod, map_pow]
    rw [Finset.prod_image fun a _ b _ e' => jinj e']
    refine Finset.prod_congr rfl fun τ _ => ?_
    show j ((u τ : ℤ_[l]) : ℚ_[l]) ^ M = _
    rw [hu]; rfl
  let Y : ℤ_[l] := y0 ^ 2 - s * y0 + q
  have hY : J Y = w S := by simp [Y, w, hy]
  have z : aeval Y (f S) = 0 := Ji (by
    rw [map_zero]
    have := Polynomial.aeval_algHom_apply J.toIntAlgHom Y (f S)
    refine this.symm.trans ?_
    show aeval (J Y) (f S) = 0
    rw [hY]; exact f1 S)
  have tY : PadicInt.toZMod Y = 0 := by simpa [Y, y0] using e
  have z2 := congrArg PadicInt.toZMod z
  have := Polynomial.aeval_algHom_apply (PadicInt.toZMod (p := l)).toIntAlgHom Y (f S)
  have z3 : aeval (0 : ZMod l) (f S) = 0 := by
    have t : (PadicInt.toZMod (p := l)).toIntAlgHom Y = 0 := tY
    rw [t] at this; rw [this]; simpa using z2
  rw [← Polynomial.coeff_zero_eq_aeval_zero'] at z3
  have z4 : ((f S).coeff 0 : ZMod l) = 0 := by simpa using z3
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 z4
  have le1 := Int.natAbs_dvd_natAbs.2 d
  have le2 := Nat.le_of_dvd (Int.natAbs_pos.2 (f0 S)) le1
  have le3 : ((f S).coeff 0).natAbs ≤ Finset.univ.sup fun S => (f S).coeff 0 |>.natAbs :=
    Finset.le_sup (f := fun S => (f S).coeff 0 |>.natAbs) (Finset.mem_univ S)
  simp at le2
  omega

theorem unit_pow {l : ℕ} [Fact l.Prime] (x : (ZMod l)ˣ) {q p b c M : ℕ} (hp : p.Prime)
    (h : x ^ (q * p ^ b) = 1) (hc : ¬ p ^ c ∣ l - 1) (hM : q * p ^ c ∣ M) : x ^ M = 1 := by
  have hd1 := orderOf_dvd_of_pow_eq_one h
  have hd2 : orderOf x ∣ l - 1 := by
    have := orderOf_dvd_card (x := x)
    rwa [ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : l.Prime)] at this
  have d0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
  obtain ⟨j, d, hd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.ne_one
  have hj : j < c := by
    by_contra hj
    exact hc (((pow_dvd_pow p (not_lt.1 hj)).trans (e ▸ Dvd.intro _ rfl)).trans hd2)
  have hcop : Nat.Coprime d (p ^ b) := Nat.Coprime.pow_right _
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hd).symm
  have hdq : d ∣ q := hcop.dvd_of_dvd_mul_right ((Dvd.intro_left _ e.symm).trans hd1)
  refine orderOf_dvd_iff_pow_eq_one.1 (Dvd.dvd.trans ?_ hM)
  rw [e, mul_comm q]
  exact Nat.mul_dvd_mul (pow_dvd_pow p hj.le) hdq

theorem bound (k : Fld) (hk : FiniteDimensional ℚ k) (B : Finset ℕ) (c : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
      (normOfPlaceUnder k P - 1) * p ^ c ∣ M := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk }
  let f : ℕ → ℕ := fun p => Ideal.absNorm (Ideal.span {(p : 𝓞 k)}) * p ^ c
  refine ⟨(B.sup f).factorial, Nat.factorial_pos _, fun p hB hp P hP hm => ?_⟩
  have := hP.isPrime
  have e : normOfPlaceUnder k P = Ideal.absNorm (P.under (𝓞 k)) := rfl
  have hm' : (p : 𝓞 k) ∈ P.under (𝓞 k) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hm
  have n0 : Ideal.absNorm (Ideal.span {(p : 𝓞 k)}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have le : P.under (𝓞 k) ≥ Ideal.span {(p : 𝓞 k)} := (Ideal.span_singleton_le_iff_mem _).2 hm'
  have d := Nat.le_of_dvd (Nat.pos_of_ne_zero n0) (Ideal.absNorm_dvd_absNorm_of_le le)
  have q1 : normOfPlaceUnder k P ≠ 1 := fun h => (inferInstance : (P.under (𝓞 k)).IsPrime).ne_top
    (Ideal.absNorm_eq_one_iff.1 (e ▸ h))
  have q0 : normOfPlaceUnder k P ≠ 0 := fun h => n0 (Nat.eq_zero_of_zero_dvd (by
    have := Ideal.absNorm_dvd_absNorm_of_le le; rwa [← e, h] at this))
  have hp0 := pow_pos hp.pos c
  refine Nat.dvd_factorial (Nat.mul_pos (by omega) hp0) (le_trans ?_ (Finset.le_sup hB))
  exact Nat.mul_le_mul_right _ (by rw [e] at *; omega)

variable {F : Type} [Field F]
def dg (m : Matrix (Fin 2) (Fin 2) F) : Prop := m 0 1 = 0 ∧ m 1 0 = 0
def ad (m : Matrix (Fin 2) (Fin 2) F) : Prop := m 0 0 = 0 ∧ m 1 1 = 0
theorem diagonal_mul_diagonal_isDiagonal {a b : Matrix (Fin 2) (Fin 2) F} (x : dg a) (y : dg b) : dg (a * b) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two, x1, x2, y1, y2]
theorem ad_mul {a b : Matrix (Fin 2) (Fin 2) F} (x : ad a) (y : ad b) : dg (a * b) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp [dg, Matrix.mul_apply, Fin.sum_univ_two, x1, x2, y1, y2]
theorem diagonal_mul_antidiagonal {a b : Matrix (Fin 2) (Fin 2) F} (x : dg a) (y : ad b) : ad (a * b) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp [ad, Matrix.mul_apply, Fin.sum_univ_two, x1, x2, y1, y2]
theorem ad_mul' {a b : Matrix (Fin 2) (Fin 2) F} (x : ad a) (y : dg b) : ad (a * b) := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  simp [ad, Matrix.mul_apply, Fin.sum_univ_two, x1, x2, y1, y2]
theorem not_both (g : GL (Fin 2) F) (x : dg g.val) (y : ad g.val) : False := by
  have h := g.det_ne_zero
  rw [Matrix.det_fin_two, x.1, y.1] at h
  simp at h
theorem tri {m : Matrix (Fin 2) (Fin 2) F} (h : m 1 0 = 0) :
    m 0 0 ^ 2 - m.trace * m 0 0 + m.det = 0 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, h]; ring
end EllipticTateModule.ResidualFullImage
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.ResidualFullImage
variable {l : ℕ} [Fact l.Prime]

structure ResidualRepBasisProperties (k : Fld) (W : WeierstrassCurve Qb) (r : G → GL (Fin 2) (ZMod l)) : Prop where
  hom : IsHom (Gal k) r
  fz : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, r g = 1
  unr : ∀ (P : Ideal Zb) (a : ℤ), P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, r g = 1
  fr : ∀ (P : Ideal Zb) (a : ℤ) (φ : G), P.IsMaximal → GoodAt k W P a → (l : Zb) ∉ P → IsFrob k P φ →
    (r φ).val.trace = a ∧ (r φ).val.det = normOfPlaceUnder k P
  det : ∀ g ∈ Gal k, (r g).val.det = (um l (ez l g) : ZMod l)
  tr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal k,
    (r g).val.trace = (um l (ez l g) : ZMod l) + 1

theorem hom_one {A : Type} [CommGroup A] {H : Subgroup G} {f : G → A} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem hom_conj {A : Type} [CommGroup A] {H : Subgroup G} {f : G → A} (h : IsHom H f) {s g : G}
    (hs : s ∈ H) (hg : g ∈ H) : f (s⁻¹ * g * s) = f g := by
  rw [h _ (mul_mem (inv_mem hs) hg) _ hs, h _ (inv_mem hs) _ hg, mul_comm (f s⁻¹), mul_assoc,
    ← h _ (inv_mem hs) _ hs, inv_mul_cancel, hom_one h, mul_one]

theorem fin_emb (k : Fld) (hk : FiniteDimensional ℚ k) : Finite (k →+* ℚ_[l]) := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk }
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  let j : ℚ_[l] →+* ℂ := ι.toRingHom.comp (algebraMap ℚ_[l] (Ql l))
  exact Finite.of_injective (fun τ : k →+* ℚ_[l] => j.comp τ) fun a b e =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun e x)

theorem noB {k : Fld} {W : WeierstrassCurve Qb} {B : Finset ℕ} {r : G → GL (Fin 2) (ZMod l)}
    (pk : ResidualRepBasisProperties k W r) (hI : T.AbelianInertiaImages) (hR : T.CyclotomicPowerReciprocity) (hfd : FiniteDimensional ℚ k) (hsp : SplC l k)
    {P₀ : Ideal Zb} {a s : ℤ} {p h M c m : ℕ} {π : 𝓞 k} (hm : m = 2 * M * h)
    (hP₀ : P₀.IsMaximal) (hg : GoodAt k W P₀ a) (hl₀ : (l : Zb) ∉ P₀) (hq : normOfPlaceUnder k P₀ = p)
    (hspan : Ideal.span {π} = P₀.under (𝓞 k) ^ h)
    (hL : ∀ (R : Type) [CommRing R] (x : R), x ^ 2 - a * x + ((p : ℤ) : R) = 0 →
      (x ^ m) ^ 2 - s * x ^ m + ((p : ℤ) : R) ^ m = 0)
    (hA : ∀ (T : Finset (k →+* ℚ_[l])) (u : (k →+* ℚ_[l]) → ℤ_[l]),
      (∀ τ, ((u τ : ℤ_[l]) : ℚ_[l]) = τ π) →
      (PadicInt.toZMod (∏ τ ∈ T, u τ ^ (2 * M))) ^ 2 - s * PadicInt.toZMod (∏ τ ∈ T, u τ ^ (2 * M)) +
        (((p : ℤ) ^ m : ℤ) : ZMod l) ≠ 0)
    (hgood : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a)
    (hMB : ∀ p ∈ B, p.Prime → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (normOfPlaceUnder k P - 1) * p ^ c ∣ M)
    (hc : ∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) :
    ¬ ∀ g ∈ Gal k, (r g).val 1 0 = 0 := by
  intro st
  let χ : G → (ZMod l)ˣ := fun g => if h : (r g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have hχ : ∀ g ∈ Gal k, (χ g : ZMod l) = (r g).val 0 0 := fun g hg => by
    have h0 : (r g).val 0 0 ≠ 0 := fun e => (r g).det_ne_zero (by
      rw [Matrix.det_fin_two, e, st g hg]; simp)
    simp [χ, h0]
  have hh : IsHom (Gal k) χ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hχ _ (mul_mem hx hy), hχ _ hx, hχ _ hy, pk.hom x hx y hy]
    simp [Matrix.mul_apply, Fin.sum_univ_two, st y hy])
  have hF : IsOpenKernelHom (Gal k) χ := by
    obtain ⟨N, a, b⟩ := pk.fz
    exact ⟨hh, N, a, fun g hg => Units.ext (by
      rw [hχ g hg.1, b g hg]; simp)⟩
  let e : G → (ZMod l)ˣ := fun g => um l (ez l g)
  have he : IsHom (Gal k) e := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, ← pk.det _ (mul_mem hx hy), ← pk.det _ hx, ← pk.det _ hy, pk.hom x hx y hy]
    simp [Matrix.det_mul])
  have hIk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k := fun P a b =>
    (Ine_le_Dec P).trans (hsp P a b)
  have key : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, χ g = 1 ∨ χ g = e g := by
    intro P hP hl g hg
    have hk := hIk P hP hl hg
    have t := tri (st g hk)
    rw [pk.tr P hP hl g ⟨hg, hk⟩, pk.det g hk, ← hχ g hk] at t
    have : ((χ g : ZMod l) - 1) * ((χ g : ZMod l) - (e g : ZMod l)) = 0 := by
      show _ * (_ - (um l (ez l g) : ZMod l)) = 0
      linear_combination t
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (Units.ext (sub_eq_zero.1 h))
    · exact .inr (Units.ext (sub_eq_zero.1 h))
  have dich : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      (∀ g ∈ Ine P, χ g = e g) ∨ ∀ g ∈ Ine P, χ g = 1 := by
    intro P hP hl
    by_contra hn
    push_neg at hn
    obtain ⟨⟨g, hg, h1⟩, y, hy, h2⟩ := hn
    have hgk := hIk P hP hl hg
    have hyk := hIk P hP hl hy
    have a1 := (key P hP hl g hg).resolve_right h1
    have a2 := (key P hP hl y hy).resolve_left h2
    rcases key P hP hl _ (mul_mem hg hy) with a3 | a3
    · rw [hh _ hgk _ hyk, a1, one_mul] at a3; exact h2 a3
    · rw [hh _ hgk _ hyk, he _ hgk _ hyk, a1, a2, one_mul] at a3
      exact h1 (a1.trans (mul_eq_right.1 a3.symm).symm)
  let Mt : (k →+* ℚ_[l]) → Ideal Zb → Prop := fun τ P => P.IsMaximal ∧ (l : Zb) ∈ P ∧
    ∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1
  let n : (k →+* ℚ_[l]) → ℤ := fun τ => if ∃ P, Mt τ P ∧ ∀ g ∈ Ine P, χ g = e g then 1 else 0
  have hin : ∀ (τ : k →+* ℚ_[l]) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1) → ∀ g ∈ Ine P, χ g = um l (ez l g) ^ n τ := by
    intro τ P hP hl hx g hg
    by_cases hc : ∃ P, Mt τ P ∧ ∀ g ∈ Ine P, χ g = e g
    · have : n τ = 1 := if_pos hc
      rw [this, zpow_one]
      obtain ⟨Q, ⟨hQ, hlQ, hxQ⟩, hall⟩ := hc
      have := hP.isPrime
      have := hQ.isPrime
      obtain ⟨t, ht, rfl⟩ := trans_primes k Q P (Ideal.ext fun x => by rw [hxQ, hx])
      have hgk := hIk _ hP hl hg
      have := hall _ (mem_Ine_smul.1 hg)
      rwa [hom_conj hh ht hgk, hom_conj he ht hgk] at this
    · have : n τ = 0 := if_neg hc
      rw [this, zpow_zero]
      exact (dich P hP hl).resolve_left (fun h => hc ⟨P, ⟨hP, hl, hx⟩, h⟩) g hg
  have hout : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, χ g ^ M = 1 := by
    intro P hP hl g hg
    by_cases ho : Off B P
    · obtain ⟨a, ha⟩ := hgood P hP ho
      have : χ g = 1 := Units.ext (by rw [hχ g hg.2, pk.unr P a hP ha hl g hg]; simp)
      rw [this, one_pow]
    · simp only [Off, not_forall, not_not] at ho
      obtain ⟨p', hB, hp', hm'⟩ := ho
      obtain ⟨b, hb⟩ := hI.1 k _ χ p' P hfd hp' hP hm' ⟨fun x hx y hy => hh x hx.2 y hy.2, by
        obtain ⟨-, N, a, b⟩ := hF
        exact ⟨N, a, fun g hg => b g ⟨hg.1.2, hg.2⟩⟩⟩ g hg
      exact unit_pow _ hp' hb (hc p' hB hp') (hMB p' hB hp' P hP hm')
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P₀ hfd hP₀
  obtain ⟨u, hu, hrec⟩ := hR l k (ZMod l)ˣ (um l) χ n M h π P₀ φ hfd hsp hF hin hout hP₀ hl₀ hφ hspan
  have := fin_emb (l := l) k hfd
  have := Fintype.ofFinite (k →+* ℚ_[l])
  let T : Finset (k →+* ℚ_[l]) := Finset.univ.filter fun τ => n τ = 1
  have hprod : χ φ ^ (2 * M * h) = ∏ τ ∈ T, um l (u τ) ^ (2 * M) := by
    rw [hrec, finprod_eq_prod_of_fintype, Finset.prod_filter]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h1 : n τ = 1
    · rw [if_pos h1, h1, mul_one]; norm_cast
    · have h0 : n τ = 0 := by
        by_contra h2; simp only [n] at h1 h2; split_ifs at h1 h2 <;> simp_all
      rw [if_neg h1, h0]; simp
  have hx : (χ φ : ZMod l) ^ 2 - a * (χ φ : ZMod l) + ((p : ℤ) : ZMod l) = 0 := by
    have t := tri (st φ hφ.1)
    obtain ⟨f1, f2⟩ := pk.fr P₀ a φ hP₀ hg hl₀ hφ
    rw [f1, f2, hq, ← hχ φ hφ.1] at t
    simpa using t
  have := hL (ZMod l) _ hx
  refine hA T (fun τ => (u τ : ℤ_[l])) hu ?_
  have e2 : PadicInt.toZMod (∏ τ ∈ T, (u τ : ℤ_[l]) ^ (2 * M)) = (χ φ : ZMod l) ^ m := by
    rw [hm, ← Units.val_pow_eq_pow_val, hprod, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp [um]
  rw [e2]
  push_cast
  push_cast at this
  exact this
end EllipticTateModule.ResidualFullImage
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain NumberField Filter Topology WithZero
noncomputable section
namespace EllipticTateModule
namespace SahLemmaCyclotomic
lemma exists_character_extension_trivial_on_range {M K A : Type} [CommGroup M] [CommGroup K] [CommGroup A] [Finite A] [IsCyclic A] (U : Subgroup M)
    (f : K →* M) (l : M →* A) (h : ∀ b ∈ U, ∀ u z, b * f u = z ^ Nat.card A → l (f u) = 1) :
    ∃ μ : M →* A, (∀ u, μ (f u) = 1) ∧ ∀ a ∈ U, μ a = l a := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let e : A ≃* rootsOfUnity (Nat.card A) ℂ :=
    mulEquivOfCyclicCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm
  obtain ⟨m, hm⟩ := ClassFieldsTheory.D.exists_character_extension_of_ker_le ((U.subtype.coprod f).coprod (powMonoidHom (Nat.card A)))
    (((Subgroup.subtype _).comp e.toMonoidHom).comp
      (((l.comp U.subtype).comp (MonoidHom.fst _ K)).comp (MonoidHom.fst _ M))) (by
    rintro ⟨⟨b, u⟩, z⟩ hz
    have e1 : b * f u = z⁻¹ ^ Nat.card A := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left hz
    have := congrArg l e1
    rw [map_mul, h b b.2 u _ e1, map_pow, pow_card_eq_one', mul_one] at this
    simp [this])
  let m' : M →* rootsOfUnity (Nat.card A) ℂ := m.codRestrict _ fun z => by simpa using hm (1, z)
  exact ⟨e.symm.toMonoidHom.comp m', fun u => e.symm_apply_eq.2 (Subtype.ext (by simpa [m'] using hm ((1, u), 1))),
    fun a ha => e.symm_apply_eq.2 (Subtype.ext (by simpa [m'] using hm ((⟨a, ha⟩, 1), 1)))⟩

variable {k : Fld} [NumberField k] {A : Type} [CommGroup A]
def un (v : HeightOneSpectrum (𝓞 k)) (c : A) : (v.adicCompletion k)ˣ →* A :=
  MonoidHom.mk' (fun x => c ^ log (Valued.v (x : v.adicCompletion k))) fun x y => by
    rw [Units.val_mul, Valuation.map_mul, log_mul (by simp) (by simp), zpow_add]
lemma un_eq_one_of_valued_eq_one {v : HeightOneSpectrum (𝓞 k)} (c : A) {x : (v.adicCompletion k)ˣ}
    (h : Valued.v (x : v.adicCompletion k) = 1) : un v c x = 1 := by simp [un, h]

lemma crit [Finite A] [IsCyclic A] (S T : Finset (HeightOneSpectrum (𝓞 k))) (hd : ∀ v ∈ S, v ∉ T)
    (c : HeightOneSpectrum (𝓞 k) → A) (h : ∀ u : kˣ, (∀ v ∉ S, (Nat.card A : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ z, CharactersWithLocalConditions.loc t u = z ^ Nat.card A) → ∏ v ∈ S, c v ^ ord v u = 1) :
    ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      ∀ v ∈ S, UnramHom χ v ∧ FrobVal χ v (c v) := by
  let l : IdeleGroup₄ k →* A := ∏ v ∈ S, (un v (c v)).comp (evI v)
  have hl : ∀ a, l a = ∏ v ∈ S, un v (c v) (evI v a) := fun a => MonoidHom.finsetProd_apply _ _ _
  let U : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ S ⊓ ⨅ t ∈ T, (powMonoidHom (Nat.card A)).range.comap (evI t)
  have hU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T, ∃ z, evI t a = z ^ Nat.card A := fun a => by
    simp [U, Subgroup.mem_iInf, eq_comm]
  obtain ⟨μ, o2, hμ⟩ := exists_character_extension_trivial_on_range U (principalIdele₄ k) l fun b hb u z hz => by
    have e : ∀ v, CharactersWithLocalConditions.loc v u = evI v (principalIdele₄ k u) := fun v => (ideleComponent_principalIdele₂ v u).symm
    have := h u (fun v hv => by
      have := congrArg (fun a => Valued.v (evI v a : v.adicCompletion k)) hz
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mem_idelesUnitOutside₂.1 ((hU b).1 hb).1 v hv,
        one_mul] at this
      rw [ord_eq, dvd_neg, e, this, log_pow]
      exact Dvd.intro _ rfl) fun t ht => by
        obtain ⟨y, hy⟩ := ((hU b).1 hb).2 t ht
        exact ⟨evI t z / y, by rw [div_pow, ← hy, ← map_pow, ← hz, map_mul, e, mul_div_cancel_left]⟩
    simp only [ord_eq, zpow_neg, Finset.prod_inv_distrib, inv_eq_one, e] at this
    exact (hl _).trans this
  obtain ⟨ξ, N, hN, h1, -, -, h3⟩ := exists_gal (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) μ (Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, ∃ y, evI v a = y ^ Nat.card A := (eventually_all_finset T).2 fun v _ =>
      (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact pow_nhds v (Nat.card_pos (α := A)).ne')
    filter_upwards [this, (isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)] with a h ha
    show μ a = 1
    rw [hμ a ((hU a).2 ⟨mem_idelesUnitOutside₂.2 fun v _ => mem_idelesUnitOutside₂.1 ha v id, h⟩), hl]
    exact Finset.prod_eq_one fun v _ => un_eq_one_of_valued_eq_one _ (mem_idelesUnitOutside₂.1 ha v id))) o2
  have hS : ∀ v ∈ S, ∀ b a, IsLocalIdeleAtFinitePlace v b a → μ a = un v (c v) b := fun v hv b a h => by
    rw [hμ a ((hU a).2 ⟨mem_idelesUnitOutside₂.2 fun w hw => by rw [h.ne fun e => hw (by rw [e]; exact hv)]; simp,
      fun t ht => ⟨1, by rw [h.ne fun e => hd v hv (e ▸ ht), one_pow]⟩⟩), hl,
      Finset.prod_eq_single_of_mem v hv fun w _ hw => by rw [h.ne hw, map_one], h.self]
  refine ⟨ξ, N, hN, h1, fun v hv => ⟨fun P hP ho g hg => ?_, fun P hP ho g hg => ?_⟩⟩
  · obtain ⟨w, e, hw⟩ := exists_valued_recL_eq_one_of_mem_inertia weil (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) ⟨k, inferInstance, v, P, hP, ho⟩ ⟨hg, g.2⟩
    obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)
    rw [← h3 v P hP ho w g a e ha, hS v hv _ a ha, un_eq_one_of_valued_eq_one _ hw]
  · obtain ⟨w, e, hw⟩ := exists_valued_weilReciprocityMap_of_isFrob weil (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) ⟨k, inferInstance, v, P, hP, ho⟩ hg
    obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)
    rw [← h3 v P hP ho w g a e ha, hS v hv _ a ha]
    exact (congrArg (fun t => c v ^ log t) hw).trans (by simp)

lemma act_mu {n : ℕ} (hn : n ≠ 0) (g : G) : ∃ a : ℕ, ∀ z : Qb, z ^ n = 1 → g z = z ^ a := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨a, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← ha, pow_right_comm]

lemma sah_lemma₂ {n : ℕ} (hn : n ≠ 0) (hk : ∀ z ∈ k, z ^ n = 1 → z ^ 2 = 1) (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) {y : Qb}
    (hyN : y ∈ k ⊔ AutomorphyLiftingStatement.cyc n) (hy : y ^ n = ((u : k) : Qb)) : (n : ℤ) ∣ 2 * ord v u := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have y0 : y ≠ 0 := by rintro rfl; simp [hn, eq_comm] at hy
  have fu : ∀ g ∈ Gal k, g y ^ n = y ^ n := fun g hg => by rw [← map_pow, hy, mem_Gal.1 hg _ (u : k).2]
  have h1 : (ζ ^ ord v u) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [← hζ.zpow_eq_one_iff_dvd, mul_comm, zpow_mul, zpow_ofNat]
  refine hk _ (mem_of_fixed fun s hs => ?_) h1
  obtain ⟨a, ha⟩ := act_mu hn s
  have hw : s y / y ^ a ∈ k := mem_of_fixed fun t ht => by
    obtain ⟨b, hb⟩ := act_mu hn t
    have e : ((s * t)⁻¹ * (t * s)) y = y := (mem_Gal (k := k ⊔ AutomorphyLiftingStatement.cyc n)).1 (by
      rw [Gal_sup]
      refine ⟨(Gal k).mul_mem (inv_mem (mul_mem hs ht)) (mul_mem ht hs), mem_Gal_cyc.2 fun z hz => (s * t).injective ?_⟩
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha z hz, hb z hz,
        map_pow, map_pow, ha z hz, hb z hz, pow_right_comm]) y hyN
    have e' := congrArg (s * t) e
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at e'
    have e2 := ha (t y / y) (by rw [div_pow, fu t ht, div_self (pow_ne_zero _ y0)])
    have : t y ≠ 0 := by simpa
    have : s y ≠ 0 := by simpa
    rw [map_div₀, div_pow] at e2
    rw [map_div₀, map_pow, e']
    field_simp at e2 ⊢
    linear_combination e2
  let w : kˣ := Units.mk0 ⟨_, hw⟩ fun e => by simpa [y0] using congrArg Subtype.val e
  have e : w ^ n * u ^ a = u := Units.ext (Subtype.ext (by
    change (s y / y ^ a) ^ n * ((u : k) : Qb) ^ a = (u : k)
    rw [div_pow, fu s hs, ← hy, pow_right_comm, div_mul_cancel₀ _ (by simp [y0])]))
  have e1 := congrArg (ord v) e
  rw [ord_mul, ord_pow, ord_pow] at e1
  rw [ha _ h1, ← zpow_natCast, ← zpow_mul]
  conv_rhs => rw [← e1, zpow_add₀ (hζ.ne_zero hn), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul, mul_comm]
end SahLemmaCyclotomic
open SahLemmaCyclotomic

theorem gw (hCh : CharactersWithLocalConditions.Chebotarev) : T.GrunwaldWangUnramified := by
  intro k A _ _ _ S c B hk _ hμ hS
  have := nf k
  have hn : 0 < Nat.card A := Nat.card_pos
  set n := Nat.card A
  have := fd_cyc hn
  have hN : GalOver k (k ⊔ AutomorphyLiftingStatement.cyc n) := ⟨le_sup_left, fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    refine ⟨(Gal k).mul_mem (mul_mem hg hh.1) (inv_mem hg), mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Gal_cyc.1 hh.2 _ (by rw [← map_pow, hz, map_one]),
      ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩
  have hB : ∀ p ∈ B.filter Nat.Prime ∪ n.primeFactors, p.Prime := fun p hp =>
    (Finset.mem_union.1 hp).elim (fun h => (Finset.mem_filter.1 h).2) Nat.prime_of_mem_primeFactors
  obtain ⟨S', hS'⟩ := exists_places k _ hB
  have hm : ∀ (P : Ideal Zb) [P.IsMaximal], ¬ Off B P → placeUnderMaximalIdeal₃ k P ∈ S' := fun P _ h => by
    simp only [Off, not_forall, not_not] at h
    obtain ⟨p, h1, h2, h3⟩ := h
    exact (hS' _).2 ⟨p, by simp [h1, h2], (nat_mem_under k P p).2 h3⟩
  obtain ⟨U, hU⟩ := vFinite k n hn S'
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hn
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hCh hN.1 _ hB (y u)
  let c' : HeightOneSpectrum (𝓞 k) → A := fun v =>
    if h : ∃ P ∈ S, P.under (𝓞 k) = v.asIdeal then c h.choose else 1
  obtain ⟨ξ, N, h0, h1, h2⟩ := crit S' (U.image fun u => placeUnderMaximalIdeal₃ k (Q u)) (fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hS' _).1 hv
    exact hQB u p hp ((nat_mem_under k _ p).1 h)) c' fun u hu hT => by
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ k ⊔ AutomorphyLiftingStatement.cyc n := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (r := n) (fun h => ?_) u₀
          (z / CharactersWithLocalConditions.loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · obtain ⟨p, hp, h⟩ := exists_prime_mem hn.ne' h
          exact hQB u₀ p (Finset.mem_union_right _ hp) h
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact mem_Gal_cyc.1 (Gal_anti le_sup_right (hQs u₀ hφ)) _ (congrArg (fun x : Zb => (x : Qb)) he)
      have e1 := mul_mem hyN (hN.1 (b : k).2)
      have e2 : (y u₀ * ((b : k) : Qb)) ^ n = ((u₀ * b ^ n : kˣ) : k) := by rw [mul_pow, hy]; simp
      refine Finset.prod_eq_one fun v _ => ?_
      simp only [c']
      split_ifs with h
      · obtain ⟨hP, -, ⟨d, hd⟩ | hd, -⟩ := hS _ h.choose_spec.1
        · rw [hd, ← sq, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one]
          exact (Int.natCast_dvd_natCast.2 (orderOf_dvd_natCard d)).trans (sah_lemma₂ hn.ne' hμ v _ e1 e2)
        · rw [← orderOf_dvd_iff_zpow_eq_one]
          refine (Int.natCast_dvd_natCast.2 (orderOf_dvd_natCard _)).trans ?_
          rw [← show placeUnderMaximalIdeal₃ k h.choose = v from HeightOneSpectrum.ext h.choose_spec.2]
          refine dvd_ord hN (fun g hg => ?_) _ e1 e2
          rw [Gal_sup]
          refine ⟨hg.2, mem_Gal_cyc.2 fun z hz => ?_⟩
          exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ hd
            (z := ⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩) (RingOfIntegers.ext hz) hg.1)
      · simp
  refine ⟨fun g => if h : g ∈ Gal k then ξ ⟨g, h⟩ else 1, ⟨fun a ha b hb => ?_, N, h0, fun g hg => ?_⟩,
    fun P hP hO g hg => ?_, fun P hP φ hφ => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  · exact (dif_pos hg.1).trans (h1 _ hg.2)
  · exact (dif_pos hg.2).trans ((h2 _ (hm P hO)).1 P hP rfl _ hg.1)
  · obtain ⟨hM, hO, -, -⟩ := hS P hP
    have h : ∃ P' ∈ S, P'.under (𝓞 k) = (placeUnderMaximalIdeal₃ k P).asIdeal := ⟨P, hP, rfl⟩
    have := (hS _ h.choose_spec.1).1
    refine (dif_pos hφ.1).trans (((h2 _ (hm P hO)).2 P hM rfl _ hφ).trans ((dif_pos h).trans ?_))
    rw [(hS _ h.choose_spec.1).2.2.2 P hP (trans_primes k _ _ h.choose_spec.2)]
end EllipticTateModule
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {l : ℕ} [Fact l.Prime]
lemma exists_padic_eq_of_decomposition_le {j : Qb →+* Ql l} {P : Ideal Zb} {N : Fld} (h : PadicHodge.Ind j P) (hd : Dec P ≤ Gal N) {z : Qb} (hz : z ∈ N) :
    ∃ y : ℚ_[l], algebraMap ℚ_[l] (Ql l) y = j z := by
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[l]) (j z)).2 fun g => by
    have : PadicHodge.res j g ∈ Dec P := (PadicHodge.res_homeo h).2 ▸ ⟨g, rfl⟩
    rw [← PadicHodge.res_spec, mem_Gal.1 (hd this) z hz])
  exact ⟨y, hy⟩
lemma isometry_algebraMap_padic_closure : Isometry (algebraMap ℚ_[l] (Ql l)) :=
  AddMonoidHomClass.isometry_of_norm _ fun x => norm_algebraMap' _ x
lemma isClosed_range_algebraMap_padic₅ : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l))) :=
  isometry_algebraMap_padic_closure.isUniformInducing.isComplete_range.isClosed
def zq (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Ql l := (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom
lemma zq_injective₂ : Function.Injective (zq l) := fun _ _ h => Subtype.ext (isometry_algebraMap_padic_closure.injective h)
lemma lift_Z {z : Ql l} (h : z ∈ Set.range (algebraMap ℚ_[l] (Ql l))) (h1 : ‖z‖ = 1) :
    ∃ u : ℤ_[l]ˣ, zq l u = z := by
  obtain ⟨y, rfl⟩ := h
  rw [norm_algebraMap'] at h1
  have u := (PadicInt.isUnit_iff (z := ⟨y, h1.le⟩)).2 h1
  exact ⟨u.unit, rfl⟩
lemma hensel (h2 : l ≠ 2) (u : ℤ_[l]ˣ) (h : ‖(u : ℤ_[l]) - 1‖ < 1) : IsSquare u := by
  have n2 : ‖(2 : ℤ_[l])‖ = 1 := by
    rw [← Nat.cast_ofNat, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out) Nat.prime_two).2 h2
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := l) (F := Polynomial.X ^ 2 - Polynomial.C (u : ℤ_[l])) (a := 1) (by
    have : (1 : ℤ_[l]) + 1 = 2 := by norm_num
    simp [this, n2, ← norm_neg (1 - (u : ℤ_[l]))]; simpa using h)
  have e : z * z = u := by simpa [sub_eq_zero, sq] using hz
  have zu : IsUnit z := isUnit_of_mul_isUnit_left (e ▸ u.isUnit)
  exact ⟨zu.unit, Units.ext (by simpa using e.symm)⟩
lemma mem_of_isClosed_of_frobenius_inv_mem (hc : Chebotarev) {k : Fld} [fd : FiniteDimensional ℚ k] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    {Z : Set (Gal k)} (hZ : IsClosed Z)
    (e : ∀ P : Ideal Zb, P.IsMaximal → (∀ p ∈ B, (p : Zb) ∉ P) → ∀ φ : Gal k, IsFrob k P φ → φ⁻¹ ∈ Z) (g) :
    g ∈ Z := by
  by_contra ne
  have o : Subtype.val '' Zᶜ ∈ 𝓝 (g : G) :=
    ((isOpen_Gal k).isOpenMap_subtype_val _ hZ.isOpen_compl).mem_nhds ⟨g, ne, rfl⟩
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.tendsto (by rwa [one_mul]))
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hc k M c1 (c3.over (le_sup_left.trans c2)) g⁻¹ (inv_mem g.2) B hB
  obtain ⟨x, hx, ex⟩ := hs (Gal_anti (le_sup_right.trans c2) p4)
  simp only [inv_mul_cancel_right] at ex
  exact hx (by convert e P p1 p2 ⟨φ, p3.1⟩ p3; exact Subtype.ext ex)
lemma small_N {k : Fld} {s : Set (Gal k)} (hs : s ∈ 𝓝 1) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k,
    (g : G) ∈ Gal N → g ∈ s := by
  rw [nhds_subtype_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, h⟩ := hs
  obtain ⟨N, hN, h3⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 ht
  exact ⟨N, hN, fun g hg => h (h3 hg)⟩
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
  {μ : IdeleGroup₄ k →* Qbˣ} {ρ : HeightOneSpectrum (𝓞 k)} {N : Fld} {j : Qb →+* Ql l} {P₀ : Ideal Zb}
structure Dat (r : ℕ) [Fact r.Prime] (δ : k) (σ : k ≃ₐ[ℚ] k) (μ : IdeleGroup₄ k →* Qbˣ) (ρ : HeightOneSpectrum (𝓞 k))
    (N : Fld) (j : Qb →+* Ql l) (P₀ : Ideal Zb) : Prop where
  q : Q r δ σ
  mu : IsQuadraticSymbolIdeleCharacter r (algebraMap k Qb) ρ μ
  hN : ∀ a, (μ a : Qb) ∈ N
  kN : k ≤ N
  ind : PadicHodge.Ind j P₀
  lP : (l : Zb) ∈ P₀
  dec : Dec P₀ ≤ Gal N
  hs : ∀ s : G, s ∉ Gal k → ∀ a : k, (σ a : Qb) = s a
  lr : l ≠ r
  l2 : l ≠ 2
  nml : ∀ s g : G, g ∈ Gal k → s * g * s⁻¹ ∈ Gal k
  spl : EllipticTateModule.SplC l N
abbrev sj (j : Qb →+* Ql l) (k : Fld) : k →+* Ql l := j.comp (algebraMap k Qb)
def mj (j : Qb →+* Ql l) (μ : IdeleGroup₄ k →* Qbˣ) : IdeleGroup₄ k →* (Ql l)ˣ := (Units.map j.toMonoidHom).comp μ
def ml (j : Qb →+* Ql l) (μ : IdeleGroup₄ k →* Qbˣ) : IdeleGroup₄ k →* (Ql l)ˣ := lAt (sj j k) / mj j μ
lemma coe_ml_eq_lAt_div (a : IdeleGroup₄ k) : (ml j μ a : Ql l) = lAt (sj j k) a / j (μ a) := by simp [ml, mj, div_eq_mul_inv]
lemma IsQuadraticSymbolIdeleCharacter.cont {i : k →+* Qb} (h : IsQuadraticSymbolIdeleCharacter r i ρ μ) : Continuous (mj j μ) := by
  refine cont_of_ker _ (s := (IdelesUnitOutside₂ ∅ ⊓ (PrincipalUnits₅ ρ (-1)).comap (evI ρ) : Subgroup (IdeleGroup₄ k)))
    (((isOpen_idelesUnitOutside ∅).inter ((isOpen_principalUnits₃ ρ (-1)).preimage (continuous_ideleComponent₄ ρ))).mem_nhds
      (show (1 : IdeleGroup₄ k) ∈ (IdelesUnitOutside₂ ∅ ⊓ (PrincipalUnits₅ ρ (-1)).comap (evI ρ) : Subgroup (IdeleGroup₄ k)) from one_mem _)) fun a ⟨h1, h2⟩ => ?_
  have := h.un a h1 1 (by
    have := h2.2; simp only [Int.cast_one]
    exact this.trans_lt (WithZero.exp_lt_exp.2 (by norm_num) |>.trans_eq WithZero.exp_zero))
  ext; simp [mj, this]
lemma Dat.heckeCharacter_principal_eq_one (D : Dat r δ σ μ ρ N j P₀) (x : kˣ) : ml j μ (principalIdele₄ k x) = 1 := Units.ext (by
  rw [coe_ml_eq_lAt_div, lAt_principal, D.mu.pr]; exact div_self ((map_ne_zero (sj j k)).2 x.ne_zero))
lemma Dat.inf (D : Dat r δ σ μ ρ N j P₀) (x) : ml j μ ((x, 1) : IdeleGroup₄ k) = 1 := by
  have h : ((x, 1) : IdeleGroup₄ k) ∈ IdelesUnitOutside₂ ∅ := mem_idelesUnitOutside₂.2 fun w _ => by rw [ideleComponent_infinite_eq_one₂]; simp
  ext; rw [coe_ml_eq_lAt_div, lAt_inf, D.mu.one h (ideleComponent_infinite_eq_one₂ ρ x)]; simp
lemma Dat.cont (D : Dat r δ σ μ ρ N j P₀) : Continuous (ml j μ) :=
  (show Continuous (lAt (sj j k)) from (Continuous.units_map _ (exists_ellAdicCharacterLocal (sj j k)).choose_spec.choose_spec.1).comp
    (continuous_ideleComponent₄ _)).div' D.mu.cont |>.congr fun _ => rfl
lemma Dat.rng (D : Dat r δ σ μ ρ N j P₀) {z : Qb} (hz : z ∈ N) : j z ∈ Set.range (algebraMap ℚ_[l] (Ql l)) :=
  let ⟨y, hy⟩ := exists_padic_eq_of_decomposition_le D.ind D.dec hz; ⟨y, hy⟩
lemma Dat.rng_l (D : Dat r δ σ μ ρ N j P₀) (a : IdeleGroup₄ k) : (ml j μ a : Ql l) ∈ Set.range (algebraMap ℚ_[l] (Ql l)) := by
  obtain ⟨v, τ, hτ⟩ := exists_ellAdicCharacterLocal (sj j k)
  have h1 : τ (evI v a) ∈ Set.range (algebraMap ℚ_[l] (Ql l)) :=
    (HeightOneSpectrum.denseRange_algebraMap k v).induction_on (p := fun y => τ y ∈ _) (evI v a : FinitePlaceCompletion v)
      (isClosed_range_algebraMap_padic₅.preimage hτ.1) fun y => by
        rw [← RingHom.comp_apply, hτ.2]; exact D.rng (D.kN y.2)
  obtain ⟨y1, e1⟩ := h1
  obtain ⟨y2, e2⟩ := D.rng (D.hN a)
  rw [coe_ml_eq_lAt_div, hτ.lAt, ← e1, ← e2, ← map_div₀]
  exact ⟨_, rfl⟩
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
  {μ : IdeleGroup₄ k →* Qbˣ} {ρ : HeightOneSpectrum (𝓞 k)} {N : Fld} {j : Qb →+* Ql l} {P₀ : Ideal Zb}
lemma lAt_ne {σ : k →+* Ql l} {v : HeightOneSpectrum (𝓞 k)} (h : v ≠ (exists_ellAdicCharacterLocal σ).choose) (b) : lAt σ (atF v b) = 1 := by
  ext; simp [lAt, (localIdele_spec v b).ne (Ne.symm h)]
lemma coe_ml_atF_eq_inv_of_not_mem (h : (l : 𝓞 k) ∉ (v : HeightOneSpectrum (𝓞 k)).asIdeal) (b) :
    (ml j μ (atF v b) : Ql l) = (j (μ (atF v b)))⁻¹ := by rw [coe_ml_eq_lAt_div, embeddingCharacter_localIdele_eq_one_of_not_mem _ h]; simp
variable [IsCMField k] {θ : Gal k →* (Ql l)ˣ}
lemma Dat.val (D : Dat r δ σ μ ρ N j P₀) (hc : Continuous θ) (hθ : hecke k θ = ml j μ) (g : Gal k) :
    ∃ u : ℤ_[l]ˣ, zq l u = θ g := by
  obtain ⟨a, ha⟩ := phi_surj ClassFieldsTheory.classFieldTheory_of_reciprocity g
  have e := hecke_spec hc a g ha
  rw [hθ] at e
  refine lift_Z ?_ (le_antisymm (norm_le hc g) ?_)
  · obtain ⟨y, hy⟩ := D.rng_l a
    exact ⟨y⁻¹, by rw [map_inv₀, hy, e]; simp⟩
  · have e1 : ‖(θ g : Ql l)‖ * ‖(θ g⁻¹ : Ql l)‖ = 1 := by
      rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, NormOneClass.norm_one]
    nlinarith [norm_le hc g⁻¹, norm_nonneg (θ g : Ql l)]
lemma recL_valued_eq_exp_deg (hc : Continuous θ) (hθ : hecke k θ = ml j μ) {v : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 k) = v.asIdeal) {g : G} (hg : g ∈ WW k P) :
    ext1 θ g = ml j μ (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, hg⟩)) ∧
    Valued.v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, hg⟩ : FinitePlaceCompletion v) = WithZero.exp (deg k P g) :=
  ⟨(hθ ▸ loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity hc v P hP ho ⟨g, hg⟩).symm, rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, hg⟩⟩
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
  {μ : IdeleGroup₄ k →* Qbˣ} {ρ : HeightOneSpectrum (𝓞 k)} {N : Fld} {j : Qb →+* Ql l} {P₀ : Ideal Zb}
  [IsCMField k] {θ : Gal k →* (Ql l)ˣ}
lemma nat_smul {n : ℕ} {s : G} {P : Ideal Zb} : (n : Zb) ∈ s • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show s⁻¹ • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) n]
lemma eps_inv' (g : G) : eps l g⁻¹ = (eps l g)⁻¹ := by
  have h1 := eps_mul' (l := l) 1 1
  rw [mul_one] at h1
  have e1 : eps l (1 : G) = 1 := (mul_right_eq_self₀.1 h1.symm).resolve_right (AutomorphyLiftingStatement.eps_ne _)
  have := eps_mul' (l := l) g g⁻¹
  rw [mul_inv_cancel, e1] at this
  exact eq_inv_of_mul_eq_one_right this.symm
lemma Dat.frobenius_mul_conj_eq_eps (D : Dat r δ σ μ ρ N j P₀) (hc : Continuous θ) (hθ : hecke k θ = ml j μ) {s : G} (hs : s ∉ Gal k)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hr : (r : Zb) ∉ P) (h2 : ((2 : ℕ) : Zb) ∉ P) (φ : Gal k)
    (hφ : IsFrob k P φ) : (θ φ : Ql l) * θ ⟨s * φ * s⁻¹, D.nml s φ φ.2⟩ = eps l φ := by
  obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
  have hP' : (s • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  obtain ⟨v', ho'⟩ : ∃ v' : HeightOneSpectrum (𝓞 k), (s • P).under (𝓞 k) = v'.asIdeal :=
    ⟨(ptP k inferInstance _ hP').v, rfl⟩
  let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
  let x' : WeilDeligneTheory.Pt := ⟨k, inferInstance, v', s • P, hP', ho'⟩
  obtain ⟨F, t⟩ := exists_localTransport (x := x) (x' := x') (σ := σ.toRingEquiv) (D.hs s hs) rfl
  have hf : IsFrob k (s • P) (s * φ * s⁻¹) := t.frob (by simpa [mul_assoc] using hφ)
  have := hP
  obtain ⟨a1, a2⟩ := recL_valued_eq_exp_deg hc hθ hP ho (mem_weilGroup_of_isFrob hφ)
  obtain ⟨b1, b2⟩ := recL_valued_eq_exp_deg hc hθ hP' ho' (mem_weilGroup_of_isFrob hf)
  rw [deg_frob hφ] at a2
  rw [deg_frob hf] at b2
  have e := D.q.frob D.mu t.ov (mt (mem_over ho).2 hr) (mt (mem_over ho).2 h2) a2 b2
  have e' := congrArg j e
  rw [ext1_mem _ φ.2] at a1
  rw [ext1_mem _ (D.nml s φ φ.2)] at b1
  have q : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := (weil.phi x).2.2.2
  rw [show θ ⟨_, _⟩ = θ φ from rfl] at a1
  rw [a1, b1, coe_ml_atF_eq_inv_of_not_mem (mt (mem_over ho).2 hl), coe_ml_atF_eq_inv_of_not_mem (mt (mem_over ho').2 (mt nat_smul.1 hl)), eps_W hl (mem_weilGroup_of_isFrob hφ),
    deg_frob hφ, q, zpow_one]
  simp only [map_mul, map_natCast, map_one] at e'
  rw [← mul_inv]
  exact (eq_inv_of_mul_eq_one_right e').symm
lemma Dat.nrm (D : Dat r δ σ μ ρ N j P₀) (hc : Continuous θ) (hθ : hecke k θ = ml j μ) {s : G} (hs : s ∉ Gal k)
    (g : Gal k) : (θ g : Ql l) * θ ⟨s * g * s⁻¹, D.nml s g g.2⟩ = eps l g := by
  have c1 : Continuous fun g : Gal k => (⟨s * g * s⁻¹, D.nml s g g.2⟩ : Gal k) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hp : ∀ p ∈ ({l, r, 2} : Finset ℕ), p.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl)
    exacts [Fact.out, Fact.out, Nat.prime_two]
  refine mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) {l, r, 2} hp (Z := {g | (θ g : Ql l) * θ ⟨s * g * s⁻¹, D.nml s g g.2⟩ = eps l g})
    (isClosed_eq ((Units.continuous_val.comp (hc.comp continuous_id)).mul (Units.continuous_val.comp (hc.comp c1)))
      ((GaloisComparison.eps_cont l).comp continuous_subtype_val)) (fun P hP hB φ hφ => ?_) g
  have := D.frobenius_mul_conj_eq_eps hc hθ hs hP (hB l (by simp)) (hB r (by simp)) (hB 2 (by simp)) φ hφ
  have e : (⟨s * (φ⁻¹ : Gal k) * s⁻¹, D.nml s _ (φ⁻¹ : Gal k).2⟩ : Gal k) = (⟨s * φ * s⁻¹, D.nml s φ φ.2⟩ : Gal k)⁻¹ :=
    Subtype.ext (by simp [mul_assoc])
  show (θ φ⁻¹ : Ql l) * θ ⟨s * (φ⁻¹ : Gal k) * s⁻¹, _⟩ = eps l (φ⁻¹ : Gal k)
  rw [e, map_inv, map_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, ← mul_inv, this, Subgroup.coe_inv, eps_inv']
lemma Dat.ine (D : Dat r δ σ μ ρ N j P₀) (hc : Continuous θ) (hθ : hecke k θ = ml j μ) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 k)} (ho : P.under (𝓞 k) = v.asIdeal) (hr : (r : Zb) ∉ P)
    (hL : ∀ b, lAt (sj j k) (atF v b) = 1) {g : G} (hg : g ∈ LocalInertiaGroup k P) : ext1 θ g = 1 := by
  have := hP
  obtain ⟨a1, a2⟩ := recL_valued_eq_exp_deg hc hθ hP ho (localInertiaGroup_le_weilGroup hg)
  rw [deg_eq_zero_of_mem_localInertiaGroup hg] at a2
  rw [a1]
  ext
  rw [coe_ml_eq_lAt_div, hL, D.mu.at (mt (mem_over ho).2 hr) (a2.trans WithZero.exp_zero)]
  simp
lemma Dat.split (D : Dat r δ σ μ ρ N j P₀) {s : G} (hs : s ∉ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    {v : HeightOneSpectrum (𝓞 k)} (ho : P.under (𝓞 k) = v.asIdeal) (ho' : (s • P).under (𝓞 k) = v.asIdeal) : False := by
  have hP' : (s • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  obtain ⟨t1, t2⟩ := weil.mv ⟨k, inferInstance, v, P, hP, ho⟩ ⟨k, inferInstance, v, s • P, hP', ho'⟩ le_rfl ho'
  set t := WeilDeligneTheory.mv ⟨k, inferInstance, v, P, hP, ho⟩ ⟨k, inferInstance, v, s • P, hP', ho'⟩
  have : t⁻¹ * s ∈ Dec P := by
    change (t⁻¹ * s) • P = P
    rw [mul_smul, show s • P = t • P from t2, inv_smul_smul]
  exact hs ((Subgroup.mul_mem_cancel_left _ (inv_mem t1)).1 (Gal_anti D.kN (D.spl P hP hl this)))
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {r : ℕ} [Fact r.Prime] {δ : k} {σ : k ≃ₐ[ℚ] k}
  {μ : IdeleGroup₄ k →* Qbˣ} {ρ : HeightOneSpectrum (𝓞 k)} {N : Fld} {j : Qb →+* Ql l} {P₀ : Ideal Zb}
  [IsCMField k] {θ : Gal k →* (Ql l)ˣ}
lemma norm_zq_eq_norm (x : ℤ_[l]) : ‖zq l x‖ = ‖x‖ := norm_algebraMap' _ (x : ℚ_[l])
lemma two_primes {p p' : ℕ} (h : p.Prime) (h' : p'.Prime) (ne : p ≠ p') {P : Ideal Zb} (hP : P.IsMaximal)
    (a : (p : Zb) ∈ P) (b : (p' : Zb) ∈ P) : False := by
  obtain ⟨x, y, e⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h h').2 ne)).map (Int.castRingHom Zb)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ (by simpa using a))
    (P.mul_mem_left _ (by simpa using b))))
lemma small_th (hc : Continuous θ) (n : ℕ) : ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ h : Gal k, (h : G) ∈ Gal N' →
    ‖(θ h : Ql l) - 1‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := by
  have p : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨N', f, h⟩ := small_N (k := k) (s := {h | ‖(θ h : Ql l) - 1‖ < (l : ℝ) ^ (-(n : ℤ))})
    ((isOpen_lt (((Units.continuous_val.comp hc).sub continuous_const).norm) continuous_const).mem_nhds (by simp; positivity))
  exact ⟨N', f, fun g hg => (h g hg).le⟩
theorem Dat.main (D : Dat r δ σ μ ρ N j P₀) {s₀ : G} (h₀ : s₀ ∉ Gal k) (B : Finset ℕ)
    (hsq : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)), P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P → ¬ Off B P →
      P.under (𝓞 k) = v.asIdeal → ∀ b, ∃ y ∈ N, (μ (atF v b) : Qb) = y ^ 2) :
    ∃ ψ : G → ℤ_[l]ˣ, IsCMTypeCharacter ⊥ k ψ ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P →
      (∀ g ∈ Ine P ⊓ Gal k, ψ g = 1) ∧ (¬ Off B P → ∀ g ∈ AutomorphyLiftingStatement.loc k P, IsSquare (ψ g)) := by
  obtain ⟨θ, hc, hθ⟩ := gal_of_hecke ClassFieldsTheory.classFieldTheory_of_reciprocity (ml j μ) D.cont D.heckeCharacter_principal_eq_one D.inf
  choose u hu using D.val hc hθ
  let ψ : G → ℤ_[l]ˣ := fun g => if h : g ∈ Gal k then u ⟨g, h⟩ else 1
  have e : ∀ g (h : g ∈ Gal k), zq l (ψ g) = θ ⟨g, h⟩ := fun g h => by simp only [ψ, dif_pos h]; exact hu _
  have inj : ∀ a b : ℤ_[l]ˣ, zq l a = zq l b → a = b := fun a b h => Units.ext (zq_injective₂ h)
  have hom : IsHom (Gal k) ψ := fun a ha b hb => inj _ _ (by
    rw [Units.val_mul, map_mul, e _ (mul_mem ha hb), e _ ha, e _ hb, ← Units.val_mul, ← map_mul]; rfl)
  have one : ∀ g, g ∈ Gal k → ext1 θ g = 1 → ψ g = 1 := fun g h h1 => inj _ _ (by
    rw [e _ h, ← ext1_mem (⇑θ) h, h1]; simp)
  have nr : ∀ s, s ∉ Gal k → ∀ g ∈ Gal k, ψ g * ψ (s * g * s⁻¹) = ez l g := fun s hs g hg => inj _ _ (by
    rw [Units.val_mul, map_mul, e _ hg, e _ (D.nml s g hg)]
    exact D.nrm hc hθ hs ⟨g, hg⟩)
  have dk : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, g ∈ LocalInertiaGroup k P := fun P hP hl g hg =>
    ⟨hg, Gal_anti D.kN (D.spl P hP hl (Ine_le_Dec P hg))⟩
  have hrl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (r : Zb) ∉ P := fun P hP a b =>
    two_primes Fact.out Fact.out D.lr hP a b
  have fin1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k, ψ g = 1 :=
    fun P hP hl hr g hg => by
      obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
      exact one g hg.2 (D.ine hc hθ hP ho hr (embeddingCharacter_localIdele_eq_one_of_not_mem _ (mt (mem_over ho).2 hl)) hg)
  refine ⟨ψ, ⟨⟨hom, fun n => ?_⟩, fun s _ hs g hg => nr s hs g hg, fun P hP hl => ?_, {l, r}, fun P hP hB => ?_⟩, fun P hP hl hr =>
    ⟨fin1 P hP hl hr, fun hB g hg => ?_⟩⟩
  · obtain ⟨N', f, h⟩ := small_th hc n
    refine ⟨N', f, fun g hg => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 ?_)⟩
    have := h ⟨g, hg.1⟩ hg.2
    rwa [← e g hg.1, ← map_one (zq l), ← map_sub, norm_zq_eq_norm] at this
  · obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
    by_cases hv : v = (exists_ellAdicCharacterLocal (sj j k)).choose
    · left
      intro g hg
      have hP' : (s₀ • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s₀)
      obtain ⟨v', ho'⟩ : ∃ v' : HeightOneSpectrum (𝓞 k), (s₀ • P).under (𝓞 k) = v'.asIdeal :=
        ⟨(ptP k inferInstance _ hP').v, rfl⟩
      have hg' := dk P hP hl g hg
      have m : s₀ * g * s₀⁻¹ ∈ LocalInertiaGroup k (s₀ • P) := ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hg), D.nml _ _ hg'.2⟩
      have := one _ m.2 (D.ine hc hθ hP' ho' (mt nat_smul.1 (hrl P hP hl))
        (lAt_ne fun e => D.split h₀ hP hl ho (ho'.trans (by rw [e, hv]))) m)
      simpa [this] using nr s₀ h₀ g hg'.2
    · right
      exact fun g hg => one g (dk P hP hl g hg).2 (D.ine hc hθ hP ho (hrl P hP hl) (lAt_ne hv) (dk P hP hl g hg))
  · refine fin1 P hP (hB l (by simp) Fact.out) (hB r (by simp) Fact.out)
  · obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
    obtain ⟨N', f, hN'⟩ := small_th hc 1
    have := hP
    obtain ⟨w, hw, hn⟩ := weil.dense ⟨k, inferInstance, v, P, hP, ho⟩ N' f g hg
    have hwk : w ∈ Gal k := (weilGroup_le_loc hw).2
    have hh : w⁻¹ * g ∈ Gal k := mul_mem (inv_mem hwk) hg.2
    rw [show g = w * (w⁻¹ * g) by group, hom _ hwk _ hh]
    refine IsSquare.mul ?_ (hensel D.l2 _ ?_)
    · obtain ⟨a1, -⟩ := recL_valued_eq_exp_deg hc hθ hP ho hw
      obtain ⟨y, hy, ey⟩ := hsq P v hP hl hr hB ho (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨w, hw⟩)
      obtain ⟨t, ht⟩ := D.rng hy
      have e1 : zq l (ψ w) = algebraMap ℚ_[l] (Ql l) t⁻¹ ^ 2 := by
        rw [e w hwk, ← ext1_mem (⇑θ) hwk, a1, coe_ml_atF_eq_inv_of_not_mem (mt (mem_over ho).2 hl), ey, map_pow, ← ht, map_inv₀, inv_pow]
      have e2 : ‖algebraMap ℚ_[l] (Ql l) t⁻¹‖ = 1 := by
        have := congrArg norm e1
        rw [norm_zq_eq_norm, PadicInt.isUnit_iff.1 (ψ w).isUnit, norm_pow] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this.symm
      obtain ⟨u₀, e3⟩ := lift_Z ⟨_, rfl⟩ e2
      exact ⟨u₀, inj _ _ (by rw [e1, ← e3, Units.val_mul, map_mul, _root_.sq])⟩
    · have := hN' ⟨_, hh⟩ hn
      rw [← e _ hh, ← map_one (zq l), ← map_sub, norm_zq_eq_norm] at this
      refine this.trans_lt ?_
      have p : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
      simpa using inv_lt_one_of_one_lt₀ p
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.ImaginaryQuadraticHeckeChar
variable {r : ℕ} {δ : Qb}
abbrev Mq (δ : Qb) : Fld := IntermediateField.adjoin ℚ {δ}
lemma no_real {z : ℂ} (hr : 0 < r) (h : z ^ 2 = -(r : ℂ)) (e : (starRingEnd ℂ) z = z) : False := by
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.1 e
  have : x ^ 2 = -(r : ℝ) := by exact_mod_cast h
  have : (0 : ℝ) < r := by exact_mod_cast hr
  nlinarith [sq_nonneg x]
lemma exists_s (hr : 0 < r) (h : δ ^ 2 = -(r : Qb)) : ∃ s : G, s ∉ Gal (Mq δ) := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  refine ⟨c, fun m => no_real (z := φ δ) hr (by rw [← map_pow, h]; simp) ?_⟩
  rw [← hc, mem_Gal_adjoin.1 m]
lemma s_neg (h : δ ^ 2 = -(r : Qb)) {s : G} (hs : s ∉ Gal (Mq δ)) : s δ = -δ := by
  have : (s δ) ^ 2 = δ ^ 2 := by rw [← map_pow, h]; simp
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 this).resolve_left fun e => hs (mem_Gal_adjoin.2 e)
lemma imaginaryQuadratic₂ (hr : 0 < r) (h : δ ^ 2 = -(r : Qb)) : ImaginaryQuadratic (Mq δ) := ⟨r, δ, hr, h, rfl⟩
lemma s_mem (hr : 0 < r) (h : δ ^ 2 = -(r : Qb)) (s : G) {x : Qb} (hx : x ∈ (Mq δ)) : s x ∈ (Mq δ) := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (Mq δ)]
  rintro ⟨t, ht⟩
  have e : (s⁻¹ * t * s) x = x := mem_Gal.1 ((imaginaryQuadratic₂ hr h).conj s ht) x hx
  have h2 : s⁻¹ (s x) = x := by rw [← AlgEquiv.mul_apply]; simp
  exact (s⁻¹).injective (e.trans h2.symm)
lemma exists_conjugation_adjoinElementField (hr : 0 < r) (h : δ ^ 2 = -(r : Qb)) {s₀ : G} (h₀ : s₀ ∉ Gal (Mq δ)) :
    ∃ σ : (Mq δ) ≃ₐ[ℚ] (Mq δ), ∀ s, s ∉ Gal (Mq δ) → ∀ a : (Mq δ), (σ a : Qb) = s a := by
  have : FiniteDimensional ℚ (Mq δ) := fd_adjoin δ
  let f : (Mq δ) →ₐ[ℚ] (Mq δ) := (s₀.toAlgHom.comp (Mq δ).val).codRestrict (Mq δ).toSubalgebra fun x => s_mem hr h s₀ x.2
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun s hs a => ?_⟩
  have m : s₀⁻¹ * s ∈ Gal (Mq δ) := mem_Gal_adjoin.2 (by
    have h2 : s₀⁻¹ (s₀ δ) = δ := by rw [← AlgEquiv.mul_apply]; simp
    rw [s_neg h h₀, map_neg] at h2
    rw [AlgEquiv.mul_apply, s_neg h hs, map_neg, h2])
  have e : s₀ ((s₀⁻¹ * s) a) = s a := by rw [← AlgEquiv.mul_apply]; simp
  rw [← e, mem_Gal.1 m a a.2]
  rfl
lemma fr_le (h : δ ^ 2 = -(r : Qb)) : Module.finrank ℚ (Mq δ) ≤ 2 := by
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral δ)]
  have : Polynomial.aeval δ (Polynomial.X ^ 2 + Polynomial.C (r : ℚ)) = 0 := by simp [h]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ δ this) ?_).trans ?_
  · exact (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero
  · exact (Polynomial.natDegree_X_pow_add_C).le
lemma cm [NumberField (Mq δ)] (hr : 0 < r) (h : δ ^ 2 = -(r : Qb)) {σ : (Mq δ) ≃ₐ[ℚ] (Mq δ)}
    (hs : σ ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩ = -⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩) :
    IsCMField (Mq δ) := by
  set d : (Mq δ) := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have d2 : d ^ 2 = -(r : (Mq δ)) := Subtype.ext (by simpa using h)
  have d0 : d ≠ 0 := fun e => by
    rw [e] at d2
    exact (Nat.cast_ne_zero.2 hr.ne') (by simpa using d2.symm : (r : (Mq δ)) = 0)
  refine cm_of σ (fun φ x => ?_) fun e => ?_
  · have z2 : (φ d) ^ 2 = -(r : ℂ) := by rw [← map_pow, d2]; simp
    have c2 : ((starRingEnd ℂ) (φ d)) ^ 2 = (φ d) ^ 2 := by
      rw [← map_pow, z2]; simp
    have c3 : (starRingEnd ℂ) (φ d) = -φ d :=
      (sq_eq_sq_iff_eq_or_eq_neg.1 c2).resolve_left (no_real hr z2)
    have : (φ.comp σ.toAlgHom.toRingHom).toRatAlgHom = ((starRingEnd ℂ).comp φ).toRatAlgHom :=
      IntermediateField.adjoin_algHom_ext ℚ (fun y hy => by
        have e : (⟨y, IntermediateField.subset_adjoin _ _ hy⟩ : (Mq δ)) = d := Subtype.ext hy
        show φ (σ _) = (starRingEnd ℂ) (φ _)
        rw [e, hs, map_neg, c3])
    exact congrArg (fun f : (Mq δ) →ₐ[ℚ] ℂ => f x) this
  · rw [e] at hs
    exact d0 (self_eq_neg.1 hs)
end EllipticTateModule.ImaginaryQuadraticHeckeChar
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter EllipticTateModule.ImaginaryQuadraticHeckeChar
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule
theorem psi : T.ImaginaryQuadraticCMCharExists := by
  intro r δ B hp h3 h4 h
  have : Fact r.Prime := ⟨hp⟩
  have hr := hp.pos
  have fd : FiniteDimensional ℚ (Mq δ) := fd_adjoin δ
  have : NumberField (Mq δ) := { to_finiteDimensional := fd }
  obtain ⟨s₀, h₀⟩ := exists_s hr h
  obtain ⟨σ, hσ⟩ := exists_conjugation_adjoinElementField hr h h₀
  let d : Mq δ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have sd : σ d = -d := Subtype.ext ((hσ s₀ h₀ d).trans (s_neg h h₀))
  have cmf := cm hr h sd
  have q : Q r d σ := ⟨fr_le h, Subtype.ext (by simpa [d] using h), sd, h3, h4⟩
  obtain ⟨ρ, μ, hμ⟩ := q.mu (algebraMap (Mq δ) Qb)
  obtain ⟨X, hX⟩ := idele_fin (E := Mq δ)
  obtain ⟨S, hS⟩ := exists_places (Mq δ) (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  choose π hπ using ex_pi (K := Mq δ)
  choose y hy using fun v => IsAlgClosed.exists_pow_nat_eq (μ (atF v (π v)) : Qb) two_pos
  let T : Finset Qb := insert δ (X.image (fun z => (μ (1, z) : Qb)) ∪ S.image y)
  let N : Fld := IntermediateField.adjoin ℚ (T : Set Qb)
  have fN : FiniteDimensional ℚ N :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have tN : ∀ x ∈ T, x ∈ N := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have kN : Mq δ ≤ N := IntermediateField.adjoin_simple_le_iff.2 (tN δ (by simp [T]))
  have hN : ∀ a, (μ a : Qb) ∈ N := fun a => by
    obtain ⟨z, hz, x, he⟩ := hX a.2
    have hu : a * (principalIdele₄ _ x * (1, z))⁻¹ ∈ IdelesUnitOutside₂ ∅ := mem_idelesUnitOutside₂.2 fun w _ => he w
    have e : (μ a : Qb) = μ (a * (principalIdele₄ _ x * (1, z))⁻¹) * (μ (principalIdele₄ _ x) * μ (1, z)) := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [e, hμ.pr]
    refine N.mul_mem ?_ (N.mul_mem (kN (x : Mq δ).2) (tN _ (by
      simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact .inr (.inl ⟨z, hz, rfl⟩))))
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : Qb))).1 (by rw [hμ.pm _ hu, one_pow]) with e | e <;> rw [e]
    exacts [N.one_mem, N.neg_mem N.one_mem]
  have hsq : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 (Mq δ))), P.IsMaximal → (r : Zb) ∉ P → ¬ Off B P →
      P.under (𝓞 (Mq δ)) = v.asIdeal → ∀ b, ∃ y ∈ N, (μ (atF v b) : Qb) = y ^ 2 := fun P v hP hr' hB ho b => by
    unfold Off at hB
    simp only [not_forall, not_not] at hB
    obtain ⟨p, m1, m2, m3⟩ := hB
    have : Fact p.Prime := ⟨m2⟩
    have hv : v ∈ S := (hS v).2 ⟨p, Finset.mem_filter.2 ⟨m1, m2⟩, (mem_over ho).1 m3⟩
    have e : b = (b * π v ^ (-od b)) * π v ^ (od b) := by group
    have u1 := hμ.at (mt (mem_over ho).2 hr') (mem_completionUnits_iff_valued.1 (split (hπ v) b))
    refine ⟨y v ^ (od b), zpow_mem (tN _ ?_) _, ?_⟩
    · simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact .inr (.inr ⟨v, hv, rfl⟩)
    · conv_lhs => rw [e, map_mul, map_mul, u1, one_mul, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, ← hy v]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  refine ⟨N, fN, fun l _ hs lr l2 _ => ?_⟩
  obtain ⟨j, P₀, m, hl, ind⟩ := PadicHodge.exists_place (p := l)
  have D : Dat r d σ μ ρ N j P₀ := ⟨q, hμ, hN, kN, ind, hl, hs P₀ m hl, hσ, lr, l2, fun s g hg => by
    simpa using (imaginaryQuadratic₂ hr h).conj s⁻¹ hg, hs⟩
  exact D.main h₀ B fun P v hP _ hr' hB ho => hsq P v hP hr' hB ho
end EllipticTateModule
end
end
