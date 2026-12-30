import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup

structure AutomorphicCompatibility {m : ℕ} (W : World m) (X : TensorProductLifting.Ext W) (k : Fld) [NumberField k] [IsCMField k] where
  R : W.Cusp → AutomorphicRepresentationsGL.Cusp k (Fin m) → Prop
  ex : ∀ π, W.fld π = k → ∃ Pi, R π Pi
  uniq : ∀ π Pi Pi', R π Pi → R π Pi' → Pi = Pi'
  of : ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin m), Pi.IsRegularAlgebraic → ∃ π, W.fld π = k ∧ R π Pi
  cj : ∀ π Pi, R π Pi → (W.cj π = W.dual π ↔ Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual)
  loc : ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin m)) w, Pi.IsLoc w (Pi.loc w) ∧ ∀ σ, Pi.IsLoc w σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w)
  loc1 : ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin 1)) w, Pi.IsLoc w (Pi.loc w) ∧ ∀ σ, Pi.IsLoc w σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w)
  unr : ∀ π Pi, R π Pi → ∀ (w : Pl k) P, P.IsMaximal → P.under (𝓞 k) = w.asIdeal →
    (W.unr π P ↔ (Pi.loc w).Sph)
  st : ∀ π Pi, R π Pi → ∀ (w : Pl k) P, P.IsMaximal → P.under (𝓞 k) = w.asIdeal →
    (W.st π P ↔ AutomorphicRepresentationsGL.IsSt (Pi.loc w))
  typ : ∀ π Pi, R π Pi → ∀ (w : Pl k) P hP ho q θ t, t.Prime → orderOf (q : ZMod t) = m → Tame P t θ →
    CharactersWithLocalConditions.Dec P ≤ Gal k →
    (W.typ π P q θ ↔ HasInertialType (pt w P hP ho) m (AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ (Pi.loc w)) q θ)
  w0 : ∀ π Pi, R π Pi → (W.w0 π ↔ Pi.Wt 0)
  wl : ∀ π Pi lam, R π Pi → (X.wl π lam ↔ Pi.Wt fun _ => lam)
  tr : ∀ π Pi F E₀, R π Pi → W.RC F E₀ π → ∀ (w : Pl k) P hP ho (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) φ,
    (l : Zb) ∉ P → (Pi.loc w).Sph → IsFrob k P φ → ι (gen (W.r π l ι) φ⁻¹).val.trace =
      (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ ((Pi.loc w).tw ((1 - (m : ℂ)) / 2)))).sum
  act : ∀ π Pi F E₀ σ, R π Pi → W.RC F E₀ π →
    ∃ Pi', R (W.act σ π) Pi' ∧ ∀ w, AutomorphicRepresentationsGL.IsAutC σ (Pi.loc w) (Pi'.loc w)
  star : ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin m)) (C : AdConj k) w e,
    Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual → IsInducedByConjugation k C w e →
    IsStar e (Pi.loc w) (Pi.loc (conjPlace k w))
  pcr : ∀ π Pi F E₀, R π Pi → W.RC F E₀ π → ∀ (w : Pl k) P hP ho (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
    (l : Zb) ∈ P → (∀ a ∈ AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ (Pi.loc w), a.1.2 = 0) → TensorProductLifting.IsPotentiallyCrystalline W l k P (W.r π l ι)
  rc : ∀ (x : Pt) (n : ℕ) (σ σ' : Rp (AutomorphicComparison.GLv (Fin n) x.v)), σ.Good →
    SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.rec' x _ σ) = n ∧ (AutomorphicRepresentationsGL.IsIsomorphicRep σ σ' → AutomorphicRepresentationsGL.rec' x _ σ = AutomorphicRepresentationsGL.rec' x _ σ')

end DefiniteUnitaryGroup
end
section
open scoped NumberField
open NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
namespace DefiniteUnitaryGroup
def UnramifiedPrimeNotDvdDiscr : Prop := ∀ (k : Fld) [NumberField k] (t : ℕ), t.Prime → UnramIn t k → ¬ (t : ℤ) ∣ discr k
def NonemptyAutomorphicDictionary : Prop := ∀ (m : ℕ) (k : Fld) [NumberField k] [IsCMField k], Odd m →
  Nonempty (AutomorphicCompatibility (AutomorphicRepresentationsGL.automorphicGaloisModel m) (AutomorphicRepresentationsGL.ext m) k)
end DefiniteUnitaryGroup
end
section

open scoped NumberField Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup

theorem ex_above (E : Type) [Field E] [NumberField E] [Algebra E Qb] (w : Pl E) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under _ = w.asIdeal := by
  have := w.isMaximal
  obtain ⟨P, h, h'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, h, h'.over.symm⟩

theorem tDisc : UnramifiedPrimeNotDvdDiscr := fun k _ t ht h => by
  rw [not_dvd_discr_iff_forall_mem k (𝓞 k) (Nat.prime_iff_prime_int.1 ht)]
  intro Q hQ hm
  obtain ⟨P, hP, e⟩ := ex_above k ⟨Q, hQ, fun e => by
    rw [e, Ideal.mem_bot] at hm; exact ht.ne_zero (by exact_mod_cast hm)⟩
  dsimp only at e
  subst e
  exact WeilDeligneTheory.unram_int k P (h P hP ((nat_mem_under k P t).1 (by exact_mod_cast hm)))

theorem isUnramifiedOverRat_of_inertia_le (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] (w : Pl k)
    (e : P.under _ = w.asIdeal) (h : Ine P ≤ Gal k) : IsUnramifiedOverRat w := by
  obtain ⟨p, hp, hm⟩ := exists_prime_under P
  have hp' := Nat.prime_iff_prime_int.1 hp
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hp'.ne_zero).2 hp',
    by simpa using hp.ne_zero⟩
  have : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_span_iff w.isPrime.ne_top hp').2 (by
    rw [← e]; simpa using (nat_mem_under k P p).2 hm)
  have h1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    have := WeilDeligneTheory.unram_int k P h
    simp only [← e]
    exact Ideal.ramificationIdx_eq_one _ _
  have := HeightOneSpectrum.valuation_liesOver k v w (algebraMap ℤ ℚ p)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot, h1, pow_one,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_singleton hp'.ne_zero rfl] at this
  exact ⟨p, hp, by simpa using this.symm⟩

theorem residueCard_eq_of_frobenius_mem_gal {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (h : k ≤ k') {P : Ideal Zb}
    [P.IsMaximal] {φ : G} (hφ : IsFrob k P φ) (h' : φ ∈ Gal k') : GaloisComparison.qq k' P = GaloisComparison.qq k P := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  rcases Nat.lt_or_ge 1 f with h1 | h1
  · exact absurd (WeilDeligneTheory.small_deg hf h1 (WeilDeligneTheory.frob_iff.1 hφ) h') one_ne_zero
  · rw [hf, le_antisymm h1 f0, pow_one]

section
variable {F E₀ : Fld} [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)] (hF : TR F) (hE : ImaginaryQuadratic E₀)
include hF hE

theorem cc_eq {s : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal E₀) (x : ↥(F ⊔ E₀)) :
    s x = IsCMField.complexConj _ x := by
  obtain ⟨δ, -, h1, -, h3⟩ := imaginaryQuadratic_exists_sign_generator hE
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  have c1 : c ∈ Gal F := mem_Gal.2 fun x hx => φ.injective (by
    have := hF.2
    rw [hc]
    exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
      (φ.comp F.val.toRingHom)) ⟨x, hx⟩)
  have c2 : c ∉ Gal E₀ := fun hs => h3 φ (by rw [← hc, (h1 c).1 hs])
  have := mem_Gal.1 (mem_Gal_sup.2 ⟨mul_mem (inv_mem c1) hs, inv_mul_mem_gal_of_imaginaryQuadratic hE c2 hs'⟩) x x.2
  rw [← mul_inv_cancel_left c s, AlgEquiv.mul_apply, this]
  refine φ.injective ((hc _).trans ?_)
  exact (IsCMField.complexEmbedding_complexConj _ (φ.comp (F ⊔ E₀).val.toRingHom) x).symm

theorem under_cc {s : G} (hs : s ∈ Gal F) (hs' : s ∉ Gal E₀) {P : Ideal Zb} {w : Pl ↥(F ⊔ E₀)}
    (e : P.under _ = w.asIdeal) : (s • P).under _ = (conjPlace _ w).asIdeal := by
  ext a
  change algebraMap _ Zb a ∈ s • P ↔ IsCMField.ringOfIntegersComplexConj _ a ∈ w.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← e]
  change _ ↔ algebraMap _ Zb _ ∈ P
  refine iff_of_eq (congrArg (· ∈ P) (RingOfIntegers.ext ?_))
  exact cc_eq hF hE (inv_mem hs) (fun h => hs' (inv_mem_iff.1 h)) a
end

theorem tPl : TPl := fun F E₀ _ _ hF hE => by
  refine ⟨fun P hP => ⟨placeUnderMaximalIdeal₃ _ P, rfl⟩, fun P w hP e => ?_⟩
  have := hF.1
  obtain ⟨s, hs, hs'⟩ := exists_cc hF hE
  have hq : Ideal.absNorm w.asIdeal = GaloisComparison.qq (F ⊔ E₀) P := by
    rw [← e, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  refine ⟨⟨fun h g hg => by_contra fun hn => h ?_, fun h hc => hs' ?_⟩, isUnramifiedOverRat_of_inertia_le _ P w e,
    fun N => by rw [← e, nat_mem_under], fun P' w' hP' e' => ⟨?_, ?_⟩, fun φ hφ h1 h2 => ⟨?_, ?_⟩,
    fun h => ?_, fun q hp hm h => ?_⟩
  · have := under_cc hF hE hg.2 hn e
    rw [mem_Dec.1 hg.1, e] at this
    exact HeightOneSpectrum.ext this.symm
  · obtain ⟨g, hg, h'⟩ := trans_primes (F ⊔ E₀) (s • P) P (by rw [under_cc hF hE hs hs' e, hc, e])
    have := h ⟨(by rw [← mul_smul] at h'; exact h'.symm : g * s ∈ CharactersWithLocalConditions.Dec P),
      mul_mem (Gal_sup_le_left hg) hs⟩
    exact (mul_mem_cancel_left (Gal_sup_le_right hg)).1 this
  · rintro ⟨g, hg, rfl⟩
    by_cases h : g ∈ Gal E₀
    · refine .inl (HeightOneSpectrum.ext ?_)
      rw [← e, ← e']
      exact (Same.under ⟨g, mem_Gal_sup.2 ⟨hg, h⟩, rfl⟩).symm
    · exact .inr (HeightOneSpectrum.ext (e'.symm.trans (under_cc hF hE hg h e)))
  · rintro (rfl | rfl)
    · obtain ⟨g, hg, h⟩ := trans_primes (F ⊔ E₀) P P' (e.trans e'.symm)
      exact ⟨g, Gal_sup_le_left hg, h⟩
    · obtain ⟨g, hg, h⟩ := trans_primes (F ⊔ E₀) (s • P) P' ((under_cc hF hE hs hs' e).trans e'.symm)
      exact ⟨g * s, mul_mem (Gal_sup_le_left hg) hs, by rw [mul_smul, h]⟩
  · have h3 := mem_Gal_sup.2 ⟨hφ.1, h1⟩
    refine ⟨h3, fun x => ?_⟩
    have := residueCard_eq_of_frobenius_mem_gal le_sup_left hφ h3
    unfold GaloisComparison.qq at this
    rw [this]; exact hφ.2 x
  · intro g hg
    have := nf F
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc (F ⊔ E₀) le_sup_left hφ hg.2 hg.1
    exact mul_mem (mul_mem (pow_mem h1 j) (h2 hi)) (Gal_sup_le_right hn)
  · obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
    rw [hq, residueCard_eq_of_frobenius_mem_gal le_sup_left hφ (mem_Gal_sup.2 ⟨hφ.1, h (WeilDeligneTheory.frob_loc hφ)⟩)]
  · obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob ⊥ P
    rw [hq, residueCard_eq_of_frobenius_mem_gal bot_le hφ (h (WeilDeligneTheory.frob_loc hφ).1)]
    exact card_bot hp hP hm

end DefiniteUnitaryGroup
end
section

open scoped NumberField Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial

namespace DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions

theorem kummer_exists_div_pow_fixed {n : ℕ} (hn : n.Prime) (H : Subgroup G) (hμ : ∀ g ∈ H, ∀ e : Qb, e ^ n = 1 → g e = e)
    {α y : Qb} (h0 : α ≠ 0) (y0 : y ≠ 0) (hα : ∀ g ∈ H, g (α ^ n) = α ^ n) (hy : ∀ g ∈ H, g (y ^ n) = y ^ n)
    (h : ∀ g ∈ H, g α = α → g y = y) : ∃ j : ℕ, ∀ g ∈ H, g (y / α ^ j) = y / α ^ j := by
  have : NeZero n := ⟨hn.ne_zero⟩
  by_cases hc : ∀ g ∈ H, g α = α
  · exact ⟨0, fun g hg => by simpa using h g hg (hc g hg)⟩
  push Not at hc
  obtain ⟨s, hs, hne⟩ := hc
  have r : ∀ g ∈ H, ∀ x : Qb, x ≠ 0 → g (x ^ n) = x ^ n → (g x / x) ^ n = 1 := fun g _ x x0 e => by
    rw [div_pow, ← map_pow, e, div_self (pow_ne_zero _ x0)]
  have := Fact.mk hn
  have hη : IsPrimitiveRoot (s α / α) n := by
    have := orderOf_eq_prime (r s hs α h0 (hα s hs)) (fun e => hne ((div_eq_one_iff_eq h0).1 e))
    exact this ▸ IsPrimitiveRoot.orderOf _
  set η := s α / α with e
  have p : ∀ (x : Qb) (ε : Qb), ε ^ n = 1 → s x = ε * x → ∀ i : ℕ, (s ^ i) x = ε ^ i * x :=
    fun x ε h1 h2 i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hμ s hs ε h1, h2]; ring
  obtain ⟨j, -, hj⟩ := hη.eq_pow_of_pow_eq_one (r s hs y y0 (hy s hs))
  refine ⟨j, fun g hg => ?_⟩
  obtain ⟨i, -, hi⟩ := hη.eq_pow_of_pow_eq_one (r g hg α h0 (hα g hg))
  have a1 : g α = η ^ i * α := by rw [hi]; field_simp
  have a2 := p α η hη.pow_eq_one (by rw [e]; field_simp) i
  have a3 := p y (η ^ j) (hj ▸ r s hs y y0 (hy s hs)) (by rw [hj]; field_simp) i
  have a4 := h (g⁻¹ * s ^ i) (mul_mem (inv_mem hg) (pow_mem hs i)) (by
    rw [AlgEquiv.mul_apply, a2, ← a1, ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl)
  have a5 : g y = (η ^ j) ^ i * y := by
    rw [← a3]; conv_lhs => rw [← a4, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
  have := hη.ne_zero hn.ne_zero
  rw [map_div₀, map_pow, a1, a5, mul_pow, ← pow_mul, ← pow_mul, mul_comm i j]
  field_simp

theorem kummer_exists_pow_eq_pow_of_fixed {n : ℕ} (hn : n.Prime) (E : Fld) {ζ z : Qb} (hζ : IsPrimitiveRoot ζ n) (c : E)
    (hz : z ^ n = c) (h : ∀ g ∈ Gal E, g ζ = ζ → g z = z) :
    ∃ (d : ℕ) (x : E), 0 < d ∧ d < n ∧ x ^ n = c ^ d := by
  have hi : IsIntegral E ζ := (Algebra.IsIntegral.isIntegral (R := ℚ) ζ).tower_top
  have := IntermediateField.adjoin.finiteDimensional hi
  have hm : z ∈ (IntermediateField.adjoin E {ζ}).restrictScalars ℚ := mem_of_fixed fun g hg =>
    h g (mem_Gal.2 fun x hx => mem_Gal.1 hg x (IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : E)))
      (mem_Gal.1 hg _ (IntermediateField.mem_adjoin_simple_self E ζ))
  refine ⟨Module.finrank E (IntermediateField.adjoin E {ζ}),
    Algebra.norm E (⟨z, hm⟩ : IntermediateField.adjoin E {ζ}), Module.finrank_pos, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank hi]
    refine (natDegree_le_of_dvd (minpoly.dvd E ζ (p := cyclotomic n E) ?_)
      (cyclotomic_ne_zero _ _)).trans_lt ?_
    · rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hζ.isRoot_cyclotomic hn.pos
    · rw [natDegree_cyclotomic]; exact Nat.totient_lt n hn.one_lt
  · rw [← map_pow, ← Algebra.norm_algebraMap]
    exact congrArg _ (Subtype.ext hz)

variable {F E₀ : Fld} [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)] [NumberField F]
  (hF : TR F) (hE : ImaginaryQuadratic E₀)
include hF hE

theorem dvd_ord_of_mem_kummer_compositum {n : ℕ} (hn : n.Prime) (h2 : n ≠ 2) {ζ α y : Qb} (hζ : IsPrimitiveRoot ζ n)
    (a : ↥(F ⊔ E₀)) (ha : a * star a = 1) (hα : α ^ n = a) (u : Fˣ) (hy : y ^ n = ((u : F) : Qb))
    (h : y ∈ F ⊔ E₀ ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {α})
    (v : HeightOneSpectrum (𝓞 F)) : (n : ℤ) ∣ ord v u := by
  have a0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
  have h0 : α ≠ 0 := fun e => a0 (by rw [e, zero_pow hn.ne_zero] at hα; exact_mod_cast hα.symm)
  have y0 : y ≠ 0 := fun e => u.ne_zero (by rw [e, zero_pow hn.ne_zero] at hy; exact_mod_cast hy.symm)
  let U : ↥(F ⊔ E₀) := ⟨((u : F) : Qb), (le_sup_left : F ≤ F ⊔ E₀) (u : F).2⟩
  obtain ⟨j, hj⟩ := kummer_exists_div_pow_fixed hn (Gal (F ⊔ E₀) ⊓ Gal (IntermediateField.adjoin ℚ {ζ}))
    (fun g hg e he => fix_mu hn hζ (mem_Gal_adjoin.1 hg.2) he) h0 y0
    (fun g hg => by rw [hα]; exact mem_Gal.1 hg.1 _ a.2)
    (fun g hg => by rw [hy]; exact mem_Gal.1 hg.1 _ U.2)
    (fun g hg e => mem_Gal.1 (by rw [Gal_sup, Gal_sup]; exact ⟨hg, mem_Gal_adjoin.2 e⟩) y h)
  obtain ⟨d, x, d0, dn, hx⟩ := kummer_exists_pow_eq_pow_of_fixed hn (F ⊔ E₀) hζ (U / a ^ j) (z := y / α ^ j)
    (by rw [div_pow, ← pow_mul, mul_comm j, pow_mul, hα, hy]; simp [U])
    fun g hg e => hj g ⟨hg, mem_Gal_adjoin.2 e⟩
  obtain ⟨s, hs, hs'⟩ := exists_cc hF hE
  have hU : star U = U := Subtype.ext ((cc_eq hF hE hs hs' U).symm.trans (mem_Gal.1 hs _ (u : F).2))
  have h3 : (x * star x) ^ n = U ^ (2 * d) := by
    rw [mul_pow, ← star_pow, hx, star_pow, ← mul_pow, star_div₀, hU, star_pow, div_mul_div_comm,
      ← mul_pow, ha, one_pow, div_one, pow_mul, sq]
  have h4 : ((x * star x : ↥(F ⊔ E₀)) : Qb) ∈ F := mem_of_fixed fun g hg => by
    by_cases e : g ∈ Gal E₀
    · exact mem_Gal.1 (mem_Gal_sup.2 ⟨hg, e⟩) _ (x * star x).2
    · rw [cc_eq hF hE hg e]
      exact congrArg Subtype.val (show star (x * star x) = _ by rw [star_mul, star_star])
  have h5 : (⟨_, h4⟩ : F) ^ n = (u : F) ^ (2 * d) := Subtype.ext (congrArg Subtype.val h3 :)
  have h6 : (⟨_, h4⟩ : F) ≠ 0 := fun e => by
    rw [e, zero_pow hn.ne_zero] at h5; exact pow_ne_zero _ u.ne_zero h5.symm
  have h7 := congrArg (ord v) (Units.ext h5 : Units.mk0 _ h6 ^ n = u ^ (2 * d))
  rw [ord_pow, ord_pow] at h7
  refine ((Nat.prime_iff_prime_int.1 hn).dvd_or_dvd (Dvd.intro _ h7)).resolve_left fun e => ?_
  rcases hn.dvd_mul.1 (Int.natCast_dvd_natCast.1 e) with e | e
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hn Nat.prime_two).1 e)
  · exact (Nat.le_of_dvd d0 e).not_gt dn

end DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
end
