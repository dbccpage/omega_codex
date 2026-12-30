import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.GenericPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U.NonsplitElementEigenvalues

theorem swap {l : ℕ} [Fact l.Prime] (l2 : l ≠ 2) {A : Type} [Field A] (i : ZMod l →+* A) {T E : ZMod l} {α β : A}
    (hs : α + β = i T) (hp : α * β = i E) (hn : ¬ IsSquare (T ^ 2 - 4 * E)) : α ^ l = β ∧ β ^ l = α ∧ α ≠ β := by
  have pp : l.Prime := Fact.out
  have : CharP A l := charP_of_injective_ringHom i.injective l
  have D0 : T ^ 2 - 4 * E ≠ 0 := fun h => hn (by rw [h]; exact IsSquare.zero)
  have hD : (T ^ 2 - 4 * E) ^ (l / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one l D0 with h | h
    · exact absurd ((ZMod.euler_criterion l D0).2 h) hn
    · exact h
  have d2 : (α - β) ^ 2 = i (T ^ 2 - 4 * E) := by
    rw [map_sub, map_mul, map_pow, ← hs, ← hp, map_ofNat]; ring
  have odd : l = 2 * (l / 2) + 1 := by
    have := pp.eq_two_or_odd; omega
  have dl : (α - β) ^ l = -(α - β) := by
    rw [odd, pow_succ, pow_mul, d2, ← map_pow, hD]; simp
  have sl : α ^ l + β ^ l = α + β := by
    rw [← add_pow_char, hs, ← map_pow, ZMod.pow_card]
  rw [sub_pow_char] at dl
  have h2 : (2 : A) ≠ 0 := fun h => by
    have : ((2 : ℕ) : ZMod l) = 0 := i.injective (by rw [map_natCast, map_zero]; exact_mod_cast h)
    have := (ZMod.natCast_eq_zero_iff 2 l).1 this
    exact l2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 this)
  have a1 : α ^ l = β := mul_left_cancel₀ h2 (by linear_combination sl + dl)
  have b1 : β ^ l = α := mul_left_cancel₀ h2 (by linear_combination sl - dl)
  refine ⟨a1, b1, fun e => ?_⟩
  have : i (T ^ 2 - 4 * E) = 0 := by rw [← d2, e]; simp
  exact D0 (i.injective (by simpa using this))

theorem tr_of {A : Type} [Field A] {l : ℕ} [Fact l.Prime] (i : ZMod l →+* A) (m : GL (Fin 2) (ZMod l)) {α β : A}
    (h : m.val.charpoly.map i = (X - C α) * (X - C β)) : α + β = i m.val.trace ∧ α * β = i m.val.det := by
  have h' : (m.val.map i).charpoly = (X - C α) * (X - C β) := by rw [Matrix.charpoly_map, h]
  obtain ⟨a, b⟩ := ModularityOverCMFields.DualFrobeniusEigenvalues.tr_det h'
  refine ⟨a.symm.trans ?_, b.symm.trans ?_⟩
  · rw [Matrix.trace_fin_two, Matrix.trace_fin_two]; simp
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp

theorem conds {l : ℕ} [Fact l.Prime] (l2 : l ≠ 2) {A : Type} [Field A] (i : ZMod l →+* A) (m m' : GL (Fin 2) (ZMod l))
    (c : ZMod l) (c2 : c ^ 2 ≠ 1) (c4 : c ^ 4 ≠ 1) (c8 : c ^ 8 ≠ 1)
    (hn : ¬ IsSquare (m.val.trace ^ 2 - 4 * m.val.det)) (hn' : ¬ IsSquare (m'.val.trace ^ 2 - 4 * m'.val.det))
    {α β α' β' : A} (h : m.val.charpoly.map i = (X - C α) * (X - C β))
    (h' : m'.val.charpoly.map i = (X - C α') * (X - C β')) :
    α ≠ β ∧ α ≠ i c * β ∧ α * α' ≠ i c ^ 2 * (β * β') ∧ α * α' ≠ i c ^ 4 * (β * β') := by
  have pp : l.Prime := Fact.out
  obtain ⟨s, p⟩ := tr_of i m h
  obtain ⟨s', p'⟩ := tr_of i m' h'
  obtain ⟨a, b, ne⟩ := swap l2 i s p hn
  obtain ⟨a', b', -⟩ := swap l2 i s' p' hn'
  have d0 : ∀ g : GL (Fin 2) (ZMod l), i g.val.det ≠ 0 := fun g z => by
    have : g.val.det = 0 := i.injective (by simpa using z)
    have u := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
    rw [this] at u; exact not_isUnit_zero u
  have A0 : α * β ≠ 0 := p ▸ d0 m
  have A0' : α' * β' ≠ 0 := p' ▸ d0 m'
  have e1 : α ^ (l + 1) = β ^ (l + 1) := by rw [pow_succ, a, pow_succ, b, mul_comm]
  have e2 : α' ^ (l + 1) = β' ^ (l + 1) := by rw [pow_succ, a', pow_succ, b', mul_comm]
  have key : ∀ (x y : A) (d : ZMod l), y ≠ 0 → x ^ (l + 1) = y ^ (l + 1) → x = i d * y → d ^ 2 = 1 := fun x y d y0 e f => by
    rw [f, mul_pow] at e
    have h1 : i d ^ (l + 1) = 1 := mul_right_cancel₀ (pow_ne_zero _ y0) (by rw [e, one_mul])
    have h3 : i d ^ l = i d := by rw [← map_pow, ZMod.pow_card]
    have h4 : i d ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [← h3]; rw [← pow_succ]; exact h1
    apply i.injective
    rw [map_pow, map_one]; exact h4
  have B0 : β ≠ 0 := right_ne_zero_of_mul A0
  have B0' : β' ≠ 0 := right_ne_zero_of_mul A0'
  have e3 : (α * α') ^ (l + 1) = (β * β') ^ (l + 1) := by rw [mul_pow, mul_pow, e1, e2]
  refine ⟨ne, fun f => c2 (key _ _ c B0 e1 f), fun f => c4 ?_, fun f => c8 ?_⟩
  · have := key _ _ (c ^ 2) (mul_ne_zero B0 B0') e3 (by rw [map_pow]; exact f)
    rw [← this]; ring
  · have := key _ _ (c ^ 4) (mul_ne_zero B0 B0') e3 (by rw [map_pow]; exact f)
    rw [← this]; ring

end ModularityOverCMFields.U.NonsplitElementEigenvalues
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U.NonsplitElementEigenvalues

theorem mem_gal_bot₂ (g : G) : g ∈ Gal ⊥ := Gal_bot g

theorem core {l : ℕ} [Fact l.Prime] {k : Fld} {r : Rep 2 (ZMod l)} (fk : FiniteDimensional ℚ k) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r) {σ : G}
    (H : ∀ x : G, x * σ * x⁻¹ ∈ Gal k ∧ ¬ IsSquare ((r (x * σ * x⁻¹)).val.trace ^ 2 - 4 * (r (x * σ * x⁻¹)).val.det)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ l ∧ EllipticTateModule.SplC q k ∧ (q : ZMod l) = TotallyRealModularity.eb l σ ∧ ∀ (Q : Ideal Zb) (φ : G), Q.IsMaximal →
      (q : Zb) ∈ Q → IsFrob ⊥ Q φ → φ ∈ Gal k ∧ (∀ g ∈ Ine Q, g ∈ Gal k ∧ r g = 1) ∧
        ¬ IsSquare ((r φ).val.trace ^ 2 - 4 * (r φ).val.det) := by
  have pl : l.Prime := Fact.out
  obtain ⟨N, fN, hN⟩ := res.fz.2
  have fc : FiniteDimensional ℚ (cyc l) := fd_cyc pl.pos
  have fM : FiniteDimensional ℚ ((k ⊔ N ⊔ cyc l : Fld)) := inferInstance
  obtain ⟨Y, fY, hY, nY⟩ := exists_normal (k ⊔ N ⊔ cyc l)
  have Yk : Gal Y ≤ Gal k := Gal_anti (le_sup_left.trans (le_sup_left.trans hY))
  have YN : Gal Y ≤ Gal N := Gal_anti (le_sup_right.trans (le_sup_left.trans hY))
  have Yc : Gal Y ≤ Gal (cyc l) := Gal_anti (le_sup_right.trans hY)
  obtain ⟨P, hP, hB, hI, φ₀, hF, hφ⟩ := EllipticTateModule.L.cheb ⊥ Y fY ⟨bot_le, fun g _ h hh => nY g h hh⟩ σ (mem_gal_bot₂ _) {l}
    (by simpa using pl)
  have lP : (l : Zb) ∉ P := hB l (by simp)
  obtain ⟨q, qp, qP⟩ := (have := hP; exists_prime_under P)
  have ql : q ≠ l := fun e => lP (e ▸ qP)
  have nf0 : NumberField (⊥ : Fld) := nf ⊥
  have one : ∀ (Q : Ideal Zb) (φ : G), Q.IsMaximal → (q : Zb) ∈ Q → IsFrob ⊥ Q φ →
      Ine Q ≤ Gal Y ∧ ∃ x : G, (x * σ * x⁻¹)⁻¹ * φ ∈ Gal Y := fun Q φ hQ qQ f => by
    obtain ⟨t, rfl⟩ := same_bot qp hP hQ qP qQ
    have I : Ine (t • P) ≤ Gal Y := fun g hg => by
      have := nY t _ (hI ⟨mem_Ine_smul.1 hg, mem_gal_bot₂ _⟩)
      simpa [mul_assoc] using this
    refine ⟨I, t, ?_⟩
    have := hP
    have f1 : IsFrob ⊥ (t • P) (t * φ₀ * t⁻¹) := by
      simpa using ClassFieldsTheory.A.frob_conj hF (mem_gal_bot₂ t⁻¹)
    have : (t • P).IsMaximal := hQ
    have a := I (ClassFieldsTheory.A.frob_eq f1 f)
    have b := nY t _ (inv_mem hφ)
    have := mul_mem b a
    convert this using 1
    group
  have fr : ∀ (Q : Ideal Zb) (φ : G), Q.IsMaximal → (q : Zb) ∈ Q → IsFrob ⊥ Q φ → φ ∈ Gal k ∧
      (∀ g ∈ Ine Q, g ∈ Gal k ∧ r g = 1) ∧ ¬ IsSquare ((r φ).val.trace ^ 2 - 4 * (r φ).val.det) := fun Q φ hQ qQ f => by
    obtain ⟨I, x, hx⟩ := one Q φ hQ qQ f
    have s1 := (H x).1
    have e : φ = (x * σ * x⁻¹) * ((x * σ * x⁻¹)⁻¹ * φ) := by group
    have m : φ ∈ Gal k := by rw [e]; exact mul_mem s1 (Yk hx)
    have rr : r φ = r (x * σ * x⁻¹) := by
      rw [e, res.fz.1 _ s1 _ (Yk hx), hN _ ⟨Yk hx, YN hx⟩, mul_one]
    refine ⟨m, fun g hg => ⟨Yk (I hg), hN _ ⟨Yk (I hg), YN (I hg)⟩⟩, ?_⟩
    rw [rr]; exact (H x).2
  refine ⟨q, qp, ql, fun Q hQ qQ => ?_, ?_, fr⟩
  · have := hQ
    obtain ⟨φ, f⟩ := exists_frob ⊥ Q
    exact dec_le fk hQ (fun g hg => ((fr Q φ hQ qQ f).2.1 g hg).1) f (fr Q φ hQ qQ f).1
  · have q0 : Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = q := card_bot qp hP qP
    have e1 : (modCyclotomicCharacter l φ₀ : ZMod l) = q := by rw [modCyclotomicCharacter_frob hP lP hF, q0]
    have e2 : modCyclotomicCharacter l (φ₀⁻¹ * σ) = 1 := modCyclotomicCharacter_one (Yc hφ)
    have e3 : modCyclotomicCharacter l σ = modCyclotomicCharacter l φ₀ := by
      rw [map_mul, map_inv] at e2
      exact (inv_mul_eq_one.1 e2).symm
    show _ = (modCyclotomicCharacter l σ : ZMod l)
    rw [e3, e1]
end ModularityOverCMFields.U.NonsplitElementEigenvalues
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U
namespace NonsplitElementEigenvalues
open TotallyRealModularity.Se

theorem small {l : ℕ} [Fact l.Prime] (h : 30 < l) {c : ZMod l} (ho : orderOf c = l - 1) {n : ℕ} (n0 : 0 < n)
    (n2 : n ≤ 12) : c ^ n ≠ 1 := fun e => by
  have := Nat.le_of_dvd n0 (ho ▸ orderOf_dvd_of_pow_eq_one e)
  omega

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → TotallyRealModularity.Γ F}

theorem mem_u {q : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : (q : 𝓞 F) ∈ v.asIdeal) :
    (q : 𝓞 k) ∈ (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm) v).asIdeal := by
  have hI : (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm) v).asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv σ.symm) :=
    (Ideal.map_comap_of_equiv (f := RingOfIntegers.mapRingEquiv σ.symm)).symm
  rw [hI]
  have := Ideal.mem_map_of_mem (RingOfIntegers.mapRingEquiv σ.symm) hv
  rwa [map_natCast] at this

theorem split_back (σ : k ≃+* F) {q : ℕ} [Fact q.Prime] (h : EllipticTateModule.SplC q k) : TotallyRealModularity.Splits F q := by
  intro v hv
  let f : 𝓞 F ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
  have hI : (ArtinSatoTate.Tr.plE f v).asIdeal = v.asIdeal.map f := (Ideal.map_comap_of_equiv (f := f)).symm
  obtain ⟨a, b⟩ := TotallyRealModularity.StableLatticeIwasawa.absNorm_eq_and_notMem_sq_of_splitsCompletely h (ArtinSatoTate.Tr.plE f v) (mem_u (σ := σ) hv)
  refine ⟨(ArtinSatoTate.Tr.absNorm_comap f v).symm.trans a, fun c => b ?_⟩
  rw [hI, ← Ideal.map_pow]
  have := Ideal.mem_map_of_mem f c
  rwa [map_natCast] at this

theorem frob_back (M : TotallyRealModularity.NumberFieldGaloisModel F k σ τ e) {q : ℕ} (qp : q.Prime) (sq : EllipticTateModule.SplC q k)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (qv : (q : 𝓞 F) ∈ v.asIdeal) (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) :
    (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P).IsMaximal ∧ (q : Zb) ∈ HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P ∧ IsFrob ⊥ (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P) (Tm M Φ.σ) := by
  have := Φ.prime
  have hu := HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) (v' := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm) v) rfl Φ.P Φ.lies
  have hm := HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu
  have qQ : (q : Zb) ∈ HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P := by
    have h1 : (q : 𝓞 k) ∈ (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P).under (𝓞 k) := by rw [hu]; exact mem_u (σ := σ) qv
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  have hf : IsFrob k (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P) (Tm M Φ.σ) :=
    HilbertGaloisRepresentation.ContragredientRepresentation.T_frob σ.symm τ.symm (h_of M) (v' := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm) v) rfl Φ
  refine ⟨hm, qQ, Gal_bot _, fun x => ?_⟩
  have c1 : Nat.card (𝓞 (⊥ : Fld) ⧸ (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P).under (𝓞 (⊥ : Fld))) = q := card_bot qp hm qQ
  have c2 : EllipticTateModule.normOfPlaceUnder k (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Φ.P) = q := ModularityOverCMFields.FrobeniusPolynomialPairs.q_over sq qp inferInstance hm qQ
  rw [c1, ← c2]
  exact hf.2 x
end
end NonsplitElementEigenvalues
open NonsplitElementEigenvalues ModularityOverCMFields.DualFrobeniusEigenvalues TotallyRealModularity.Se

theorem genAutoOf : GenAutoOf := by
  rintro ⟨C, hC⟩
  refine ⟨max C 30, fun l _ k R r hl fk un rep res dual dt => ?_⟩
  have c1 : C < l := lt_of_le_of_lt (le_max_left _ _) hl
  have c2 : 30 < l := lt_of_le_of_lt (le_max_right _ _) hl
  obtain ⟨σ, ho, H⟩ := hC l k r c1 fk un res
  obtain ⟨q, qp, ql, sp, qe, fr⟩ := core fk res H
  have ho' : orderOf (q : ZMod l) = l - 1 := qe ▸ ho
  have l2 : l ≠ 2 := by omega
  obtain ⟨i, Y, hY⟩ := id dual
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  let _ := i.toAlgebra
  let j : AlgebraicClosure (ZMod l) →+* kl l :=
    (IsAlgClosed.lift : AlgebraicClosure (ZMod l) →ₐ[ZMod l] kl l).toRingHom
  refine ⟨q, ⟨qp, ql, sp, fun h => ?_, fun Q Q' φ φ' hQ hQ' qQ qQ' f f' => ?_⟩, res, dual, fun Q φ hQ qQ f z => ?_⟩
  · apply small c2 ho' (n := 12) (by norm_num) le_rfl
    apply i.injective
    rw [map_pow, map_natCast, h, map_one]
  · obtain ⟨hk, In, D⟩ := fr Q φ hQ qQ f
    obtain ⟨hk', -, D'⟩ := fr Q' φ' hQ' qQ' f'
    refine ⟨fun g hg => ?_, fun α β α' β' c c' => ?_⟩
    · have h3 := (In g hg.1).2
      apply Units.ext
      refine (hY g hg.2).trans ?_
      rw [h3]
      simp
    · obtain ⟨a, b, ab, ha, hb, a0, b0⟩ := eig j i (r φ) Y _ (hY φ hk) c
      obtain ⟨a', b', ab', ha', hb', a0', b0'⟩ := eig j i (r φ') Y _ (hY φ' hk') c'
      obtain ⟨-, g1, g2, g3⟩ := NonsplitElementEigenvalues.conds l2 (algebraMap (ZMod l) (AlgebraicClosure (ZMod l))) (r φ) (r φ') (q : ZMod l)
        (small c2 ho' (by norm_num) (by norm_num)) (small c2 ho' (by norm_num) (by norm_num))
        (small c2 ho' (by norm_num) (by norm_num)) D D' (α := b) (β := a) (α' := b') (β' := a')
        (by rw [ab, mul_comm]) (by rw [ab', mul_comm])
      simp only [map_natCast] at g1 g2 g3
      refine ⟨?_, ModularityOverCMFields.DualFrobeniusEigenvalues.conds j (by simp) ha hb ha' hb' a0 b0 a0' b0' g2,
        ModularityOverCMFields.DualFrobeniusEigenvalues.conds j (by simp) ha hb ha' hb' a0 b0 a0' b0' g3⟩
      have := ModularityOverCMFields.DualFrobeniusEigenvalues.conds j (c := (q : AlgebraicClosure (ZMod l))) (d := (q : kl l)) (by simp) ha hb (a' := 1) (b' := 1)
        (α' := 1) (β' := 1) (by simp) (by simp) a0 b0 one_ne_zero one_ne_zero (by simpa using g1)
      simpa using this
  · exact (fr Q φ hQ qQ f).2.2 (by rw [z]; exact IsSquare.zero)

theorem genFreeOf : GenFreeOf := by
  rintro ⟨C, hC⟩ mx
  refine ⟨max C 30, fun K _ _ p _ r hl sp lg cy => ?_⟩
  have c1 : C < p := lt_of_le_of_lt (le_max_left _ _) hl
  have c2 : 30 < p := lt_of_le_of_lt (le_max_right _ _) hl
  have pp : p.Prime := Fact.out
  obtain ⟨k, σ, τ, e, M⟩ := mx K
  have : NumberField k := NumberField.of_ringEquiv K k σ.symm
  have fk : FiniteDimensional ℚ k := inferInstance
  have spC := splitsCompletely_of_splits M sp
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k (fun g => r (e g)) := ⟨fz_of M r lg.1, fun g hg => det_eq_modCyclotomic_galoisModel M cy hg, full_of M lg.2⟩
  obtain ⟨s, ho, H⟩ := hC p k _ c1 fk (TotallyRealModularity.Pg.unramIn_of_SplC spC) res
  obtain ⟨q, qp, ql, sq, qe, fr⟩ := core fk res H
  have ho' : orderOf (q : ZMod p) = p - 1 := qe ▸ ho
  have := Fact.mk qp
  have p2 : p ≠ 2 := by omega
  have G' : Generic' r := by
    refine ⟨q, qp, split_back σ sq, fun h => ql ((Nat.prime_dvd_prime_iff_eq pp qp).1 ((ZMod.natCast_eq_zero_iff q p).1 h)).symm,
      small c2 ho' (by norm_num) le_rfl, fun v v' qv qv' Φ Φ' => ?_⟩
    obtain ⟨hQ, qQ, f⟩ := frob_back M qp sq qv Φ
    obtain ⟨hQ', qQ', f'⟩ := frob_back M qp sq qv' Φ'
    obtain ⟨-, In, D⟩ := fr _ _ hQ qQ f
    obtain ⟨-, -, D'⟩ := fr _ _ hQ' qQ' f'
    simp only [e_T M] at D D'
    refine ⟨fun γ hγ => ?_, fun α β α' β' c c' => ?_⟩
    · have h1 := (In (Tm M γ) (HilbertGaloisRepresentation.ContragredientRepresentation.T_mem_Ine_inf_Gal σ.symm τ.symm (h_of M) Φ.P γ hγ).1).2
      simpa only [e_T M] using h1
    · have := NonsplitElementEigenvalues.conds p2 (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (r Φ.σ) (r Φ'.σ) (q : ZMod p)
        (small c2 ho' (by norm_num) (by norm_num)) (small c2 ho' (by norm_num) (by norm_num))
        (small c2 ho' (by norm_num) (by norm_num)) D D' c c'
      simpa only [map_natCast] using this
  obtain ⟨q, a, b, d, f, h⟩ := id G'
  exact ⟨G', q, a, b, d, f, fun v v' m m' Φ Φ' => ⟨(h v v' m m' Φ Φ').1, fun α β α' β' x y =>
    ((h v v' m m' Φ Φ').2 α β α' β' x y).2⟩⟩
end ModularityOverCMFields.U
end
end
