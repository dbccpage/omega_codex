import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RegularNilpotentJordanForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.LagrangeResolvents
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.PerfectSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.SpectralNorm
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open scoped Matrix

noncomputable section
namespace DworkFamily.M

section groups
variable {n : ℕ} {k : Type} [Field k]
def HasFrobeniusFixedEntries (q : ℕ) (g : GL (Fin n) k) : Prop := ∀ i j, g.val i j ^ q = g.val i j
def IsDiagonalGL (g : GL (Fin n) k) : Prop := ∀ i j, i ≠ j → g.val i j = 0
end groups

def BigImageGroupCriterion : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p t u : ℕ) (k : Type) [Field k] [IsAlgClosed k]
  [CharP k p] (Γ Γg T : Subgroup (GL (Fin n) k)) (x φ : GL (Fin n) k) (ζ : k), p.Prime →
  (∀ c : kˣ, IsOfFinOrder c) → Finite Γ → Γg ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γg, g * h * g⁻¹ ∈ Γg) → T ≤ Γ →
  Group.IsSolvable T → Γ ≤ Γg ⊔ T → t.Prime → LarsenPinkRootElements.J n < t → 23 ^ n ^ 2 < t → orderOf (u : ZMod t) = n →
  p ≡ 1 [MOD t] → IsPrimitiveRoot ζ t → x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) → x ∈ Γ →
  φ ∈ Γ → φ * x * φ⁻¹ = x ^ u → (∀ g ∈ Γ, g.val.trace ^ p = g.val.trace) →
  (∀ g ∈ Γg, IsDiagonalGL g) ∨
  ((∀ g ∈ Γg, ∃ τ, LarsenPink.Mono g τ) ∧ ∀ i j : Fin n, ∃ g ∈ Γg, ∃ τ, LarsenPink.Mono g τ ∧ τ i = j) ∨
  ∃ X : GL (Fin n) k, (∀ g : GL (Fin n) k, HasFrobeniusFixedEntries p g → g.val.det = 1 → X⁻¹ * g * X ∈ Γg) ∧
    ∀ g ∈ Γ, ∃ c : kˣ, HasFrobeniusFixedEntries p (c • (X * g * X⁻¹))

def GoursatSimpleFactor : Prop := ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] (H : Subgroup (G₁ × G₂)),
  (∀ a, ∃ b, (a, b) ∈ H) → (∀ b, ∃ a, (a, b) ∈ H) → IsSimpleGroup G₁ → (∃ a b : G₁, a * b ≠ b * a) →
  (¬ ∃ f : G₂ →* G₁, Function.Surjective f) → ∀ a, (a, (1 : G₂)) ∈ H

section covers
variable (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
def GaloisGroupFixing (w : Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {g | g w = w}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    show a (b w) = w
    rw [show b w = w from hb, show a w = w from ha]
  inv_mem' {a} ha := by
    show a.symm w = w
    rw [AlgEquiv.symm_apply_eq]; exact (show a w = w from ha).symm
def IsPlaceOver (w : Ω) (a : k) (O : ValuationSubring Ω) : Prop :=
  (∀ c : k, algebraMap k Ω c ∈ O) ∧ w ∈ O ∧ O.valuation (w - algebraMap k Ω a) < 1
def Ine (w : Ω) (O : ValuationSubring Ω) : Set (Ω ≃ₐ[k] Ω) :=
  {g | g ∈ GaloisGroupFixing k Ω w ∧ (∀ z, g z ∈ O ↔ z ∈ O) ∧ ∀ z ∈ O, O.valuation (g z - z) < 1}
end covers

def CoversOfMultiplicativeGroup : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω] (w : Ω) (H : Subgroup (Ω ≃ₐ[k] Ω)) (S : Finset Ω), Transcendental k w →
  Algebra.IsAlgebraic (IntermediateField.adjoin k {w}) Ω → H ≤ GaloisGroupFixing k Ω w →
  (∀ g ∈ GaloisGroupFixing k Ω w, ∀ h ∈ H, g * h * g⁻¹ ∈ H) → (∀ g ∈ GaloisGroupFixing k Ω w, (∀ y ∈ S, g y = y) → g ∈ H) →
  (∀ (a : k) (O : ValuationSubring Ω), a ≠ 0 → IsPlaceOver k Ω w a O → Ine k Ω w O ⊆ H) →
  ∃ (M : ℕ) (y : Ω), 0 < M ∧ y ^ M = w ∧ ∀ g ∈ GaloisGroupFixing k Ω w, g ∈ H ↔ g y = y

def KummerCoversOfLine : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω] (w : Ω) (H : Subgroup (Ω ≃ₐ[k] Ω)) (S : Finset Ω) (Z : Finset k), Transcendental k w →
  Algebra.IsAlgebraic (IntermediateField.adjoin k {w}) Ω → H ≤ GaloisGroupFixing k Ω w →
  (∀ g ∈ GaloisGroupFixing k Ω w, ∀ h ∈ GaloisGroupFixing k Ω w, g * h * g⁻¹ * h⁻¹ ∈ H) → (∀ g ∈ GaloisGroupFixing k Ω w, (∀ y ∈ S, g y = y) → g ∈ H) →
  (∀ (a : k) (O : ValuationSubring Ω), a ∉ Z → IsPlaceOver k Ω w a O → Ine k Ω w O ⊆ H) →
  ∃ (M : ℕ) (y : k → Ω), 0 < M ∧ (∀ a ∈ Z, y a ^ M = w - algebraMap k Ω a) ∧
    ∀ g ∈ GaloisGroupFixing k Ω w, (∀ a ∈ Z, g (y a) = y a) → g ∈ H

def ART : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (X Y : Multiset (G → (kl p)ˣ)),
  FiniteDimensional ℚ M → (∀ θ ∈ X + Y, IsHom (Gal M) θ ∧ Sm (Gal M) θ) →
  Multiset.card X + Multiset.card Y < p →
  (∃ B : Finset ℕ, ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq M P).Prime → IsFrob M P φ →
    (X.map fun θ => ((θ φ : (kl p)ˣ) : kl p)).sum = (Y.map fun θ => ((θ φ : (kl p)ˣ) : kl p)).sum) →
  Multiset.Rel (fun θ θ' => ∀ g ∈ Gal M, θ g = θ' g) X Y

end DworkFamily.M
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open scoped NumberField

noncomputable section
namespace DworkFamily.M
namespace MonodromyResidueSums

theorem card_dom (F : Type) [CommRing F] [IsDomain F] (q : ℕ) (hq : q.Prime) (hq0 : (q : F) = 0)
    (hroot : ∀ z : F, z ^ q = z) : Nat.card F = q := by
  have hchar : ringChar F = q := CharP.ringChar_of_prime_eq_zero hq hq0
  have : CharP F q := hchar ▸ ringChar.charP _
  have : Fact q.Prime := ⟨hq⟩
  classical
  set f : F[X] := X ^ q - X with hf
  have hdeg : f.natDegree = q := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq.one_lt), natDegree_X_pow]
  have hf0 : f ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hdeg
    exact hq.ne_zero hdeg.symm
  have hmem : ∀ z : F, z ∈ f.roots.toFinset := by
    intro z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp [hf, Polynomial.IsRoot, hroot z]
  have hinj : Function.Injective (fun z => (⟨z, hmem z⟩ : {x // x ∈ f.roots.toFinset})) :=
    fun a b hab => by simpa using hab
  have : Finite F := Finite.of_injective _ hinj
  have hle : Nat.card F ≤ q := by
    have h1 : Nat.card F ≤ Nat.card {x // x ∈ f.roots.toFinset} :=
      Nat.card_le_card_of_injective _ hinj
    have h2 : Nat.card {x // x ∈ f.roots.toFinset} = f.roots.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have h3 := (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)
    omega
  have hge : q ≤ Nat.card F := by
    have := Nat.card_le_card_of_injective (ZMod.castHom (dvd_refl q) F) (RingHom.injective _)
    simpa [Nat.card_zmod] using this
  exact le_antisymm hle hge

theorem card_res (k : Fld) (P : Ideal Zb) [hP : P.IsPrime] (q : ℕ) (hq : q.Prime) (hqP : (q : Zb) ∈ P)
    (h : ∀ y : 𝓞 k, algebraMap (𝓞 k) Zb y ^ q - algebraMap (𝓞 k) Zb y ∈ P) :
    Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = q := by
  have hIp : (P.under (𝓞 k)).IsPrime := Ideal.IsPrime.under (𝓞 k) P
  refine card_dom _ q hq ?_ ?_
  · have h1 : (q : 𝓞 k) ∈ P.under (𝓞 k) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hqP
    have h2 := Ideal.Quotient.eq_zero_iff_mem.2 h1
    rwa [map_natCast] at h2
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.under_def, Ideal.mem_comap,
      map_sub, map_pow]
    exact h y

theorem exists_prime (P : Ideal Zb) (hP : P.IsMaximal) : ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P := by
  have hint : (algebraMap ℤ Zb).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have hm : (P.comap (algebraMap ℤ Zb)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hint P
  have hne : P.comap (algebraMap ℤ Zb) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
  have hpr := Submodule.IsPrincipal.prime_generator_of_isPrime (P.comap (algebraMap ℤ Zb)) hne
  set a := Submodule.IsPrincipal.generator (P.comap (algebraMap ℤ Zb)) with ha
  have hmem : a ∈ P.comap (algebraMap ℤ Zb) := Submodule.IsPrincipal.generator_mem _
  refine ⟨a.natAbs, Int.prime_iff_natAbs_prime.1 hpr, ?_⟩
  obtain ⟨c, hc⟩ : a ∣ (a.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
  have h2 : (a.natAbs : ℤ) ∈ P.comap (algebraMap ℤ Zb) := by
    rw [hc]; exact Ideal.mul_mem_right _ _ hmem
  rw [Ideal.mem_comap] at h2
  simpa using h2

theorem coe_alg (k : Fld) (y : 𝓞 k) : ((algebraMap (𝓞 k) Zb y : Zb) : Qb) = ((y : k) : Qb) := rfl

theorem coe_smul (g : G) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl

theorem bot_int (y : 𝓞 (⊥ : Fld)) : ∃ n : ℤ, algebraMap (𝓞 (⊥ : Fld)) Zb y = (n : Zb) := by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 (y : (⊥ : Fld)).2
  have hi0 : IsIntegral ℤ ((y : (⊥ : Fld)) : Qb) :=
    (NumberField.RingOfIntegers.isIntegral_coe y).map (IsScalarTower.toAlgHom ℤ (⊥ : Fld) Qb)
  have hi : IsIntegral ℤ r := by
    rw [← hr] at hi0
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective).1 hi0
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine ⟨n, ?_⟩
  apply NumberField.RingOfIntegers.ext
  show ((y : (⊥ : Fld)) : Qb) = algebraMap (𝓞 Qb) Qb (n : Zb)
  rw [← hr]
  simp

theorem card_bot (P : Ideal Zb) [hP : P.IsPrime] (q : ℕ) (hq : q.Prime) (hqP : (q : Zb) ∈ P) :
    Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = q := by
  refine card_res ⊥ P q hq hqP fun y => ?_
  obtain ⟨n, hn⟩ := bot_int y
  rw [hn]
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ n ^ q - n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
    push_cast; rw [ZMod.pow_card]; simp)
  have h2 : (n : Zb) ^ q - n = q * (c : Zb) := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) hc
  rw [h2]
  exact Ideal.mul_mem_right _ _ hqP

theorem frob_down (M : Fld) (P : Ideal Zb) (hP : P.IsMaximal) (φ : G) (hφ : φ ∈ Gal M)
    (h : IsFrob ⊥ P φ) : (GaloisComparison.qq M P).Prime ∧ IsFrob M P φ := by
  obtain ⟨q, hq, hqP⟩ := exists_prime P hP
  have : P.IsPrime := hP.isPrime
  have hb := card_bot P q hq hqP
  have h1 : ∀ x : Zb, φ • x - x ^ q ∈ P := fun x => by simpa [hb] using h.2 x
  have hfix : ∀ y : 𝓞 M, φ • algebraMap (𝓞 M) Zb y = algebraMap (𝓞 M) Zb y := fun y => by
    apply NumberField.RingOfIntegers.ext
    show φ ((y : M) : Qb) = ((y : M) : Qb)
    exact (IntermediateField.mem_fixingSubgroup_iff M φ).1 hφ _ (y : M).2
  have hc : Nat.card (𝓞 M ⧸ P.under (𝓞 M)) = q := card_res M P q hq hqP fun y => by
    have := P.neg_mem_iff.2 (h1 (algebraMap (𝓞 M) Zb y))
    rwa [neg_sub, hfix] at this
  refine ⟨by rw [GaloisComparison.qq, hc]; exact hq, hφ, fun x => ?_⟩
  rw [hc]; exact h1 x

end MonodromyResidueSums
end DworkFamily.M
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open scoped NumberField

noncomputable section
namespace DworkFamily.M
namespace MonodromyResidueSums

theorem rel_of_sum {H L α : Type} [Group H] [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (X Y : Multiset α) (χ : α → H →* L) (hc : Multiset.card X + Multiset.card Y < p)
    (hs : ∀ h, (X.map fun a => χ a h).sum = (Y.map fun a => χ a h).sum) :
    Multiset.Rel (fun a b => χ a = χ b) X Y := by
  classical
  have hXY : X.map χ = Y.map χ := by
    set X' := X.map χ with hX'
    set Y' := Y.map χ with hY'
    set S := (X' + Y').toFinset with hS
    have key : ∀ (Z : Multiset (H →* L)), Z.toFinset ⊆ S → ∀ h,
        (Z.map fun m => m h).sum = ∑ m ∈ S, (Z.count m : L) * m h := by
      intro Z hZ h
      rw [Finset.sum_multiset_map_count]
      simp only [nsmul_eq_mul]
      refine Finset.sum_subset hZ fun m _ hm => ?_
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hm)]
      simp
    have hsX : X'.toFinset ⊆ S := fun m hm => by
      rw [hS, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inl (by simpa using hm)
    have hsY : Y'.toFinset ⊆ S := fun m hm => by
      rw [hS, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inr (by simpa using hm)
    have li := linearIndependent_iff'.1 (linearIndependent_monoidHom H L) S
      (fun m => (X'.count m : L) - (Y'.count m : L)) (by
        funext h
        have h1 := key X' hsX h
        have h2 := key Y' hsY h
        have h3 : (X'.map fun m => m h).sum = (Y'.map fun m => m h).sum := by
          rw [hX', hY', Multiset.map_map, Multiset.map_map]; exact hs h
        rw [h1, h2] at h3
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          Pi.zero_apply, h3, sub_self])
    ext m
    by_cases hm : m ∈ S
    · have h0 := li m hm
      have h1 : ((X'.count m : ℕ) : L) = (Y'.count m : ℕ) := sub_eq_zero.1 h0
      have h2 := (CharP.natCast_eq_natCast L p).1 h1
      have hx : X'.count m < p := by
        have h5 := Multiset.count_le_card m X'
        have h6 : Multiset.card X' = Multiset.card X := Multiset.card_map _ _
        omega
      have hy : Y'.count m < p := by
        have h5 := Multiset.count_le_card m Y'
        have h6 : Multiset.card Y' = Multiset.card Y := Multiset.card_map _ _
        omega
      exact Nat.ModEq.eq_of_lt_of_lt h2 hx hy
    · rw [Multiset.count_eq_zero_of_notMem fun h => hm (hsX (by simpa using h)),
        Multiset.count_eq_zero_of_notMem fun h => hm (hsY (by simpa using h))]
  have h := (Multiset.rel_eq (s := X.map χ) (t := Y.map χ)).2 hXY
  exact Multiset.rel_map.1 h

def res (H : Subgroup G) {L : Type} [Field L] (θ : G → Lˣ) : H →* L := by
  classical
  exact if h : IsHom H θ then
    { toFun := fun g => ((θ g : Lˣ) : L)
      map_one' := by
        have h1 := h 1 H.one_mem 1 H.one_mem
        rw [mul_one] at h1
        have h2 : θ 1 = 1 := by simpa using h1.symm
        simp [h2]
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, h _ a.2 _ b.2, Units.val_mul] }
  else 1

theorem res_apply (H : Subgroup G) {L : Type} [Field L] {θ : G → Lˣ} (h : IsHom H θ) (g : H) :
    res H θ g = ((θ g : Lˣ) : L) := by
  unfold res
  rw [dif_pos h]
  rfl

theorem gal_anti {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff a g).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff b g).1 hg x (h hx)

theorem field_of {Q : Type} [One Q] (H : Subgroup G) (s : Multiset (G → Q))
    (h : ∀ θ ∈ s, Sm H θ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ θ ∈ s, ∀ g ∈ H, g ∈ Gal N → θ g = 1 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | cons a s ih =>
    obtain ⟨N, hN, hs⟩ := ih fun θ hθ => h θ (Multiset.mem_cons_of_mem hθ)
    obtain ⟨N', hN', ha⟩ := h a (Multiset.mem_cons_self a s)
    refine ⟨N ⊔ N', IntermediateField.finiteDimensional_sup N N', fun θ hθ g hg hgN => ?_⟩
    rcases Multiset.mem_cons.1 hθ with rfl | hθ
    · exact ha g hg (gal_anti le_sup_right hgN)
    · exact hs θ hθ g hg (gal_anti le_sup_left hgN)

theorem gal_closure (M N₀ : Fld) (h1 : FiniteDimensional ℚ M) (h2 : FiniteDimensional ℚ N₀) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ M ≤ N ∧ N₀ ≤ N := by
  obtain ⟨K, hK⟩ : ∃ K : Fld, K = M ⊔ N₀ := ⟨_, rfl⟩
  have hfd : FiniteDimensional ℚ K := hK ▸ IntermediateField.finiteDimensional_sup M N₀
  have hle : K ≤ IntermediateField.normalClosure ℚ K Qb := IntermediateField.le_normalClosure _
  refine ⟨IntermediateField.normalClosure ℚ K Qb, ?_, ⟨bot_le, fun g _ h hh => ?_⟩,
    (hK ▸ le_sup_left : M ≤ K).trans hle, (hK ▸ le_sup_right : N₀ ≤ K).trans hle⟩
  · infer_instance
  · have hn : Normal ℚ (IntermediateField.normalClosure ℚ K Qb) := by
      have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
      exact _root_.normalClosure.normal ℚ K Qb
    have hmap := IntermediateField.normal_iff_forall_map_le.1 hn
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have h3 : (g⁻¹ : G) x ∈ IntermediateField.normalClosure ℚ K Qb :=
      hmap (g⁻¹ : G).toAlgHom ⟨x, hx, rfl⟩
    have h4 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ h3
    show g (h ((g⁻¹ : G) x)) = x
    rw [h4]
    exact AlgEquiv.apply_symm_apply g x

theorem mem_gal_bot (g : G) : g ∈ Gal (⊥ : Fld) :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes r

theorem sums (hC : Chebotarev) (p : ℕ) [Fact p.Prime] (M : Fld) (X Y : Multiset (G → (kl p)ˣ))
    (hM : FiniteDimensional ℚ M) (hθ : ∀ θ ∈ X + Y, IsHom (Gal M) θ ∧ Sm (Gal M) θ)
    (hex : ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq M P).Prime →
      IsFrob M P φ → (X.map fun θ => ((θ φ : (kl p)ˣ) : kl p)).sum =
        (Y.map fun θ => ((θ φ : (kl p)ˣ) : kl p)).sum) (g : G) (hg : g ∈ Gal M) :
    (X.map fun θ => ((θ g : (kl p)ˣ) : kl p)).sum =
      (Y.map fun θ => ((θ g : (kl p)ˣ) : kl p)).sum := by
  obtain ⟨N₀, hN₀, htriv⟩ := field_of (Gal M) (X + Y) fun θ h => (hθ θ h).2
  obtain ⟨N, hN, hgal, hMN, hN₀N⟩ := gal_closure M N₀ hM hN₀
  obtain ⟨B, hB⟩ := hex
  obtain ⟨P, hPm, hoff, -, φ, hφ, hgN⟩ := hC ⊥ N hN hgal g (mem_gal_bot g) (B.filter Nat.Prime)
    fun q hq => (Finset.mem_filter.1 hq).2
  have hd : φ⁻¹ * g ∈ Gal M := gal_anti hMN hgN
  have hφM : φ ∈ Gal M := by
    have := (Gal M).mul_mem hg ((Gal M).inv_mem hd)
    simpa using this
  obtain ⟨hqq, hfr⟩ := frob_down M P hPm φ hφM hφ
  have hsum := hB P φ hPm (fun q hqB hq => hoff q (Finset.mem_filter.2 ⟨hqB, hq⟩)) hqq hfr
  have hval : ∀ θ ∈ X + Y, θ g = θ φ := fun θ h => by
    have h1 := (hθ θ h).1 φ hφM _ hd
    rw [mul_inv_cancel_left, htriv θ h _ hd (gal_anti hN₀N hgN), mul_one] at h1
    exact h1
  rw [Multiset.map_congr rfl fun θ h => congrArg Units.val (hval θ (Multiset.mem_add.2 (Or.inl h))),
    Multiset.map_congr (t := Y) rfl fun θ h => congrArg Units.val (hval θ (Multiset.mem_add.2 (Or.inr h)))]
  exact hsum

end MonodromyResidueSums
end DworkFamily.M
end
end
section

open scoped Matrix Pointwise

noncomputable section
namespace DworkFamily.Q.GeometricDetClass

section
variable {K : Type} [Field K] {n : ℕ}

def Pw (K : Type) [Field K] (n q : ℕ) : Subgroup Kˣ where
  carrier := {x | ∃ a : Kˣ, a ^ q = a ∧ a ^ n = x}
  one_mem' := ⟨1, one_pow _, one_pow _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [mul_pow, ha, hb], mul_pow _ _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, by rw [inv_pow, ha], inv_pow _ _⟩

abbrev dU (M : GL (Fin n) K) : Kˣ := Matrix.GeneralLinearGroup.det M

theorem coe_detUnit (M : GL (Fin n) K) : (dU M : K) = M.val.det := rfl

theorem smul_val (c : Kˣ) (A : GL (Fin n) K) : (c • A).val = (c : K) • A.val := rfl

theorem dU_smul_eq_pow_mul (c : Kˣ) (M : GL (Fin n) K) : dU (c • M) = c ^ n * dU M := by
  apply Units.ext
  rw [coe_detUnit, smul_val, Matrix.det_smul, Fintype.card_fin]
  simp

def IsProjectivelyRational (q : ℕ) (M : GL (Fin n) K) : Prop := ∃ c : Kˣ, DworkFamily.M.HasFrobeniusFixedEntries q (c • M)

open Classical in
def cl (q : ℕ) (M : GL (Fin n) K) : Kˣ ⧸ Pw K n q :=
  if h : IsProjectivelyRational q M then QuotientGroup.mk (dU (h.choose • M)) else 1

variable {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem rat_mul {A B : GL (Fin n) K} (hA : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) A) (hB : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) B) :
    DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) (A * B) := by
  have : ExpChar K p := ExpChar.prime Fact.out
  intro i j
  rw [Units.val_mul, Matrix.mul_apply, ← iterateFrobenius_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, hA i k, hB k j]

theorem rat_det {A : GL (Fin n) K} (hA : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) A) : dU A ^ (p ^ f) = dU A := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have e : (iterateFrobenius K p f).mapMatrix A.val = A.val := by
    ext i j
    simp [iterateFrobenius_def, hA i j]
  have hd := RingHom.map_det (iterateFrobenius K p f) A.val
  rw [e, iterateFrobenius_def] at hd
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_detUnit]
  exact hd

omit [Fact p.Prime] [CharP K p] in
theorem ratio {q : ℕ} (hn : 0 < n) {c c' : Kˣ} {M : GL (Fin n) K} (h : DworkFamily.M.HasFrobeniusFixedEntries q (c • M))
    (h' : DworkFamily.M.HasFrobeniusFixedEntries q (c' • M)) : (c'⁻¹ * c) ^ q = c'⁻¹ * c := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M.val i j ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : M.val = 0 := by
      ext i j
      exact hc i j
    have hd := M.isUnit.map (Matrix.detMonoidHom (n := Fin n) (R := K))
    have : Matrix.detMonoidHom M.val = (0 : K) := by
      rw [h0]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      simp [Matrix.det_zero]
    rw [this] at hd
    exact not_isUnit_zero hd
  have e1 := h i j
  have e2 := h' i j
  rw [smul_val, Matrix.smul_apply, smul_eq_mul, mul_pow] at e1 e2
  have hX : M.val i j ^ q ≠ 0 := pow_ne_zero _ hij
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow]
  have hc : (c : K) ≠ 0 := c.ne_zero
  have hc' : (c' : K) ≠ 0 := c'.ne_zero
  have key : (c : K) ^ q * c' = c * (c' : K) ^ q := by
    apply mul_right_cancel₀ hX
    linear_combination (c' : K) * e1 - (c : K) * e2
  have hq : (c' : K) ^ q ≠ 0 := pow_ne_zero _ hc'
  field_simp
  linear_combination key

omit [Fact p.Prime] [CharP K p] in
theorem cl_eq {q : ℕ} (hn : 0 < n) {c : Kˣ} {M : GL (Fin n) K} (h : DworkFamily.M.HasFrobeniusFixedEntries q (c • M)) :
    cl q M = QuotientGroup.mk (dU (c • M)) := by
  have hp : IsProjectivelyRational q M := ⟨c, h⟩
  rw [cl, dif_pos hp, QuotientGroup.eq]
  have hc := hp.choose_spec
  refine ⟨hp.choose⁻¹ * c, ratio hn h hc, ?_⟩
  rw [dU_smul_eq_pow_mul, dU_smul_eq_pow_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel, mul_one, mul_pow, inv_pow]

theorem cl_mul (hn : 0 < n) {A B : GL (Fin n) K} (hA : IsProjectivelyRational (p ^ f) A) (hB : IsProjectivelyRational (p ^ f) B) :
    cl (p ^ f) (A * B) = cl (p ^ f) A * cl (p ^ f) B := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨c', hc'⟩ := hB
  have e : (c * c') • (A * B) = (c • A) * (c' • B) := by
    apply Units.ext
    rw [Units.val_mul, smul_val, smul_val, smul_val, Units.val_mul, Units.val_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
  have h : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) ((c * c') • (A * B)) := by
    rw [e]
    exact rat_mul hc hc'
  rw [cl_eq hn h, cl_eq hn hc, cl_eq hn hc', e, ← QuotientGroup.mk_mul]
  exact congrArg _ (map_mul Matrix.GeneralLinearGroup.det _ _)

theorem cl_pow (hn : 0 < n) {A : GL (Fin n) K} (hA : IsProjectivelyRational (p ^ f) A) : cl (p ^ f) A ^ n = 1 := by
  obtain ⟨c, hc⟩ := hA
  rw [cl_eq hn hc, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨_, rat_det hc, rfl⟩

omit [CharP K p] in
theorem cl_one (hn : 0 < n) : cl (p ^ f) (1 : GL (Fin n) K) = 1 := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) ((1 : Kˣ) • (1 : GL (Fin n) K)) := by
    intro i j
    rw [one_smul, Units.val_one, Matrix.one_apply]
    split_ifs
    · simp
    · exact zero_pow hq
  rw [cl_eq hn h, one_smul, show dU (1 : GL (Fin n) K) = 1 from map_one _]
  rfl

omit [Fact p.Prime] [CharP K p] in
theorem cl_triv {q : ℕ} (hn : 0 < n) {c : Kˣ} {M : GL (Fin n) K} (h : DworkFamily.M.HasFrobeniusFixedEntries q (c • M)) (h1 : cl q M = 1) :
    ∃ a : K, a ^ q = a ∧ a ^ n = (c • M).val.det := by
  rw [cl_eq hn h, QuotientGroup.eq_one_iff] at h1
  obtain ⟨a, ha, hd⟩ := h1
  refine ⟨a, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ha]
  · rw [← Units.val_pow_eq_pow_val, hd]
    rfl
end
end DworkFamily.Q.GeometricDetClass
end
end
section

noncomputable section
namespace DworkFamily.M.KummerLagrangeResolvent
open Polynomial IntermediateField algebraAdjoinAdjoin

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem transc_mul {t : Ω} (ht : Transcendental k t) {ζ : k} (hζ : ζ ≠ 0) :
    Transcendental k (algebraMap k Ω ζ * t) := by
  intro h
  apply ht
  have h2 := (isAlgebraic_algebraMap (R := k) (A := Ω) ζ⁻¹).mul h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ, map_one, one_mul] at h2

theorem alg_up {w t : Ω} (h : w ∈ k⟮t⟯) [Algebra.IsAlgebraic k⟮w⟯ Ω] :
    Algebra.IsAlgebraic k⟮t⟯ Ω := by
  have hle : k⟮w⟯ ≤ k⟮t⟯ := IntermediateField.adjoin_simple_le_iff.2 h
  let _ : Algebra k⟮w⟯ k⟮t⟯ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k⟮w⟯ k⟮t⟯ Ω := .of_algebraMap_eq (fun _ => rfl)
  exact (inferInstance : Algebra.IsAlgebraic k⟮w⟯ Ω).extendScalars
    (show Function.Injective (algebraMap k⟮w⟯ k⟮t⟯) from (IntermediateField.inclusion hle).injective)

theorem exists_place {t : Ω} (ht : Transcendental k t) :
    ∃ O : ValuationSubring Ω, (∀ c : k, algebraMap k Ω c ∈ O) ∧ t ∈ O.nonunits := by
  let A : Subring Ω := (Algebra.adjoin k {t}).toSubring
  have htA : t ∈ A := Algebra.self_mem_adjoin_singleton k t
  let I : Ideal A := Ideal.span {⟨t, htA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one I).1 h)
    obtain ⟨p, hp⟩ := adj_aeval (k := k) (s := t) ⟨b.1, b.2⟩
    have h1 : (b : Ω) * t = 1 := congrArg Subtype.val hb
    have h2 : aeval t (p * X - 1) = 0 := by
      simp only [map_sub, map_mul, aeval_X, map_one]
      rw [← hp, h1, sub_self]
    have h3 := transcendental_iff.1 ht _ h2
    have h4 := congrArg (fun q => coeff q 0) h3
    simp at h4
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨O, fun c => h1 ((Algebra.adjoin k {t}).algebraMap_mem c), h2 ⟨⟨t, htA⟩, ?_, rfl⟩⟩
  exact Ideal.subset_span rfl

variable [CharZero k] [IsAlgClosed Ω]

theorem auto_ext {t : Ω} (ht : Transcendental k t) [Algebra.IsAlgebraic k⟮t⟯ Ω] {ζ : k}
    (hζ : ζ ≠ 0) : ∃ g : Ω ≃ₐ[k] Ω, g t = algebraMap k Ω ζ * t := by
  let t' := algebraMap k Ω ζ * t
  have ht' : Transcendental k t' := transc_mul ht hζ
  have hle1 : k⟮t'⟯ ≤ k⟮t⟯ := IntermediateField.adjoin_simple_le_iff.2
    (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k t))
  have hle2 : k⟮t⟯ ≤ k⟮t'⟯ := IntermediateField.adjoin_simple_le_iff.2 (by
    have : t = algebraMap k Ω ζ⁻¹ * t' := by
      simp only [t']
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ, map_one, one_mul]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k t'))
  have hEq : k⟮t'⟯ = k⟮t⟯ := le_antisymm hle1 hle2
  let σ : k⟮t⟯ ≃ₐ[k] k⟮t⟯ := (RatFunc.algEquivOfTranscendental t ht).symm.trans
    ((RatFunc.algEquivOfTranscendental t' ht').trans (IntermediateField.equivOfEq hEq))
  have hσ : ((σ (AdjoinSimple.gen k t) : k⟮t⟯) : Ω) = t' := by
    have h0 : (RatFunc.algEquivOfTranscendental t ht).symm (AdjoinSimple.gen k t) = RatFunc.X := by
      rw [AlgEquiv.symm_apply_eq]
      ext
      simp
    simp only [σ, AlgEquiv.trans_apply, h0]
    have hgen : ∀ x : k⟮t'⟯, ((IntermediateField.equivOfEq hEq x : k⟮t⟯) : Ω) = (x : Ω) :=
      fun x => rfl
    rw [hgen]
    exact RatFunc.algEquivOfTranscendental_X t' ht'
  have : IsAlgClosure k⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  let E := IsAlgClosure.equivOfEquiv Ω Ω σ.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := E) (fun c => ?_), ?_⟩
  · have h1 : algebraMap k Ω c = algebraMap k⟮t⟯ Ω (algebraMap k k⟮t⟯ c) := rfl
    rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
    simp
  · have h1 : t = algebraMap k⟮t⟯ Ω (AdjoinSimple.gen k t) := rfl
    show E t = _
    conv_lhs => rw [h1]
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    exact hσ

theorem exists_stab [IsAlgClosed k] {t : Ω} (ht : Transcendental k t) [Algebra.IsAlgebraic k⟮t⟯ Ω]
    {ζ : k} (hζ : ζ ≠ 0) (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O)
    (hs : t ∈ O.nonunits) :
    ∃ g : Ω ≃ₐ[k] Ω, g t = algebraMap k Ω ζ * t ∧ ∀ z, g z ∈ O ↔ z ∈ O := by
  obtain ⟨g₀, hg₀⟩ := auto_ext ht hζ
  let O' := O.comap (g₀ : Ω →+* Ω)
  have hmem : ∀ z, z ∈ O' ↔ g₀ z ∈ O := fun z => ValuationSubring.mem_comap
  have hk' : ∀ c : k, algebraMap k Ω c ∈ O' := fun c => by
    rw [hmem, AlgEquiv.commutes]; exact hk c
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hs' : t ∈ O'.nonunits := by
    refine O'.mem_nonunits_iff_or.2 (Or.inr ?_)
    rw [hmem, map_inv₀, hg₀]
    have h1 : algebraMap k Ω ζ * t ∈ O.nonunits := nonunits_mul O (hk ζ) hs
    rcases O.mem_nonunits_iff_or.1 h1 with h | h
    · exact absurd h (mul_ne_zero (by simpa using hζ) ht0)
    · exact h
  obtain ⟨h, hh⟩ := conj_k t ht O O' hk hk' hs hs'
  refine ⟨(h.restrictScalars k).trans g₀, ?_, fun z => ?_⟩
  · have : h t = t := h.commutes (AdjoinSimple.gen k t)
    simp [this, hg₀]
  · rw [hh z, hmem]
    rfl

end
end DworkFamily.M.KummerLagrangeResolvent
end
end
section

noncomputable section
namespace DworkFamily.M.KummerLagrangeResolvent
open Polynomial IntermediateField algebraAdjoinAdjoin

section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

theorem kummer_dvd (w y : Ω) (a : k) (M : ℕ) (hM : 0 < M) (R : k[X]) (hR : R ≠ 0)
    (hw : Transcendental k w) [Algebra.IsAlgebraic k⟮w⟯ Ω] (hy : y ^ M = aeval w R)
    (hfix : ∀ O, IsPlaceOver k Ω w a O → ∀ g ∈ Ine k Ω w O, g y = y) :
    M ∣ R.rootMultiplicity a := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (w - algebraMap k Ω a) hM
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k M
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  have hwt : w = t ^ M + algebraMap k Ω a := by rw [ht]; ring
  have htr : Transcendental k t := fun h =>
    hw (hwt ▸ (h.pow M).add (isAlgebraic_algebraMap a))
  have ht0 : t ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hmemw : w ∈ k⟮t⟯ := by
    rw [hwt]
    exact add_mem (pow_mem (mem_adjoin_simple_self k t) M) (IntermediateField.algebraMap_mem _ _)
  have := alg_up hmemw
  obtain ⟨O, hk, hs⟩ := exists_place htr
  have htO : t ∈ O := O.nonunits_subset hs
  obtain ⟨g, hgt, hgO⟩ := exists_stab htr hζ0 O hk hs
  have hgw : g w = w := by
    conv_lhs => rw [hwt]
    rw [map_add, map_pow, hgt, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul,
      AlgEquiv.commutes, ← hwt]
  have hwa : w - algebraMap k Ω a ∈ O.nonunits := by
    rw [← ht]
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ]
    exact nonunits_mul O (O.pow_mem htO n) hs
  have hwO : w ∈ O := by
    rw [hwt]; exact O.add_mem _ _ (O.pow_mem htO M) (hk a)
  have hPl : IsPlaceOver k Ω w a O := ⟨hk, hwO, O.mem_nonunits_iff.1 hwa⟩
  have hIne : g ∈ Ine k Ω w O := ⟨hgw, hgO, fun z hz =>
    O.mem_nonunits_iff.1 (inertia_of_stab t htr O hk hs g hgO hz)⟩
  have hgy := hfix O hPl g hIne
  obtain ⟨U, hU, hU'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  set e := R.rootMultiplicity a with he
  have hUa : U.eval a ≠ 0 := fun h => hU' (dvd_iff_isRoot.2 h)
  have hu : y ^ M = (t ^ e) ^ M * aeval w U := by
    rw [hy]
    conv_lhs => rw [hU]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    rw [← ht, ← pow_mul, ← pow_mul, mul_comm M e]
  have huc : aeval w U = aeval t (U.comp (X ^ M + C a)) := by
    rw [aeval_comp]
    simp [hwt]
  have huO : aeval w U ∈ O := by rw [huc]; exact aeval_mem O hk htO _
  have hun : aeval w U ∉ O.nonunits := by
    rw [huc, nonunit_iff O hk hs, coeff_zero_eq_eval_zero, eval_comp]
    simpa [hM.ne'] using hUa
  have hte : t ^ e ≠ 0 := pow_ne_zero _ ht0
  obtain ⟨z, hz⟩ : ∃ z, z * t ^ e = y := ⟨y / t ^ e, div_mul_cancel₀ _ hte⟩
  have hzM : z ^ M = aeval w U := by
    have : z ^ M * (t ^ e) ^ M = aeval w U * (t ^ e) ^ M := by
      rw [← mul_pow, hz, hu, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ hte) this
  have hvu : O.valuation (aeval w U) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 huO) (not_lt.1 fun h => hun (O.mem_nonunits_iff.2 h))
  have hvz : O.valuation z = 1 := by
    have : O.valuation z ^ M = 1 := by rw [← map_pow, hzM, hvu]
    exact (pow_eq_one_iff.1 this).resolve_right hM.ne'
  have hzO : z ∈ O := (O.valuation_le_one_iff _).1 hvz.le
  have hz0 : z ≠ 0 := fun h => by simp [h] at hvz
  have hzi : z⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hvz, inv_one])
  have hgz : algebraMap k Ω (ζ ^ e) * g z = z := by
    have h1 := congrArg g hz
    rw [map_mul, hgy, map_pow, hgt, mul_pow, ← map_pow, ← hz] at h1
    have : (algebraMap k Ω (ζ ^ e) * g z) * t ^ e = z * t ^ e := by rw [← h1]; ring
    exact mul_right_cancel₀ hte this
  have hgzz := inertia_of_stab t htr O hk hs g hgO hzO
  have h1 : algebraMap k Ω (1 - ζ ^ e) ∈ O.nonunits := by
    have : algebraMap k Ω (1 - ζ ^ e) = z⁻¹ * (algebraMap k Ω (ζ ^ e) * (g z - z)) := by
      rw [mul_sub, hgz, map_sub, map_one]
      field_simp
    rw [this]
    exact nonunits_mul O hzi (nonunits_mul O (hk _) hgzz)
  have h2 := const_nonunit O hk h1
  exact hζ.dvd_of_pow_eq_one e (by linear_combination -h2)

omit [CharZero k] in
theorem poly_factor (R : k[X]) (Z : Finset k) (M : ℕ)
    (hdvd : ∀ a, a ∉ Z → M ∣ R.rootMultiplicity a) :
    ∃ (c : k) (W : k[X]) (e : k → ℕ), R = C c * W ^ M * ∏ b ∈ Z, (X - C b) ^ e b := by
  classical
  have hs := (IsAlgClosed.splits R).eq_prod_roots
  set T := R.roots.toFinset
  have h1 : (R.roots.map (fun a => X - C a)).prod =
      ∏ b ∈ T, (X - C b) ^ R.rootMultiplicity b := by
    rw [Finset.prod_multiset_map_count]
    exact Finset.prod_congr rfl (fun b _ => by rw [count_roots])
  refine ⟨R.leadingCoeff, ∏ b ∈ T.filter (· ∉ Z), (X - C b) ^ (R.rootMultiplicity b / M),
    fun b => R.rootMultiplicity b, ?_⟩
  have h2 : (∏ b ∈ T.filter (· ∉ Z), (X - C b) ^ (R.rootMultiplicity b / M)) ^ M =
      ∏ b ∈ T.filter (· ∉ Z), (X - C b) ^ R.rootMultiplicity b := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun b hb => ?_)
    rw [← pow_mul, Nat.div_mul_cancel (hdvd b (Finset.mem_filter.1 hb).2)]
  have h3 : ∏ b ∈ T.filter (· ∈ Z), (X - C b) ^ R.rootMultiplicity b =
      ∏ b ∈ Z, (X - C b) ^ R.rootMultiplicity b := by
    refine Finset.prod_subset (fun b hb => (Finset.mem_filter.1 hb).2) (fun b hb hb' => ?_)
    have : b ∉ T := fun h => hb' (Finset.mem_filter.2 ⟨h, hb⟩)
    have h0 : R.rootMultiplicity b = 0 := by
      rw [← count_roots]
      exact Multiset.count_eq_zero.2 (fun h => this (Multiset.mem_toFinset.2 h))
    rw [h0, pow_zero]
  rw [h2, ← h3, mul_assoc, mul_comm (∏ b ∈ T.filter (· ∉ Z), _),
    Finset.prod_filter_mul_prod_filter_not, ← h1]
  exact hs

omit [CharZero k] in
theorem root_in_k {M : ℕ} (hM : 0 < M) {x : Ω} (hx : x ^ M = 1) :
    ∃ c : k, algebraMap k Ω c = x := by
  have hm : (X ^ M - 1 : k[X]).Monic := by simpa using monic_X_pow_sub_C (1 : k) hM.ne'
  have h0 : ((X ^ M - 1 : k[X]).map (algebraMap k Ω)) ≠ 0 := (hm.map _).ne_zero
  have h1 : x ∈ ((X ^ M - 1 : k[X]).map (algebraMap k Ω)).roots := by
    rw [mem_roots h0]
    simp [hx]
  rw [Splits.roots_map (IsAlgClosed.splits _)] at h1
  obtain ⟨c, -, hc⟩ := Multiset.mem_map.1 h1
  exact ⟨c, hc⟩

omit [CharZero k] in
theorem fix_of_factor (w : Ω) (Z : Finset k) (M : ℕ) (hM : 0 < M) (y : k → Ω)
    (hy : ∀ a ∈ Z, y a ^ M = w - algebraMap k Ω a) (R : k[X]) (hR : R ≠ 0)
    (hdvd : ∀ a, a ∉ Z → M ∣ R.rootMultiplicity a) (u : Ω) (hu0 : u ≠ 0)
    (hu : u ^ M = aeval w R) (g : Ω ≃ₐ[k] Ω) (hgw : g w = w) (hgy : ∀ a ∈ Z, g (y a) = y a) :
    g u = u := by
  obtain ⟨c, W, e, hR'⟩ := poly_factor R Z M hdvd
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hM
  let r : Ω := aeval w (C c' * W)
  let Y : Ω := ∏ b ∈ Z, y b ^ e b
  have h1 : (r * Y) ^ M = u ^ M := by
    rw [hu]
    conv_rhs => rw [hR']
    simp only [r, Y, mul_pow, ← Finset.prod_pow, map_mul, map_prod, map_pow, map_sub, aeval_X,
      aeval_C, ← hc']
    congr 1
    refine Finset.prod_congr rfl (fun b hb => ?_)
    rw [← hy b hb, ← pow_mul, ← pow_mul, mul_comm]
  have hrY : r * Y ≠ 0 := fun h => by
    rw [h, zero_pow hM.ne'] at h1
    exact pow_ne_zero M hu0 h1.symm
  obtain ⟨ξ, hξ⟩ := root_in_k (k := k) hM (x := u / (r * Y)) (by
    rw [div_pow, h1, div_self (pow_ne_zero M hu0)])
  have hu' : u = algebraMap k Ω ξ * (r * Y) := by
    rw [hξ, div_mul_cancel₀ _ hrY]
  have hr : g r = r := by
    simp only [r]
    have := Polynomial.aeval_algHom_apply (g : Ω →ₐ[k] Ω) w (C c' * W)
    rw [show (g : Ω →ₐ[k] Ω) w = w from hgw] at this
    exact this.symm
  have hY : g Y = Y := by
    simp only [Y, map_prod, map_pow]
    exact Finset.prod_congr rfl (fun b hb => by rw [hgy b hb])
  rw [hu', map_mul, map_mul, hr, hY, AlgEquiv.commutes]

end
end DworkFamily.M.KummerLagrangeResolvent
end
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.M

theorem gt : BigImageGroupCriterion := by
  intro n hn h2 p t u k _ _ _ Γ Γg T x φ ζ hp hfo hfin hgΓ hnorm hTΓ hsol hΓ ht hJ norms_le_uniformBound hu hpt hζ hx
    hxΓ hφΓ hφx htr
  by_cases hmono : ∃ g ∈ Γ, ¬ ∃ τ, LarsenPink.Mono g τ
  · right; right
    have hG : LarsenPink.GroupMain n (LarsenPinkRootElements.J n) := by
      rw [LarsenPinkRootElements.J, dif_pos ⟨hn, h2⟩]; exact (LarsenPinkRootElements.groupMain hn h2).choose_spec
    obtain ⟨f, F', N₀, X, hq, hK, hN, hN1, hN2, hper, -⟩ :=
      hG p t u k Γ x φ ζ hp hfo hfin ht hJ norms_le_uniformBound hu hζ hx hxΓ hφΓ hφx hmono
    have hnt : n < t := by
      have h1 : n < 23 ^ n := Nat.lt_pow_self (by norm_num)
      have h3 : 23 ^ n ≤ 23 ^ n ^ 2 :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) n)
      omega
    have h2t : 2 < t := by have := hn.two_le; omega
    have hp3 : 3 ≤ p := by
      have h1 : t ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).1 hpt.symm
      have h3 := Nat.le_of_dvd (by have := hp.one_lt; omega) h1
      omega
    have hf0 : f ≠ 0 := by
      rintro rfl
      norm_num at hq
    let c : GL (Fin n) k →* GL (Fin n) k := (MulAut.conj X⁻¹).toMonoidHom
    have hY : N₀.map c ≤ Γg := by
      apply PerfectSubgroupSoluble.perfect_le hgΓ hnorm hTΓ hsol hΓ
      · rw [← Subgroup.map_commutator, hper]
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨w, hw, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hN1 hg)
        obtain ⟨γ, hγ, rfl⟩ := hw
        refine Subgroup.mem_sup_of_normal_right.2 ⟨γ, hγ, z, hz, ?_⟩
        have hz' : X * z = z * X := Subgroup.mem_center_iff.1 hz X
        show γ * z = X⁻¹ * ((X * γ * X⁻¹) * z) * X⁻¹⁻¹
        calc γ * z = X⁻¹ * (X * γ * X⁻¹ * (X * z)) := by group
          _ = _ := by rw [hz']; group
    have hNΓg : ∀ g ∈ N₀, X⁻¹ * g * X ∈ Γg := by
      intro g hg
      have := hY ⟨g, hg, rfl⟩
      have e : c g = X⁻¹ * g * X := by
        show X⁻¹ * g * X⁻¹⁻¹ = _
        rw [inv_inv]
      rwa [e] at this
    rcases hK with hK | hK
    swap
    · exact (PerfectSubgroupSoluble.not_conj_mem_unitary_fixed_sup_center hn h2 ht hnt h2t hu hp hpt hζ x X hx F' hK (hN2 ⟨x, hxΓ, rfl⟩)).elim
    have hq' : ∀ g : GL (Fin n) k, (∀ i j, g.val i j ^ p ^ f = g.val i j) → g.val.det = 1 →
        g ∈ N₀ := by
      intro g hg hdet
      rw [hN]
      refine ⟨?_, ?_⟩
      · apply Units.ext
        rw [hK]
        ext i j
        simp [hg]
      · show g ∈ Matrix.GeneralLinearGroup.det.ker
        rw [MonoidHom.mem_ker]
        exact Units.ext hdet
    have f1 : f = 1 := PerfectSubgroupSoluble.f_eq_one hp hp3 hf0
      (PerfectSubgroupSoluble.diag_trace hp (pow_ne_zero _ hp.ne_zero) hn.two_le (fun d hd hdet => by
        have h1 := htr _ (hgΓ (hNΓg d (hq' d hd hdet)))
        have e : (X⁻¹ * d * X).val.trace = d.val.trace := by
          show ((X⁻¹).val * d.val * X.val).trace = _
          rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        rwa [e] at h1))
    subst f1
    refine ⟨X, fun g hg hdet => hNΓg _ (hq' g (fun i j => by rw [pow_one]; exact hg i j) hdet), fun g hgΓ' => ?_⟩
    obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 (hN2 ⟨g, hgΓ', rfl⟩)
    have hzi := Subgroup.inv_mem _ hz
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hzi
    obtain ⟨a, ha⟩ := hzi
    refine ⟨a, ?_⟩
    have hyy : ∀ i j, y.val i j ^ p = y.val i j := by
      intro i j
      have h1 : F' y = y := hy
      have h3 := congrFun (congrFun ((hK y).symm.trans (congrArg Units.val h1)) i) j
      simpa using h3
    have e2 : X * g * X⁻¹ = y * z := e.symm
    have e3 : a • (X * g * X⁻¹) = y := by
      apply Units.ext
      have e4 : (a • (X * g * X⁻¹)).val = (X * g * X⁻¹).val * (z⁻¹).val := by
        rw [← ha]
        ext i j
        simp [Units.smul_def, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
      rw [e4, ← Units.val_mul, e2]
      simp
    intro i j
    rw [e3]
    exact hyy i j
  · push Not at hmono
    obtain ⟨σ, hσ⟩ := hmono φ hφΓ
    rcases PerfectSubgroupSoluble.mono_case hn Γ Γg hgΓ hnorm hmono hφΓ hσ
      (PerfectSubgroupSoluble.shift hn ht hu hζ hx hσ hφx) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end DworkFamily.M
end
end
section

open Polynomial

noncomputable section
namespace DworkFamily.M

namespace SpectralNormValuationRing

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
  [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic (RatFunc k) Ω]

theorem scF (H : Subgroup (Ω ≃ₐ[RatFunc k] Ω)) (hN : H.Normal) (hO : IsOpen (H : Set (Ω ≃ₐ[RatFunc k] Ω)))
    (hin : ∀ a : k, a ≠ 0 → ∀ O : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ O) →
      algebraMap (RatFunc k) Ω RatFunc.X ∈ O →
      O.valuation (algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a) < 1 →
      ∀ g : Ω ≃ₐ[RatFunc k] Ω, (∀ z, g z ∈ O ↔ z ∈ O) → (∀ z ∈ O, O.valuation (g z - z) < 1) → g ∈ H) :
    ∃ (M : ℕ) (y : Ω), 0 < M ∧ y ^ M = wE k Ω ∧ ∀ g : Ω ≃ₐ[RatFunc k] Ω, g ∈ H ↔ g y = y := by
  haveI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  haveI : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois (RatFunc k) Ω := IsAlgClosure.isGalois _ _
  let Hc : ClosedSubgroup (Ω ≃ₐ[RatFunc k] Ω) := ⟨H, Subgroup.isClosed_of_isOpen H hO⟩
  set E := IntermediateField.fixedField H with hE
  have hfix : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  obtain ⟨fd, gal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).1
    ⟨by rw [hfix]; exact hO, by rw [hfix]; exact hN⟩
  have hSa := hSa_of E (fun a ha O h1 h2 h3 g h4 h5 e he =>
    (IntermediateField.mem_fixedField_iff H e).1 he g (hin a ha O h1 h2 h3 g h4 h5))
  obtain ⟨M, y, hM, hy, hT⟩ := exists_root_generator_of_laurent_expansions hSa
  refine ⟨M, y, hM, ?_, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have := congrArg (fun x : E => (x : Ω)) hy
    simpa [wE] using this
  · exact (IntermediateField.mem_fixedField_iff H _).1 y.2 g hg
  · rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    let f2 : E →ₐ[k] Ω := E.val.restrictScalars k
    let f1 : E →ₐ[k] Ω := ((g.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp f2
    let T : IntermediateField k E := (AlgHom.equalizer f1 f2).toIntermediateField (fun x hx => by
      have h1 : f1 x = f2 x := hx
      show f1 x⁻¹ = f2 x⁻¹
      rw [map_inv₀, map_inv₀, h1])
    intro e he
    have := hT T (show f1 y = f2 y from hg) ⟨e, he⟩
    exact this

end SpectralNormValuationRing

open SpectralNormValuationRing

theorem sc : CoversOfMultiplicativeGroup := by
  intro k _ _ _ Ω _ _ _ w H S hw halg hHP hn ho hin
  have inj : Function.Injective (aeval w : k[X] →ₐ[k] Ω) := transcendental_iff_injective.1 hw
  let φ : RatFunc k →ₐ[k] Ω := IsFractionRing.liftAlgHom (K := RatFunc k) inj
  have hφ : φ RatFunc.X = w := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp
  letI : Algebra (RatFunc k) Ω := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) Ω := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hwE : wE k Ω = w := hφ
  have hXw : algebraMap (RatFunc k) Ω RatFunc.X = w := hφ
  have hfix : ∀ g : Ω ≃ₐ[k] Ω, g w = w → ∀ f : RatFunc k,
      g (algebraMap (RatFunc k) Ω f) = algebraMap (RatFunc k) Ω f := by
    intro g hg f
    have hp : ∀ p : k[X], g (aeval (wE k Ω) p) = aeval (wE k Ω) p := by
      intro p
      rw [hwE]
      have := aeval_algHom_apply (g : Ω →ₐ[k] Ω) w p
      rw [show (g : Ω →ₐ[k] Ω) w = w from hg] at this
      exact this.symm
    rw [← f.num_div_denom, map_div₀, pw, pw, map_div₀, hp, hp]
  let ρ : (Ω ≃ₐ[RatFunc k] Ω) →* (Ω ≃ₐ[k] Ω) :=
    { toFun := fun g => g.restrictScalars k
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  have hρ : ∀ (g : Ω ≃ₐ[RatFunc k] Ω) z, ρ g z = g z := fun _ _ => rfl
  have hρP : ∀ g, ρ g ∈ GaloisGroupFixing k Ω w := fun g => by
    show g w = w
    rw [← hXw, g.commutes]
  have hrange : ∀ z ∈ IntermediateField.adjoin k ({w} : Set Ω), ∃ f, algebraMap (RatFunc k) Ω f = z := by
    intro z hz
    have h1 : IntermediateField.adjoin k ({w} : Set Ω) ≤ φ.fieldRange :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ rfl; exact ⟨RatFunc.X, hφ⟩)
    obtain ⟨f, hf⟩ := h1 hz
    exact ⟨f, hf⟩
  have hF : ∀ f : RatFunc k, algebraMap (RatFunc k) Ω f ∈ IntermediateField.adjoin k ({w} : Set Ω) := by
    intro f
    have hw' : wE k Ω ∈ IntermediateField.adjoin k ({w} : Set Ω) := by
      rw [hwE]; exact IntermediateField.subset_adjoin k _ rfl
    have hp : ∀ p : k[X], aeval (wE k Ω) p ∈ IntermediateField.adjoin k ({w} : Set Ω) := by
      intro p
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => IntermediateField.smul_mem _ (pow_mem hw' i)
    rw [← f.num_div_denom, map_div₀, pw, pw]
    exact div_mem (hp _) (hp _)
  haveI halg' : Algebra.IsAlgebraic (RatFunc k) Ω := by
    set A := IntermediateField.adjoin k ({w} : Set Ω) with hA
    letI : Algebra (RatFunc k) A :=
      ((algebraMap (RatFunc k) Ω).codRestrict A.toSubfield.toSubring hF).toAlgebra
    haveI : IsScalarTower (RatFunc k) A Ω := .of_algebraMap_eq' rfl
    haveI : Algebra.IsAlgebraic (RatFunc k) A := ⟨fun a => by
      obtain ⟨f, hf⟩ := hrange a a.2
      have : a = algebraMap (RatFunc k) A f := Subtype.ext hf.symm
      rw [this]
      exact isAlgebraic_algebraMap f⟩
    exact Algebra.IsAlgebraic.trans (RatFunc k) A Ω
  haveI : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  haveI : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois (RatFunc k) Ω := IsAlgClosure.isGalois _ _
  let H' : Subgroup (Ω ≃ₐ[RatFunc k] Ω) := H.comap ρ
  have hN : H'.Normal := ⟨fun h hh g => by
    show ρ (g * h * g⁻¹) ∈ H
    rw [map_mul, map_mul, map_inv]
    exact hn (ρ g) (hρP g) (ρ h) hh⟩
  have hO : IsOpen (H' : Set (Ω ≃ₐ[RatFunc k] Ω)) := by
    let T := IntermediateField.adjoin (RatFunc k) (S : Set Ω)
    haveI : FiniteDimensional (RatFunc k) T := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    have hle : T.fixingSubgroup ≤ H' := fun g hg =>
      ho (ρ g) (hρP g) (fun y hy => (IntermediateField.mem_fixingSubgroup_iff T g).1 hg y
        (IntermediateField.subset_adjoin _ _ hy))
    exact Subgroup.isOpen_mono hle ((InfiniteGalois.isOpen_iff_finite T).2 inferInstance)
  have hin' : ∀ a : k, a ≠ 0 → ∀ O : ValuationSubring Ω, (∀ c, algebraMap k Ω c ∈ O) →
      algebraMap (RatFunc k) Ω RatFunc.X ∈ O →
      O.valuation (algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω a) < 1 →
      ∀ g : Ω ≃ₐ[RatFunc k] Ω, (∀ z, g z ∈ O ↔ z ∈ O) → (∀ z ∈ O, O.valuation (g z - z) < 1) → g ∈ H' := by
    intro a ha O h1 h2 h3 g h4 h5
    rw [hXw] at h2 h3
    exact hin a O ha ⟨h1, h2, h3⟩ ⟨hρP g, h4, h5⟩
  obtain ⟨M, y, hM, hy, hall⟩ := scF H' hN hO hin'
  refine ⟨M, y, hM, hy.trans hwE, fun g hg => ?_⟩
  let g' : Ω ≃ₐ[RatFunc k] Ω := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (hfix g hg)
  have e1 : ρ g' = g := by ext z; rfl
  have e2 := hall g'
  rw [← e1]
  exact e2

end DworkFamily.M
end
end
