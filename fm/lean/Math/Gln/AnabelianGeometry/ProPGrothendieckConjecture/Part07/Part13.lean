import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField

def ZG' : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (t : Ω) (p : ℕ) [Fact p.Prime]
  (ψ : (Ω ≃ₐ[IntermediateField.adjoin K {t}] Ω) →* ℤ_[p]ˣ), (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  Cv (IntermediateField.adjoin K {t}) ∅ → Odd p → Continuous ψ → Ge (IntermediateField.adjoin K {t}) ≤ (ψ ^ (p - 1)).ker

example : ZG' ↔ InvariantCharactersOnLineVanish := by
  constructor
  · intro h K Ω _ _ _ _ _ L hL hK t ht p _ ψ hp hψ s hs
    subst ht
    exact h K Ω t p ψ hK hL ((Fact.out : p.Prime).odd_of_ne_two hp) hψ hs
  · intro h K Ω _ _ _ _ _ t p _ ψ hK hL hp hψ s hs
    exact h K Ω _ hL hK t rfl p ψ (by rintro rfl; exact absurd hp (by decide)) hψ s hs

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}

theorem mem_geometricGroup_iff_forall_isAlgebraic (g : Ω ≃ₐ[L] Ω) : g ∈ Ge L ↔ ∀ x, IsAlgebraic K x → g x = x := by
  unfold Ge
  rw [mem_fixingSubgroup_iff]
  rfl

theorem isAlgebraic_of_pow_eq_one₃ {N : ℕ} (hN : N ≠ 0) {z : Ω} (hz : z ^ N = 1) : IsAlgebraic K z :=
  IsAlgebraic.of_pow (Nat.pos_of_ne_zero hN) (hz ▸ isAlgebraic_one)

theorem conj_mem_geometricGroup₃ (σ : Ω ≃ₐ[L] Ω) {g : Ω ≃ₐ[L] Ω} (hg : g ∈ Ge L) : σ * g * σ⁻¹ ∈ Ge L := by
  rw [mem_geometricGroup_iff_forall_isAlgebraic] at hg ⊢
  intro x hx
  have : IsAlgebraic K (σ⁻¹ x) := hx.algHom ((σ⁻¹).restrictScalars K).toAlgHom
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ this]
  exact σ.apply_symm_apply x

variable [CharZero K] [IsAlgClosed Ω]

theorem exists_ne_zero_eigenvector_geometricGroup (km : KummerResolvents) (hL : Cv L ∅) {p : ℕ} [Fact p.Prime] (ψ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ) (hψ : Continuous ψ)
    (κ : ℤ_[p]ˣ →* Ωˣ) (hκ : IsLocallyConstant κ) {N : ℕ} (hN : N ≠ 0) (h1 : ∀ u, (κ u : Ω) ^ N = 1) :
    ∃ r ≠ 0, ∀ g ∈ Ge L, g r = κ (ψ g) * r := by
  have := hL.2.2.2.1
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : CharZero L := algebraRat.charZero _
  obtain ⟨r, hr, h⟩ := km L Ω (Ge L) ((κ.comp ψ).comp (Ge L).subtype)
    (hκ.comp_continuous (hψ.comp continuous_subtype_val))
    (fun g h => (mem_geometricGroup_iff_forall_isAlgebraic g.1).1 g.2 _ (isAlgebraic_of_pow_eq_one₃ hN (h1 _)))
  exact ⟨r, hr, fun g hg => h ⟨g, hg⟩⟩

theorem mem_sup_algebraicClosure_of_geometricGroup_fixed (hL : Cv L ∅) (x : Ω) (h : ∀ g ∈ Ge L, g x = x) : x ∈ L ⊔ algebraicClosure K Ω := by
  have := hL.2.2.2.1
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : CharZero L := algebraRat.charZero _
  have : IsGalois L Ω := {}
  let M : IntermediateField L Ω := extendScalars (le_sup_left : L ≤ L ⊔ algebraicClosure K Ω)
  have : x ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    intro g hg
    refine h g ((mem_geometricGroup_iff_forall_isAlgebraic g).2 fun y hy => ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff M g).1 hg y
      ((le_sup_right : algebraicClosure K Ω ≤ L ⊔ _) (mem_algebraicClosure_iff.2 hy))
  exact this

theorem character_pow_sub_one_eq_one_of_inertia (cj : PlaceExtensionsConjugate) (km : KummerResolvents) (tm : TM) (ab : FiniteCharactersSeePrincipalUnits) (iv : InertiaFixedRootValue) (fb : FrobeniusElementsExist₂) (hL : Cv L ∅) (hF : IsFinitelyGeneratedField L)
    {p : ℕ} [Fact p.Prime] (ψ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ) (hp : p ≠ 2) (hψ : Continuous ψ)
    (V : ValuationSubring Ω) (hV : IsPlaceTrivialOnConstants K V) (g : Ω ≃ₐ[L] Ω) (hg : g ∈ Ge L) (hi : In V g) : ψ g ^ (p - 1) = 1 := by
  have := hL.2.2.2.1
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : CharZero L := algebraRat.charZero _
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have pp : p.Prime := Fact.out
  obtain ⟨f1, f2⟩ := fb L Ω hF
  obtain ⟨S, hS⟩ := f2 ∅
  obtain ⟨q, hq, hqS⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finset (insert p S)
  have hq : q.Prime := hq
  have : Fact q.Prime := ⟨hq⟩
  rw [Finset.mem_insert, not_or] at hqS
  obtain ⟨j, -⟩ := hS q hqS.2
  obtain ⟨s, ⟨n, hn⟩, hs⟩ := ((f1 q j).and_eventually (iv K Ω L hL V hV).2).exists
  obtain ⟨d, hd, hds⟩ := hs V hV rfl
  have hσ := (cj L Ω V V).2 (d * s) hds
  by_contra hne
  have hq1 : 1 < q ^ n := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.1 hn.1) hq.one_lt
  have hu : (ψ g ^ (q ^ n - 1)) ^ (p - 1) ≠ 1 := by
    rw [← pow_mul]
    exact (ab p Ω _ hp hne).1 _ (mul_ne_zero (Nat.sub_ne_zero_of_lt hq1) (Nat.sub_ne_zero_of_lt pp.one_lt))
  obtain ⟨m, κ, k1, k2, k3⟩ := (ab p Ω _ hp hu).2
  have hN : p ^ m ≠ 0 := pow_ne_zero _ pp.ne_zero
  have h1 : ∀ u, (κ u : Ω) ^ p ^ m = 1 := fun u => by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, k2]; rfl
  obtain ⟨r, hr, h⟩ := exists_ne_zero_eigenvector_geometricGroup km hL ψ hψ κ k1 hN h1
  have hc := h _ (conj_mem_geometricGroup₃ (d * s) hg)
  rw [map_mul ψ, map_mul ψ, map_inv, mul_inv_cancel_comm] at hc
  have hal : IsAlgebraic K ((p ^ m : ℕ) : Ω) := by
    rw [← map_natCast (algebraMap K Ω)]; exact isAlgebraic_algebraMap _
  have hv : V.valuation ((p ^ m : ℕ) : Ω) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₉ V (Nat.cast_ne_zero.2 hN) (hV.2 _ hal) (hV.2 _ hal.inv)
  have e : (κ (ψ g) : Ω) = d (s (κ (ψ g))) :=
    (tm Ω V g.toRingEquiv (d * s).toRingEquiv (p ^ m) r (κ (ψ g)) (κ (ψ g)) hv hi hσ).2 hr (h1 _) (h1 _) (h g hg) hc
  rw [frobenius_apply_rootOfUnity_eq_pow j n s hn (((Nat.coprime_primes hq pp).2 hqS.1).pow_right m) _ (h1 _), map_pow,
    (mem_geometricGroup_iff_forall_isAlgebraic d).1 hd _ (isAlgebraic_of_pow_eq_one₃ hN (h1 _)), ← Units.val_pow_eq_pow_val, Units.val_inj] at e
  apply k3
  rw [map_pow]
  apply mul_right_cancel (b := κ (ψ g))
  rw [pow_sub_one_mul (by omega), one_mul, ← e]
end

theorem zg : PlaceExtensionsConjugate → KummerResolvents → TM → FiniteCharactersSeePrincipalUnits → InertiaFixedRootValue → FrobeniusElementsExist₂ → InvariantCharactersOnLineVanish := by
  intro cj km tm ab iv fb K Ω _ _ _ _ _ L hL hK t ht p _ ψ hp hψ s hs
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have pp : p.Prime := Fact.out
  have hF : IsFinitelyGeneratedField L := ht ▸ isFinitelyGeneratedField_adjoin_simple hK t
  by_contra hne
  obtain ⟨m, κ, k1, k2, k3⟩ := (ab p Ω _ hp hne).2
  have hN : p ^ m ≠ 0 := pow_ne_zero _ pp.ne_zero
  have h0 : ∀ u, κ u ^ p ^ m = 1 := fun u => by rw [← MonoidHom.pow_apply, k2]; rfl
  have h1 : ∀ u, (κ u : Ω) ^ p ^ m = 1 := fun u => by rw [← Units.val_pow_eq_pow_val, h0]; rfl
  obtain ⟨r, hr, h⟩ := exists_ne_zero_eigenvector_geometricGroup km hL ψ hψ κ k1 hN h1
  have hx : r ^ p ^ m ∈ L ⊔ algebraicClosure K Ω :=
    mem_sup_algebraicClosure_of_geometricGroup_fixed hL _ fun g hg => by rw [map_pow, h g hg, mul_pow, h1, one_mul]
  have htL : t ∈ L := ht ▸ mem_adjoin_simple_self K t
  have hle : L ⊔ algebraicClosure K Ω ≤ ((algebraicClosure K Ω)⟮t⟯).restrictScalars K := by
    refine sup_le ?_ fun x hx => IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : algebraicClosure K Ω)
    rw [ht, adjoin_simple_le_iff]
    exact mem_adjoin_simple_self _ t
  have htr : Transcendental (algebraicClosure K Ω) t := fun ha => by
    have hb : IsAlgebraic K t := ha.restrictScalars K
    have : Algebra.IsAlgebraic K L := ht ▸ isAlgebraic_adjoin_simple hb.isIntegral
    have := hL.2.1
    rw [trdeg_eq_zero] at this
    exact zero_ne_one this
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨y, hy, e⟩ := exists_mem_adjoin_pow_eq_of_valuation_eq t htr _ hN r hr (hle hx) fun V v1 v2 => by
    have hV : IsPlaceTrivialOnConstants K V := ⟨v1, fun x hx => v2 ⟨x, mem_algebraicClosure_iff.2 hx⟩⟩
    obtain ⟨y, hy, e⟩ := (iv K Ω L hL V hV).1 r _ hN hx fun g hg hi => by
      have a1 : κ (ψ g) ^ (p - 1) = 1 := by
        rw [← map_pow, character_pow_sub_one_eq_one_of_inertia cj km tm ab iv fb hL hF ψ hp hψ V hV g hg hi, map_one]
      have cop : (p - 1).Coprime (p ^ m) :=
        ((Nat.coprime_self_sub_left pp.one_le).2 (Nat.coprime_one_left p)).pow_right m
      rw [h g hg, (pow_eq_one_iff_of_coprime cop).1 ⟨a1, h0 _⟩, Units.val_one, one_mul]
    exact ⟨y, hle hy, e⟩
  have hy0 : y ≠ 0 := by rintro rfl; exact pow_ne_zero _ hr (e.trans (zero_pow hN))
  have s1 : s y = y := by
    clear e hy0
    induction hy using adjoin_induction with
    | mem x hx => obtain rfl : x = t := hx; exact s.commutes ⟨x, htL⟩
    | algebraMap c => exact (mem_geometricGroup_iff_forall_isAlgebraic s).1 hs _ (mem_algebraicClosure_iff.1 c.2)
    | add x y hx hy a b => rw [map_add, a, b]
    | mul x y hx hy a b => rw [map_mul, a, b]
    | inv x hx a => rw [map_inv₀, a]
  have s2 : s (r / y) = r / y :=
    (mem_geometricGroup_iff_forall_isAlgebraic s).1 hs _ (isAlgebraic_of_pow_eq_one₃ hN (by rw [div_pow, e, div_self (pow_ne_zero _ hy0)]))
  rw [map_div₀, s1, div_left_inj' hy0, h s hs, mul_left_eq_self₀] at s2
  exact k3 (Units.val_eq_one.1 (s2.resolve_right hr))

end FinitelyGeneratedFields
end ProPGrothendieck
