import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part06

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open IntermediateField ProPGrothendieck.FinitelyGeneratedFields

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [CharZero K] [IsAlgClosed Ω]

theorem character_inertia_pow_sub_one_eq_one (hL : Cv L ∅) (hF : IsFinitelyGeneratedField L) {p : ℕ} [Fact p.Prime] (ψ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ) (hp : p ≠ 2)
    (hψ : Continuous ψ) (V : ValuationSubring Ω) (hV : IsPlaceTrivialOnConstants K V)
    (iv : ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∃ d ∈ Ge L, ∀ x, s (d x) ∈ V ↔ x ∈ V)
    (g : Ω ≃ₐ[L] Ω) (hg : g ∈ Ge L) (hi : In V g) : ψ g ^ (p - 1) = 1 := by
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
  obtain ⟨s, ⟨n, hn⟩, d, hd, hds⟩ := ((f1 q j).and_eventually iv).exists
  have hσ := (cj L Ω V V).2 (s * d) hds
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
  have hc := h _ (conj_mem_geometricGroup₃ (s * d) hg)
  rw [map_mul ψ, map_mul ψ, map_inv, mul_inv_cancel_comm] at hc
  have hal : IsAlgebraic K ((p ^ m : ℕ) : Ω) := by
    rw [← map_natCast (algebraMap K Ω)]; exact isAlgebraic_algebraMap _
  have hv : V.valuation ((p ^ m : ℕ) : Ω) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₉ V (Nat.cast_ne_zero.2 hN) (hV.2 _ hal) (hV.2 _ hal.inv)
  have e : (κ (ψ g) : Ω) = s (d (κ (ψ g))) :=
    (tm Ω V g.toRingEquiv (s * d).toRingEquiv (p ^ m) r (κ (ψ g)) (κ (ψ g)) hv hi hσ).2 hr (h1 _) (h1 _) (h g hg) hc
  rw [(mem_geometricGroup_iff_forall_isAlgebraic d).1 hd _ (isAlgebraic_of_pow_eq_one₃ hN (h1 _)), frobenius_apply_rootOfUnity_eq_pow j n s hn (((Nat.coprime_primes hq pp).2 hqS.1).pow_right m) _ (h1 _),
    ← Units.val_pow_eq_pow_val, Units.val_inj] at e
  apply k3
  rw [map_pow]
  apply mul_right_cancel (b := κ (ψ g))
  rw [pow_sub_one_mul (by omega), one_mul, ← e]
end

theorem zg_holds : InvariantCharactersOnLineVanish := by
  intro K Ω _ _ _ _ _ L hL hK t ht p _ ψ hp hψ s hs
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
  have := hL.2.2.2.1
  have hLt : ∀ x : L, x.1 ∈ (algebraicClosure K Ω)⟮t⟯ := fun x => hle (le_sup_left (a := L) x.2)
  have hd : Algebra.trdeg (algebraicClosure K Ω) Ω ≤ 1 := by
    have := IntermediateField.isAlgebraic_adjoin_iff_top.1
      (isAlgebraic_of_algebraMap_comp_eq (E := L) (Ω := Ω) (algebraicClosure K Ω)⟮t⟯ (L.val.toRingHom.codRestrict _ hLt) fun _ => rfl)
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk (algebraicClosure K Ω) ({t} : Set Ω)
  obtain ⟨y, hy, e⟩ := exists_mem_adjoin_pow_eq_of_valuation_eq t htr _ hN r hr (hle hx) fun V v1 v2 => by
    have hV : IsPlaceTrivialOnConstants K V := ⟨v1, fun x hx => v2 ⟨x, mem_algebraicClosure_iff.2 hx⟩⟩
    obtain ⟨u, u0, u1, u2⟩ := exists_parameter_adjoin_eq V v2 hd v1 htr
    let ρ : (Ω ≃ₐ[(algebraicClosure K Ω)⟮u⟯] Ω) →* (Ω ≃ₐ[L] Ω) := galoisHomOfBaseChange fun a => ⟨⟨a.1, u2.ge (hLt a)⟩, rfl⟩
    have hρ : ∀ g, ρ g ∈ Ge L := fun g => (mem_geometricGroup_iff_forall_isAlgebraic _).2 fun x hx =>
      g.commutes (algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 hx⟩)
    have iv : ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, ∃ d ∈ Ge L, ∀ x, s (d x) ∈ V ↔ x ∈ V := (eventually_nhds_one_algEquiv_apply_eq u).mono fun s hs => by
      obtain ⟨d, hd⟩ := exists_algEquiv_preserving_place V v2 hd u0 u1 s.toRingEquiv.toRingHom (fun c => ⟨⟨s c, mem_algebraicClosure_iff.2
        ((mem_algebraicClosure_iff.1 c.2).algHom (s.restrictScalars K).toAlgHom)⟩, rfl⟩) (congrArg _ hs)
      exact ⟨ρ d, hρ d, hd⟩
    rw [← u2]
    refine exists_valuation_eq_of_inertia_fixes_root V v2 hd v1 u0 u1 r hr _ hN (u2.ge (hle hx)) fun g hi => ?_
    have a1 : κ (ψ (ρ g)) ^ (p - 1) = 1 := by
      rw [← map_pow, character_inertia_pow_sub_one_eq_one hL hF ψ hp hψ V hV iv _ (hρ g) hi, map_one]
    have cop : (p - 1).Coprime (p ^ m) :=
      ((Nat.coprime_self_sub_left pp.one_le).2 (Nat.coprime_one_left p)).pow_right m
    have := h _ (hρ g)
    rw [(pow_eq_one_iff_of_coprime cop).1 ⟨a1, h0 _⟩, Units.val_one, one_mul] at this
    exact this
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

end ProPGrothendieck.FreeGroupTowers
