import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.BracketWeight
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SymbolDerivations.Root
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.Blind
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}
  (H : Hyp Th n) (σ : Site Th n A S) {ι : Type} [Fintype ι] {G : ι → Coef p n} {f : ι → Fam F O n} {s s' : σ.𝒜.A}

theorem Site.IsSym.iff {r} (h : σ.IsSym e c r s) : σ.IsSym e c r s' ↔ s - s' ∈ σ.ideal c := by
  obtain ⟨dC, cC⟩ := σ.domain_C
  have hp : (p : σ.Γ.C) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hd : (p ^ e * c : σ.Γ.C) ∣ p ^ e * σ.Γ.c (s - s') ↔ s - s' ∈ σ.ideal c := by
    rw [mul_dvd_mul_iff_left hp, σ.dvd_c_iff]
  rw [← hd, Site.IsSym, show r - (p : σ.Γ.C) ^ e * σ.Γ.c s' = (r - p ^ e * σ.Γ.c s) + p ^ e * σ.Γ.c (s - s') by rw [map_sub]; ring]
  exact dvd_add_right h

theorem Site.IsBlindFlagInvariantSymbol.congr (h : σ.IsBlindFlagInvariantSymbol c s) (e : s - s' ∈ σ.ideal c) : σ.IsBlindFlagInvariantSymbol c s' := by
  intro R _ _ _ _ y hy d hd st
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 e
  have z := ArtinAllFieldsProofs.DerivationDualNumbers.der_natCast y.toRingHom ⟨⟨d, ?_⟩, hd.1⟩ hd.2.1 c
  · have : d (s - s') = 0 := by
      rw [← huv, hd.1, hd.2.1, hd.2.1, show d (σ.𝒜.P.t (.last n)) = 0 from congrFun st.t _, show d (c : σ.𝒜.A) = 0 from z,
        show y.toRingHom (c : σ.𝒜.A) = 0 by rw [map_natCast]; exact hy.c, show y.toRingHom (σ.𝒜.P.t (.last n)) = 0 from hy.t]
      simp
    have h2 := hd.1 (s - s') s'
    rw [sub_add_cancel, h y hy d hd st, this, zero_add] at h2
    exact h2.symm
  · simpa using hd.1 0 0

include H

theorem Site.IsSym.weight (h : σ.IsSym e c (σ.form m G f) s) {ξ β w} (hξ : IsSymmetry σ.𝒜.P ξ β)
    (hG : ∀ i, ξ (Coef.ev σ.𝒜.P (G i)) - w * Coef.ev σ.𝒜.P (G i) ∈ σ.ideal 0) :
    ξ s - (w + m * β) * s ∈ σ.ideal c := by
  obtain ⟨D, hc, hj, hb⟩ := ArtinAllFieldsProofs.DerivationDualNumbers.exists_derivation_extension_bracket_eq_mul H σ hξ
  obtain ⟨dC, cC⟩ := σ.domain_C
  have hp : (p : σ.Γ.C) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have c0 {a : σ.𝒜.A} (ha : a ∈ σ.ideal 0) : σ.Γ.c a = 0 := by
    simpa using (σ.dvd_c_iff 0).2 ha
  have hl (f : σ.Γ.X) : D (σ.Γ.lead m f) = σ.Γ.c (m * β) * σ.Γ.lead m f := by
    rw [GenericLocalData.lead, Derivation.leibniz, hj, smul_zero, add_zero, Derivation.leibniz_pow, hb, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]
    obtain _ | k := m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hF : D (σ.form m G f) = σ.Γ.c (w + m * β) * σ.form m G f := by
    rw [Site.form, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := c0 (hG i)
    rw [map_sub, map_mul, sub_eq_zero] at this
    rw [Derivation.leibniz, hl, hc, this, smul_eq_mul, smul_eq_mul, map_add]; ring
  obtain ⟨q, hq⟩ := h
  have hD := congrArg D hq
  have kp : D ((p : σ.Γ.C) ^ e) = 0 := by rw [← Nat.cast_pow, Derivation.map_natCast]
  simp only [map_sub, Derivation.leibniz, kp, hc, hF, Derivation.map_natCast, smul_eq_mul, mul_zero, add_zero] at hD
  rw [← σ.dvd_c_iff, map_sub, map_mul, ← mul_dvd_mul_iff_left hp]
  exact ⟨σ.Γ.c (w + m * β) * q - D q, by linear_combination σ.Γ.c (w + m * β) * hq - hD⟩

theorem Site.IsSym.isBlindFlagInvariantSymbol_of_dvd (h : σ.IsSym e c (σ.form m G f) s)
    (flag : ∀ α d, σ.𝒜.IsFlagDer α d → (c : σ.𝒜.A ⧸ σ.𝒜.root α) ∣ d s) : σ.IsBlindFlagInvariantSymbol c s := by
  refine ArtinAllFieldsProofs.DerivationDualNumbers.blind_of H σ flag fun ξ hξ hG => ?_
  have := h.weight H σ hξ (w := 0) fun i => by rw [hG (G i), zero_mul, sub_zero]; exact zero_mem _
  simpa using this

theorem Site.exists_isSym_form : BaseChange₃.HoldsAtLargerLevel S fun B _ => ∀ {c}, Mode Th n c → ∀ {ι : Type} [Fintype ι] (G : ι → Coef p n)
    (f : ι → Fam F O n) (m e : ℕ), (∀ i, Fam.Ok Th (f i) S B) → (∀ T (τ : Site Th n A T), S ≤ T → T ≤ B → ∀ i, τ.Ord m (f i)) →
    (p : σ.Γ.C) ^ e ∣ σ.form m G f → ∃ s, σ.IsSym e c (σ.form m G f) s ∧ σ.IsBlindFlagInvariantSymbol c s := by
  intro 𝒬 h𝒬
  obtain ⟨Q, hQ, sym⟩ := H.symbols σ 𝒬 h𝒬
  obtain ⟨T, le, eT⟩ := ArtinAllFieldsProofs.DerivationDualNumbers.exists_lev S Q
  refine ⟨T, le, fun w hw hw' => ?_, fun {c} hc {ι} _ G f m e ok ord he => ?_⟩
  · have hm := T.prime_mem_primes.2 hw
    rw [eT, Finset.mem_union, or_iff_right (fun h => hw' (S.prime_mem_primes.1 h))] at hm
    exact hQ _ hm ⟨(F.mover w)⁻¹, inv_mem (F.mover_mem w), by rw [← F.mover_smul, inv_smul_smul]⟩
  · have hT {V : F.Lev} (hV : V ∈ auxiliaryLevels (n + 1) (.std F A) S Q) : V ≤ T := fun w hw => by
      rw [← T.prime_mem_primes, eT]
      exact hV.2.1 (V.prime_mem_primes.2 hw)
    have val (i) : σ.Γ.IsVal Q m (σ.val (f i)) := by
      refine ⟨f i, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · exact fun V hV _ _ _ _ _ _ x g o ch o' => (ok i).map V hV.1 (hT hV) x g ⟨o, hV.2.2.toClean.deep, hV.2.2.large, ch⟩ o'
      · exact fun V hV _ _ _ x o ch => (ok i).adm V hV.1 (hT hV) x ⟨o.on, hV.2.2.toClean.deep, hV.2.2.large, ch⟩ o
      · intro V hV W hW hle R _ _ x o ch u x₀ e₀ o₀ ch₀
        subst e₀
        exact (ok i).lower V W hV.1 hle (hT hW) x ⟨o, hW.2.2.toClean.deep, hW.2.2.large, ch⟩ u ⟨o₀, hV.2.2.toClean.deep, hV.2.2.large, ch₀⟩
      · exact fun V hV 𝒜' Γ' => ord V ⟨𝒜', Γ'⟩ hV.1 (hT hV) i
    obtain ⟨r, hr⟩ := he
    rcases hc with rfl | ⟨rfl, law⟩
    · obtain ⟨s, hs, hd⟩ := sym.low m e ι (fun i => Coef.ev σ.𝒜.P (G i)) (fun i => σ.val (f i)) r val hr
      have hsym : σ.IsSym e c (σ.form m G f) s := by
        rw [Site.IsSym, hr, ← mul_sub]
        exact mul_dvd_mul_left _ hs
      exact ⟨s, hsym, Site.IsSym.isBlindFlagInvariantSymbol_of_dvd H σ hsym fun α d hd' => hd α d hd' fun i => ArtinAllFieldsProofs.DerivationDualNumbers.flag_ev hd' _⟩
    · choose s hs hd using fun i => sym.high (fun V _ 𝒜' Γ' => law ⟨𝒜', Γ'⟩) m _ (val i)
      have hform : σ.form m G f = σ.Γ.c (∑ i, Coef.ev σ.𝒜.P (G i) * s i) := by
        simp only [map_sum, map_mul, hs, Site.form]
      have hmem : ∑ i, Coef.ev σ.𝒜.P (G i) * s i ∈ σ.ideal (p ^ e) := by
        rw [← σ.dvd_c_iff, ← hform, hr, Nat.cast_pow]
        exact dvd_mul_right _ _
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hmem
      have ct : σ.Γ.c (σ.𝒜.P.t (.last n)) = 0 := by
        simpa using (σ.dvd_c_iff 0).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl) : σ.𝒜.P.t (.last n) ∈ σ.ideal 0)
      have hsym : σ.IsSym e 0 (σ.form m G f) a := by
        rw [Site.IsSym, hform, ← hab, map_add, map_mul, map_mul, ct, mul_zero, add_zero, map_natCast, Nat.cast_pow, mul_comm (σ.Γ.c a) _, sub_self]
        exact dvd_zero _
      refine ⟨a, hsym, Site.IsSym.isBlindFlagInvariantSymbol_of_dvd H σ hsym fun α d hd' => ?_⟩
      rw [Nat.cast_zero, zero_dvd_iff]
      obtain ⟨da, dm, -⟩ := hd'.der
      have d0 : d 0 = 0 := by simpa using da 0 0
      have h := congrArg d hab
      have hsum : d (∑ i, Coef.ev σ.𝒜.P (G i) * s i) = 0 := by
        let D : σ.𝒜.A →+ σ.𝒜.A ⧸ σ.𝒜.root α := ⟨⟨d, d0⟩, da⟩
        show D _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        show d _ = 0
        rw [dm, ArtinAllFieldsProofs.DerivationDualNumbers.flag_ev hd', hd i α d hd', mul_zero, mul_zero, add_zero]
      have mt : Ideal.Quotient.mk (σ.𝒜.root α) (σ.𝒜.P.t (.last n)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have dn : d ((p : σ.𝒜.A) ^ e) = 0 := by
        rw [← Nat.cast_pow]
        exact ArtinAllFieldsProofs.DerivationDualNumbers.der_natCast (Ideal.Quotient.mk _) ⟨⟨d, d0⟩, da⟩ dm (p ^ e)
      rw [hsum, da, dm, dm, mt, ArtinAllFieldsProofs.DerivationDualNumbers.flag_t hd', Nat.cast_pow, dn, mul_zero, mul_zero, zero_add, zero_mul, add_zero, add_zero] at h
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (d a)
      rw [← hx, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
      rw [← hx, Ideal.Quotient.eq_zero_iff_mem]
      exact ArtinAllFieldsProofs.DerivationDualNumbers.mem_root_of_pow_mul σ.Γ.ready.toClean α e h

end ArtinAllFields.EisensteinLadder
