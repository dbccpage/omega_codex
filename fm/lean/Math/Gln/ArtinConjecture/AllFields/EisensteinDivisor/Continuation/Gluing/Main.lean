import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Refinement.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Gluing.Algebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {𝒜 : Base O (n + 1) b S}

theorem GenericLocalData.exists_symbols (H : Imports F Th n) {𝒜 : Base O (n + 1) b S} (Γ : GenericLocalData Th 𝒜) {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) :
    ∃ Q : Finset F.Prime, F.prime ⁻¹' Q ⊆ 𝒬 ∧ Γ.Symbols Q := by
  obtain ⟨prime, normal, -⟩ := 𝒜.normal Γ.ready.toClean
  obtain ⟨o, max⟩ := Glue.over_and_ideal_eq_maximalIdeal Γ
  obtain ⟨s, hs, seeds⟩ := Γ.reg_open H
  have := Glue.finite_root (n := n + 1) S
  let Z := {z : Ideal 𝒜.A | z.IsPrime ∧ 𝒜.AugmentationIdealModP ≤ z ∧ (z.map (Ideal.Quotient.mk 𝒜.AugmentationIdealModP)).height ≤ 1 ∧ s ∈ z}
  have fin : Z.Finite := ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _).subset
    fun z ⟨_, a, c, e⟩ => Glue.mem_minimalPrimes hs e a c
  obtain ⟨Q, sub, all⟩ := Glue.exists_union_auxiliary_primes Γ (𝒬 := 𝒬) ((fin.image Γ.Reg).union (Set.finite_range Γ.Flat)) (by
    rintro _ (⟨z, ⟨_, a, c, -⟩, rfl⟩ | ⟨α, rfl⟩)
    exacts [Γ.continues_reg H h𝒬 a c, Γ.continues_flat H h𝒬 α])
  have reg (z : Ideal 𝒜.A) (a : z.IsPrime) (c : 𝒜.AugmentationIdealModP ≤ z) (e : (z.map (Ideal.Quotient.mk 𝒜.AugmentationIdealModP)).height ≤ 1) :
      ∃ ν : Γ.C, (p : Γ.C) ∣ ν - 1 ∧ (Laws n b S Th Q → ν = 1) ∧ ∀ m f, Γ.IsVal Q m f → Γ.Reg z (ν ^ m * Γ.lead m f) := by
    by_cases m : s ∈ z
    · exact all _ (.inl ⟨z, ⟨a, c, e, m⟩, rfl⟩)
    · exact ⟨1, by simp, by simp, by simpa using seeds z a c m Q⟩
  refine ⟨Q, sub, fun m e ι _ G f r ord eq => ?_, fun law m f ord => ?_⟩
  · have sum (ν : Γ.C) : ∑ i, Γ.c (G i) * (ν ^ m * Γ.lead m (f i)) = p ^ e * (ν ^ m * r) := by
      simp only [mul_left_comm _ (ν ^ m), ← Finset.mul_sum, eq]
    have near {ν : Γ.C} (h : (p : Γ.C) ∣ ν - 1) : (p : Γ.C) ∣ ν ^ m * r - r := by
      simpa [sub_mul] using (h.trans (sub_one_dvd_pow_sub_one ν m)).mul_right r
    obtain ⟨x, hx⟩ := o.glue_mod (x := r) fun z a c h => by
      obtain ⟨ν, one, -, h⟩ := reg z a c h
      rw [max, map_natCast]
      refine ⟨_, near one, Glue.reg_cancel c (e := e) ?_⟩
      rw [← sum]
      exact Finset.sum_induction _ _ (fun _ _ => RegAt.add) (map_zero Γ.c ▸ regAt_map 0) fun i _ => (regAt_map _).mul (h _ _ (ord i))
    rw [map_natCast] at hx
    refine ⟨x, hx, fun α d hd hG => ?_⟩
    obtain ⟨_, ne, -, _⟩ := Glue.root_primes 𝒜 Γ.ready.toClean α
    obtain ⟨ν, one, -, h⟩ := all _ (.inr ⟨α, rfl⟩)
    have k := Glue.pow_dvd hd (.sum hd.der G _ hG fun i => Glue.flat (h _ _ (ord i)) hd) (e := e + 1) (s := (p ^ e : ℕ) * x) (by
      rw [sum, map_mul, map_natCast, Nat.cast_pow, ← mul_sub, pow_succ]
      exact mul_dvd_mul_left _ (by simpa using (near one).add hx))
    rw [hd.der.2.1, Glue.der_nat hd.der, mul_zero, add_zero, map_natCast, Nat.cast_pow, pow_succ] at k
    exact (mul_dvd_mul_iff_left (pow_ne_zero e (mt (Ideal.Quotient.eq_zero_iff_mem (a := (p : 𝒜.A))).1 ne))).1 k
  · obtain ⟨x, hx⟩ := o.glue (x := Γ.lead m f) fun z a c h => by
      obtain ⟨ν, -, one, h⟩ := reg z a c h
      simpa [max, one law] using h m f ord
    refine ⟨x, hx, fun α d hd => ?_⟩
    obtain ⟨_, -, prime, -⟩ := Glue.root_primes 𝒜 Γ.ready.toClean α
    obtain ⟨ν, -, one, h⟩ := all _ (.inr ⟨α, rfl⟩)
    refine ((Ideal.span {(p : 𝒜.A)}).map (Ideal.Quotient.mk (𝒜.root α))).iInf_pow_eq_bot_of_isDomain
      (fun e => prime.ne_top (by rw [← Ideal.comap_map_quotientMk, e]; rfl)) |>.le (Ideal.mem_iInf.2 fun e => ?_)
    simpa [Ideal.map_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
      Glue.pow_dvd hd (Glue.flat (h m f ord) hd) (e := e) (s := x) (by simp [one law, hx])

end ArtinAllFields.EisensteinContinuation₃
