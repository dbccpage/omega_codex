import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
theorem exists_prime_stratification {R Z F : Type} [CommRing R] [IsNoetherianRing R] [Field F] (v : Z → R →+* F) (a : Ideal R → R) (ha : ∀ I, I.IsPrime → a I ∉ I) (J : Ideal R) :
    ∃ (S : Finset (Ideal R)) (b : Ideal R → R), (∀ I ∈ S, J ≤ I ∧ I.IsPrime ∧ b I ∉ I ∧ a I ∣ b I) ∧
      ∀ z, (∀ P ∈ J, v z P = 0) → ∃! I, I ∈ S ∧ v z (b I) ≠ 0 ∧ ∀ P ∈ I, v z P = 0 := by
  induction J using IsNoetherian.induction with
  | hgt J ih =>
  by_cases hJ : J = ⊤
  · exact ⟨∅, a, by simp, fun z h => by simpa using h 1 (hJ ▸ trivial)⟩
  obtain ⟨I, hI⟩ := Ideal.nonempty_minimalPrimes hJ
  have hf := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  have p := hI.1.1
  have : ∀ I' : Ideal R, ∃ c ∉ I, I' ∈ Ideal.minimalPrimes J → I' ≠ I → c ∈ I' := fun I' => by
    by_contra! h
    obtain ⟨h1, h2, -⟩ := h 1 p.one_notMem
    have : I' ≤ I := fun c hc => not_not.1 fun hn => (h c hn).2.2 hc
    exact h2 (this.antisymm (hI.2 h1.1 this))
  choose c c1 c2 using this
  obtain ⟨d, hd⟩ : ∃ d, d = a I * ∏ I' ∈ hf.toFinset, c I' := ⟨_, rfl⟩
  have d1 : d ∉ I := fun h => (p.mem_or_mem (hd ▸ h)).elim (ha I p) fun h => by
    obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h; exact c1 i h
  obtain ⟨S, b, h1, h2⟩ := ih (J ⊔ Ideal.span {d}) (left_lt_sup.2 fun h => d1 (hI.1.2 (h (Ideal.mem_span_singleton_self d))))
  have d2 : ∀ I' ∈ S, d ∈ I' := fun I' h => (h1 I' h).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self d))
  have d3 : ∀ I' ∈ S, Function.update b I d I' = b I' := fun I' h => Function.update_of_ne (fun e : I' = I => d1 (e ▸ d2 I' h)) _ _
  refine ⟨insert I S, Function.update b I d, fun I' h => ?_, fun z hz => ?_⟩
  · rcases Finset.mem_insert.1 h with rfl | h
    · exact ⟨hI.1.2, p, by simpa using d1, by simp [hd]⟩
    · rw [d3 I' h]; exact ⟨le_sup_left.trans (h1 I' h).1, (h1 I' h).2⟩
  by_cases h0 : v z d = 0
  · obtain ⟨I', ⟨e1, e2, e3⟩, e4⟩ := h2 z (show J ⊔ Ideal.span {d} ≤ RingHom.ker (v z) from sup_le hz ((Ideal.span_singleton_le_iff_mem _).2 h0))
    refine ⟨I', ⟨Finset.mem_insert_of_mem e1, by rwa [d3 I' e1], e3⟩, fun y ⟨f1, f2, f3⟩ => ?_⟩
    rcases Finset.mem_insert.1 f1 with rfl | h
    · simp [h0] at f2
    · exact e4 y ⟨h, by rwa [d3 y h] at f2, f3⟩
  · refine ⟨I, ⟨Finset.mem_insert_self _ _, by simpa using h0, ?_⟩, fun y ⟨f1, _, f3⟩ => (Finset.mem_insert.1 f1).resolve_right fun h => h0 (f3 d (d2 y h))⟩
    have := RingHom.ker_isPrime (v z)
    obtain ⟨I', e1, e2⟩ := Ideal.exists_minimalPrimes_le (show J ≤ RingHom.ker (v z) from hz)
    by_cases e : I' = I
    · exact e ▸ e2
    · exact absurd (e2 (hd ▸ I'.mul_mem_left _ (I'.prod_mem (hf.mem_toFinset.2 e1) (c2 I' e1 e)))) h0
theorem str_holds : Str := by
  intro ka kb σ _ _ _ _ a ha
  obtain ⟨S, b, h1, h2⟩ := exists_prime_stratification (fun z : σ → kb => (MvPolynomial.aeval z : MvPolynomial σ ka →ₐ[ka] kb).toRingHom) a ha ⊥
  exact ⟨S, b, fun I h => (h1 I h).2, fun z => h2 z (by simp)⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
