import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Twist.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.MarkedGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Geo Ine IsPlaceOverPoint ClosedCyclicSubgroup₂ Chi)
open AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.ProLQuotientsDensityOne.CanonicalGeneratorTwist
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem gl_map {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] (φ : F →* F')
    (hφ : Continuous φ) {x y : F} {u : ℤ_[l]} (h : IsPadicPower₂ l x u y) : IsPadicPower₂ l (φ x) u (φ y) := by
  obtain ⟨e, e1, e2, e3⟩ := h
  exact ⟨φ.comp e, hφ.comp e1, by rw [MonoidHom.comp_apply, e2], by rw [MonoidHom.comp_apply, e3]⟩

theorem gl_conj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (g : F) {x y : F} {u : ℤ_[l]}
    (h : IsPadicPower₂ l x u y) : IsPadicPower₂ l (g * x * g⁻¹) u (g * y * g⁻¹) :=
  gl_map l (MulAut.conj g).toMonoidHom (by show Continuous fun z : F => g * z * g⁻¹; fun_prop) h

theorem fre_of_unit_powers {F : Type} [Group F] [TopologicalSpace F] {r : ℕ} {b b' : Fin r → F} {h : ℤ_[l]ˣ} (hF : Fre l b)
    (hp : ∀ i : Fin r, IsPadicPower₂ l (b i) (h : ℤ_[l]) (b' i)) : Fre l b' := by
  refine ⟨hF.1, fun P _ _ hP a => ?_⟩
  have hl : l.Prime := Fact.out
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (j + 1) (h : ℤ_[l]))
  set n := (h : ℤ_[l]).appr (j + 1) with hn
  have hc : (Nat.card P).Coprime n := by
    rw [hj]
    refine Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hl).2 fun ⟨c, hc⟩ => ?_)
    refine PadicInt.irreducible_p.not_isUnit (isUnit_of_mul_isUnit_left (y := (c : ℤ_[l]) + (l : ℤ_[l]) ^ j * s) ?_)
    have : (l : ℤ_[l]) * (c + (l : ℤ_[l]) ^ j * s) = h := by
      rw [hc] at hs; push_cast at hs; linear_combination -hs
    rw [this]; exact h.isUnit
  have key : ∀ (t : F →* P) (i : Fin r), t (b' i) = powCoprime hc (t (b i)) := fun t i => by
    obtain ⟨e, -, e2, e3⟩ := hp i
    have e4 : Multiplicative.ofAdd (h : ℤ_[l]) =
        Multiplicative.ofAdd (1 : ℤ_[l]) ^ n * Multiplicative.ofAdd ((l : ℤ_[l]) * s) ^ l ^ j := by
      rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
      congr 1
      simp only [nsmul_eq_mul, mul_one, Nat.cast_pow]
      linear_combination hs
    rw [e3, e4, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e2, ← hj, pow_card_eq_one', mul_one]; rfl
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := hF.2 P hP fun i => (powCoprime hc).symm (a i)
  exact ⟨t, ⟨t1, fun i => by rw [key, t2, Equiv.apply_symm_apply]⟩,
    fun t' ht => t3 t' ⟨ht.1, fun i => by rw [← ht.2 i, key, Equiv.symm_apply_apply]⟩⟩

theorem conj_generatorAtInfinity_cyclotomic_pow_geometric {k : Type} [Field k] [NumberField k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {ι : Kb k →+* Ω} {ε : ℕ+ → Kb k}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {π : (Ω ≃ₐ[RatFunc k] Ω) →* E} (hε : Eps ε) (ho : IsEmbeddingOverBase k ι)
    (hc : Continuous pr) (hP : ProP l pr.ker) (h1 : Continuous π)
    (h2 : ∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) (τ ν : Ω ≃ₐ[RatFunc k] Ω)
    (hν : CanI k (fun M : ℕ+ => ι (ε M)) ν) (f : pr.ker) (hf : (f : E) = π ν) :
    ∃ g : pr.ker, IsPadicPower₂ l f (chi l k (pr (π τ)) : ℤ_[l]) (g * MulAut.conjNormal (π τ) f * g⁻¹) := by
  have := co_cpt hc
  have z1 : ∀ M : ℕ+, IsPrimitiveRoot (ι (ε M)) (M : ℕ) := fun M => (hε.1 M).map_of_injective ι.injective
  have z3 : ∀ M : ℕ+, IsPrimitiveRoot (τ (ι (ε M))) (M : ℕ) := fun M => (z1 M).map_of_injective τ.injective
  have z4 : ∀ M N : ℕ+, τ (ι (ε (M * N))) ^ (N : ℕ) = τ (ι (ε M)) := fun M N => by rw [← map_pow, ← map_pow, hε.2]
  have hr : Rel l (fun M => ι (ε M)) (fun M => τ (ι (ε M))) (chi l k (pr (π τ)) : ℤ_[l]) := fun a n hn => by
    obtain ⟨b, hb⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.gr_chi (pr (π τ)) (lp l a)
    obtain ⟨t, ht⟩ := co_chi l (j := a) hb
    have h0 := (z1 (lp l a)).ne_zero (lp l a).ne_zero
    have e1 : τ (ι (ε (lp l a))) = ι (ε (lp l a)) ^ b := by rw [← h2, hb _ (hε.1 _).pow_eq_one, map_pow]
    obtain ⟨s, hs⟩ := ((z1 (lp l a)).zpow_eq_one_iff_dvd ((b : ℤ) - n)).1 (by
      rw [zpow_sub₀ h0, zpow_natCast, ← e1, div_eq_one_iff_eq (zpow_ne_zero _ h0)]; exact hn)
    have hs' : (b : ℤ_[l]) - n = (l : ℤ_[l]) ^ a * s := by
      have := congrArg (Int.cast : ℤ → ℤ_[l]) hs
      simpa [CanonicalGeneratorTwist.lp] using this
    rw [nsmul_eq_mul, Nat.cast_pow] at ht
    exact ⟨s - t, by linear_combination hs' - ht⟩
  have hν' := hν
  obtain ⟨O, o0, o1, o2, o3⟩ := hν'
  obtain ⟨ν', n1, n2⟩ := (exists_canonicalGenerator_padicPow l hr z1 z3 z4 (co_geo ho h2) ⟨ν, o2.1⟩ hP
    (continuous_induced_rng.2 (h1.comp continuous_subtype_val))).2 hν
  have hinv : ∀ w : Ω, τ⁻¹ (τ w) = w := fun w => τ.symm_apply_apply w
  have hμ : CanI k (fun M => τ (ι (ε M))) (τ * ν * τ⁻¹) := by
    refine ⟨O.comap (τ⁻¹ : Ω ≃ₐ[RatFunc k] Ω).toRingEquiv.toRingHom, fun c => ?_, ?_, ⟨conj_mem_geo o2.1 τ, fun w => ?_⟩,
      fun M r hr => ?_⟩
    · show τ⁻¹ (algebraMap k Ω c) ∈ O
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) Ω, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      exact o0 c
    · show τ⁻¹ (algebraMap (RatFunc k) Ω RatFunc.X) ∉ O
      rwa [AlgEquiv.commutes]
    · show τ⁻¹ w ∈ O ↔ τ⁻¹ (τ (ν (τ⁻¹ w))) ∈ O
      rw [hinv]; exact o2.2 _
    · show τ (ν (τ⁻¹ r)) = _
      rw [o3 M _ (by rw [← map_pow, hr, map_inv₀, AlgEquiv.commutes]), map_mul]
      exact congrArg _ (τ.apply_symm_apply r)
  obtain ⟨g, hg, e⟩ := generatorsAtInfinityConjugate_holds k Ω _ z3 z4 _ _ hμ n1
  refine ⟨co_geo ho h2 ⟨g, hg⟩, ?_⟩
  have e1 : co_geo ho h2 ⟨ν, o2.1⟩ = f := Subtype.ext hf.symm
  have e2 : co_geo ho h2 ν' = co_geo ho h2 ⟨g, hg⟩ * MulAut.conjNormal (π τ) f * (co_geo ho h2 ⟨g, hg⟩)⁻¹ := by
    apply Subtype.ext
    show π ν' = π g * (π τ * f * (π τ)⁻¹) * (π g)⁻¹
    rw [e, hf]; simp only [map_mul, map_inv]
  rwa [e1, e2] at n2

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.MarkedGluing
