import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.OnePlaceOverPrime
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise IntermediateField

theorem exists_mul_eq_mul_not_mem_prime_dedekind {R : Type} [CommRing R] [IsDedekindDomain R] (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) (x y : R) :
    ∃ a s : R, s ∉ p ∧ (x * a = y * s ∨ y * a = x * s) := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp (Localization.AtPrime p)
  have hi : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap R (Localization.AtPrime p) x) (algebraMap R _ y)
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p.primeCompl c
  refine ⟨a, s, s.2, hc.imp (fun e => hi ?_) (fun e => hi ?_)⟩ <;>
    rw [map_mul, map_mul, ← e, mul_assoc, h]

variable (l : ℕ) [Fact l.Prime] {Ω : Type} [Field Ω]

theorem norm_embedding_le_one_of_isIntegral (ι : Ω →+* Qb l) {x : Ω} (hx : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 := by
  have h1 : IsIntegral ℤ (ι x) := hx.map ι.toIntAlgHom
  have h2 : IsIntegral (PadicAlgCl.valued l).v.valuationSubring (ι x) := h1.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have h3 : ι x ∈ (PadicAlgCl.valued l).v.valuationSubring := hy ▸ y.2
  rw [Valuation.mem_valuationSubring_iff] at h3
  rw [← PadicAlgCl.valuation_coe]
  exact_mod_cast h3

def jsW (ι : Ω →+* Qb l) : Ideal (𝓞 Ω) where
  carrier := {x | ‖ι x‖ < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change ‖ι ((a : Ω) + b)‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' := fun c x hx => by
    change ‖ι ((c : Ω) * x)‖ < 1
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_embedding_le_one_of_isIntegral l ι c.2) (norm_nonneg _) hx

theorem primeOfEmbedding_isPrime₂ (ι : Ω →+* Qb l) : (jsW l ι).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖ι 1‖ < 1 := h
    simp at this
  · have h1 : ‖ι ((a : Ω) * b)‖ < 1 := h
    rw [map_mul, norm_mul] at h1
    by_contra hn
    rw [not_or] at hn
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 hn.1) (not_lt.1 hn.2)))

theorem prime_mem_primeOfEmbedding (ι : Ω →+* Qb l) : (l : 𝓞 Ω) ∈ jsW l ι := by
  change ‖ι (algebraMap (𝓞 Ω) Ω l)‖ < 1
  rw [map_natCast, map_natCast]
  exact (AbsoluteGrothendieck.ThricePuncturedLine.norm_prime_Qb_pos_and_lt_one l).2

theorem span_prime_isMaximal_and_eq_comap (w : Ideal (𝓞 Ω)) [hw : w.IsPrime] (h : (l : 𝓞 Ω) ∈ w) :
    (Ideal.span {(l : ℤ)}).IsMaximal ∧ Ideal.span {(l : ℤ)} = w.comap (algebraMap ℤ (𝓞 Ω)) := by
  have h0 : (l : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hm : (Ideal.span {(l : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  refine ⟨hm, hm.eq_of_le (Ideal.comap_ne_top _ hw.ne_top) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact h

theorem primeOfEmbedding_isMaximal (ι : Ω →+* Qb l) : (jsW l ι).IsMaximal := by
  have := primeOfEmbedding_isPrime₂ l ι
  obtain ⟨h1, h2⟩ := span_prime_isMaximal_and_eq_comap l _ (prime_mem_primeOfEmbedding l ι)
  exact CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ (h2 ▸ h1)

variable [CharZero Ω]

theorem exists_isIntegral_mul_eq_of_isAlgebraic_embedding (ι : Ω →+* Qb l) {z : Ω} (hz : IsAlgebraic ℚ z) :
    ∃ a s : Ω, IsIntegral ℤ a ∧ IsIntegral ℤ s ∧ ¬ ‖ι s‖ < 1 ∧ (z * a = s ∨ a = z * s) := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have : NumberField ℚ⟮z⟯ := {}
  let j : ℚ⟮z⟯ →+* Ω := algebraMap _ _
  have hp := primeOfEmbedding_isPrime₂ l (ι.comp j)
  have hb : jsW l (ι.comp j) ≠ ⊥ := fun h => by
    have h1 := prime_mem_primeOfEmbedding l (ι.comp j)
    rw [h, Ideal.mem_bot] at h1
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h1)
  obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective (A := 𝓞 ℚ⟮z⟯) (IntermediateField.AdjoinSimple.gen ℚ z)
  obtain ⟨a, s, hs, h⟩ := exists_mul_eq_mul_not_mem_prime_dedekind _ hb x y
  let f : 𝓞 ℚ⟮z⟯ →+* Ω := j.comp (algebraMap _ _)
  have hy0 : f y ≠ 0 := fun h => nonZeroDivisors.ne_zero hy
    (RingOfIntegers.ext (j.injective (h.trans (map_zero j).symm)))
  have e1 : f x / f y = z := by
    have := congrArg j e
    rw [map_div₀] at this
    exact this
  refine ⟨f a, f s, a.2.map j.toIntAlgHom, s.2.map j.toIntAlgHom, hs, h.imp (fun t => ?_) (fun t => ?_)⟩
  all_goals
    have t1 := congrArg f t
    rw [map_mul, map_mul] at t1
    generalize f a = A, f s = S, f x = X, f y = Y at *
    rw [← e1]
    field_simp
    linear_combination t1

theorem norm_le_one_of_primeOfEmbedding_eq (ι ι' : Ω →+* Qb l) (h : jsW l ι = jsW l ι') {z : Ω} (hz : IsAlgebraic ℚ z) (h1 : ‖ι z‖ ≤ 1) : ‖ι' z‖ ≤ 1 := by
  have H : ∀ x : Ω, IsIntegral ℤ x → ¬ ‖ι x‖ < 1 → 1 ≤ ‖ι' x‖ := fun x hx hn =>
    not_lt.1 fun t => hn (show (⟨x, hx⟩ : 𝓞 Ω) ∈ jsW l ι from h ▸ t)
  have G : ∀ x : Ω, 1 ≤ ‖ι' x‖ → IsIntegral ℤ (z * x) → ‖ι' z‖ ≤ 1 := fun x hx hi => by
    have := norm_embedding_le_one_of_isIntegral l ι' hi
    rw [map_mul, norm_mul] at this
    exact (le_mul_of_one_le_right (norm_nonneg _) hx).trans this
  obtain ⟨a, s, ha, hs, hn, e | e⟩ := exists_isIntegral_mul_eq_of_isAlgebraic_embedding l ι hz
  · refine G a (H a ha fun t => hn ?_) (e ▸ hs)
    rw [← e, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right h1 (norm_nonneg _) t
  · exact G s (H s hs hn) (e ▸ ha)

theorem nonempty_algebraicClosure_ringEquiv (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] : Nonempty (Kb K ≃+* Ω) :=
  ⟨(IsAlgClosure.equiv K (Kb K) Ω).toRingEquiv⟩

theorem exists_galois_lift_of_primeOfEmbedding_eq [IsAlgClosure ℚ Ω] (ι : Ω →+* Qb l) (φ : Ω ≃+* Ω) (h : jsW l ι = jsW l (ι.comp φ.toRingHom)) :
    ∃ τ : padicAbsGaloisGroup l, ∀ z, ι (φ z) = τ (ι z) := by
  obtain ⟨e⟩ := nonempty_algebraicClosure_ringEquiv ℚ Ω
  have ha : ∀ z : Ω, IsAlgebraic ℚ z := (IsAlgClosure.isAlgebraic (R := ℚ)).isAlgebraic
  obtain ⟨σ, hσ⟩ := AbsoluteGrothendieck.ThricePuncturedLine.exists_Gk_eq_ringEquiv ((e.trans φ).trans e.symm)
  have he : ∀ z, e (σ z) = φ (e z) := fun z => by rw [hσ]; simp
  have hd : σ ∈ AbsoluteGrothendieck.ThricePuncturedLine.Dec (AbsoluteGrothendieck.ThricePuncturedLine.padicEmbeddingValuationSubring l (ι.comp e.toRingHom)) := fun z => by
    rw [AbsoluteGrothendieck.ThricePuncturedLine.mem_O_iff_norm_embedding_le_one, AbsoluteGrothendieck.ThricePuncturedLine.mem_O_iff_norm_embedding_le_one]
    change ‖ι (e z)‖ ≤ 1 ↔ ‖ι (e (σ z))‖ ≤ 1
    rw [he]
    exact ⟨norm_le_one_of_primeOfEmbedding_eq l _ _ h (ha _), norm_le_one_of_primeOfEmbedding_eq l _ _ h.symm (ha _)⟩
  obtain ⟨τ, hτ⟩ := AbsoluteGrothendieck.ThricePuncturedLine.exists_padic_lift_of_mem_Dcp l _ (AbsoluteGrothendieck.ThricePuncturedLine.mem_Dcp_of_mem_Dec l _ hd)
  refine ⟨τ, fun z => ?_⟩
  have t : ι (e (σ (e.symm z))) = τ (ι (e (e.symm z))) := hτ (e.symm z)
  rwa [he, e.apply_symm_apply] at t

theorem exists_primeOfEmbedding_eq [IsAlgClosure ℚ Ω] (w : Ideal (𝓞 Ω)) [w.IsPrime] (h : (l : 𝓞 Ω) ∈ w) : ∃ ι : Ω →+* Qb l, jsW l ι = w := by
  have : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  let ι : Ω →ₐ[ℚ] Qb l := IsAlgClosed.lift
  have := primeOfEmbedding_isPrime₂ l ι.toRingHom
  obtain ⟨g, hg⟩ := gal_trans ℚ Ω (jsW l ι.toRingHom) w (by
    ext x
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : 𝓞 ℚ) = x :=
      ⟨Rat.ringOfIntegersEquiv x, Rat.ringOfIntegersEquiv.injective (by simp)⟩
    have t := ((span_prime_isMaximal_and_eq_comap l _ (prime_mem_primeOfEmbedding l ι.toRingHom)).2.symm.trans (span_prime_isMaximal_and_eq_comap l w h).2)
    have t1 := SetLike.ext_iff.1 t n
    simpa [Ideal.mem_comap] using t1)
  refine ⟨ι.toRingHom.comp (g⁻¹ : Ω ≃ₐ[ℚ] Ω).toRingEquiv.toRingHom, ?_⟩
  ext x
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

theorem isAlgClosure_rat_Kb (k : Type) [Field k] [NumberField k] : IsAlgClosure ℚ (Kb k) :=
  ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ k (Kb k)⟩

theorem primeOfEmbedding_inertia_le_Dk (k : Type) [Field k] [NumberField k] (ι : Kb k →+* Qb l) : (jsW l ι).inertia (AbsGaloisGroup₂ k) ≤ Dk l ι ⊤ := by
  intro σ hσ
  have := isAlgClosure_rat_Kb k
  obtain ⟨τ, hτ⟩ := exists_galois_lift_of_primeOfEmbedding_eq l ι σ.toRingEquiv (by
    ext x
    have t : σ • x - x ∈ jsW l ι := hσ x
    change x ∈ jsW l ι ↔ σ • x ∈ jsW l ι
    exact ⟨fun u => by simpa using add_mem t u, fun u => by simpa using sub_mem u t⟩)
  exact ⟨(σ, τ), ⟨hτ, trivial⟩, rfl⟩

theorem prime_of_embedding (l : ℕ) [Fact l.Prime] : PrimeOfPadicEmbedding l := fun k _ _ =>
  ⟨fun ι => ⟨jsW l ι, primeOfEmbedding_isMaximal l ι, prime_mem_primeOfEmbedding l ι, primeOfEmbedding_inertia_le_Dk l k ι⟩, fun w hw h => by
    have := isAlgClosure_rat_Kb k
    obtain ⟨ι, rfl⟩ := exists_primeOfEmbedding_eq l w h
    exact ⟨ι, primeOfEmbedding_inertia_le_Dk l k ι⟩⟩
end ProPGrothendieck.MeasureValuedCocycles
