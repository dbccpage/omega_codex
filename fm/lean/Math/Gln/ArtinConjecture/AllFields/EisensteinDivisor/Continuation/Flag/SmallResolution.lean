import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Parameters
namespace ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
open IsLocalRing Matrix Polynomial
variable {A Λ ι : Type} [CommRing A] [CommRing Λ] [IsLocalRing A] [Fintype ι]

def Full (R : Subring A) : Prop := ∀ u x, IsUnit u → u ∈ R → u * x ∈ R → x ∈ R

theorem exists_localization (g : Λ →+* A) : ∃ (P : Type) (_ : CommRing P) (_ : Algebra Λ P)
    (_ : IsLocalization.AtPrime P ((maximalIdeal A).comap g)) (_ : IsLocalRing P) (G : P →+* A),
    IsLocalHom G ∧ ∀ x, G (algebraMap Λ P x) = g x := by
  let 𝔭 := (maximalIdeal A).comap g
  have hu (x : 𝔭.primeCompl) : IsUnit (g x) := not_not.1 x.2
  refine ⟨Localization.AtPrime 𝔭, inferInstance, inferInstance, inferInstance, inferInstance, IsLocalization.lift hu, ⟨fun x hx => ?_⟩, by simp⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl x
  rw [IsLocalization.lift_mk'] at hx
  exact (IsLocalization.AtPrime.isUnit_mk'_iff _ 𝔭 _ _).2 fun h => h (isUnit_of_mul_isUnit_left hx)

theorem exists_const (r y : Λ) (F : Λ[X]) : ∃ (k : ℕ) (c : Λ) (Q : Λ[X]), C y ^ k * F = C c + Q * (C r + C y * X) := by
  induction F using Polynomial.induction_on with
  | C a => exact ⟨0, a, 0, by simp⟩
  | add F G hF hG =>
    obtain ⟨k, c, Q, e⟩ := hF
    obtain ⟨k', c', Q', e'⟩ := hG
    refine ⟨k + k', y ^ k' * c + y ^ k * c', C y ^ k' * Q + C y ^ k * Q', ?_⟩
    simp only [C_add, C_mul, C_pow]
    linear_combination C y ^ k' * e + C y ^ k * e'
  | monomial n a h =>
    obtain ⟨k, c, Q, e⟩ := h
    refine ⟨k + 1, -r * c, C y * X * Q + C c, ?_⟩
    simp only [C_neg, C_mul]
    linear_combination C y * X * e

theorem line {y : ι → Λ} {y₁ y₂ r₁ r₂ ω q : Λ} (coord : IsCoord (Sum.elim y ![r₁, r₂, ω]))
    (h₁ : ∃ c : ι → Λ, ∑ i, c i * y i = y₁ ∧ ∃ i, IsUnit (c i)) (h₂ : y₂ ∈ ideal y) (g : Λ →+* A) (z : A)
    (ker : RingHom.ker g = Ideal.span {y₁ * r₂ - y₂ * r₁, r₂ + ω * (y₁ + q)}) (hy : ∀ i, g (y i) ∈ maximalIdeal A) (hq : IsUnit (g q))
    (e₁ : g r₁ + g y₁ * z = 0) (e₂ : g r₂ + g y₂ * z = 0) (gen : ∀ R : Subring A, Full R → (∀ x, g x ∈ R) → z ∈ R → ∀ x, x ∈ R) :
    IsCoord (g ∘ y) ∧ ∀ F : Λ[X], F.eval₂ g z ∈ ideal (g ∘ y) → F ∈ (ideal (Sum.elim y ![r₁, r₂, ω])).map C := by
  obtain ⟨d, hd, i₀, unit⟩ := h₁
  have h₁ : y₁ ∈ ideal y := Ideal.mem_span_range_iff_exists_fun.2 ⟨d, hd⟩
  obtain ⟨P, _, _, _, _, G, _, hG⟩ := exists_localization (eval₂RingHom g z)
  let 𝔭 := (maximalIdeal A).comap (eval₂RingHom g z)
  let c := (algebraMap Λ[X] P).comp C
  let Z := algebraMap Λ[X] P X
  have hc (x) : G (c x) = g x := by simp [c, hG]
  have hZ : G Z = z := by simp [Z, hG]
  let f := ![c r₁ + c y₁ * Z, c r₂ + c y₂ * Z, c (r₂ + ω * (y₁ + q))]
  have hf (i) : G (f i) = 0 := by
    have : g (r₂ + ω * (y₁ + q)) = 0 := ker.ge (Ideal.subset_span (.inr rfl))
    fin_cases i
    exacts [by simpa [f, hc, hZ] using e₁, by simpa [f, hc, hZ] using e₂, (hc _).trans this]
  have same (R : Type) [CommRing R] (v : P →+* R) : (∀ i, v (c (Sum.elim y ![r₁, r₂, ω] i)) = 0) ↔ ∀ j, v (Sum.elim f (c ∘ y) j) = 0 := by
    rw [Sum.forall, Sum.forall, and_comm]
    refine and_congr_left fun h => ?_
    have a : v (c y₁) = 0 := map_zero_of_mem (τ := y) (v.comp c) h h₁
    have b : v (c y₂) = 0 := map_zero_of_mem (τ := y) (v.comp c) h h₂
    have u : IsUnit (v (c q)) := (isUnit_of_map_unit G _ (by rwa [hc])).map v
    simp +contextual [f, Fin.forall_fin_succ, a, b, u.mul_left_eq_zero]
  have same' (K : Ideal P) := same _ (Ideal.Quotient.mk K)
  simp only [Ideal.Quotient.eq_zero_iff_mem] at same'
  have mem := (same' (maximalIdeal P)).2 (by
    rintro (i | i) h
    · simpa [hf] using IsUnit.map G h
    · exact hy i (hc _ ▸ IsUnit.map G h))
  have co : IsCoord (Sum.elim f (c ∘ y)) := coord_congr (coord_poly coord 𝔭.primeCompl mem) (by simp [add_comm]) same
  have prime : (ideal f).IsPrime := (co.comp Sum.inl_injective).isFrame.prime
  have ne : c y₁ ∉ ideal f := fun h => by
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    obtain ⟨_, -, ind⟩ := co
    exact ind (Sum.elim (-a) (c ∘ d)) (by simp [ha, ← hd]) (.inr i₀) (unit.map c)
  have onto : Function.Surjective G := gen G.range (by
    rintro _ x hu ⟨u, rfl⟩ ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (isUnit_of_map_unit G u hu).dvd (a := w)
    exact ⟨w, hu.mul_left_cancel (by rwa [← map_mul])⟩) (fun x => ⟨_, hc x⟩) ⟨_, hZ⟩
  have kerG : RingHom.ker G = ideal f := by
    refine le_antisymm (fun x hx => ?_) (ideal_le.2 hf)
    obtain ⟨F, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl x
    rw [IsLocalization.mk'_mem_iff] at hx ⊢
    obtain ⟨k, a, Q, e⟩ := exists_const r₁ y₁ F
    have e : c y₁ ^ k * algebraMap _ P F = c a + algebraMap _ P Q * f 0 := by simpa [c, f, Z] using congrArg (algebraMap _ P) e
    have : g a = 0 := by simpa [RingHom.mem_ker.1 hx, hf, hc] using congrArg G e.symm
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 (ker.le this)
    refine (prime.mem_or_mem ?_).resolve_left fun h => ne (prime.mem_of_pow_mem k h)
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨![algebraMap _ P Q - c u * c y₂, c u * c y₁, c v], ?_⟩
    simp [e, Fin.sum_univ_three, f]; ring
  have hgy : g ∘ y = G ∘ c ∘ y := funext fun i => (hc _).symm
  refine ⟨hgy ▸ coord_quot co G onto kerG, fun F hF => ?_⟩
  let K : Ideal Λ[X] := (ideal (Sum.elim y ![r₁, r₂, ω])).map C
  have all := (same' (K.map (algebraMap _ P))).1 fun i => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem C (mem_ideal _ i))
  have : algebraMap _ P F ∈ ((ideal (c ∘ y)).map G).comap G := by rwa [map_ideal, ← hgy, Ideal.mem_comap, hG]
  rw [Ideal.comap_map_of_surjective' G onto, kerG] at this
  obtain ⟨s, hs, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl P K F).1
    (sup_le (ideal_le.2 fun i => all (.inr i)) (ideal_le.2 fun i => all (.inl i)) this)
  have le : K ≤ 𝔭 := Ideal.map_le_iff_le_comap.2 (ideal_le.2 fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff P 𝔭 _).1 (mem i))
  exact (((Ideal.isPrime_map_C_iff_isPrime _).2 coord.isFrame.prime).mem_or_mem e).resolve_left fun h => hs (le h)
end ArtinAllFields.EisensteinContinuation₃.FlagBlowupChart
