import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.InductionPairings
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGalois.InducedDatumApproximation

def Spl (ℓ : ℕ) (B : Type) [Field B] [NumberField B] : Prop :=
  ∀ P : RamanujanSelberg.Pl B, (ℓ : 𝓞 B) ∈ P.asIdeal → P.asIdeal.ramificationIdx ℤ = 1 ∧ P.asIdeal.inertiaDeg ℤ = 1

section
variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

theorem mem_under (ℓ : ℕ) (P : RamanujanSelberg.Pl B) : (ℓ : 𝓞 A) ∈ (P.under (𝓞 A)).asIdeal ↔ (ℓ : 𝓞 B) ∈ P.asIdeal := by
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem spl_down {ℓ : ℕ} (h : Spl ℓ B) : Spl ℓ A := by
  intro P hP
  obtain ⟨Q, rfl⟩ := exists_over (K := B) P
  have hQ := (mem_under ℓ Q).1 hP
  exact (deg_one (F := A) Q (h Q hQ).1 (h Q hQ).2).2

theorem spl_rel {ℓ : ℕ} (h : Spl ℓ B) (P : RamanujanSelberg.Pl B) (hP : (ℓ : 𝓞 B) ∈ P.asIdeal) :
    P.asIdeal.ramificationIdx (𝓞 A) = 1 ∧ P.asIdeal.inertiaDeg (𝓞 A) = 1 :=
  (deg_one (F := A) P (h P hP).1 (h P hP).2).1
end

section
variable {B : Type} [Field B] [NumberField B]

theorem natCast_ne_zero' {ℓ : ℕ} (hℓ : ℓ.Prime) : (ℓ : 𝓞 B) ≠ 0 := by
  exact_mod_cast hℓ.ne_zero

theorem places_over_finite {ℓ : ℕ} (hℓ : ℓ.Prime) : {u : RamanujanSelberg.Pl B | (ℓ : 𝓞 B) ∈ u.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 B)}) ?_).subset fun u hu => ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact natCast_ne_zero' hℓ
  · exact Ideal.dvd_span_singleton.2 hu

theorem not_unit {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ IsUnit (ℓ : 𝓞 B) := by
  intro h
  have h2 := h.map (Algebra.norm ℤ (S := 𝓞 B))
  rw [show (ℓ : 𝓞 B) = algebraMap ℤ (𝓞 B) ℓ from (map_natCast _ _).symm, Algebra.norm_algebraMap,
    RingOfIntegers.rank] at h2
  have h3 := Int.isUnit_iff_natAbs_eq.1 h2
  rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.pow_eq_one] at h3
  rcases h3 with h3 | h3
  · exact hℓ.one_lt.ne' h3
  · exact (Module.finrank_pos (R := ℚ) (M := B)).ne' h3

theorem exists_place_over {ℓ : ℕ} (hℓ : ℓ.Prime) : ∃ u : RamanujanSelberg.Pl B, (ℓ : 𝓞 B) ∈ u.asIdeal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 B)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_unit hℓ)
  refine ⟨⟨M, hM.isPrime, ?_⟩, hle (Ideal.subset_span rfl)⟩
  intro h0
  rw [h0, le_bot_iff, Ideal.span_singleton_eq_bot] at hle
  exact natCast_ne_zero' hℓ hle

theorem unr_ae (hM : Main) (hNP : NearPar) (f : RamanujanSelberg.Form B) (hf : Sph f.φ) : ∀ᶠ v in cofinite, Unr v f.φ := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.e_r1.ofForm_ex hM hL f hf
  have h := hNP a ε r hL B f φ hφ
  filter_upwards [hf] with v hv
  obtain ⟨x, hx⟩ := hv
  exact (h.2.2.1 v).1 (h.2.1 v x hx).1

theorem sub_one {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hp : ∀ i, (ℓ i).Prime) (u : RamanujanSelberg.Pl B) :
    {i | (ℓ i : 𝓞 B) ∈ u.asIdeal}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  have hne : ℓ i ≠ ℓ j := hℓ.injective.ne hij
  have hc : IsCoprime (ℓ i : ℤ) (ℓ j : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hp i) (hp j)).2 hne)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 B))
  simp only [eq_intCast, Int.cast_natCast] at hab
  have h1 : (1 : 𝓞 B) ∈ u.asIdeal := hab ▸ u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ hi) (u.asIdeal.mul_mem_left _ hj)
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem eventually_unr (hM : Main) (hNP : NearPar) {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hp : ∀ i, (ℓ i).Prime)
    (f : RamanujanSelberg.Form B) (hf : Sph f.φ) : ∃ i₀, ∀ i ≥ i₀, ∀ u : RamanujanSelberg.Pl B, (ℓ i : 𝓞 B) ∈ u.asIdeal → Unr u f.φ := by
  have hbad : {u : RamanujanSelberg.Pl B | ¬ Unr u f.φ}.Finite := unr_ae hM hNP f hf
  have hS : (⋃ u ∈ {u : RamanujanSelberg.Pl B | ¬ Unr u f.φ}, {i | (ℓ i : 𝓞 B) ∈ u.asIdeal}).Finite :=
    hbad.biUnion fun u _ => (sub_one hℓ hp u).finite
  obtain ⟨N, hN⟩ := hS.bddAbove
  refine ⟨N + 1, fun i hi u hu => ?_⟩
  by_contra hnu
  have : i ∈ ⋃ u ∈ {u : RamanujanSelberg.Pl B | ¬ Unr u f.φ}, {i | (ℓ i : 𝓞 B) ∈ u.asIdeal} :=
    Set.mem_biUnion (x := u) hnu hu
  have := hN this
  omega

theorem exists_marks (hMk : Markers) (ℓ : ℕ → ℕ) (hp : ∀ i, (ℓ i).Prime) :
    ∃ (η : ℕ → RamanujanSelberg.Form B) (w : ℕ → RamanujanSelberg.Pl B), ∀ i, (ℓ i : 𝓞 B) ∈ (w i).asIdeal ∧ FinChar (η i) ∧
      EqAtAlmostAllPlaces (cuspFormDatum (η i) ^ 2) 1 ∧ ¬ Unr (w i) (η i).φ ∧
      ∀ u : RamanujanSelberg.Pl B, (∃ j ≤ i, (ℓ j : 𝓞 B) ∈ u.asIdeal) → u ≠ w i → Unr u (η i).φ := by
  choose w hw using fun i => exists_place_over (B := B) (hp i)
  have hfin : ∀ i, {u : RamanujanSelberg.Pl B | ∃ j ≤ i, (ℓ j : 𝓞 B) ∈ u.asIdeal}.Finite := fun i => by
    have e : {u : RamanujanSelberg.Pl B | ∃ j ≤ i, (ℓ j : 𝓞 B) ∈ u.asIdeal} =
        ⋃ j ∈ Finset.range (i + 1), {u | (ℓ j : 𝓞 B) ∈ u.asIdeal} := by
      ext u
      simp
    rw [e]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => places_over_finite (hp j)
  choose η hη using fun i => hMk B (w i) (hfin i).toFinset
  exact ⟨η, w, fun i => ⟨hw i, (hη i).1, (hη i).2.1, (hη i).2.2.1,
    fun u hu hne => (hη i).2.2.2 u ((hfin i).mem_toFinset.2 hu) hne⟩⟩
end

end ArtinGaloisProofs.e_chars
