import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem

section places
variable {F : Type} [Field F] [NumberField F]

theorem unr_of_sat (f : RamanujanSelberg.Form F) (hf : Sph f.φ) (w : RamanujanSelberg.Pl F) (a : Multiset ℂ) (h : RamanujanSelberg.Sat w f.φ a) :
    Unr w f.φ :=
  ⟨hf, f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, a, h⟩

theorem unr_ae (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∀ᶠ w in cofinite, Unr w f.φ := by
  filter_upwards [hf] with w ⟨a, ha⟩ using unr_of_sat f hf w a ha

theorem primes_in_place (w : RamanujanSelberg.Pl F) : {l : ℕ | l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal}.Subsingleton := by
  rintro l1 ⟨h1, m1⟩ l2 ⟨h2, m2⟩
  by_contra hne
  have hc : IsCoprime (l1 : ℤ) (l2 : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h1 h2).2 hne)
  obtain ⟨a, b, hab⟩ := hc
  have : (1 : 𝓞 F) ∈ w.asIdeal := by
    have e : ((a * l1 + b * l2 : ℤ) : 𝓞 F) = 1 := by rw [hab]; simp
    rw [← e]; push_cast
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ (by exact_mod_cast m1))
      (w.asIdeal.mul_mem_left _ (by exact_mod_cast m2))
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem natCast_ne_zero' (l : ℕ) (hl : l.Prime) : (l : 𝓞 F) ≠ 0 := by
  intro h
  have : ((l : 𝓞 F) : F) = 0 := by rw [h]; rfl
  push_cast at this
  exact hl.ne_zero (by exact_mod_cast this)

theorem places_over_finite (l : ℕ) (hl : l.Prime) : {w : RamanujanSelberg.Pl F | (l : 𝓞 F) ∈ w.asIdeal}.Finite := by
  have hne : Ideal.span {(l : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact natCast_ne_zero' l hl
  refine (Ideal.finite_factors hne).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hw

theorem bad_primes_finite (S : Set (RamanujanSelberg.Pl F)) (hS : S.Finite) :
    {l : ℕ | l.Prime ∧ ∃ w ∈ S, (l : 𝓞 F) ∈ w.asIdeal}.Finite := by
  have : {l : ℕ | l.Prime ∧ ∃ w ∈ S, (l : 𝓞 F) ∈ w.asIdeal} ⊆
      ⋃ w ∈ S, {l : ℕ | l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal} := by
    rintro l ⟨hl, w, hw, hm⟩
    exact Set.mem_biUnion hw ⟨hl, hm⟩
  exact (hS.biUnion fun w _ => (primes_in_place w).finite).subset this

theorem exists_place_over (l : ℕ) (hl : l.Prime) : ∃ w : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ w.asIdeal := by
  have hnu : ¬ IsUnit (l : 𝓞 F) := by
    intro hu
    have h1 := hu.map (Algebra.norm ℤ (S := 𝓞 F))
    rw [show (l : 𝓞 F) = algebraMap ℤ (𝓞 F) l by simp, Algebra.norm_algebraMap, Int.isUnit_iff] at h1
    have hd : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    have h2 : (2 : ℤ) ≤ (l : ℤ) ^ Module.finrank ℤ (𝓞 F) := by
      have : (2 : ℤ) ≤ l := by exact_mod_cast hl.two_le
      calc (2 : ℤ) ≤ l := this
        _ = (l : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (l : ℤ) ^ Module.finrank ℤ (𝓞 F) := pow_le_pow_right₀ (by linarith) hd
    rcases h1 with h1 | h1 <;> omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(l : 𝓞 F)})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  refine ⟨⟨M, hM.isPrime, ?_⟩, hle (Ideal.mem_span_singleton_self _)⟩
  intro hb
  have := hle (Ideal.mem_span_singleton_self (l : 𝓞 F))
  rw [hb, Ideal.mem_bot] at this
  exact natCast_ne_zero' l hl this

theorem unrOver_ev (f : RamanujanSelberg.Form F) (hf : Sph f.φ) (ls : ℕ → ℕ) (hinj : Function.Injective ls)
    (hp : ∀ i, (ls i).Prime) : ∀ᶠ i in atTop, UnrOver (ls i) f := by
  have hbad : {w : RamanujanSelberg.Pl F | ¬ Unr w f.φ}.Finite := unr_ae f hf
  have hfin := ((bad_primes_finite _ hbad).preimage hinj.injOn)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [hfin.compl_mem_cofinite] with i hi w hw
  by_contra hc
  exact hi ⟨hp i, w, hc, hw⟩

theorem good_prime' {F' : Type} [Field F'] [NumberField F'] (P : Set ℕ) (hP : P.Infinite) (hPp : ∀ l ∈ P, l.Prime)
    (f : RamanujanSelberg.Form F) (hf : Sph f.φ) (g : RamanujanSelberg.Form F') (hg : Sph g.φ) :
    ∃ l ∈ P, (∀ w : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ w.asIdeal → Unr w f.φ) ∧
      ∀ w : RamanujanSelberg.Pl F', (l : 𝓞 F') ∈ w.asIdeal → Unr w g.φ := by
  have h1 := bad_primes_finite _ (unr_ae f hf)
  have h2 := bad_primes_finite _ (unr_ae g hg)
  obtain ⟨l, hl, hn⟩ := (hP.sdiff (h1.union h2)).nonempty
  refine ⟨l, hl, fun w hw => ?_, fun w hw => ?_⟩
  · by_contra hc
    exact hn (Or.inl ⟨hPp l hl, w, hc, hw⟩)
  · by_contra hc
    exact hn (Or.inr ⟨hPp l hl, w, hc, hw⟩)

end places

theorem markers_seq' (hmk : ArtinGalois.BaseChangeIntermediate.Markers) (K : Type) [Field K] [NumberField K] (P : Set ℕ) (hP : P.Infinite)
    (hPp : ∀ l ∈ P, l.Prime) (l₀ : ℕ) (hl₀ : l₀.Prime) :
    ∃ (l : ℕ → ℕ) (η : ℕ → RamanujanSelberg.Form K), Function.Injective l ∧
      ∀ i, l i ∈ P ∧ Marker (l i) (η i) ∧ UnrOver l₀ (η i) := by
  have hP' : (P \ {l₀}).Infinite := hP.sdiff (Set.finite_singleton l₀)
  let e := hP'.natEmbedding
  let ls : ℕ → ℕ := fun i => (e i).1
  have hls : ∀ i, ls i ∈ P ∧ ls i ≠ l₀ := fun i => ⟨(e i).2.1, (e i).2.2⟩
  have hinj : Function.Injective ls := fun i j h => e.injective (Subtype.ext h)
  have hex : ∀ i, ∃ η : RamanujanSelberg.Form K, Marker (ls i) η ∧ UnrOver l₀ η := by
    intro i
    have hpi := hPp _ (hls i).1
    obtain ⟨w0, hw0⟩ := exists_place_over (F := K) (ls i) hpi
    let Z := ((places_over_finite (F := K) (ls i) hpi).union (places_over_finite (F := K) l₀ hl₀)).toFinset
    obtain ⟨η, hF, hsq, hw, hZ⟩ := hmk K w0 Z
    refine ⟨η, ⟨hF, hsq, w0, ⟨hw0, hw⟩, fun w ⟨hwl, hwn⟩ => ?_⟩, fun w hw' => ?_⟩
    · by_contra hne
      exact hwn (hZ w (by simp [Z, hwl]) hne)
    · have hne : w ≠ w0 := by
        rintro rfl
        exact (hls i).2 (primes_in_place w ⟨hpi, hw0⟩ ⟨hl₀, hw'⟩)
      exact hZ w (by simp [Z, hw']) hne
  choose η hη using hex
  exact ⟨ls, η, hinj, fun i => ⟨(hls i).1, (hη i).1, (hη i).2⟩⟩

end ArtinGaloisProofs.e_s3
