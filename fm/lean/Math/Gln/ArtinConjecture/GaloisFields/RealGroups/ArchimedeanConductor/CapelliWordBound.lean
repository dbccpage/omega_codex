import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanPolynomial
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.L4
open DworkFamily.St (Fld)
variable {k : Fld} [NumberField k] [IsCMField k]

def τq (q : InfinitePlace k × Bool) : k →+* ℂ :=
  if q.2 then ComplexEmbedding.conjugate q.1.embedding else q.1.embedding

theorem τq_bij : Function.Bijective (τq (k := k)) := by
  have hc : ∀ w : InfinitePlace k, w.IsComplex := fun w => NumberField.IsTotallyComplex.isComplex w
  constructor
  · rintro ⟨p, b⟩ ⟨p', b'⟩ h
    have hp : p = p' := by
      have e1 : InfinitePlace.mk (τq (p, b)) = p := by
        cases b <;> simp [τq, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
      have e2 : InfinitePlace.mk (τq (p', b')) = p' := by
        cases b' <;> simp [τq, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
      rw [← e1, ← e2, h]
    subst hp
    have hne : ComplexEmbedding.conjugate p.embedding ≠ p.embedding := by
      intro h'
      have := hc p
      rw [InfinitePlace.isComplex_iff] at this
      exact this (ComplexEmbedding.isReal_iff.2 h')
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm (by simpa [τq] using hne)
    · exact absurd h (by simpa [τq] using hne)
    · rfl
  · intro τ
    rcases InfinitePlace.embedding_mk_eq τ with h | h
    · exact ⟨(InfinitePlace.mk τ, false), by simp [τq, h]⟩
    · exact ⟨(InfinitePlace.mk τ, true), by simp only [τq, if_true, h, ComplexEmbedding.conjugate, star_star]⟩

theorem prod_τq {M : Type} [CommMonoid M] (F : (k →+* ℂ) → M) : ∏ q, F (τq q) = ∏ τ, F τ :=
  Fintype.prod_bijective _ τq_bij _ _ (fun _ => rfl)

def word (u : ℂ) : List (InfinitePlace k × Bool × ℂ) :=
  (Finset.univ : Finset (InfinitePlace k × Bool)).toList.map fun q => (q.1, q.2, u)

theorem capelliWord_eq_prod (S : RamanujanSelberg.RealIsobaricSum k) (u : ℂ) :
    capelliEigenvalueProduct S (word u) = ∏ τ, ∏ i, ((formInfinitesimalCharacter (S.f i) τ).map (u - ·)).prod := by
  unfold capelliEigenvalueProduct word
  rw [List.map_map, ← prod_τq]
  rw [show ((fun q : InfinitePlace k × Bool × ℂ => capEig S q.1 q.2.1 q.2.2) ∘ fun q : InfinitePlace k × Bool => (q.1, q.2, u))
      = fun q => ∏ i, ((formInfinitesimalCharacter (S.f i) (τq q)).map (u - ·)).prod from rfl]
  exact Finset.prod_map_toList _ _


theorem card_infinitesimalChar_le (hT : Tree) (f : RamanujanSelberg.Form k) (τ : k →+* ℂ) : (formInfinitesimalCharacter f τ).card ≤ f.n := by
  by_cases hs : ArtinGalois.Aut.Sph f.φ
  · obtain ⟨π, hu, hl⟩ := ArtinGaloisProofs.a12_l1d.down_form f
    rw [ArtinGaloisProofs.a12_l1d.infinitesimalChar_eq_of_link hT f hs π hu hl τ, RegularReciprocity.RegularAlgebraicWeight.infCard k f.n π f.pos τ]
  · have h0 : formInfinitesimalCharacter f τ = 0 := by
      unfold formInfinitesimalCharacter
      rw [dif_neg]
      rintro ⟨l, ψ, hψ, hne, -⟩
      unfold ArtinGalois.Aut.SatakeSpan at hψ
      have hb : ψ ∈ (⊥ : Submodule ℂ (RamanujanSelberg.G k f.n → ℂ)) :=
        Submodule.span_le.2 (fun x hx => absurd hx.1 hs) hψ
      exact hne ((Submodule.mem_bot ℂ).1 hb)
    rw [h0]
    exact Nat.zero_le _

theorem pt_bound {N : ℝ} (hN : 0 ≤ N) {u z : ℂ} (hu : ‖u‖ ≤ N) (h : 1 / 2 ≤ ‖u - z‖) :
    1 + ‖z‖ ≤ (2 * N + 4) * ‖u - z‖ := by
  by_cases hz : ‖z‖ ≤ N + 1
  · nlinarith
  · have h2 : ‖z‖ - ‖u‖ ≤ ‖u - z‖ := by
      have := norm_sub_norm_le z u
      rw [norm_sub_rev] at this
      linarith
    push Not at hz
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * N + 4)]

theorem norm_prod_map (m : Multiset ℂ) (g : ℂ → ℂ) : ‖(m.map g).prod‖ = (m.map fun z => ‖g z‖).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

theorem multiset_bound (m : Multiset ℂ) (u : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ z ∈ m, 1 + ‖z‖ ≤ c * ‖u - z‖) :
    (m.map fun z => 1 + ‖z‖).prod ≤ c ^ m.card * ‖(m.map (u - ·)).prod‖ := by
  calc _ ≤ (m.map fun z => c * ‖u - z‖).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun z _ => by positivity) h
    _ = _ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, norm_prod_map]

theorem prod_nonneg' (m : Multiset ℂ) : 0 ≤ (m.map fun z => 1 + ‖z‖).prod :=
  Multiset.prod_nonneg fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    positivity

theorem part2 (hT : Tree) (r : ℕ) : ∃ (C : ℝ) (ls : List (List (InfinitePlace k × Bool × ℂ))), 1 ≤ C ∧
    ∀ S : RamanujanSelberg.RealIsobaricSum k, S.rank = r → isobaricArchimedeanConductor S ≤ C * (ls.map fun l => ‖capelliEigenvalueProduct S l‖).sum := by
  set d := Fintype.card (k →+* ℂ)
  set N : ℕ := r * d with hNdef
  have hc1 : (1 : ℝ) ≤ 2 * N + 4 := by have : (0 : ℝ) ≤ N := by positivity
                                       linarith
  refine ⟨((2 * N + 4 : ℝ)) ^ N, (List.range (N + 1)).map fun j : ℕ => word (j : ℂ), one_le_pow₀ hc1, ?_⟩
  intro S hS
  set Zs : Finset ℂ := Finset.univ.biUnion fun p : Fin S.r × (k →+* ℂ) => (formInfinitesimalCharacter (S.f p.1) p.2).toFinset
  have hsum : ∑ p : Fin S.r × (k →+* ℂ), (formInfinitesimalCharacter (S.f p.1) p.2).card ≤ N := by
    calc _ ≤ ∑ p : Fin S.r × (k →+* ℂ), (S.f p.1).n := Finset.sum_le_sum fun p _ => card_infinitesimalChar_le hT _ _
      _ = N := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Finset.mul_sum]
        show d * S.rank = N
        rw [hS, hNdef, mul_comm]
  have hZ : Zs.card ≤ N :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun p _ => Multiset.toFinset_card_le _).trans hsum)
  set Bad := (Finset.range (N + 1)).filter fun j : ℕ => ∃ z ∈ Zs, ‖(j : ℂ) - z‖ < 1 / 2
  have hB : Bad ⊆ Zs.image fun z => (⌊z.re + 1 / 2⌋).toNat := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨-, z, hz, hlt⟩ := hj
    refine Finset.mem_image.2 ⟨z, hz, ?_⟩
    have h1 : |(j : ℝ) - z.re| < 1 / 2 := by
      have := Complex.abs_re_le_norm ((j : ℂ) - z)
      simp only [Complex.sub_re, Complex.natCast_re] at this
      linarith
    have : ⌊z.re + 1 / 2⌋ = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]
    rw [this]
    simp
  have hcard : Bad.card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt ((Finset.card_le_card hB).trans (Finset.card_image_le.trans hZ)) (Nat.lt_succ_self N)
  obtain ⟨j, hjR, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hj : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjR)
  have good : ∀ i τ, ∀ z ∈ formInfinitesimalCharacter (S.f i) τ, 1 + ‖z‖ ≤ (2 * N + 4) * ‖(j : ℂ) - z‖ := by
    intro i τ z hz
    have hzZ : z ∈ Zs := Finset.mem_biUnion.2 ⟨(i, τ), Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩
    have h2 : 1 / 2 ≤ ‖(j : ℂ) - z‖ := by
      by_contra hlt
      push Not at hlt
      exact hjB (Finset.mem_filter.2 ⟨hjR, z, hzZ, hlt⟩)
    refine pt_bound (by positivity) ?_ h2
    rw [Complex.norm_natCast]
    exact_mod_cast hj
  have step : isobaricArchimedeanConductor S ≤ ∏ i, ∏ τ, ((2 * N + 4 : ℝ) ^ (formInfinitesimalCharacter (S.f i) τ).card *
      ‖((formInfinitesimalCharacter (S.f i) τ).map ((j : ℂ) - ·)).prod‖) := by
    unfold isobaricArchimedeanConductor
    exact Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun τ _ => prod_nonneg' _)
      (fun i _ => Finset.prod_le_prod₀ (fun τ _ => prod_nonneg' _)
        (fun τ _ => multiset_bound _ _ _ (by linarith) (good i τ)))
  simp only [Finset.prod_mul_distrib] at step
  have hpow : ∏ i, ∏ τ, (2 * N + 4 : ℝ) ^ (formInfinitesimalCharacter (S.f i) τ).card ≤ (2 * N + 4 : ℝ) ^ N := by
    simp only [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hc1 (by rw [← Fintype.sum_prod_type']; exact hsum)
  have hnorm : ∏ i, ∏ τ, ‖((formInfinitesimalCharacter (S.f i) τ).map ((j : ℂ) - ·)).prod‖ = ‖capelliEigenvalueProduct S (word (j : ℂ))‖ := by
    rw [capelliWord_eq_prod, norm_prod]
    simp only [norm_prod]
    exact Finset.prod_comm
  have hmem : ‖capelliEigenvalueProduct S (word (j : ℂ))‖ ≤
      (((List.range (N + 1)).map fun j : ℕ => word (k := k) (j : ℂ)).map fun l => ‖capelliEigenvalueProduct S l‖).sum :=
    List.single_le_sum (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; positivity) _
      (List.mem_map_of_mem (f := fun l => ‖capelliEigenvalueProduct S l‖)
        (List.mem_map_of_mem (f := fun j : ℕ => word (k := k) (j : ℂ)) (List.mem_range.2 (Nat.lt_succ_of_le hj))))
  have h0 : (0 : ℝ) ≤ (2 * N + 4 : ℝ) ^ N := by positivity
  calc isobaricArchimedeanConductor S ≤ _ := step
    _ ≤ (2 * N + 4 : ℝ) ^ N * ‖capelliEigenvalueProduct S (word (j : ℂ))‖ :=
        mul_le_mul hpow (le_of_eq hnorm) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) h0
    _ ≤ _ := mul_le_mul_of_nonneg_left hmem h0

end ArtinGaloisProofs.ArchimedeanPolynomial
