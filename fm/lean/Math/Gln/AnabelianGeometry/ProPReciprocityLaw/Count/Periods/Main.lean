import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Products

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count
open MumfordTateTateForms.LG Family Family.Varieties Index.Package
open Index (moduli)

variable {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}

namespace Periods

variable (ι) in
theorem exists_transcendental : ∃ t : ℂ, Transcendental ℚ t ∧ IsAlgebraic ℚ_[p] (ι t) ∧ ‖ι t‖ < 1 := by
  obtain ⟨t, ht, small⟩ := ((Algebraic.countable ℚ ℚ_[p]).dense_compl ℚ_[p]).exists_dist_lt 0 one_pos
  let f := (ι.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])).toRatAlgHom
  have e : ι (f t) = algebraMap ℚ_[p] ℂ_[p] t := ι.apply_symm_apply _
  refine ⟨f t, fun h => ht ((isAlgebraic_algHom_iff f f.injective).1 h),
    e.symm ▸ isAlgebraic_algebraMap t, ?_⟩
  rwa [e, norm_algebraMap', ← dist_zero_left]

theorem Inputs.exists_monodromy (H : Inputs ι) (hp : p ≠ 2) {g : ℕ} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ}
    {S T : Finset ℂ} {t : ℂ} (n : ℕ) (hg : 0 < g) (hΩ : IsVarietyOver S Ω)
    (reduction : HasGoodReduction (ι : ℂ →+* ℂ_[p]) Ω) (hτ : IsInertial ι τ) (fixed : ∀ s ∈ S, τ s = s)
    (sub : S ⊆ T) (hT : ∀ c ∈ T, IsAlgebraic ℚ_[p] (ι c)) (ht : t ∈ algebraicOver T) (small : ‖ι t‖ < 1)
    (transcendental : IsVarietyOver ∅ Ω → Transcendental ℚ t) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (f : ℕ → Mat (g + g) ℂ) (M : Monodromy l Ω n), l ≠ 2 ∧
      AreFrames S Ω τ n f ∧ Compares ι Ω τ n f ∧ M.Bounds f T.card ∧
      (∀ (a : ℕ) (A : Mat a ℂ) ψ, IsVarietyOver ∅ A → IsHom A Ω ψ → M.IsConstantOn τ A ψ) ∧
      ∀ (a b r e : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (P : Product Ω A B) (R : Summand B r)
        (κ : ℂ ≃+* ℂ_[l]), t = 0 → 2 ≤ r → e ≤ n → IsVarietyOver ∅ A → IsVarietyOver S B →
        R.IsCyclotomic p → R.IsLocallyDense ι τ e → M.IsLargeOn P R κ S.card e := by
  obtain ⟨l, large, prime⟩ := Nat.exists_infinite_primes (p + 3)
  have : Fact l.Prime := ⟨prime⟩
  have hl : l ≠ 2 := by omega
  obtain ⟨K₀, N, Φ, Z, y, hS, hF, -, ⟨r, parameters⟩, rfl, hy, inDisc⟩ :=
    H.disc g p l ι Ω hg.ne' hp prime hl (by omega) hΩ.1 reduction
  have fibre : Comparison.IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z := ⟨hS, ⟨l, prime, hF⟩, parameters, hy⟩
  have good : Φ.Good ι.toRingHom y := H.growth _ _ _ Φ ι r y Z fibre
  obtain ⟨i₀⟩ : Nonempty (Fin N) := by
    by_contra! empty
    obtain ⟨v, hv⟩ := (hS.rng.2 1).2 ⟨Matrix.isSymm_one, by simp⟩
    simpa [Subsingleton.elim v 0] using congrFun₂ hv ⟨0, hg⟩ ⟨0, hg⟩
  have odd : ¬p ∣ 2 ^ 5 := fun h => hp (Nat.prime_eq_prime_of_dvd_pow Fact.out Nat.prime_two h)
  have (i : ℕ) : ∃ w, InDisc Φ ι.toRingHom y w ∧ IsConjugate (τ ^ i) (Z y) (Z w) := by
    obtain ⟨Ω', h', k⟩ := exists_isConjugate hΩ.1 fun _ =>
      inertial_apply_of_pow_eq_one (isInertial_pow hτ i) odd
    obtain ⟨w, rfl⟩ := (hS.rng.2 Ω').2 ⟨h'.1, by simp⟩
    exact ⟨w, (inDisc w).2 ⟨h', sameReduction_of_isInertial (isInertial_pow hτ i) hΩ.1 k⟩, k⟩
  choose w hw conj using this
  have over_iff (i) {X} := isVarietyOver_conjugate_iff (S := X) hΩ.1
    (isPeriodMatrix_fibre hS (hw i).1) (conj i)
  have coord_iff (i) {X} := (isVarietyOver_fibre_iff (S := X) hS hF (hw i).1).symm.trans (over_iff i)
  have algebraic (i : ℕ) : ⇑(τ ^ i) '' moduli (Z y) ⊆ algebraicOver S :=
    image_subset_of_fixes (moduli_subset hΩ) (pow_mem ((mem_fixingSubgroup_iff _).2 fixed) i)
  have near (i) : Φ.Near ι.toRingHom y (ι ∘ Φ.y (w i)) :=
    (((inDisc_iff_cl hy).1 (hw i)).symm hy.mem).near LevelRing.C.near_self
  let ξ : Fin (n + 2) → Fin N → ℂ := Fin.cons (Φ.y (w 0) · + t) fun i => Φ.y (w i)
  have mem {X} (h : ∀ i ≤ n, ⇑(τ ^ i) '' moduli (Z y) ⊆ algebraicOver X) (ht : t ∈ algebraicOver X) :
      ∀ a i, ξ a i ∈ algebraicOver X :=
    Fin.cases (fun i => IsAlgebraic.add ((coord_iff 0).2 (h 0 n.zero_le) ⟨i, rfl⟩) ht)
      fun a i => (coord_iff a).2 (h a a.is_le) ⟨i, rfl⟩
  have generate (i) (hi : i ≤ n) : ⇑(τ ^ i) '' moduli (Z y) ⊆ algebraicOver (Set.range ξ.uncurry) :=
    (coord_iff i).1 <| Set.range_subset_iff.2 fun j =>
      subset_algebraicOver ⟨(Fin.succ ⟨i, by omega⟩, j), rfl⟩
  have near' : ∀ a, Φ.Near ι.toRingHom y (ι ∘ ξ a) := by
    refine Fin.cases (fun i => ?_) fun a => near a
    simp only [ξ, Fin.cons_zero, Function.comp, map_add, add_sub_right_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (near 0 i) small)
  have moves : ∃ a i, Transcendental ℚ (ξ a i) := by
    by_contra h
    simp only [Transcendental, not_exists, not_not] at h
    have k := (coord_iff 0 (X := ∅)).1 (algebraicOver_empty ▸ Set.range_subset_iff.2 (h (Fin.succ 0)))
    refine transcendental ⟨hΩ.1, fun β β' => k ⟨_, ⟨β, β', rfl⟩, rfl⟩⟩ ?_
    simpa [ξ] using (h 0 i₀).sub (h (Fin.succ 0) i₀)
  obtain ⟨Ψ, G₀, hG₀, bound⟩ := exists_hasBound hS hF hy.mem good H.bound H.approximation H.seed
    H.specialisations H.centre hg ξ near' hT (mem (fun i _ => (algebraic i).trans (algebraicOver_mono sub)) ht)
    moves rfl
  obtain ⟨G, le, hG, fixes⟩ := exists_superset (eventually_fixesConjugates hΩ.1 generate) hG₀
  obtain ⟨M, filter, scale, image, constant, large⟩ := H.monodromy _ Ψ G g n l _ τ hp hl hG hΩ.1 hτ generate
  have finite (β β') := isAlgebraic_apply ι.toRingHom (fun c hc => hT c (sub hc)) (hΩ.2 β β')
  refine ⟨l, ‹_›, _, M, hl, H.frames _ _ _ Φ r y Z τ n w S fibre good.2.2.2 finite hτ
      (fun i _ => ⟨hw i, conj i⟩) fun i _ => (over_iff i).2 (algebraic i),
    H.fontaine _ _ _ Φ ι r y Z τ n y w fibre good.2.2.2 ⟨hy.mem, by simp⟩ finite hτ
      fun i _ => ⟨hw i, conj i⟩,
    HasBound.bounds ?_ hl hΩ.1 fixes filter scale image, constant, ?_⟩
  · have frame (v) : Comparison.frame Φ ι y y v = transport Φ ι y (ι ∘ Φ.y v) := by
      have one : LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) y (ι ∘ Φ.y y) = 1 := LevelRing.C.frameMatrix_self ⟨hF, le_rfl, hS.fin⟩ hy.mem
      rw [Comparison.frame, one, inv_one, mul_one]
      rfl
    have hom : IsHom (Z y) (Z y) = LevelRing.Hom Φ y y :=
      funext fun _ => propext (hom_iff_isHom hS hF hy.mem hy.mem).symm
    simp only [frame, hom]
    exact bound G le _ Fin.succ _ fun σ k i =>
      acts_conjugate hS hF hy (hw i) (isInertial_pow hτ i) (conj i) (fixes σ k i)
  · rintro a b r e A B P R κ zero hr he hA hB
    exact large a b r e A B P R κ S hr he hA hB (fun s hs => ⟨hT s (sub hs), fixed s hs⟩) <|
      Set.range_subset_iff.2 fun u => mem (fun i hi c hc => subset_algebraicOver
        (Set.mem_iUnion₂.2 ⟨i, hi, hc⟩)) (zero ▸ isAlgebraic_zero) u.1 u.2

end Periods

theorem algebraicPeriods_of (H : Periods.Inputs ι) (hp : p ≠ 2) : AlgebraicPeriods ι := by
  intro g Ω τ n hg hΩ reduction hτ
  obtain ⟨t, transcendental, finite, small⟩ := Periods.exists_transcendental ι
  obtain ⟨l, _, f, M, hl, frames, compares, bounds, constant, -⟩ :=
    H.exists_monodromy hp (S := ∅) (T := {t}) n hg (by simpa using hΩ) reduction hτ (by simp) (by simp)
      (by simpa) (subset_algebraicOver (by simp)) small fun _ => transcendental
  exact ⟨l, ‹_›, f, M, hl, by simpa using frames, compares, bounds, constant g Ω 1 hΩ (isHom_one Ω)⟩

theorem transcendentalPeriods_of (H : Periods.Inputs ι) (hp : p ≠ 2) : TranscendentalPeriods ι := by
  intro a b r A B R τ S e n ha hr _ he hA hB moves goodA goodB hτ hS cyclotomic _ dense
  have hΩ : IsVarietyOver S (prod A B) := (isVarietyOver_prod_iff hA.1 hB.1).2
    ⟨⟨hA.1, fun β β' => algebraicOver_mono (Set.empty_subset _) (hA.2 β β')⟩, hB⟩
  obtain ⟨l, _, f, M, hl, frames, compares, bounds, constant, large⟩ :=
    H.exists_monodromy hp (t := 0) n (by omega) hΩ (hasGoodReduction_prod hA.1 hB.1 goodA goodB) hτ
      (fun s hs => (hS s hs).2) subset_rfl (fun s hs => (hS s hs).1) isAlgebraic_zero (by simp)
      fun h => (moves ((isVarietyOver_prod_iff hA.1 hB.1).1 h).2).elim
  obtain ⟨κ⟩ := (LevelRing.fieldRow.1 l).1
  exact ⟨_, _, product A B, l, ‹_›, κ, f, M, hl, hΩ, frames, compares, bounds,
    constant a A _ hA (product A B).isHom_inl, large a b r e A B _ R κ rfl hr he hA hB cyclotomic dense⟩

end MainClauses.AnabelianReciprocity.ProP.Count
