import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.FontaineComparison

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open MumfordTateTateForms.LG Family Family.Varieties Index.Package ProP.Count ProP.Count.Periods
open Index (moduli)

theorem exists_frames {p g : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ} (H : Inputs ι)
    (axSenTate : ∀ (p : ℕ) [Fact p.Prime], AnabelianReciprocityLaw.DeRham.AxSenTate p) (hp : p ≠ 2) (n : ℕ) (hg : 0 < g)
    (hΩ : IsVarietyOver ∅ Ω) (reduction : HasGoodReduction (ι : ℂ →+* ℂ_[p]) Ω) (hτ : IsInertial ι τ) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (f : ℕ → Mat (g + g) ℂ) (M : Monodromy l Ω n), l ≠ 2 ∧
      AreFrames ∅ Ω τ n f ∧ ComparesEndomorphisms ι Ω τ n f ∧ M.Bounds f 1 ∧ M.IsConstantOn τ Ω 1 := by
  obtain ⟨t, transcendental, ht, small⟩ := Periods.exists_transcendental ι
  have hT : ∀ c ∈ ({t} : Finset ℂ), IsAlgebraic ℚ_[p] (ι c) := by simpa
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
  have algebraic (i : ℕ) : ⇑(τ ^ i) '' moduli (Z y) ⊆ algebraicOver ∅ :=
    image_subset_of_fixes (moduli_subset hΩ) (by simp)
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
    exact transcendental (by simpa [ξ] using (h 0 i₀).sub (h (Fin.succ 0) i₀))
  obtain ⟨Ψ, G₀, hG₀, bound⟩ := exists_hasBound hS hF hy.mem good H.bound H.approximation H.seed
    H.specialisations H.centre hg ξ near' hT
    (mem (fun i _ => (algebraic i).trans (Count.algebraicOver_mono (Set.empty_subset _)))
      (subset_algebraicOver (by simp))) moves rfl
  obtain ⟨G, le, hG, fixes⟩ := exists_superset (eventually_fixesConjugates hΩ.1 generate) hG₀
  obtain ⟨M, filter, scale, image, constant, -⟩ := H.monodromy _ Ψ G g n l _ τ hp hl hG hΩ.1 hτ generate
  have finite (β β') : IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β')) :=
    isAlgebraic_apply ι.toRingHom (fun _ => False.elim) (hΩ.2 β β')
  refine ⟨l, ‹_›, _, M, hl, H.frames _ _ _ Φ r y Z τ n w ∅ fibre good.2.2.2 finite hτ
      (fun i _ => ⟨hw i, conj i⟩) fun i _ => (over_iff i).2 (algebraic i),
    fontaine_comparesEndomorphisms_frame axSenTate fibre good.2.2.2 finite hτ hw conj,
    HasBound.bounds ?_ hl hΩ.1 fixes filter scale image, constant g _ 1 hΩ (isHom_one _)⟩
  have frame (v) : Comparison.frame Φ ι y y v = Periods.transport Φ ι y (ι ∘ Φ.y v) := by
    have one : LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) y (ι ∘ Φ.y y) = 1 := LevelRing.C.frameMatrix_self ⟨hF, le_rfl, hS.fin⟩ hy.mem
    rw [Comparison.frame, one, inv_one, mul_one]
    rfl
  have hom : IsHom (Z y) (Z y) = LevelRing.Hom Φ y y :=
    funext fun _ => propext (hom_iff_isHom hS hF hy.mem hy.mem).symm
  simp only [frame, hom]
  exact bound G le _ Fin.succ _ fun σ k i =>
    acts_conjugate hS hF hy (hw i) (isInertial_pow hτ i) (conj i) (fixes σ k i)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
