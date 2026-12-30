import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Scalars
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology
noncomputable section
namespace ArtinAllFieldsLemmas.CharacterPowerDeterminant

open FramedDeformation in
theorem lieEl : FramedDeformation.LpScSt.LieLimitElement :=
  LpScE.lieEl_of LpScSt2.lieLimitAddClosed_holds LpScSt2.lieLimitPadicSmulClosed_holds LpScSt2.lieLimitConjStable_holds
    (LpScSt2.lieLimitBracketMemSpan_holds LpScSt2.lieLimitEntriesMem_holds LpScSt2.lieLimitConjStable_holds) LpScSt2.lieLimitEntriesMem_holds
    LpScSt2.lieLimitNonzeroEntry_holds LpScSt2.perf_holds LpScSt2.radAut_holds
    (LpScF.solvableLieImageIrreducible_of_lieSpanSolvable LpScSt4.lieSpanSolvable_holds LpScW3.conjStableSolvableLieIrreducible_holds) LpScSt2.avg_holds

open FramedDeformation in
theorem filt : FramedDeformation.LpScSt.Filt := LpScSt.filt_holds

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K]

def nb (n : ℕ) : Bool → ℕ
  | true => 1
  | false => n

def chq (χ : K →* Ql l) : K →* Matrix (Fin 1) (Fin 1) (Ql l) :=
  (Matrix.scalar (Fin 1) : Ql l →+* Matrix (Fin 1) (Fin 1) (Ql l)).toMonoidHom.comp χ

def fb {n : ℕ} (ρ : K →* Matrix (Fin n) (Fin n) (Ql l)) (χ : K →* Ql l) :
    ∀ b : Bool, K →* Matrix (Fin (nb n b)) (Fin (nb n b)) (Ql l)
  | true => chq χ
  | false => ρ

theorem characterMatrix_apply (χ : K →* Ql l) (g : K) (s t : Fin 1) : chq χ g s t = χ g := by
  simp [chq, Matrix.scalar_apply, Subsingleton.elim s t]

theorem characterMatrix_eq_one_iff (χ : K →* Ql l) (g : K) : chq χ g = 1 ↔ χ g = 1 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    rwa [characterMatrix_apply, Matrix.one_apply_eq] at h1
  · intro h
    ext s t
    rw [characterMatrix_apply, h, Subsingleton.elim s t, Matrix.one_apply_eq]

theorem exists_pow_eq_one_of_trivial_on_scalars (E : Cf l) [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] {n : ℕ}
    (ρ : K →* Matrix (Fin n) (Fin n) (Ql l)) (χ : K →* Ql l) (hE : FiniteDimensional ℚ_[l] E)
    (hρc : Continuous ρ) (hρE : ∀ g s t, ρ g s t ∈ OE E)
    (hsp : Submodule.span (Ql l) (Set.range ρ) = ⊤) (hχc : Continuous χ) (hχE : ∀ g, χ g ∈ OE E)
    (hsc : ∀ g, (∃ z : Ql l, ρ g = z • 1) → χ g = 1) : ∃ k : ℕ, 0 < k ∧ ∀ g, χ g ^ k = 1 := by
  by_contra hno
  push Not at hno
  have hF : FramedDeformation.LpScSt.Fam E (fb ρ χ) := by
    refine ⟨hE, fun b => ?_⟩
    cases b with
    | false => exact ⟨hρc, hρE, hsp⟩
    | true =>
      refine ⟨?_, fun g s t => ?_, ?_⟩
      · show Continuous (chq χ)
        refine continuous_pi fun s => continuous_pi fun t => ?_
        have e : (fun g => chq χ g s t) = fun g => χ g := funext fun g => characterMatrix_apply χ g s t
        rw [e]
        exact hχc
      · exact (congrArg (· ∈ OE E) (characterMatrix_apply χ g s t)).mpr (hχE g)
      · show Submodule.span (Ql l) (Set.range (chq χ)) = ⊤
        rw [eq_top_iff]
        intro M _
        have h1 : (1 : Matrix (Fin 1) (Fin 1) (Ql l)) ∈ Submodule.span (Ql l) (Set.range (chq χ)) :=
          Submodule.subset_span ⟨1, map_one _⟩
        have : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) (Ql l)) := by
          ext s t
          simp [Subsingleton.elim s 0, Subsingleton.elim t 0]
        rw [this]
        exact Submodule.smul_mem _ _ h1
  obtain ⟨g, c, hc, ht⟩ := lieEl l E K Bool (nb n) (fb ρ χ) true hF rfl (fun k hk => by
    obtain ⟨g, hg⟩ := hno k hk
    exact ⟨g, fun h => hg (by
      rw [← map_pow]
      exact (characterMatrix_eq_one_iff χ (g ^ k)).mp (by rw [map_pow]; exact h))⟩)
  exact hc (filt l E K Bool (nb n) (fb ρ χ) true hF rfl
    (fun g hg => (characterMatrix_eq_one_iff χ g).mpr (hsc g (hg false))) g c ht)

theorem norm_le_one [TopologicalSpace K] [CompactSpace K] (χ : K →* Ql l) (hχc : Continuous χ) (g : K) :
    ‖χ g‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hχc).isBounded.exists_norm_le
  by_contra h
  push Not at h
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop C).exists
  have := hC (χ (g ^ m)) ⟨g ^ m, trivial, rfl⟩
  rw [map_pow, norm_pow] at this
  linarith

end ArtinAllFieldsLemmas.CharacterPowerDeterminant
