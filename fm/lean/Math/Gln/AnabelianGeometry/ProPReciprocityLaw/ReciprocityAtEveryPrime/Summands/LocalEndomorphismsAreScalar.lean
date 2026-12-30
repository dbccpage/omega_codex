import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.ForestOfConjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.LinkedPartsAreTwistsUpToDuality
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.HodgeFiltrationRelations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Matrix Module ProP.Count
open Eigenforms.Summands (HasEventuallyStableLine HasLineOrHyperplane HasHodgeTateWeight)

theorem hasStableLine_of_rank_two {G k : Type} [Field k] [IsAlgClosed k] {F : Filter G} {ρ : G → Mat 2 k} {π : Mat 2 k}
    (hπ : ∀ c : k, π ≠ c • 1) (comm : ∀ᶠ σ in F, Commute π (ρ σ)) : HasEventuallyStableLine F ρ := by
  obtain ⟨c, hc⟩ := End.exists_eigenvalue π.mulVecLin
  obtain ⟨v, hv, ne⟩ := hc.exists_hasEigenvector
  have proper : End.eigenspace π.mulVecLin c ≠ ⊤ := fun h => hπ c <| ext_iff_mulVec.2 fun w => by
    simpa [smul_mulVec] using End.mem_eigenspace_iff.1 (Submodule.eq_top_iff'.1 h w)
  have line := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hv) <| by
    rw [finrank_span_singleton ne]
    exact Nat.le_of_lt_succ ((Submodule.finrank_lt proper).trans_eq (finrank_fin_fun k))
  refine ⟨v, ne, comm.mono fun σ h => (Submodule.mem_span_singleton.1 (line.ge ?_)).imp fun _ => Eq.symm⟩
  have eigen : π *ᵥ v = c • v := End.mem_eigenspace_iff.1 hv
  exact End.mem_eigenspace_iff.2 (by rw [mulVecLin_apply, mulVec_mulVec, h.eq, ← mulVec_mulVec, eigen, mulVec_smul])

theorem exists_pow_fixes_roots (n : ℕ) [Fact (1 < n)] :
    ∃ N, 0 < N ∧ ∀ (τ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ^ n = 1 → (τ ^ N) ζ = ζ := by
  refine ⟨n.totient, Nat.totient_pos.2 (NeZero.pos n), fun τ ζ hζ => ?_⟩
  have := modularCyclotomicCharacter.spec ℂ (Complex.card_rootsOfUnity n) (τ ^ n.totient) (rootsOfUnity.mkOfPowEq ζ hζ).2
  rwa [_root_.map_pow, ZMod.pow_totient, Units.val_one, ZMod.val_one, pow_one] at this

def LocalEndomorphismsAreScalar (ι : ℂ ≃+* ℂ_[2]) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ e : ℕ, ∀ (g : ℕ) (Ω : Mat g ℂ) (W : Summand Ω r) (τ : ℂ ≃+* ℂ) (π : Mat r ℂ_[2]),
    IsVarietyOver ∅ Ω → Two.GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → IsInertial ι τ → IsFull numberGalois (W.rep ι) →
    (∀ i, 0 < i → i ≤ e → ¬IsLinked numberGalois (W.rep ι) (shift τ i (W.rep ι))) →
    ¬HasLineOrHyperplane (decomposition ι) (W.rep ι) → (∀ i, ∀ w ≤ 1, HasHodgeTateWeight ι (shift τ i (W.rep ι)) w) →
    (∀ᶠ σ in decomposition ι, Commute π (W.rep ι σ)) → ∃ c : ℂ_[2], π = c • 1

theorem localEndomorphismsAreScalar {ι : ℂ ≃+* ℂ_[2]} (sen : AnabelianReciprocityLaw.DeRham.AxSenTate 2) (core : MumfordTateTateForms.CoreGen)
    (hilbert : Two.Count.Hilbert.HilbertIrreducibility) (discs : Two.Count.SmallDiscFacts ι) :
    LocalEndomorphismsAreScalar ι := by
  obtain ⟨N, pos, roots⟩ := @exists_pow_fixes_roots 32 ⟨by decide⟩
  refine fun r hr => ⟨N * (2 * r ^ 2 + 3), fun g Ω W τ π hΩ good hτ full unlinked lines weights comm => ?_⟩
  by_contra! hπ
  obtain rfl | three := hr.eq_or_lt
  · exact lines (.inl (hasStableLine_of_rank_two hπ comm))
  have power (i) : shift (τ ^ N) i (W.rep ι) = shift τ (N * i) (W.rep ι) := funext fun _ => by simp only [shift, pow_mul]
  replace hτ := Family.Varieties.isInertial_pow hτ N
  obtain ⟨V, n, _, hV, independent, window⟩ := exists_globalForest (e := 2 * r ^ 2 + 3) (τ := τ ^ N) core hΩ full
    fun i hi le => by rw [power]; exact unlinked _ (Nat.mul_pos pos hi) (Nat.mul_le_mul_left N le)
  obtain ⟨f, M, frames, compares, columns, constant⟩ :=
    exists_frames sen hilbert discs n (Nat.card V) (W.dimension_pos (by omega)) hΩ good hτ (roots τ)
  obtain ⟨κ⟩ := Seeds.Place.nonempty_ringEquiv (q := 3)
  obtain ⟨c, few⟩ := exists_conj_not_keeps three (denseOfConstant Family.Varieties.tateFacts 3 κ g r n Ω M _ V (·.1.1)
    (fun v => ⟨v.1.2, hV _ v.2⟩) (by decide) hr hΩ constant (independent 3 κ)) frames columns
  obtain ⟨R, i, j, hj, link, mem⟩ := window c
  have lines' := mt (hasLineOrHyperplane_of_link hΩ hr full link hτ.1) lines
  obtain ⟨Z, hZ, keeps⟩ := compares r _ W i j π lines' lines (link.mono (decomposition_le_numberGalois ι))
    (fun k => by rw [power]; exact weights _) comm hπ
  exact few R (fun x => ⟨_, mem x x.2⟩) Z (fun x y h => by simpa [Fin.ext_iff] using h) (fun _ => rfl) lines' hZ
    fun x => keeps x (Nat.le_of_lt_succ (hV _ (mem x x.2))) (by omega)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
