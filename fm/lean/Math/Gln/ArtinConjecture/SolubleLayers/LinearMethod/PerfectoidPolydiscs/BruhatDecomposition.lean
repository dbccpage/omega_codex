import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Annihilation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Strata
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.UnipotentAction
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}

structure IsBruhat {R : Type} [CommRing R] [Algebra ℂ_[p] R] (act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R)
    (Z ZB : Set (Pt p R)) (k : ℤ) (u : Fin N → Fin N → Kˣ) (L : List (Fin N × Fin N × ℤ)) : Prop where
  triv : ∀ φ, deRhamComplex.Closed ZB k φ → ∀ g h, Multivectors.Upper g 1 → Multivectors.Upper h 1 → deRhamComplex.Exact ZB k (AlexanderSpanierDeRhamCochain.map (act g h) φ - φ)
  coker : ∀ φ, deRhamComplex.Closed ZB k φ → ∃ ψ, deRhamComplex.Closed Z k ψ ∧ deRhamComplex.Exact ZB k (ψ - delta (fun g h => (AlexanderSpanierDeRhamCochain.map (act g h)).toLinearMap) u L φ)
  ker : ∀ φ, deRhamComplex.Closed Z k φ → deRhamComplex.Exact ZB k φ → ∃ (n : ℕ) (g h : Fin n → GL (Fin N) K) (ψ : Fin n → AlexanderSpanierDeRhamCochain p R),
    (∀ i, Multivectors.Upper (g i) 1 ∧ Multivectors.Upper (h i) 1 ∧ deRhamComplex.Closed Z k (ψ i)) ∧
    deRhamComplex.Exact Z k (delta (fun g h => (AlexanderSpanierDeRhamCochain.map (act g h)).toLinearMap) u L φ - ∑ i, (AlexanderSpanierDeRhamCochain.map (act (g i) (h i)) (ψ i) - ψ i))

variable {𝔅} in
theorem BruhatDecomposition.IsStrat.isBruhat {R : Type} [CommRing R] [Algebra ℂ_[p] R] {act pr} {Z : Set (Pt p R)} (St : IsStrat 𝔅 (N := N) act pr Z) {k u L}
    (kill : ∀ j ≤ k + 1, Kills (Z \ Pt.comap pr ⁻¹' Van F fun r s => s < r) j act (delta (fun g h => pull (act g h)) u L))
    (triv : ∀ φ, deRhamComplex.Closed (above pr Z (Tri F N)) k φ → ∀ g h, Multivectors.Upper g 1 → Multivectors.Upper h 1 →
      deRhamComplex.Exact (above pr Z (Tri F N)) k (AlexanderSpanierDeRhamCochain.map (act g h) φ - φ)) : IsBruhat act Z (above pr Z (Tri F N)) k u L := by
  have t := St.stable_van (fun r s => s < r) (by omega)
  refine ⟨triv, fun φ c => ?_, fun φ c e => ?_⟩
  · obtain ⟨E, ψ, l, a, b⟩ := St.coker St.space (isClosed_van _) St.stable_self t (kill _ le_rfl) c
    have ex χ (m : χ ∈ diffs (above pr Z (Tri F N)) k act) : deRhamComplex.Exact (above pr Z (Tri F N)) k χ :=
      Submodule.span_induction (fun _ ⟨g, h, ψ, a, e⟩ => e ▸ triv ψ a.2.2 g h a.1 a.2.1) .zero (fun _ _ _ _ => .add) (fun c _ _ h => h.smul c) m
    have := b.add (ex _ ((l _ t).2.2 k φ c))
    rw [sub_add_sub_cancel] at this
    exact ⟨ψ, a, this⟩
  · obtain ⟨E, l, e⟩ := St.ker St.space (isClosed_van _) St.stable_self t (kill k (by omega)) c e
    obtain ⟨n, a, x, sum⟩ := Submodule.mem_span_set'.1 (neg_mem ((l _ St.stable_self).2.2 k φ c))
    choose g h ψ H eq using fun i => (x i).2
    refine ⟨n, g, h, fun i => a i • ψ i, fun i => ⟨(H i).1, (H i).2.1, (H i).2.2.smul _⟩, ?_⟩
    simp only [map_smul, ← smul_sub, eq, sum, neg_sub]
    exact (congrArg _ (sub_sub_cancel (delta (fun g h => pull (act g h)) u L φ) (E φ))).mpr e

theorem FarguesFontaineRing.bruhat (u : Fin N → Fin N → Kˣ) : ∃ L : List (Fin N × Fin N × ℤ), (∀ x ∈ L, x.1 ≠ x.2.1) ∧
    IsBruhat (twoSidedMulPullback F) (InvertibleLocus F N) (InvertibleLocus F N ∩ Tri F N) (dimY F N) u L ∧
    ∀ V ⊆ Apart Λ _, IsCompact V → IsBruhat (actMatrixFactor Λ) (𝔅.X .univ V) (above (prY Λ N) (𝔅.X .univ V) (Tri F N)) (dimSubLegCount F N) u L := by
  obtain ⟨L, ne, H⟩ := BruhatDecomposition.exists_kills 𝔅 u (Fintype.card (F.Idx N) + 2)
  exact ⟨L, ne, (BruhatDecomposition.isStrat_Y 𝔅).isBruhat (fun j le => H _ _ _ _ (BruhatDecomposition.isStrat_Y 𝔅) j (by unfold dimY at le; omega)) fun _ c _ _ => BruhatDecomposition.triv_Y 𝔅 c,
    fun V a b => (BruhatDecomposition.isStrat_X 𝔅 a b).isBruhat (fun j le => H _ _ _ _ (BruhatDecomposition.isStrat_X 𝔅 a b) j (by unfold dimSubLegCount dimY at le; omega))
      fun _ c _ _ => BruhatDecomposition.triv_X 𝔅 a b c⟩
end ArtinSoluble.L.BerkovichSpaces
