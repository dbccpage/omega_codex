import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.BaseChart

namespace FormsAsCovers.Summit.Source
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open scoped Pointwise Grand.Volume

variable {e : ℕ} (W : Source e)

set_option maxHeartbeats 800000 in
theorem exists_small [NeZero e] (s : Finset W.E) (gen : ∀ j, HasGenerators (W.𝓕 j).k) (top : ⨆ j, (W.𝓚.emb j).range = ⊤) :
    ∃ C : W.Small, ∀ ψ ∈ s, ψ ∈ C.V := by
  obtain ⟨⟨A, mem, -⟩, S, count, gen⟩ := And.intro (exists_piece (W := W) s countable_empty) (W.𝓚.exists_generates gen (by simp [top]))
  choose P p big push using A.big
  have := A.chart.finite
  have pos : 0 < Volume.vol A.chart.numbers A.chart.H := A.chart.variety.vol_pos.trans_eq (A.chart.vol_eq A.chart.polytope)
  rw [A.numbers, Vol.vol_comap _ _ A.chart.polytope] at pos
  simp only [A.sum, Finset.sum_apply, push, ← Finset.sum_fn] at pos
  have nonneg (j) : 0 ≤ P j := fun G => ((A.nonneg j _).trans_eq (push j (G.comp (Pi.evalAddMonoidHom _ j)))).trans_eq (congrArg (P j) (AddMonoidHom.ext fun _ => by simp))
  choose Y y bd using fun j => (W.𝓕 j).isUnits.exists_fills (W.𝓕 j).stable (p j) (nonneg j)
  obtain ⟨𝒮⟩ : Nonempty (Variables W.K (Op W.Ω) A.V) := inferInstance
  obtain ⟨X, num, sum, _, ⟨covers, same, even, shaped⟩, -, narrow⟩ := W.𝓚.exists_variety_on W.𝓢 W.dim (fun j => ⟨P j, p j, nonneg j, big j, Y j, y j, bd j⟩) (NeZero.pos e)
    A.V.subtype.toAddMonoidHom A.polytope A.nonneg (A.sum ▸ A.chart.absorbs) push pos 𝒮.scalar 𝒮.adjoins
    ((countable_iUnion fun j => (count j).image (ofFEmb (W.𝓚.emb j))).image fun s => {(0, s)})
    (good := fun m t => W.Thin (1 / (m + 1)) (Prod.map Subtype.val id '' t)) fun m => ⟨1 / (m + 1) / 3, by positivity, eventually_thin A.V (by positivity)⟩
  obtain ⟨C, unit, num', sum', -, -, shaped', narrow'⟩ := exists_chart_of_receives 𝒮.adjoins covers same even
  refine ⟨⟨A.V, 𝒮, C, unit, num'.trans num, fun m => (shaped m).mono fun _ => shaped', _, gen, fun s m δ q => ?_⟩, mem⟩
  obtain ⟨⟨j, a, -, rfl⟩, η, z, narrow⟩ := And.intro (mem_iUnion.1 m) (narrow δ q)
  obtain ⟨b, tiny⟩ := W.𝓚.eventually_tinySet j {a} z
  refine ⟨max b 1, by positivity, ?_⟩
  simpa [sum', sum, Finset.smul_sum, term] using narrow' (narrow _ ⟨_, m, rfl⟩ (finite_singleton _) (fun _ => max b 1) (fun _ => by positivity)
    ((thinFor_image A.V _ _ _).1 (by simpa using! thinFor_zero (W := W) (tiny (a := fun _ => max b 1) (fun _ => by positivity) (le_max_left ..)))).2 _
      ((IsPolytope.sum (s := .univ) fun j _ => A.polytope j).ratCast_smul (zero_le_one.trans (le_max_right b 1)))
      (fun G => by simp [weighted, push, Finset.mul_sum, Powers.lift]) ⟨_, one_pos.trans_le (le_max_right b 1), le_rfl⟩)

end FormsAsCovers.Summit.Source
