import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ComplementarySections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.CountableGroupAtlas

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set OpHom
open Grand.Limit (IsConvex)
open Grand.Variety (emb late)
open scoped Pointwise Grand.Volume

variable {P P' ι : Type} [Limit.Divisors P'] {d : ℕ} [FormsAsCovers.Graph.Meets d P] {W : Counted P} {A : W.Atlas}

theorem scalar_section (Y : A.Places P') {ψ} (m : ψ ∈ exponents A) : IsConvex (Y.val · ψ) ∧ Y.model.self.embed (W.x ψ) ∈ Y.model.self.secs (Y.val · ψ) :=
  let ⟨k, m⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le A.mono)).1 m
  ⟨Y.model.isConvex (n := k) (show IsPolytope fun G : Val (A.piece k).V => G ⟨ψ, m⟩ from isPolytope_iff.2 ⟨{⟨ψ, m⟩}, by simp, by simp⟩),
    (A.piece k).x ⟨ψ, m⟩ ▸ scalar_mem (X := Y.model) (n := k) ⟨ψ, m⟩⟩

theorem eventually_systems {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} [Fintype ι] (H : W.Fibres 𝓖 ι) (i : ι) (E : Submodule ℚ (Exponent n))
    [Countable E] (𝓡 : Set (Set (Op (Sht (matrices L) n)))) [Countable 𝓡] : ∀ᶠ A in W.models, ∀ Y : A.Places P', ∀ ε > 0, ∃ δ > 0, ∀ s : Finset E, ∀ᶠ j in late, ∀ R ∈ 𝓡,
      Variety.Cover.Tiny 𝓖.factor.H δ R → Y.model.IsSystem ε 0 (thin 𝓖 (H.f i) (W.x <| (port H i).exp ·.1) j (s : Set E) R) := by
  obtain ⟨𝒦, sure, known⟩ := W.exists_known (P' := P')
  have each (φ) : W.monos.Mono ((port H i).exp φ) (ofFEmb (H.emb i) <| unit 𝓖 φ ·) := by
    unfold unit; split_ifs with h; exacts [by simpa [h] using! W.monos.one, (port H i).mono φ]
  filter_upwards [known, Counted.eventually_models_pairwise_piece fun _ => eventually_countable_forall.2 fun R : 𝓡 => sure (ofFEmb (H.emb i) '' R.1),
    eventually_countable_forall.2 fun ψ : E => (W.eventually_mem ((port H i).exp (-ψ.1))).and (Counted.eventually_quot (each (-ψ.1)))] with A known rows quot Y ε pos
  obtain ⟨δ, z, known⟩ := known Y _ (Model.eventually_isSystem _ (half_pos pos))
  refine ⟨_, half_pos z, fun s => ((Model.tendsto_systems (X := Y.model)).1 (tendsto_range (X := Y.model) (z := fun j (ψ : s) => W.x ((port H i).exp ψ.1.1) * H.f i (unit 𝓖 (-ψ.1.1) j))
    fun ψ => ?_) _ (half_pos pos)).mono fun j h R m tiny => ?_⟩
  · obtain ⟨k, m⟩ := (quot ψ).1.exists
    exact (((quot ψ).2 k m).mono_right (Model.sections_le_systems (X := Y.model) (n := k) (Q := 0) .zero)).congr fun _ => by rw [← map_neg, neg_neg]; rfl
  rw [thin, image_eq_range _ (s : Set E), ← show emb _ W.F '' (ofFEmb (H.emb i) '' R) = H.f i '' R from image_image ..]
  exact (Model.IsSystem.tens (known _ 1 (rows 0 1 one_pos ⟨R, m⟩) ((port H i).tiny z.le tiny)) h).mono (add_halves ε).le (add_zero 0).le

theorem eventually_eventuallyMapsCharts {κ : Type} [Countable κ] (f : κ → W.Hom W.toSource) :
    ∀ᶠ A in W.models, ∃ φ, ∃ mono : StrictMono φ, ∀ g, ∀ᶠ k in atTop, (f g).Maps (A.piece k) ((A.reindexAtlas mono).piece k) := by
  obtain ⟨index, inj⟩ := exists_injective_nat κ
  refine (eventually_countable_forall.2 fun g => Counted.eventually_symmetric (W := W) (f g)).mono fun A h => ?_
  obtain ⟨φ, mono, k⟩ := extraction_forall_of_eventually fun m => ((finite_Iic m).preimage inj.injOn).eventually_all.2 fun g _ => h g m
  exact ⟨φ, mono, fun g => (eventually_ge_atTop (index g)).mono fun m => k m g⟩

theorem exists_eventualHom {φ} {mono : StrictMono φ} (Y : A.Places P') (Y' : (A.reindexAtlas mono).Places P') {f : W.Hom W.toSource} {ρ : P' → P'}
    (maps : ∀ᶠ k in atTop, f.Maps (A.piece k) ((A.reindexAtlas mono).piece k)) (convex : ∀ ⦃u⦄, IsConvex u → IsConvex (u ∘ ρ)) (val : ∀ p ψ, Y'.val p (f.exp ψ) = Y.val (ρ p) ψ)
    (bound : ∃ C > 0, ∀ p, Y.model.weak (ρ p) ≤ C * Y'.model.weak p) :
    ∃ h : Y.model.EventualHom Y'.model (· ∘ ρ), (∀ᶠ k in atTop, h.change k = f.change) ∧ ∀ k a, f.change.j a = a → (h.change k).j a = a := by
  have this (k) : ∃ (c : Change W.K W.F W.K W.F) (e : Y.model.E k →+ Y'.model.E k), (Y.model.chart k).Maps (Y'.model.chart k) c.hom e ∧ (∀ a, f.change.j a = a → c.j a = a) ∧
      (f.Maps (A.piece k) ((A.reindexAtlas mono).piece k) → c = f.change ∧ ∀ ψ, (Y'.model.val k · (e ψ)) = (Y.model.val k · ψ) ∘ ρ) := by
    by_cases m : f.Maps (A.piece k) ((A.reindexAtlas mono).piece k)
    · exact ⟨_, m.exp, m.chart, fun _ => id, fun _ => ⟨rfl, fun ψ => funext (val · ψ.1)⟩⟩
    · exact ⟨_, _, (A.toSubsequenceAtlas mono).maps k, fun _ _ => rfl, (absurd · m)⟩
  choose c e chart const same using this
  exact ⟨⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, @convex⟩, c, e, chart, Nat.hyperfilter_le_atTop (maps.mono fun k m => (same k m).2), bound⟩, maps.mono fun k m => (same k m).1, const⟩

end FormsAsCovers.Summit.Far.Halves.Kept
