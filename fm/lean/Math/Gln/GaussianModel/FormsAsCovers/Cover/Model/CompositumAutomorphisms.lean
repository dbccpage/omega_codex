import Gln.GaussianModel.FormsAsCovers.Cover.Model.AutomorphismAction
import Gln.GaussianModel.FormsAsCovers.Cover.Model.HeightComparison

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact vol ofMap)
open Grand.Variety (late)
open scoped Pointwise Grand.Volume
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Powers.Flow k}
  (𝓚 : Compositum 𝓕 φ) (σ : SitedFieldEmbedding Ω Ω) (f : ∀ j, (𝓕 j).E →+ (𝓕 j).E)

def each : (∀ j, (𝓕 j).E) →+ ∀ j, (𝓕 j).E := .mk' (fun ψ j => f j (ψ j)) fun _ _ => funext fun _ => map_add ..

omit [Fintype J] in
theorem each_single (j ψ) : each f (Pi.single j ψ) = Pi.single j (f j ψ) := funext (Pi.apply_single (f ·) (fun _ => map_zero _) j ψ)

structure Preserves : Prop where
  const {ι : Type} [Finite ι] {A : Ω.Sub ι} : k A → σ A = A
  flow {ι : Type} [Finite ι] (t) (A : Ω.Sub ι) : σ (φ.emb t A) = φ.emb t (σ A)
  factor (j) : ∃ γ, (𝓕 j).Maps (𝓕 j) γ (f j) ∧ ∀ {ι : Type} [Finite ι] (A : (𝓕 j).F.Sub ι), σ (𝓚.emb j A) = 𝓚.emb j (γ A)

namespace Preserves
variable {𝓚 σ f} (h : Preserves 𝓚 σ f) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} {c : ℝ}
include h

omit [Complete Ω] [Products Ω] [Exact k] [Fintype J] in
theorem maps : Compositum.Maps σ 𝓚 𝓚 (each f) :=
  ⟨fun m => (h.const m).symm ▸ m, fun _ => h.flow _, fun j => let ⟨γ, m, e⟩ := h.factor j; ⟨j, γ, _, m, e, each_single f j⟩⟩

theorem scales (e : 𝓢.D = d) (pos : 0 < c) (num : ((𝓚.numbers 𝓢 e).comap (each f)).num = c • (𝓚.numbers 𝓢 e).num) : Scales σ 𝓢 𝓢 c := by
  choose γ m eq using h.factor
  choose X x bounded y using fun j => exists_both (𝓕 j) (𝓕 j).isUnits (𝓕 j).stable (γ := γ j) (f := f j)
    (fun {A} a => by rwa [(𝓚.emb j).isometry.injective ((eq j A).symm.trans (h.const (𝓚.const j a)))])
    (fun t p A => (𝓚.emb j).isometry.injective (show 𝓚.emb j _ = 𝓚.emb j _ by rw [← eq, 𝓚.flow j p, 𝓚.flow j p, h.flow, eq])) (m j).agrees (R j).polytope (R j).nonneg
  have hold {j X A} (x : (𝓕 j).isUnits.Fills (𝓕 j).stable X A) : (𝓕 j).isUnits.Holds (𝓕 j).stable X A := by simpa using x 1 one_pos
  refine ⟨h.maps.const, h.flow, h.maps.negligible, rfl, pos, _, (eventually_all.2 (x · |>.systems)).mono fun _ => 𝓚.over_prod, 𝓚.bounded_family bounded, 1, one_pos,
    fun Λ l => 𝓚.vol_ruler 𝓢 e ▸ 𝓚.hull_family 𝓢 e (R · |>.polytope) (R · |>.nonneg) (hold <| x ·) l.le, fun Λ l => ?_⟩
  convert 𝓚.hull_family 𝓢 e (fun j => (R j).polytope.comp (f j)) (fun j G => (R j).nonneg (G.comp (f j))) (hold <| y ·) l.le using 2
  · ext1 n
    simp only [famMap_apply, Compositum.family, Compositum.prod_apply, map_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [← (X j n).sys_source]; simp only [sysMap_sys, eq]
  rw [← 𝓚.vol_ruler 𝓢 e, ← Lower.vol_of_num num, Lower.vol_comap _ _ (.sum fun j _ => isPolytope_lift (R j).polytope)]
  refine congrArg _ (funext fun G => ?_)
  simp only [Lower.push, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (R j).Q (AddMonoidHom.ext fun ψ => congrArg G (each_single f j ψ))

theorem mono {τ : SitedFieldEmbedding Ω Ω} (inv : ∀ A : Ω.Sub (Unit ⊕ Unit), σ (τ A) = A) (pos : 0 < c) (tail : ∀ M, ∀ Λ > 0, 𝓢.counter.tail (image σ M) (c * Λ) = 𝓢.counter.tail M Λ)
    {ψ a} (m : (𝓚.monos 𝓢).Mono ψ a) : (𝓚.monos 𝓢).Mono (each f ψ) (OpHom.ofFEmb σ ∘ a) :=
  (agree_map inv pos tail m).trans (h.maps.mono 𝓢 fun j => ⟨_, (𝓕 j).isUnits.agrees_rep _, rfl⟩)

end Preserves
end FormsAsCovers.Cover.Model
