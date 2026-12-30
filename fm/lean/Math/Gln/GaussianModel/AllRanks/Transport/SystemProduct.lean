import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.Foundations.Classes.Transport

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub
open scoped Pointwise

variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {Φ Ψ : Type*}

def diag (x : ι → Op L) : L.Map ι ι :=
  ⟨fun v i => x i (v i), inter fun i => (x i).graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i)), fun v w => by
    rw [Lin.Sub.Rel, mem_inter, funext_iff]
    exact forall_congr' fun i => (rel_comap_prod (R := (x i).graph)).trans (by simp)⟩

@[simp] theorem diag_apply (x : ι → Op L) (v) : diag x v = fun i => x i (v i) := rfl

theorem graph_diag (x : ι → Op L) :
    (diag x).graph = inter fun i => (x i).graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i)) := rel_ext fun v w => by
  rw [Lin.Map.rel_graph, Lin.Sub.Rel, mem_inter, funext_iff]
  exact forall_congr' fun i => ((rel_comap_prod (R := (x i).graph)).trans (by simp)).symm

variable [Tensor L]

theorem perm_diag (g : Laurent.Sym) (x : ι → Op L) (X : L.Sub ι) : perm g ((diag x).image X) = (diag fun i => g • x i).image (perm g X) := by
  simp [Lin.Map.image, graph_diag]

theorem on_diag {T : Set Site} {x : ι → Op L} (h : ∀ i, Lies T (x i)) : On T (diag x).graph := by
  have := fun i => Op.lies_iff.1 (h i)
  rw [graph_diag]; in_class

variable [Complete L]

def spread (ρ : Φ → ι → Op L) (S : Set Φ) (X : L.Sub ι) : L.Sub ι := ⨆ f : S, (diag (ρ f)).image X

variable {ρ : Φ → ι → Op L} {σ : Φ → κ → Op L} {S S' : Set Φ} {X Y : L.Sub ι} {f : Φ} {x : ι → L.M} {T : Set Site}

theorem spread_le_iff : spread ρ S X ≤ Y ↔ ∀ f ∈ S, ∀ x ∈ X, (fun i => ρ f i (x i)) ∈ Y := by
  simp only [spread, iSup_le_iff, Lin.Map.image_le_iff, Subtype.forall]
  simp [SetLike.le_def]

theorem mem_spread (h : f ∈ S) (m : x ∈ X) : (fun i => ρ f i (x i)) ∈ spread ρ S X := spread_le_iff.1 le_rfl f h x m

@[gcongr] theorem spread_mono (h : S ⊆ S') (l : X ≤ Y) : spread ρ S X ≤ spread ρ S' Y :=
  spread_le_iff.2 fun _ m _ k => mem_spread (h m) (l k)

theorem spread_union : spread ρ (S ∪ S') X = spread ρ S X ⊔ spread ρ S' X :=
  eq_of_forall_ge_iff fun _ => by simp [spread_le_iff, or_imp, forall_and]

theorem spread_image (u : Ψ → Φ) (S : Set Ψ) : spread ρ (u '' S) X = spread (fun f => ρ (u f)) S X :=
  eq_of_forall_ge_iff fun _ => by simp [spread_le_iff]

theorem spread_congr {ρ' : Φ → ι → Op L} (h : ∀ f ∈ S, ∀ i, ρ f i = ρ' f i) : spread ρ S X = spread ρ' S X :=
  iSup_congr fun f => by rw [funext (h f f.2)]

theorem image_spread (u : L.Map ι κ) (h : ∀ f ∈ S, ∀ x, u (fun i => ρ f i (x i)) = fun k => σ f k (u x k)) :
    u.image (spread ρ S X) = spread σ S (u.image X) :=
  eq_of_forall_ge_iff fun _ => by simp +contextual [Lin.Map.image_le_iff, spread_le_iff, h]

theorem map_spread (u : κ → ι) : (spread ρ S X).map (.pull u) = spread (fun f k => ρ f (u k)) S (X.map (.pull u)) := by
  simpa using image_spread (ρ := ρ) (σ := fun f k => ρ f (u k)) (S := S) (X := X) (.ofMat (.pull u)) (by simp)

theorem perm_spread (g : Laurent.Sym) : perm g (spread ρ S X) = spread (fun f i => g • ρ f i) S (perm g X) := by
  simp only [spread, (perm g).map_iSup, perm_diag]

theorem on_spread (h : ∀ f ∈ S, ∀ i, Lies T (ρ f i)) (o : On T X) : On T (spread ρ S X) :=
  on_iSup fun f => (On T).relImage (on_diag (h f f.2)) o

variable [Monoid Φ] {π : ι → Φ →* Op L}

theorem le_spread (h : 1 ∈ S) : X ≤ spread (fun f i => π i f) S X := fun x m => by
  simpa using mem_spread (ρ := fun f i => π i f) h m

theorem spread_mul : spread (fun f i => π i f) (S * S') X = spread (fun f i => π i f) S (spread (fun f i => π i f) S' X) := by
  refine le_antisymm (spread_le_iff.2 ?_) (spread_le_iff.2 fun f h => ?_)
  · rintro _ ⟨f, h, g, k, rfl⟩ x m
    simpa using mem_spread (ρ := fun f i => π i f) h (mem_spread (ρ := fun f i => π i f) k m)
  · suffices spread (fun f i => π i f) S' X ≤ (diag (π · f)).preimage (spread (fun f i => π i f) (S * S') X) from
      fun x m => by simpa using this m
    exact spread_le_iff.2 fun g k x m => by simpa using mem_spread (ρ := fun f i => π i f) (Set.mul_mem_mul h k) m

end Grand.Transport
