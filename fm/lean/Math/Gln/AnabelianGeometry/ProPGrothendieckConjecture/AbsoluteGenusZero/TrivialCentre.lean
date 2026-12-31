import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem em_mem {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} (H : AllLayersGenusZero S) {g : P} (z : ∀ q, g * q * g⁻¹ = q)
    {O : Subgroup P} (l : IsLayer₂ S O) : g ∈ O := by
  induction l with
  | top => trivial
  | @step N a b n l t m =>
    obtain ⟨c, h⟩ := (H N l).1.third a b
    have k := (H N l).2.1
    exact (k.mem a b n g).2 ⟨m, k.stab c _ _ (k.ps a b) (ThreeDistinctCuspClasses.dv ⟨t, h⟩) g m (Subtype.ext (funext fun s => z _)) ▸ dvd_zero _⟩
theorem em_centre (ly : LayersGenusZero) (tl : LayerTowerIntersection) {p : ℕ} [Fact p.Prime] {n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P) {g : P}
    (z : ∀ q, g * q * g⁻¹ = q) : g = 1 :=
  tl p n P S g ⟨fun t => S.c 0 (ofAdd t), 0, 1, fun t => by simp⟩ {O | IsLayer₂ S O} ⟨⊤, .top⟩ fun _ l => ⟨em_mem (ly p n P S) z l, l, fun _ h => IsLayer₂.step 1 l h⟩
theorem em_of (ly : LayersGenusZero) (tl : LayerTowerIntersection) : EmbeddingInActions := fun p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ κ ka => by
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  refine (Continuous.isClosedEmbedding (X.π.continuous.prodMk (continuous_pi fun q => ?_)) fun e e' h => ?_).isEmbedding
  · refine (X.j.continuous.isClosedEmbedding X.inj).isEmbedding.continuous_iff.2 ?_
    show Continuous fun e => X.j ((κ e).1.1 q)
    simp only [(ka.1 _).1]; fun_prop
  · obtain ⟨u, v⟩ := Prod.mk.inj h
    obtain ⟨g, w⟩ := (X.ex (e⁻¹ * e')).1 (by rw [map_mul, map_inv, show X.π e = X.π e' from u, inv_mul_cancel])
    have : g = 1 := em_centre ly tl X.S fun q => X.inj (by
      have := (ka.1 e').1 q
      rw [← congrFun v q, (ka.1 e).1] at this
      rw [map_mul, map_mul, map_inv, w, mul_inv_rev, inv_inv, mul_assoc e⁻¹, mul_assoc e⁻¹, ← mul_assoc (e' * _), ← this]; group)
    rw [this, map_one] at w
    exact inv_mul_eq_one.1 w.symm
end ProPGrothendieck.AbsoluteGenusZero
