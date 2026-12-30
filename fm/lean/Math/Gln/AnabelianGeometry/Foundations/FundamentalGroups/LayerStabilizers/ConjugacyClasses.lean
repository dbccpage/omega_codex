import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralLayerStatement

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

def conjSubgroup {G : Type} [Group G] (x : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj x).toMonoidHom

theorem conjSubgroup_conjSubgroup {G : Type} [Group G] (x y : G) (K : Subgroup G) :
    conjSubgroup x (conjSubgroup y K) = conjSubgroup (x * y) K := by
  unfold conjSubgroup
  rw [Subgroup.map_map]
  congr 1
  ext z
  simp [mul_assoc]

theorem conjSubgroup_one {G : Type} [Group G] (K : Subgroup G) : conjSubgroup 1 K = K := by
  unfold conjSubgroup
  ext z
  simp

theorem map_conjSubgroup {G G' : Type} [Group G] [Group G'] (f : G →* G') (x : G) (K : Subgroup G) :
    (conjSubgroup x K).map f = conjSubgroup (f x) (K.map f) := by
  unfold conjSubgroup
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext z
  simp [map_mul, map_inv]

def StCls (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l N : ℕ)
    (S : Set (HPlace K F)) (V : HPlace K F) : Prop :=
  ∃ W0 : towerPlace K F E l S, W0.1.comap (algebraMap F _) = V.1 ∧
    ∀ H : Subgroup (towerGaloisGroup₂ K F E l S ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N),
      (∃ W : towerPlace K F E l S, W.1.comap (algebraMap F _) = V.1 ∧
        H = (twStab W).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N))) ↔
      ∃ x, H = conjSubgroup x ((twStab W0).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N)))

def StClsAll : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l N : ℕ)
    (S : Set (HPlace K F)) (V : HPlace K F), StCls K F E l N S V

end LimitLayerStabilizers
end G
end PadicSections

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def StTr : Prop :=
  ForallLayerHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As fun J nuL _ P j =>
    ∀ e, IsInducedLayerMap (m := m) (b := b) S nu ze Sf pl As J nuL P j e →
      ∀ Vf : ∀ i, HPlace (k i) (L i), ((∃ c, Vf = S c) ∨ (∃ a, Vf = P a)) →
      ∀ᶠ i in (U : Filter ℕ),
        ∃ (Wi : towerPlace (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)))
          (Ws : towerPlace (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))),
          Wi.1.comap (algebraMap (L i) _) = (Vf i).1 ∧ Ws.1.comap (algebraMap Sf _) = (pl Vf).1 ∧
          ((twStab Wi).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ _ l (max j m)))).map (e i) =
            (twStab Ws).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ _ l (max j m)))

end LimitLayerStabilizers
end G
end PadicSections

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

theorem cls_iff {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l N : ℕ}
    {S : Set (HPlace K F)} {V : HPlace K F} (hC : StCls K F E l N S V) (W1 : towerPlace K F E l S)
    (hW1 : W1.1.comap (algebraMap F _) = V.1)
    (H : Subgroup (towerGaloisGroup₂ K F E l S ⧸ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N)) :
    (∃ W : towerPlace K F E l S, W.1.comap (algebraMap F _) = V.1 ∧
        H = (twStab W).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N))) ↔
      ∃ x, H = conjSubgroup x ((twStab W1).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l N))) := by
  obtain ⟨W0, _, h0⟩ := hC
  obtain ⟨x1, hx1⟩ := (h0 _).1 ⟨W1, hW1, rfl⟩
  rw [h0]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x * x1⁻¹, ?_⟩
    rw [hx1, conjSubgroup_conjSubgroup, inv_mul_cancel_right]
  · rintro ⟨x, rfl⟩
    exact ⟨x * x1, by rw [hx1, conjSubgroup_conjSubgroup]⟩

theorem map_cls_iff {G G' : Type} [Group G] [Group G'] (f : G →* G') (hf : Function.Bijective f)
    (K : Subgroup G) (H : Subgroup G) :
    (∃ x, H = conjSubgroup x K) ↔ ∃ y, H.map f = conjSubgroup y (K.map f) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, map_conjSubgroup f x K⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf.2 y
    refine ⟨x, Subgroup.map_injective hf.1 ?_⟩
    rw [hy, map_conjSubgroup]

end LimitLayerStabilizers
end G
end PadicSections
