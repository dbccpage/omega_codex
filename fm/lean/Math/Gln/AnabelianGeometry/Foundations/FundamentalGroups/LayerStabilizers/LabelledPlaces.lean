import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerStabilizers.ConjugacyClasses

noncomputable section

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

def vf {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (t : Fin (n + s)) : ∀ i, HPlace (k i) (L i) :=
  if h : (t : ℕ) < n then S ⟨t, h⟩ else P ⟨t - n, by omega⟩

theorem vf_eq_or_eq {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (t : Fin (n + s)) :
    (∃ c, vf S P t = S c) ∨ (∃ a, vf S P t = P a) := by
  unfold vf
  split_ifs with h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem labAt_i {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (t : Fin (n + s)) (i : ℕ) :
    FrattiniFrame.labAt (fun c => S c i) (fun a => P a i) t = some (vf S P t i) := by
  unfold FrattiniFrame.labAt vf
  split_ifs with h1 h2 <;> first | rfl | omega

theorem labAt_s {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (t : Fin (n + s)) :
    FrattiniFrame.labAt (fun c => pl (S c)) (fun a => pl (P a)) t = some (pl (vf S P t)) := by
  unfold FrattiniFrame.labAt vf
  split_ifs with h1 h2 <;> first | rfl | omega

theorem labAt_none {K F : Type} [Field K] [Field F] [Algebra K F] {s : ℕ} (S' : Fin n → HPlace K F)
    (P' : Fin s → HPlace K F) (t : ℕ) (ht : ¬ t < n + s) : FrattiniFrame.labAt S' P' t = none := by
  unfold FrattiniFrame.labAt
  split_ifs with h1 h2 <;> first | rfl | omega

end LimitLayerStabilizers
end G
end PadicSections

namespace PadicSections
namespace G
namespace LimitLayerStabilizers

open B LabelledGroupData UltralimitFunctionField

theorem mem_dat_stab (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E]
    {Q : Type} [Group Q] (l m b j : ℕ) {n s : ℕ} (S' : Fin n → HPlace K F)
    (nuS : towerGaloisGroup₂ K F E l (Set.range S') →* Q) (ze' : K) (P' : Fin s → HPlace K F) (t : ℕ)
    (H : Subgroup (FrattiniFrame.dat K F E l m b j S' nuS ze' P').Gp) :
    H ∈ (FrattiniFrame.dat K F E l m b j S' nuS ze' P').stab t ↔
      ∃ V, FrattiniFrame.labAt S' P' t = some V ∧ ∃ W : towerPlace K F E l (FrattiniFrame.labelledPlaces S' P'),
        W.1.comap (algebraMap F _) = V.1 ∧
        H = (twStab W).map (QuotientGroup.mk' (FrattiniFrame.frattiniSeries₂ _ l (max j m))) := Iff.rfl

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

theorem inducedPreservesStabilizersGeneral_of (hC : StClsAll)
    (hT : StTr (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As) :
    InducedPreservesStabilizersGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J nuL hnu s P hP j e he
  have hTr := hT hyp J nuL hnu s P hP j e he
  have hall := Filter.eventually_all.2 fun t : Fin (n + s) => hTr (vf S P t) (vf_eq_or_eq S P t)
  filter_upwards [he.1, hall] with i hb hi
  intro t H
  by_cases ht : t < n + s
  · obtain ⟨Wi, Ws, h1, h2, h3⟩ := hi ⟨t, ht⟩
    rw [mem_dat_stab, mem_dat_stab]
    rw [labAt_i S P ⟨t, ht⟩ i, labAt_s S Sf pl P ⟨t, ht⟩]
    simp only [Option.some.injEq, exists_eq_left']
    refine (cls_iff (hC _ _ _ _ _ _ _) Wi h1 H).trans ((map_cls_iff (e i) hb _ H).trans ?_)
    rw [h3]
    exact (cls_iff (hC _ _ _ _ _ _ _) Ws h2 _).symm
  · rw [mem_dat_stab, mem_dat_stab]
    rw [labAt_none _ _ t ht, labAt_none _ _ t ht]
    simp

end LimitLayerStabilizers
end G
end PadicSections
