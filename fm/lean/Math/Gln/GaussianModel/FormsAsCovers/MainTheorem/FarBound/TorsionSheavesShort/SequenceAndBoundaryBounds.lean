import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.MiddleLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.PartsToScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.InscribedPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

namespace FormsAsCovers.Summit.Far.Short
open Main Fibres Joint

variable (G : Given)

theorem sequences : OnFour G fun _ _ _ _ _ _ w mid => HasParts w mid := by
  filter_upwards [onShort_isSound G, eventuallyOnAllWings_isSound (G := G), tilts G, inscribed G] with C short long h one _
  have key {P : Type} [Grand.Limit.Divisors P] {d} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {mid} :
    IsTilted w mid → IsSound w → IsMiddle w mid → (∀ q, mid (mid q) = mid q) → X.NearlyContainsPolytopes → HasParts w mid := by
    rintro ⟨h, card⟩ a b c e; exact h.hasParts a b c e card
  have two : C.square.NearlyContainsPolytopes := C.atlases.above.over.inscribes one rfl
  exact ⟨fun a => ⟨key (h.1 a).1 (short.1 a) (isMiddle_shortWing C a) (fun _ => rfl) one.line, key (h.1 a).2 (long.1 a) (isMiddle_level_level C a) (fun _ => rfl) one.line.line⟩,
    fun a => ⟨key (h.2 a).1 (short.2 a) (isMiddle_shortWings C a) (fun _ => rfl) two.line.line.line, key (h.2 a).2 (long.2 a) (isMiddle_wings C a) (fun _ => rfl) two.line.line.line.line⟩⟩

theorem points : OnFour G fun _ _ _ _ _ _ w mid => IsSound w ∧ IsMiddle w mid ∧ HasPoints w mid := by
  filter_upwards [onShort_isSound G, eventuallyOnAllWings_isSound (G := G), sequences G] with C short long h _
  have key {P : Type} [Grand.Limit.Divisors P] {d} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {mid} (h : HasParts w mid) (x) (y : IsWhole w mid) :
    IsSound w ∧ IsMiddle w mid ∧ HasPoints w mid := ⟨x, y.toIsMiddle, h.hasPoints x y⟩
  exact ⟨fun a => ⟨key (h.1 a).1 (short.1 a) (isWhole_shortWing C a), key (h.1 a).2 (long.1 a) (isWhole_level_level C a)⟩,
    fun a => ⟨key (h.2 a).1 (short.2 a) (isWhole_shortWings C a), key (h.2 a).2 (long.2 a) (isWhole_wings C a)⟩⟩

variable {G} in
theorem omits_shortWing_fst (C : Choices G) [C.HasGrids] (a) : Omits (C.oneFactorWithLines a) (C.shortWing a) Prod.fst :=
  ⟨.toLine _, rfl, rfl, rfl, fun q => by simp [pencils, Fin.sum_univ_succ]⟩

variable {G} in
theorem omits_wings (C : Choices G) [C.HasGrids] (a) : Omits (C.wings a) (C.shortWings a) (Prod.map (Prod.map Prod.fst id) id) :=
  ⟨(Lifting.toLine C.square.line).line.line, rfl, rfl, rfl, fun q => by simp [pencils, Fin.sum_univ_succ]⟩

theorem hasTorsion : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasTorsion w := (points G).mono fun C h _ =>
  ⟨fun a => let ⟨x, y⟩ := h.1 a; (omits_shortWing_fst C a).hasTorsion y.1 x.1 y.2.1 x.2.1 (funext fun _ => by simp [majorant_line]) y.2.2 x.2.2,
    fun a => let ⟨x, y⟩ := h.2 a; (omits_wings C a).hasTorsion y.1 x.1 y.2.1 x.2.1 (funext fun _ => by simp [majorant_line]) y.2.2 x.2.2⟩

theorem torsion : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasTorsionBound w := (hasTorsion G).mono fun _ h _ => ⟨(h.1 · |>.bound), (h.2 · |>.bound)⟩

theorem five : EventuallyOnAllWings G fun _ _ _ _ _ _ w => HasFive w := (hasTorsion G).mp eventuallyOnAllWings_hasFive

end FormsAsCovers.Summit.Far.Short
