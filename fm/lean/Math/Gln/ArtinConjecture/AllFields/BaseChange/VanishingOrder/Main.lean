import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Layers
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LocalLines
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {ψ φ φ₀ : F.G → ℤ_[p]} {n : ℕ}

theorem Lines.hasBoundedZetaOrder_of_lines (h : Lines S ψ φ₀) (hn : 0 < n) : HasBoundedZetaOrder S (ψ + (p : ℤ_[p]) ^ n • φ₀) := Probe.isProbe_add_pow_smul_of_lines h hn

theorem HasBoundedZetaOrder.layer {φ' : F'.G → ℤ_[p]} (h : HasBoundedZetaOrder S φ) (l : IsLayer φ n φ') : HasBoundedZetaOrder (S.above l.le) φ' := Probe.isProbe_above_of_isLayer h l

theorem HasBoundedZetaOrder.l2 (h : HasBoundedZetaOrder S φ) (h1 : ∀ w ∈ S, ¬ Van (bar φ) w) : S.L2 := Probe.l2_of_isProbe_of_not_van h h1

theorem Lines.l2 (h : Lines S ψ φ₀) : S.L2 := Probe.l2_of_lines h fun _ => memAt_J

theorem Lines.l2_layer {ψ' : F'.G → ℤ_[p]} (h : Lines S ψ φ₀) (l : IsLayer ψ n ψ') : (S.above l.le).L2 := Probe.l2_layer h h.l2 l

theorem exists_level_large (S : F.Lev) (hP : ∃ w ∈ E.P, F.IsWitness w) (hP' : ∃ w ∈ E.ConjugatePlaces, F.IsWitness w) : HoldsAtLargerLevel S fun T _ => T.Large :=
  LocalLines.bind (LocalLines.exists_level_full_lines S hP hP') fun _ _ ⟨f, _, _, L⟩ => .of_self ⟨f, L.l2⟩

theorem exists_level_large_and_above_large {ψ : F.G → ZMod p} (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) :
    HoldsAtLargerLevel S fun T _ => T.Large ∧ (T.above h.le).Large :=
  LocalLines.bind (LocalLines.largerLevel_full_and_exists_lines h hψ) fun _ _ ⟨f, f', _, _, L, _, l⟩ => .of_self ⟨⟨f, L.l2⟩, f', L.l2_layer l⟩

end ArtinAllFields.BaseChange₃
