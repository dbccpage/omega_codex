import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.DiscreteModules
noncomputable section
namespace ArtinSoluble.R
open DiscreteCohomology
variable {p : ℕ} [Fact p.Prime] {A M : Type} [Ring A] [AddCommGroup M] [Module A M]

def Z1p {K : Subgroup (𝔾 p)} (ρ : Representation A K M) (H : Subgroup (𝔾 p)) : Submodule A (K → M) where
  carrier := {h | h ∈ Z1 ρ H ∧ ∀ w ∉ pPlaces p, ∀ g : K, (g : 𝔾 p) ∈ w.I → (g : 𝔾 p) ∈ H → h g = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun w hw g hg h => by simp [a.2 w hw g hg h, b.2 w hw g hg h]⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, fun w hw g hg h => by simp [a.2 w hw g hg h]⟩

theorem Z1p_anti {K H H' : Subgroup (𝔾 p)} {ρ : Representation A K M} (l : H' ≤ H) : Z1p ρ H ≤ Z1p ρ H' :=
  fun _ h => ⟨Z1_anti l h.1, fun w hw g hg e => h.2 w hw g hg (l e)⟩

namespace Setting

structure Tower (D : Setting p) where
  n : ℕ
  Φ : Set (Place p)
  primeSet : IsPrimeSet D.K Φ
  cStable : D.CStable Φ
  tame : ∀ w ∈ Φ, w ∉ pPlaces p
  not_mem_R : ∀ w ∈ Φ, w ∉ D.R

def fullTower (D : Setting p) (n : ℕ) : D.Tower :=
  ⟨n, ∅, ⟨fun _ _ _ h => h, by simp⟩, fun _ h => h, fun _ h => h.elim, fun _ h => h.elim⟩

namespace Tower
variable {D : Setting p} (T : D.Tower)

structure Bot (B : D.Layer) : Prop where
  bottom : B.IsBottom T.n
  unram : ∀ w ∈ T.Φ, w.Unram D.K B.U

structure Over (B L : D.Layer) : Prop where
  bot : T.Bot B
  le : L ≤ B
  unram : UnramOutside B.U L.U (pPlaces p)

def Mem (L : D.Layer) : Prop := ∃ B, T.Over B L

structure Ext (Z : Set (Place p)) (B B' : D.Layer) : Prop where
  bot : T.Bot B'
  le : B' ≤ B
  split : ∀ v ∈ Z, v.Split B.U B'.U

structure New (L : D.Layer) (w : Place p) : Prop where
  good : D.Good w
  moving : w.IsMoving
  not_mem : w ∉ T.Φ
  unram : w.I ≤ L.U

def ker : Subgroup (𝔾 p) := ⨅ (L) (_ : T.Mem L), L.U.toSubgroup
def H : Subgroup (𝔾 p) := ⨅ (B) (_ : T.Bot B), B.U.toSubgroup
def H1 : Subgroup (𝔾 p) := T.H ⊓ D.K1

structure IsModule (ρ : Representation A D.GK M) : Prop where
  torsion : ∀ m : M, ∃ k : ℕ, p ^ k • m = 0
  fixed : ∀ m, ∃ L, T.Mem L ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ L.U → ρ g m = m

variable {T} {B B' B'' L : D.Layer} {Z Z' : Set (Place p)} {g : 𝔾 p}

theorem mem_ker : g ∈ T.ker ↔ ∀ L, T.Mem L → g ∈ L.U := by simp [ker]
theorem mem_H : g ∈ T.H ↔ ∀ B, T.Bot B → g ∈ B.U := by simp [H]
theorem Over.hasBottom (h : T.Over B L) : L.HasBottom T.n B := ⟨h.bot.bottom, h.le, h.unram⟩
theorem Over.mem (h : T.Over B L) : T.Mem L := ⟨B, h⟩
theorem Bot.over (h : T.Bot B) : T.Over B B := ⟨h, le_rfl, fun _ _ => inf_le_right⟩

theorem mem_iff : T.Mem L ↔ L.Admissible T.n ∧ ∀ w ∈ T.Φ, w.Unram D.K L.U :=
  ⟨fun ⟨B, h⟩ => ⟨⟨B, h.hasBottom⟩, fun w hw _ hg => h.unram w (T.tame w hw) ⟨hg.1, h.bot.unram w hw hg⟩⟩,
    fun ⟨⟨B, h⟩, hu⟩ => ⟨B, ⟨h.bottom, fun w hw _ hg => h.le (hu w hw hg)⟩, h.le, h.unram⟩⟩

theorem Bot.inf_isAnticyclotomic (h : T.Bot B) (h' : B'.IsAnticyclotomic₂) (hu : ∀ w ∈ T.Φ, w.Unram D.K B'.U) : T.Bot (B ⊓ B') :=
  ⟨⟨⟨fun g hg x hx => ⟨h.bottom.isAnticyclotomic.abelian g hg x hx, h'.abelian g hg x hx⟩,
    fun g hg => ⟨h.bottom.isAnticyclotomic.inverts g hg, h'.inverts g hg⟩⟩,
    fun w hw => (h.bottom.clean w hw).trans (Subgroup.relIndex_dvd_of_le_left _ fun _ hx => hx.1)⟩,
    fun w hw _ hg => ⟨h.unram w hw hg, hu w hw hg⟩⟩

theorem Bot.inf (h : T.Bot B) (h' : T.Bot B') : T.Bot (B ⊓ B') := h.inf_isAnticyclotomic h'.bottom.isAnticyclotomic h'.unram

theorem Over.inf {L' : D.Layer} (h : T.Over B L) (h' : T.Over B' L') : T.Over (B ⊓ B') (L ⊓ L') :=
  ⟨h.bot.inf h'.bot, inf_le_inf h.le h'.le,
    fun w hw _ hg => ⟨h.unram w hw ⟨hg.1, hg.2.1⟩, h'.unram w hw ⟨hg.1, hg.2.2⟩⟩⟩

theorem Over.mono (h : T.Over B L) (h' : T.Bot B') (l : B' ≤ B) : T.Over B' (L ⊓ B') := by
  simpa [l] using h.inf h'.over

theorem Mem.inf {L' : D.Layer} : T.Mem L → T.Mem L' → T.Mem (L ⊓ L') := fun ⟨_, h⟩ ⟨_, h'⟩ => (h.inf h').mem

theorem Bot.over_K1 (h : T.Bot B) : T.Over B (B ⊓ D.layerK1) :=
  ⟨h, inf_le_left, fun w _ _ hg => ⟨hg.2, D.K1_unram w ⟨hg.1, D.K_le_F (B.le_K hg.2)⟩⟩⟩

theorem Bot.ext_self (h : T.Bot B) : T.Ext Z B B := ⟨h, le_rfl, fun _ _ => inf_le_right⟩
theorem Ext.trans (h : T.Ext Z B B') (h' : T.Ext Z B' B'') : T.Ext Z B B'' :=
  ⟨h'.bot, h'.le.trans h.le, fun v hv _ hg => h'.split v hv ⟨hg.1, h.split v hv hg⟩⟩
theorem Ext.inf (h : T.Ext Z B B') (h' : T.Ext Z B B'') : T.Ext Z B (B' ⊓ B'') :=
  ⟨h.bot.inf h'.bot, inf_le_left.trans h.le, fun v hv _ hg => ⟨h.split v hv hg, h'.split v hv hg⟩⟩
theorem Ext.anti (h : T.Ext Z B B') (l : Z' ⊆ Z) : T.Ext Z' B B' := ⟨h.bot, h.le, fun v hv => h.split v (l hv)⟩
theorem Ext.D_eq (h : T.Ext Z B B') {v : Place p} (hv : v ∈ Z) : v.D ⊓ B'.U = v.D ⊓ B.U :=
  le_antisymm (fun _ hg => ⟨hg.1, h.le hg.2⟩) fun _ hg => ⟨hg.1, h.split v hv hg⟩

end Tower
end Setting
end ArtinSoluble.R
