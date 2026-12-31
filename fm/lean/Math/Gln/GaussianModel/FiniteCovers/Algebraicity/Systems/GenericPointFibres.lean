import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.LatticeValuations
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives

structure Frame (L K : Lin) [World L] [Sited K] where
  act : Aut L → Map (K.Sub Unit) (K.Sub Unit)
  isEmb (τ) : (act τ).IsEmb
  act_one (X) : act 1 X = X
  act_mul (σ τ X) : act (σ * τ) X = act σ (act τ X)
  rk_inf {S} {X Y : K.Sub Unit} : On S X → On Sᶜ Y → rk (X ⊓ Y) = rk X * rk Y
  red : Map (L.Sub Unit) (K.Sub Unit)
  isSpec : red.IsSpec
  act_red (τ X) : act τ (red X) = red (τ • X)
  on_red {S X} : On S X → On S (red X)
  red_inf {X Y} : Neutral X → Neutral Y → red (X ⊓ Y) = red X ⊓ red Y

def Frame.generic (L : Lin) [World L] : Frame L L := ⟨Aut.toMap, isEmb_aut, one_smul _, mul_smul,
  fun a b => by simpa using (On.indep a b disjoint_compl_right).rk_inf, .id, ⟨fun _ => rfl⟩, fun _ _ => rfl, id, fun _ _ => rfl⟩

variable {α β : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {P Q : α → Prop}

structure ClosedLat (P : α → Prop) : Prop extends IsLat P where
  closed : IsClosed {a | P a}

theorem ClosedLat.all {ι : Sort*} {P : ι → α → Prop} (h : ∀ i, ClosedLat (P i)) : ClosedLat fun a => ∀ i, P i a :=
  ⟨⟨fun i => (h i).bot, fun i => (h i).top, fun a b i => (h i).inf (a i) (b i), fun a b i => (h i).sup (a i) (b i)⟩,
    by convert isClosed_iInter fun i => (h i).closed; ext; simp⟩

theorem ClosedLat.and (h : ClosedLat P) (k : ClosedLat Q) : ClosedLat fun a => P a ∧ Q a := ⟨h.1.and k.1, h.2.inter k.2⟩

theorem ClosedLat.comap (h : ClosedLat P) {f : Map β α} (e : f.IsEmb) : ClosedLat fun b => P (f b) :=
  ⟨⟨f.bot ▸ h.bot, f.top ▸ h.top, fun a b => e.inf _ _ ▸ h.inf a b, fun a b => e.sup _ _ ▸ h.sup a b⟩, h.2.preimage f.continuous⟩

theorem ClosedLat.eq {f g : Map α β} (h : f.IsEmb) (k : g.IsEmb) : ClosedLat fun a => f a = g a :=
  ⟨by constructor <;> simp +contextual [h.inf, k.inf, h.sup, k.sup], isClosed_eq f.continuous g.continuous⟩

@[ext] structure ClosedLat.Elem (h : ClosedLat P) where
  val : α
  prop : P val

instance (h : ClosedLat P) : Lattice h.Elem where
  __ := PartialOrder.lift ClosedLat.Elem.val fun _ _ => ClosedLat.Elem.ext
  sup a b := ⟨_, h.sup a.2 b.2⟩
  inf a b := ⟨_, h.inf a.2 b.2⟩
  le_sup_left _ _ := le_sup_left (α := α)
  le_sup_right _ _ := le_sup_right (α := α)
  sup_le _ _ _ := sup_le (α := α)
  inf_le_left _ _ := inf_le_left (α := α)
  inf_le_right _ _ := inf_le_right (α := α)
  le_inf _ _ _ := le_inf (α := α)
instance (h : ClosedLat P) : BoundedOrder h.Elem := { top := ⟨_, h.top⟩, bot := ⟨_, h.bot⟩, le_top _ := le_top (α := α), bot_le _ := bot_le (α := α) }
instance (h : ClosedLat P) : RankLattice h.Elem := ⟨fun a => rk a.1, rk_bot (α := α), fun a b => rk_sup_add_inf a.1 b.1, fun _ _ l => rk_strictMono (α := α) l⟩
instance [CompleteSpace α] (h : ClosedLat P) : CompleteSpace h.Elem := (completeSpace_iff_isComplete_range
  (Isometry.of_dist_eq (f := fun a : h.Elem => a.1) fun _ _ => rfl).isUniformInducing).2 <| by
    convert h.closed.isComplete
    exact Set.ext fun a => ⟨fun ⟨b, e⟩ => e ▸ b.2, fun p => ⟨⟨a, p⟩, rfl⟩⟩
instance [CompleteSpace α] (h : ClosedLat P) : CompleteLattice h.Elem := Flags.completeLattice _

end FiniteCoverTheory.Systems
