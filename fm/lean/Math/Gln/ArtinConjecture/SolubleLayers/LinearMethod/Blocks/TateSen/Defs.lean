import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusMaps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.BanachModules
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Fintype n] [DecidableEq n]

variable (p R) in
theorem isTate [h : Coef p R] : IsTate R := ⟨h.tate.imp fun t k => ⟨k.1, by simpa [← k.2] using h.norm_le 1⟩⟩

def D (J : Ivl) (ρ : ContinuousWeilRep K R n) : Submodule R (n → Ann p R J) where
  carrier := {x | ∀ g : inertia K, cyc g.1 = 1 → twI J ρ g x = x}
  zero_mem' _ _ := map_zero _
  add_mem' a b g h := by rw [map_add, a g h, b g h]
  smul_mem' _ _ a g h := by rw [map_smul, a g h]

theorem isClosed_D (J : Ivl) (ρ : ContinuousWeilRep K R n) : IsClosed (D J ρ : Set (n → Ann p R J)) := by
  change IsClosed {x | ∀ g : inertia K, cyc g.1 = 1 → twI J ρ g x = x}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (twI J ρ g).2 continuous_id

instance (J : Ivl) (ρ : ContinuousWeilRep K R n) : CompleteSpace (D J ρ) := (isClosed_D J ρ).completeSpace_coe

instance instIsBoundedSMulSubtypeMemSubmodule {V : Type} [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V] (S : Submodule R V) : IsBoundedSMul R S :=
  .of_norm_smul_le fun a x => norm_smul_le a x.1

structure Inner (I J : Ivl) : Prop where
  fst : J.fst < I.fst
  snd : I.snd < J.snd

theorem Inner.le {I J : Ivl} (h : Inner I J) : I ≤ J := ⟨h.1.le, h.2.le⟩

end ArtinSoluble.L.Blk.Tate
