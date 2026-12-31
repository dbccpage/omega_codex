import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCollisions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
open Filter Topology
namespace ArtinSoluble.L.Crys.Site
open Chars
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {χ χ₀ : S.X}

variable (S) in
def off : Set S.X := {χ | χ ∈ S.clean ∧ ∀ b, Blk.Off (Blk.twist (S.δ b) (onUnits (S.π b.1)) χ)}

theorem gen_subset_off : S.gen ⊆ S.off := fun _ h => ⟨h.1, fun b => CrystallineBlocks.off_gen (h.2 b.1)⟩

theorem eventually_off (h : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀) {P : BallNeighbourhood χ₀} {w : ∀ b : S.β, S.X → S.H b.1 → A}
    (hw : ∀ b, P.Sec (S.Z b) (w b)) : ∀ᶠ χ in P.ballZariskiNhds, (∀ b, red C (w b χ) ≠ 0) → χ ∈ S.off := by
  filter_upwards [LocalHartogs.eventually_coll h P, eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => LocalHartogs.red_eq_zero h (hw (S.v, i))] with χ c z n
  refine ⟨c.1, fun b => by_contra fun o => ?_⟩
  obtain ⟨-, i, s, rfl⟩ := c.2 b o
  exact n _ (z i s o)

theorem hartogs (h : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀) {P : BallNeighbourhood χ₀} {V : Type} [NormedAddCommGroup V] [NormedSpace C V]
    [FiniteDimensional C V] {f : S.X → V} (k : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ S.off →
      ∃ g : S.X → C, Approx P.U g ∧ g χ ≠ 0 ∧ Approx P.U fun ψ => g ψ • f ψ) : P.RegOn S.off f := by
  let _ : NontriviallyNormedField C := .ofNormNeOne (P.rat.imp fun x (e : ‖x‖ = P.r) => ⟨norm_pos_iff.1 (P.pos.trans_eq e.symm), e.trans_ne P.lt.ne⟩)
  have e := Module.finBasis C V
  choose g r a using fun j => LocalHartogs.extend (P := P) (Y := S.off) (f := fun χ => e.repr (f χ) j)
    ((LocalHartogs.eventually_coll h P).mono fun χ c n => (not_forall.1 fun o => n ⟨c.1, o⟩).elim fun b o => (c.2 b o).1)
    (k.mono fun χ k m => (k m).imp fun g a => ⟨a.1, a.2.1, by simpa using (a.2.2.unif.map (e.coord j).toContinuousLinearMap).approx⟩)
  exact ⟨_, .sum .univ fun j _ => (r j).smul (.const (e j)), (eventually_all.2 a).mono fun χ a m => by simp only [← a _ m, e.sum_repr]⟩

theorem Frames.shift_injective (F : S.Frames) (h : χ ∈ S.gen) (b) : Function.Injective ((F.F b.1).shift (S.shift b χ)) :=
  (CrystallineBlocks.shift_bijective F (h.2 b.1).flat).1

theorem Frames.mem_span_h (F : S.Frames) (s b) : ∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∀ w ∈ F.blocks.half s b χ, ∀ x : S.Block b χ,
    (F.F b.1).shift (S.shift b χ) x = S.cls b χ w → x ∈ Submodule.span A ((F.B b.1).h _ '' cmType (S.K b.1) s) :=
  CrystallineBlocks.mem_span_h F s b

variable (S) in
theorem dense_hyp : Blk.Full (fun u => onUnits (S.π u)) ∧ Blk.Distinct C (fun u j => S.δ (u, j)) ∧
    ∀ u, Blk.IsLocal S.E (onUnits (S.π u)) :=
  ⟨CrystallineBlocks.full S, ⟨fun u σ => ⟨S.w u σ (S.eps ^ S.top), fun j => (CrystallineBlocks.like_δ (u, j)).wt σ⟩, fun _ _ _ e => ⟨_, CrystallineBlocks.δ_ne e⟩⟩, CrystallineBlocks.isLocal⟩

end ArtinSoluble.L.Crys.Site
