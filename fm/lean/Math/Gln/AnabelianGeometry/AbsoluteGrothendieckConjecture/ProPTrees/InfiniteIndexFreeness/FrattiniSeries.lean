import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.FiniteLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem fr_hom_pow {G : Subgroup F} {l : F → ZMod p} (hl : isLocallyConstantHomZMod p G l) {y : F} (hy : y ∈ G)
    (n : ℕ) : l (y ^ n) = n * l y := by
  induction n with
  | zero => simp [homP_map_one p hl]
  | succ n ih =>
    rw [pow_succ, hl.2 _ (G.pow_mem hy n) _ hy, ih]
    push_cast
    ring

def fr_fr (W : Subgroup F) : Subgroup F where
  carrier := {x | x ∈ W ∧ ∀ l, isLocallyConstantHomZMod p W l → l x = 0}
  one_mem' := ⟨W.one_mem, fun l hl => homP_map_one p hl⟩
  mul_mem' := fun {x y} hx hy => ⟨W.mul_mem hx.1 hy.1, fun l hl => by
    rw [hl.2 _ hx.1 _ hy.1, hx.2 l hl, hy.2 l hl, add_zero]⟩
  inv_mem' := fun {x} hx => ⟨W.inv_mem hx.1, fun l hl => by
    rw [homP_map_inv p hl hx.1, hx.2 l hl, neg_zero]⟩

theorem fr_fr_le (W : Subgroup F) : fr_fr p W ≤ W := fun _ hx => hx.1

theorem fr_fr_mem {W : Subgroup F} {x : F} :
    x ∈ fr_fr p W ↔ x ∈ W ∧ ∀ l, isLocallyConstantHomZMod p W l → l x = 0 := Iff.rfl

variable (F) in
def fr_W : ℕ → Subgroup F
  | 0 => ⊤
  | j + 1 => fr_fr p (fr_W j)

theorem fr_W_succ (j : ℕ) : fr_W p F (j + 1) = fr_fr p (fr_W p F j) := rfl

theorem fr_fr_normal [IsTopologicalGroup F] {W : Subgroup F} (hW : W.Normal) :
    (fr_fr p W).Normal := by
  constructor
  intro x hx g
  refine ⟨hW.conj_mem x hx.1 g, fun l hl => ?_⟩
  let l' : F → ZMod p := fun z => l (g * z * g⁻¹)
  have hl' : isLocallyConstantHomZMod p W l' := by
    refine ⟨?_, fun a ha b hb => ?_⟩
    · let m : W → W := fun z => ⟨g * (z : F) * g⁻¹, hW.conj_mem _ z.2 g⟩
      have hm : Continuous m :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      exact hl.1.comp_continuous hm
    · show l (g * (a * b) * g⁻¹) = l (g * a * g⁻¹) + l (g * b * g⁻¹)
      have e : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [e]
      exact hl.2 _ (hW.conj_mem _ ha g) _ (hW.conj_mem _ hb g)
  exact hx.2 l' hl'
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem fr_toZMod_zero {z : ℤ_[p]} (h : ‖z‖ < 1) : PadicInt.toZMod z = 0 := by
  have := AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃.mp_toZMod_eq_of_norm_lt p (x := z) (y := 0) (by simpa using h)
  simpa using this

theorem fr_surf {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (W : Subgroup F) (hW : IsOpen (W : Set F)) : Surf p W :=
  AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ W hW

theorem fr_fr_open {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b) {W : Subgroup F} (hW : IsOpen (W : Set F)) :
    IsOpen (fr_fr p W : Set F) := by
  obtain ⟨K, hK, hKo⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isOpen_subgroup_eq_levelSubgroup p hW (ab_and_fr_of_isOpen p hP hS W hW).1 1
  obtain ⟨g', a', b', hS'⟩ := fr_surf p hP hS W hW
  refine Subgroup.isOpen_mono (fun x hx => ?_) hKo
  have hx' : x ∈ NN p 1 W := by
    have : x ∈ (K : Set F) := hx
    rw [hK] at this
    exact this
  refine ⟨hx'.1, fun l hl => ?_⟩
  obtain ⟨M, hM, hMl⟩ := exists_padicHom_lift_of_homP p hS' hl
  rw [← hMl x hx'.1]
  apply fr_toZMod_zero
  have h1 := hx'.2 M hM
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h2 : (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by
    simp only [Nat.cast_one, zpow_neg, zpow_one]
    exact inv_lt_one_of_one_lt₀ hp1
  exact lt_of_le_of_lt h1 h2

theorem fr_W_on {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b) (j : ℕ) : IsOpen (fr_W p F j : Set F) ∧ (fr_W p F j).Normal := by
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · show IsOpen ((⊤ : Subgroup F) : Set F)
      rw [Subgroup.coe_top]
      exact isOpen_univ
    · show (⊤ : Subgroup F).Normal
      infer_instance
  | succ j ih =>
    rw [fr_W_succ]
    exact ⟨fr_fr_open p hP hS ih.1, fr_fr_normal p ih.2⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
