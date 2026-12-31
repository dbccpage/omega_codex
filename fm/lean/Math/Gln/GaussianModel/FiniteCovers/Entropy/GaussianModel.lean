import Gln.GaussianModel.FiniteCovers.Entropy.FiniteEntropies
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.RiemannRoch.Defs
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives

abbrev Reg := ℕ+ × ℕ

abbrev State := ∀ r : Reg, Fin r.1

structure ActsOn (T : Set Reg) (f : State → State) : Prop where
  writes (s) : ∀ r ∉ T, f s r = s r
  reads {s s' : State} : (∀ r ∈ T, s r = s' r) → ∀ r ∈ T, f s r = f s' r

theorem ActsOn.mono {S T : Set Reg} {f} (h : ActsOn S f) (l : S ⊆ T) : ActsOn T f :=
  ⟨fun s r n => h.writes s r fun m => n (l m), fun e r m => by
    by_cases k : r ∈ S
    · exact h.reads (fun r m => e r (l m)) r k
    · rw [h.writes _ r k, h.writes _ r k, e r m]⟩

theorem ActsOn.comp {T : Set Reg} {f g} (h : ActsOn T f) (k : ActsOn T g) : ActsOn T (f ∘ g) :=
  ⟨fun s r n => (h.writes _ r n).trans (k.writes s r n), fun e => h.reads (k.reads e)⟩

theorem ActsOn.symm {T : Set Reg} {γ : Equiv.Perm State} (h : ActsOn T γ) : ActsOn T γ.symm := by
  classical
  have w (s) : ∀ r ∉ T, γ.symm s r = s r := fun r n => by simpa using (h.writes (γ.symm s) r n).symm
  refine ⟨w, fun {s s'} e r m => ?_⟩
  have : γ (T.piecewise (γ.symm s) s') = s' := funext fun r => by
    by_cases k : r ∈ T
    · rw [h.reads (s' := γ.symm s) (by simp +contextual) r k, γ.apply_symm_apply, e r k]
    · simp [h.writes _ r k, k]
  rw [← this]; simp [m]

def Gates : Subgroup (Equiv.Perm State) where
  carrier := {γ | ∃ T : Finset Reg, ActsOn T γ}
  one_mem' := ⟨∅, by simp, by simp⟩
  mul_mem' := fun ⟨S, h⟩ ⟨T, k⟩ => ⟨S ∪ T, (h.mono (by simp)).comp (k.mono (by simp))⟩
  inv_mem' := fun ⟨S, h⟩ => ⟨S, h.symm⟩

abbrev States (S : Finset Reg) := ∀ r : S, Fin r.1.1

def shows {α : Type*} (S : Finset Reg) (k : States S → α) : Setoid State := .ker fun s => k (S.restrict s)

def hides {α : Type*} (S : Finset Reg) (k : States S → α) : Setoid State := .ker fun s => (k (S.restrict s), fun r : {r // r ∉ S} => s r)

theorem shows_iff {α : Type*} {S : Finset Reg} {k : States S → α} {s s'} : shows S k s s' ↔ k (S.restrict s) = k (S.restrict s') := .rfl

theorem hides_iff {α : Type*} {S : Finset Reg} {k : States S → α} {s s'} :
    hides S k s s' ↔ k (S.restrict s) = k (S.restrict s') ∧ ∀ r ∉ S, s r = s' r :=
  Prod.ext_iff.trans (and_congr_right' (funext_iff.trans Subtype.forall))

variable {L : Lin} [World L]

open ProbabilityTheory in
structure Gauss (C : Constants L) where
  site : Reg × ℕ ↪ Site
  flag : Setoid State → L.SubspaceFlag
  neg : Setoid State → L.SubspaceFlag
  gate : Gates →* Aut L
  const_flag {α : Type} (S) (k : _ → α) : (flag (shows S k)).In (C ·)
  const_neg {α : Type} (S) (k : _ → α) : (neg (hides S k)).In (C ·)
  const_gate (γ) : C (Aut.graph (gate γ))
  on_flag {α : Type} (S) (k : _ → α) : (flag (shows S k)).In (On (site '' (Prod.fst ⁻¹' S)) ·)
  on_neg {α : Type} (S) (k : _ → α) : (neg (hides S k)).In (On (site '' (Prod.fst ⁻¹' S)) ·)
  on_gate {S : Finset Reg} {γ : Gates} : ActsOn S γ.1 → On (site '' (Prod.fst ⁻¹' S)) (Aut.graph (gate γ))
  gate_flag {α : Type} (γ S) (k : _ → α) : gate γ • flag (shows S k) = flag ((shows S k).comap γ.1.symm)
  gate_smul_neg {α : Type} (γ S) (k : _ → α) : gate γ • neg (hides S k) = neg ((hides S k).comap γ.1.symm)
  law_flag {α : Type} (S) (k : _ → α) : (flag (shows S k)).law = gaussianReal 0 (ent k).toNNReal
  law_neg {α : Type} (S) (k : _ → α) : (neg (hides S k)).law = gaussianReal 0 (given id k).toNNReal
  flag_add_neg {α : Type} (S) (k : _ → α) : flag (shows S k) + neg (hides S fun _ => ()) = neg (hides S k)
  joint_neg {α β : Type} (S) {k : _ → α} {k' : _ → β} : k.FactorsThrough k' →
    joint (flag (shows S k)) (neg (hides S k')) = (flag (shows S k)).law.prod (neg (hides S k')).law
  part {α β : Type} (S) (k : _ → α) (k' : _ → β) : ∃ y : L.SubspaceFlag, y.In (C ·) ∧ y.In (On (.range site) ·) ∧
    y.law = gaussianReal 0 (given k k').toNNReal ∧ joint y (flag (shows S k')) = y.law.prod (flag (shows S k')).law ∧
      y + flag (shows S k') = flag (shows S fun x => (k x, k' x)) ∧ d2 y (flag (shows S k)) ≤ √(info k k')

variable {C : Constants L}

def Gauss.sites (G : Gauss C) : Set Site := Set.range G.site

@[ext] structure Model (G : Gauss C) (Ω : Type) where
  lens : Lens State Ω
  finitary : ∃ T : Finset Reg, DependsOn lens.get T ∧ ∀ a, ActsOn T (lens.set a)

namespace Model
variable {G : Gauss C} {Ω A : Type} {α : Type*} (M : Model G Ω)

theorem perm_mem (γ) : M.lens.perm γ ∈ Gates := by
  obtain ⟨T, d, h⟩ := M.finitary
  exact ⟨T, fun s => (h _).writes s, fun {s s'} e => by simpa [d e] using (h (γ (M.lens.get s'))).reads e⟩

def flag (k : Ω → α) : L.SubspaceFlag := G.flag (.ker fun s => k (M.lens.get s))

def total (t : ℝ) : L.SubspaceFlag := if 0 ≤ t then t • M.flag id else (-t) • G.neg (.ker M.lens.rest)

def neg (k : Ω → α) : L.SubspaceFlag := M.flag k + M.total (-1)

def gate : Equiv.Perm Ω →* Aut L := G.gate.comp (M.lens.perm.codRestrict _ M.perm_mem)

def restrict (l : Lens Ω A) : Model G A := ⟨M.lens.trans l, by
  obtain ⟨T, d, h⟩ := M.finitary
  exact ⟨T, fun s s' e => by simp [d e], fun a => ⟨fun s => (h _).writes s, fun {s s'} e => by
    simpa [d e] using (h (l.set a (M.lens.get s'))).reads e⟩⟩⟩

def Parallel (y : L.SubspaceFlag) : Prop := pair y (M.total (-1)) = -pair y (M.total 1)

end Model
end FiniteCoverTheory.Entropy
