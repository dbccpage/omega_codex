import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.GroupsOnLines
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def constGroupFamily {Z : Type} (g : Grp B) : ParametricGroup B Z :=
  ⟨g.2.length, fun _ => g.1, fun a => (g.2.get a).1, fun _ a => (g.2.get a).2⟩

lemma constGroupFamily_ev {Z : Type} (g : Grp B) (z : Z) : (constGroupFamily g : ParametricGroup B Z).ev z = g := by
  simp [constGroupFamily, ParametricGroup.ev]

lemma map_constGroupFamily_ev {Z : Type} (pre : List (Grp B)) (z : Z) :
    (pre.map (constGroupFamily (Z := Z))).map (·.ev z) = pre := by
  simp [List.map_map, Function.comp_def, constGroupFamily_ev]

def AdmissibleFixedGroups (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (x : ℝ) (pre : List (Grp B)) : Prop :=
  (∃ cf₀ rest, pre = ((0 : ℂ), cf₀) :: rest) ∧
  (∀ g ∈ pre, g.2.length ≤ c.R ∧ 0 ≤ g.1.re ∧ ∀ ξ ∈ g.2, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ x) ∧
  ∀ g ∈ pre.tail, 2 * x + W.ι i / 2 ≤ g.1.re

def newG {Z : Type} {m : ℕ} (α : Z → ℂ) (π : Fin m → B.Form) (s : Z → Fin m → ℂ) : ParametricGroup B Z := ⟨m, α, π, s⟩

lemma adm_pre {x : ℝ} {Z : Type} {S : Set Z} {pre : List (Grp B)} (hpre : AdmissibleFixedGroups W c i x pre)
    {u : Z → ℂ} (hu : ∀ z ∈ S, 0 ≤ (u z).re ∧ x ≤ (u z).re + 2 * W.ι i)
    {m : ℕ} {α : Z → ℂ} {π : Fin m → B.Form} {s : Z → Fin m → ℂ}
    (hπ : ∀ a, W.Pool c i (π a)) (hm : m ≤ c.R) (hx0 : 0 ≤ x) (hι : 0 ≤ W.ι i)
    (hα : ∀ z ∈ S, 2 * x + W.ι i / 2 ≤ (α z).re) (hs : ∀ z ∈ S, ∀ a, |(s z a).re| ≤ x) :
    IsAdmissibleParametricConfiguration W c i x S u (pre.map constGroupFamily ++ [newG α π s]) := by
  obtain ⟨⟨cf₀, rest, rfl⟩, h2, h3⟩ := hpre
  refine ⟨hu, ⟨constGroupFamily ((0 : ℂ), cf₀), rest.map constGroupFamily ++ [newG α π s], by simp, fun z _ => rfl⟩, ?_, ?_⟩
  · intro G hG
    rcases List.mem_append.1 hG with hG | hG
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hG
      obtain ⟨hl, h0, hp⟩ := h2 g hg
      refine ⟨fun a => (hp _ (List.get_mem _ _)).1, hl, fun z _ => ⟨h0, fun a => (hp _ (List.get_mem _ _)).2⟩⟩
    · simp only [List.mem_singleton] at hG; subst hG
      exact ⟨hπ, hm, fun z hz => ⟨by have := hα z hz; simp only [newG] at this ⊢; linarith, hs z hz⟩⟩
  · intro G hG
    simp only [List.map_cons, List.cons_append, List.tail_cons] at hG
    rcases List.mem_append.1 hG with hG | hG
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hG
      exact fun z _ => h3 g (by simpa using hg)
    · simp only [List.mem_singleton] at hG; subst hG
      exact hα

lemma pre_ev {Z : Type} (pre : List (Grp B)) {m : ℕ} (α : Z → ℂ) (π : Fin m → B.Form) (s : Z → Fin m → ℂ)
    (z : Z) (gs : List (Grp B)) :
    (pre.map constGroupFamily ++ [newG α π s]).map (fun G : ParametricGroup B Z => G.ev z) ++ gs =
      pre ++ ((α z, List.ofFn fun a => (π a, s z a)) :: gs) := by
  rw [List.map_append, map_constGroupFamily_ev, List.append_assoc]; rfl

end ArtinGaloisProofs.A6High
