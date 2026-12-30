import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.LabelledConfigurationBounds ArtinGalois.LabelledConfigurationBounds.Dg
variable {m r n : ℕ} (d : Dg m r n)

def gr : SimpleGraph (Fin m) := SimpleGraph.fromRel fun x y => (x, y) ∈ d.Edges₂

theorem mem_comp {a b : Fin m} : b ∈ d.comp a ↔ (gr d).Reachable a b := Iff.rfl

theorem comp_self' (a : Fin m) : a ∈ d.comp a := SimpleGraph.Reachable.refl a

theorem comp_eq' {a b : Fin m} (h : b ∈ d.comp a) : d.comp b = d.comp a := by
  ext c
  exact ⟨fun hc => SimpleGraph.Reachable.trans h hc, fun hc => (SimpleGraph.Reachable.symm h).trans hc⟩

structure Roots (rt : Fin m → Fin m) : Prop where
  mem : ∀ a, rt a ∈ d.comp a
  cst : ∀ a b, b ∈ d.comp a → rt b = rt a

variable {d} {rt : Fin m → Fin m}

def rk (d : Dg m r n) (rt : Fin m → Fin m) (a : Fin m) : ℕ := (gr d).dist (rt a) a

theorem exists_step {G : SimpleGraph (Fin m)} (a c : Fin m) (hne : c ≠ a) (p : G.Walk a c) :
    ∃ b, G.Adj a b ∧ G.Reachable b c ∧ G.dist b c + 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hab p' =>
    rename_i b
    exact ⟨b, hab, p'.reachable, by simpa using SimpleGraph.dist_le p'⟩

theorem exists_par (h : Roots d rt) (a : Fin m) (ha : rt a ≠ a) :
    ∃ b, (gr d).Adj a b ∧ rt b = rt a ∧ rk d rt b < rk d rt a := by
  have hr : (gr d).Reachable a (rt a) := h.mem a
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨b, hab, -, hd⟩ := exists_step a (rt a) ha p
  refine ⟨b, hab, h.cst a b (SimpleGraph.Adj.reachable hab), ?_⟩
  unfold rk
  rw [h.cst a b (SimpleGraph.Adj.reachable hab), SimpleGraph.dist_comm (u := rt a) (v := b),
    SimpleGraph.dist_comm (u := rt a) (v := a)]
  omega

def par (d : Dg m r n) (rt : Fin m → Fin m) (h : Roots d rt) (a : Fin m) : Fin m :=
  if ha : rt a ≠ a then Classical.choose (exists_par h a ha) else a

theorem par_spec (h : Roots d rt) {a : Fin m} (ha : rt a ≠ a) :
    (gr d).Adj a (par d rt h a) ∧ rt (par d rt h a) = rt a ∧ rk d rt (par d rt h a) < rk d rt a := by
  unfold par; rw [dif_pos ha]; exact Classical.choose_spec (exists_par h a ha)

def edge (d : Dg m r n) (rt : Fin m → Fin m) (h : Roots d rt) (a : Fin m) : Fin m × Fin m :=
  if par d rt h a < a then (par d rt h a, a) else (a, par d rt h a)

theorem edge_mem (hv : d.Valid) (h : Roots d rt) {a : Fin m} (ha : rt a ≠ a) :
    edge d rt h a ∈ d.Edges₂ ∧ (edge d rt h a).1 < (edge d rt h a).2 := by
  obtain ⟨hadj, -, -⟩ := par_spec h ha
  have hadj' := hadj
  simp only [gr, SimpleGraph.fromRel_adj] at hadj'
  obtain ⟨hne, hE⟩ := hadj'
  unfold edge
  split_ifs with hlt
  · rcases hE with hE | hE
    · exact absurd (hv.2.2 _ hE) (by simp only; omega)
    · exact ⟨hE, hlt⟩
  · have hlt' : a < par d rt h a := lt_of_le_of_ne (not_lt.1 hlt) hne
    rcases hE with hE | hE
    · exact ⟨hE, hlt'⟩
    · exact absurd (hv.2.2 _ hE) (by simp only; omega)

theorem edge_inj (h : Roots d rt) {a b : Fin m} (ha : rt a ≠ a) (hb : rt b ≠ b)
    (e : edge d rt h a = edge d rt h b) : a = b := by
  obtain ⟨-, -, hra⟩ := par_spec h ha
  obtain ⟨-, -, hrb⟩ := par_spec h hb
  unfold edge at e
  split_ifs at e with h1 h2 h2 <;> simp only [Prod.mk.injEq] at e
  · exact e.2
  · exfalso; rw [e.1] at hra; rw [← e.2] at hrb; omega
  · exfalso; rw [e.2] at hra; rw [← e.1] at hrb; omega
  · exact e.1

end ArtinGaloisProofs.A6Rest
