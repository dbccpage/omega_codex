import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits
import Gln.GaussianModel.FiniteCovers.Entropy.FlagSupport

noncomputable section
namespace FiniteCoverTheory.Entropy.Model
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type}

structure LiesOn (M : Model G Ω) (τ : Aut L) (U : Set Site) : Prop where
  flag {α : Type} (k : Ω → α) : (τ • M.flag k).In (On U ·)
  total (t) : (τ • M.total t).In (On U ·)
  lead (B) [NeZero B] (x) : (τ • M.lead B x).In (On U ·)

theorem exists_apart (M : Model G (Ω × A)) : ∃ (τ : Aut L) (U : Set Site), C (Aut.graph τ) ∧ On G.sites (Aut.graph τ) ∧ U ⊆ G.sites ∧
    (M.restrict .fst).LiesOn τ U ∧ (M.restrict .snd).LiesOn τ (G.sites \ U) := by
  have fresh {A} (M : Model G A) (T) := have := M.finite; have := M.nonempty; exists_fresh G A T
  obtain ⟨S, _, a, -⟩ := fresh (M.restrict .fst) ∅
  obtain ⟨T, _, b, d⟩ := fresh (M.restrict .snd) S
  obtain ⟨P, e, f⟩ := a.exists_prod b d
  obtain ⟨δ, h⟩ := exists_moves M P
  have key {A} {M N : Model G A} {T U} (h : Moves δ M N) (w : N.Within T) (l : G.sitesOf T ⊆ U) : M.LiesOn (G.gate δ) U :=
    ⟨fun k => h.flag k ▸ fun a => On.mono (N.sited_flag w.1 k a) l, fun t => h.total t ▸ fun a => On.mono (N.sited_total w.1 w.2 t a) l,
      fun B _ x => M.smul_lead B x h.get ▸ fun a => On.mono (N.sited_lead B x w.1 a) l⟩
  exact ⟨_, G.sitesOf S, G.const_gate δ, G.on_sites_graph_gate δ, Set.image_subset_range .., key (h.restrict _) (e ▸ a) le_rfl,
    key (h.restrict _) (f ▸ b) (Set.subset_inter (Set.image_subset_range ..) (Offset.apart G d).subset_compl_left)⟩

end FiniteCoverTheory.Entropy.Model
