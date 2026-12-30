import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction

namespace FiniteCoverTheory.Shadows.Probe
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {Ω : SubField L} {P : Probe L Z} {F : L.Sheaf ι}

def Presents (P : Probe L Z) (Ω : SubField L) (F : L.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (V : κ → L.Div) (X : L.Sub κ) (f : Mat κ ι), (∀ k, P.IsDiv (V k)) ∧ Ω X ∧ Bdl X ∧ (sheaf X ⊓ ideals V).map f = F

theorem presents_sheaf {X : L.Sub ι} (o : Ω X) (x : Bdl X) : P.Presents Ω (sheaf X) :=
  ⟨ι, ‹_›, fun _ => 0, X, 1, fun _ => by simpa using P.isDiv_self.smul le_rfl, o, x, by simp [ideal_zero]⟩

theorem Presents.fibre {G : L.Sheaf κ} (g : Mat ι κ) : P.Presents Ω F → P.Presents Ω G → P.Presents Ω (F ⊓ G.comap g) := by
  rintro ⟨_, _, V, X, f, v, o, x, rfl⟩ ⟨_, _, V', X', f', v', o', x', rfl⟩
  refine ⟨_, inferInstance, Sum.elim V V', X.prod X' ⊓ Lin.Sub.ker (g.comp (f.comp .fst) - f'.comp .snd), f.comp .fst, Sum.forall.2 ⟨v, v'⟩,
    Ω.toClass.inf (Ω.toClass.prod o o') (Ω.toClass.comap Ω.toClass.bot), by in_class, ?_⟩
  rw [sheaf_inf (by in_class) (by in_class), sheaf_prod x x', sheaf_ker, ideals_elim]
  ext y
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨z, ⟨⟨a, e⟩, b⟩, k⟩ => ⟨⟨_, ⟨a.1, b.1⟩, k⟩, _, ⟨a.2, b.2⟩, k ▸ e.symm⟩,
    fun ⟨⟨z, a, k⟩, z', b, e⟩ => ⟨Sum.elim z z', ⟨⟨⟨a.1, b.1⟩, (congrArg _ k).trans e.symm⟩, a.2, b.2⟩, k⟩⟩

theorem sheaves_iff : P.sheaves Ω F ↔ P.Presents Ω F := by
  refine ⟨fun h => ?_, fun ⟨_, _, V, X, f, v, o, _, e⟩ =>
    e ▸ Class.map _ (Class.inf _ (P.sheaves_sheaf o) (Class.inter _ fun k => Class.comap _ (v k).sheaves))⟩
  have top {ι : Type} [Finite ι] : P.Presents Ω (⊤ : L.Sheaf ι) := sheaf_top (L := L) (ι := ι) ▸ presents_sheaf Ω.toClass.top Bdl.top
  let Q : Class (Core.lin L) :=
    { Mem := P.Presents Ω, top
      inf := fun a b => by simpa using a.fibre 1 b
      map := fun {_ _ _ _ g _} ⟨κ, _, V, X, f, v, o, x, e⟩ => ⟨κ, ‹_›, V, X, g.comp f, v, o, x, by rw [← e, Lin.Sub.map_map]⟩
      comap := fun {_ _ _ _ g _} a => by simpa using top.fibre g a }
  refine (sInf_le ⟨fun _ _ X o => ?_, fun V v => ?_⟩ : P.sheaves Ω ≤ Q) h
  · by_cases x : Bdl X
    · exact presents_sheaf o x
    · rw [sheaf_of_not_isBundle x, ← sheaf_bot]; exact presents_sheaf Ω.toClass.bot Bdl.bot
  · exact ⟨Unit, inferInstance, fun _ => V, ⊤, 1, fun _ => v, Ω.toClass.top, Bdl.top, by simp⟩

theorem sheaves_move (h : P.sheaves Ω F) (g) : P.sheaves Ω (move g F) := by
  obtain ⟨κ, _, V, X, f, v, o, x, rfl⟩ := sheaves_iff.1 h
  exact sheaves_iff.2 ⟨κ, ‹_›, V, perm g X, f, v, Ω.perm_mem g o, Invariant.bdl_perm g x, by rw [Hom.map_map, Hom.map_inf, move_sheaf, move_ideals]⟩

theorem sheaves_smul {V} (h : P.sheaves Ω F) (k : P.IsDiv V) : P.sheaves Ω (ideal V • F) := by
  obtain ⟨κ, _, U, X, f, u, o, x, rfl⟩ := sheaves_iff.1 h
  refine sheaves_iff.2 ⟨κ, ‹_›, fun i => V + U i, X, f, fun i => k.add (u i), o, x, ?_⟩
  rw [smul_map _ (by apart), inf_comm _ (ideals U), smul_inf_sheaf (by apart) (by apart), ideal_smul_ideals k.nonneg fun i => (u i).nonneg, inf_comm]

end FiniteCoverTheory.Shadows.Probe
