import Gln.GaussianModel.Cohomology.Motive.FieldExtension
import Gln.GaussianModel.Cohomology.Classes.BaseChange.GroundRing
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k K R S : Type} [Field k] [Field K] [OpField R] [Algebra k R] [OpField S] [Algebra K S] {W X Y Z : Variety k} {W' X' Y' Z' : Variety K}
  {σ : k →+* K} {w : Map W' W} {f : Map X' X} {g : Map Y' Y} {h : Map Z' Z} (hw : w.Ground σ) (hf : f.Ground σ) (hg : g.Ground σ) (hh : h.Ground σ)
  {e : R →ₒ S} (s : ∀ a, e (algebraMap k R a) = algebraMap K S (σ a))

theorem Motive.square_comp {p : Map Y X} {p' : Map Y' X'} {q : Map Z Y} {q' : Map Z' Y'} (a : p.comp g = f.comp p') (b : q.comp h = g.comp q') :
    (p.comp q).comp h = f.comp (p'.comp q') := (congrArg p.comp b).trans (congrArg (Map.comp · q') a)

theorem Motive.square_pair {p : Map W X} {p' : Map W' X'} {q : Map W Y} {q' : Map W' Y'} [p.Linear] [p'.Linear] [q.Linear] [q'.Linear]
    (a : p.comp w = f.comp p') (b : q.comp w = g.comp q') : (p.pair q).comp w = (hf.prodMap hg).comp (p'.pair q') := by
  refine Map.prod_ext ?_ ?_
  · change ((X.fst Y).comp (p.pair q)).comp w = ((X.fst Y).comp (hf.prodMap hg)).comp (p'.pair q')
    rw [Map.fst_pair, a, hf.fst_prodMap]; exact congrArg f.comp (Map.fst_pair p' q').symm
  · change ((X.snd Y).comp (p.pair q)).comp w = ((X.snd Y).comp (hf.prodMap hg)).comp (p'.pair q')
    rw [Map.snd_pair, b, hf.snd_prodMap]; exact congrArg g.comp (Map.snd_pair p' q').symm

open Motive
variable [W.Projective] [W.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth]
  [W'.Projective] [W'.IsSmooth] [X'.Projective] [X'.IsSmooth] [Y'.Projective] [Y'.IsSmooth] [Z'.Projective] [Z'.IsSmooth]
  (φ : CorrespondenceSpace X Y R) (x x' : ClassSpace X R)
include hf s

namespace CorrespondenceSpace

theorem change_dot : change f e.toRingHom x ⬝ change f e.toRingHom x' = x ⬝ x' := by
  rw [dot_def, ← change_mul (hf.changes _ s), chi_change (hf.changes _ s), dot_def]

theorem change_logLine (a : X.G) : change f e.toRingHom (logLine a) = logLine (f.deg a) := by
  rw [logLine, comm_chern _ (change_twist (hf.changes _ s) a), change_one (hf.changes _ s), logLine]

include hw hg in
theorem change_pull_mul {p : Map W X} {p' : Map W' X'} {q : Map W Y} {q' : Map W' Y'} [p.Linear] [p'.Linear] [q.Linear] [q'.Linear]
    (a : p.comp w = f.comp p') (b : q.comp w = g.comp q') (x y) :
    change w e.toRingHom (pull p x * pull q y) = pull p' (change f e.toRingHom x) * pull q' (change g e.toRingHom y) := by
  rw [change_mul (hw.changes _ s), change_pull (hf.changes _ s) (hw.changes _ s) _ _ a, change_pull (hg.changes _ s) (hw.changes _ s) _ _ b]

theorem change_app : change g e.toRingHom (app φ x) = app (change (hf.prodMap hg) e.toRingHom φ) (change f e.toRingHom x) := by
  have c := (hf.prod hg).changes e.toRingHom s
  rw [app_def, app_def, change_push (hg.changes _ s) c _ _ (hf.snd_prodMap hg), change_mul c,
    change_pull (hf.changes _ s) c _ _ (hf.fst_prodMap hg)]

theorem change_comp (ψ : CorrespondenceSpace Y Z R) :
    change (hf.prodMap hh) e.toRingHom (ψ ⊚ φ) = change (hg.prodMap hh) e.toRingHom ψ ⊚ change (hf.prodMap hg) e.toRingHom φ := by
  have p := hf.prod hh
  rw [comp_def, comp_def, change_push (p.changes _ s) ((p.prod hg).changes _ s) _ _ (p.fst_prodMap hg),
    change_pull_mul (p.prod hg) (hg.prod hh) (hf.prod hg) s (square_pair hg hh (p.snd_prodMap hg) (square_comp (hf.snd_prodMap hh) (p.fst_prodMap hg)))
      (square_pair hf hg (square_comp (hf.fst_prodMap hh) (p.fst_prodMap hg)) (p.snd_prodMap hg))]

theorem change_transpose : change (hg.prodMap hf) e.toRingHom φᵀ = (change (hf.prodMap hg) e.toRingHom φ)ᵀ := by
  rw [transpose_def, transpose_def, change_pull ((hf.prod hg).changes _ s) ((hg.prod hf).changes _ s) _ _
    (square_pair hf hg (hg.snd_prodMap hf) (hg.fst_prodMap hf))]

theorem trace_change (φ : CorrespondenceSpace X X R) : trace (change (hf.prodMap hf) e.toRingHom φ) = trace φ := by
  rw [trace_def, trace_def, ← change_pull ((hf.prod hf).changes _ s) (hf.changes _ s) ((Map.id X).pair (.id X)) _ (square_pair hf hf rfl rfl),
    chi_change (hf.changes _ s)]

theorem change_mult : change (hf.prodMap hf) e.toRingHom (mult x) = mult (change f e.toRingHom x) := by
  rw [mult_def, mult_def]; exact change_push ((hf.prod hf).changes _ s) (hf.changes _ s) _ _ (square_pair hf hf rfl rfl) x

theorem change_Δ : change (hf.prodMap hf) e.toRingHom (Δ X) = Δ X' := by rw [Δ, change_mult hf s, change_one (hf.changes _ s), Δ]

theorem change_graph (p : Map X Y) (p' : Map X' Y') [p.Linear] [p'.Linear] (a : p.comp f = g.comp p') :
    change (hf.prodMap hg) e.toRingHom (graph p) = graph p' := by
  rw [graph, change_push ((hf.prod hg).changes _ s) (hf.changes _ s) _ ((Map.id X').pair p') (square_pair hf hg rfl a), change_one (hf.changes _ s), graph]

end CorrespondenceSpace

protected theorem IsProj.change {p : CorrespondenceSpace X X R} (P : IsProj p) : IsProj (change (hf.prodMap hf) e.toRingHom p) :=
  ⟨by rw [← change_comp hf hf hf s, P.idem], by rw [← change_transpose hf hf s, P.symm]⟩

end GaussianCohomology
