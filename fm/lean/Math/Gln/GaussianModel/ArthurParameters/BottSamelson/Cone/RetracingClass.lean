import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.MiddleChamberDetector
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.PartialFrobenius
import Gln.GaussianModel.ArthurParameters.BottSamelson.CoordinateSubspaceClasses
import Gln.GaussianModel.ArthurParameters.Trace.SplicedGallery
import Gln.GaussianModel.ArthurParameters.Trace.Limit.DegreeAsTrace

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} {G : Chevalley C n}
open Word RamanujanBound Variety Chow Trace Satake
variable {k : Type} [Field k] [IsAlgClosed k] {D : List C.Node}

theorem dim_of_injOn {X Y : Variety k} [X.Projective] [Y.Projective] {f : Y.Point → X.Point} (m : IsMap .univ f) (inj : Set.InjOn f {y | IsMax y}) (y) : (f y).dim = y.dim := by
  have : Nonempty Y.Point := ⟨y⟩
  obtain ⟨g, n, -, e⟩ := m.exists_inverse isClosed_univ (inj.mono fun _ => And.right) (isUpperSet_Ici (f y))
    fun x l c => (m.exists_closed trivial l c).imp fun _ h => ⟨trivial, h.2.2⟩
  have up := m.mono (isUpperSet_Ici y) (Set.subset_univ _)
  have : g (f y) = y := (n.comp up fun _ => m.le trivial).eqOn (isMap_id (isUpperSet_Ici y))
    (fun x l c => inj (n.isMax (m.le trivial l) (m.isMax trivial c)) c (e (m.le trivial l))) (le_refl y)
  exact (m.dim_le trivial).antisymm ((congrArg Point.dim this).ge.trans (n.dim_le (le_refl (f y))))

theorem class_retracing {z : (G.B (D ++ D.reverse) k).Point} (h : ∀ m, z ≤ pt G _ m ↔ G.Retraces (D ++ D.reverse) m) :
    z.dim = D.length ∧ ∃ c : ℂ, c ≠ 0 ∧ HasClass (.single z c) (Satake.correspondenceCycle (1 : Mat D D) (D ++ D.reverse)) := by
  have len : (D ++ D.reverse).length = D.length + D.length := by simp
  have all : hull (fun _ : (G.B D k).Point => True) = .univ := by simp [hull]
  let L (j) : Fin D.length → ℤ := if j < D.length then Trace.unit j else -Trace.unit (D.length - 1 - (j - D.length))
  obtain ⟨f, m, e, pulls⟩ := exists_splice (G := G) (D ++ D.reverse) (all ▸ isClosed_univ) (fun j (y : (G.B D k).Point) => Trace.ch (min j (D.length + D.length - j)) y) L (by simp) fun j l => by
    by_cases lt : j < D.length
    · exact ⟨D, .of (.id _), j, false, lt, by simp [lt], by simp [L, lt], fun y _ _ => by
        constructor <;> refine congrArg₂ Trace.ch ?_ (Map.pt_id y).symm <;> simp <;> omega⟩
    · exact ⟨D, .of (.id _), D.length - 1 - (j - D.length), true, by omega, by simp [List.getElem_append, lt], by simp [L, lt], fun y _ _ => by
        constructor <;> refine congrArg₂ Trace.ch ?_ (Map.pt_id y).symm <;> simp only [ite_true] <;> omega⟩
  rw [all] at m pulls
  have dim := dim_of_injOn m (fun x p y q eq => chamber_ext p q fun j l => by
    simpa [show min j (D.length + D.length - j) = j by omega] using (e x p trivial j (by omega)).symm.trans ((congrArg (Trace.ch j) eq).trans (e y q trivial j (by omega)))) (G.B D k).generic
  have iff {x} (c : IsMax x) : z ≤ x ↔ f (G.B D k).generic ≤ x := by
    obtain ⟨a, rfl⟩ := exists_pt c
    refine (h a).trans ((forall₂_congr fun j l => .trans QuotientGroup.eq.symm congr($(chamber_point l a) = $(chamber_point (Nat.sub_le _ j) a)).symm.to_iff).trans ⟨fun r => ?_, fun l => ?_⟩)
    · refine (m.le trivial (generic_le (pt G D a))).trans (chamber_ext (m.isMax trivial (isMax_pt a)) c fun j l => ?_).le
      rw [e _ (isMax_pt a) trivial j l, chamber_point (by omega), ← G.chamber_append_left D a D.reverse (by omega), ← chamber_point (by omega), ← len, min_def]
      split_ifs; exacts [rfl, (r j l).symm]
    obtain ⟨y, -, d, eq⟩ := m.exists_closed trivial l c
    intro j l
    rw [← eq, e y d trivial j l, e y d trivial _ (Nat.sub_le ..)]; congr 1; omega
  have le {x y : (G.B (D ++ D.reverse) k).Point} (h : ∀ c, IsMax c → y ≤ c → x ≤ c) : x ≤ y := fun a m =>
    by_contra fun no => have ⟨z, l, c, no⟩ := y.exists_isMax_notMem no; no (h z c l m)
  obtain rfl : z = f (G.B D k).generic := (le fun _ c => (iff c).2).antisymm (le fun _ c => (iff c).1)
  refine ⟨by rw [dim, (generic_le _).antisymm ((G.model D k).face_range_le default _), Tower.Model.dim_face _ (by simp), Finset.card_range], ?_⟩
  obtain ⟨c, ne, push⟩ := m.push_single (y := (G.B D k).generic) trivial
  refine ⟨(-1) ^ D.length * (c * 1), by simp [ne.2 dim], ?_⟩
  rw [← Finsupp.smul_single', ← push]
  refine ((Localises.map (Basis.hasClass_one generic_le) (m.degree_push (Chow.Sym.map (comb L)) (fun g => (congrArg (Pulls _ f g) (Chow.Sym.map_c₁ (comb L) g)).mpr (pulls g)) (by simp))).smul _).congr fun Φ => ?_
  rw [← (((Equiv.refl _).prodCongr Sub.reverse).trans Sub.append).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = ∑ b, Satake.correspondenceCycle 1 _ (.append (a, .reverse b)) / tangent (.append (a, .reverse b)) * Φ (bundle (.append (a, .reverse b)))
  have : (bundle a).comp (comb L) = bundle (.append (a, a.reverse)) := unit_ext fun j l => by
    simp only [AddMonoidHom.comp_apply, bundle, comb_unit _ l, L]
    refine .trans ?_ (Limit.line_append a a.1.reverse j).symm
    split_ifs with lt
    · exact comb_unit _ lt
    · rw [map_neg, comb_unit _ (by omega), Limit.line_reverse a (j := j - D.length) (by omega), neg_neg]
  rw [Fintype.sum_eq_single a fun b ne => by simp [ne.symm], this, tangent, tangent, Even.neg_one_pow (n := (D ++ D.reverse).length) (by simp)]
  refine congrArg (· * _) ?_
  obtain e | e := D.length.even_or_odd <;> simp [e.neg_one_pow, tangent, euler_append, euler_reverse, div_mul_cancel_right₀, div_neg]

theorem ConeData.class_detector (F : G.ConeData (D ++ D.reverse) k) (one : F.q = 1) : letI z := F.cone.point (F.detector one).z
    z.dim = D.length ∧ (F.map.pt z).dim = D.length ∧ ∃ c : ℂ, c ≠ 0 ∧ HasClass (.single (F.map.pt z) c) (Satake.correspondenceCycle (1 : Mat D D) (D ++ D.reverse)) := by
  have := class_retracing (z := F.map.pt (F.cone.point (F.detector one).z)) fun m => by
    refine .trans ?_ (G.retracing_le (F.tower_eq one) F.model F.ξ)
    rw [show pt G _ m = F.map.pt (F.model.coords m).pt by rw [F.map_pt, F.gal_eq one]; rfl]
    exact ⟨fun l => (F.map.exists_ge l).elim fun _ h => h.1.trans (F.map_bijective.1 h.2).le, F.map.pt_mono⟩
  exact ⟨(dim_of_injOn (Chow.isLift F.map isUpperSet_univ).1 F.map_bijective.1.injOn _).symm.trans this.1, this⟩

end ArthurParameters.Chevalley
