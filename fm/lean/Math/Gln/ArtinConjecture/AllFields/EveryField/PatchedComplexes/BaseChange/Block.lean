import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx PatchedBaseChange
open An.KosBC (Comm)
namespace PatchedBaseChange
variable {R R' H ι : Type} [Group H] [CommRing R] [CommRing R'] {φ : R →+* R'}

theorem baseChange_tensor_maps {V V' M M'} (b : ComplexBaseChangeData (G := H) φ V V') (w : Semi φ M M') (h : IsBC w.f) :
    ∃ c : ComplexBaseChangeData φ ((onComplexes (tensorRight M)).obj V) ((onComplexes (tensorRight M')).obj V'), (∀ (t : M ⟶ M) (t' : M' ⟶ M'), (∀ x, w.f (t.hom x) = t'.hom (w.f x)) →
      Comm c c (wh V t) (wh V' t')) ∧ ∀ f f', Comm b b f f' → Comm c c ((onComplexes (tensorRight M)).map f) ((onComplexes (tensorRight M')).map f') := by
  choose u k e using fun i => semi_tensor (b.η i) w (b.bc i) h
  have left (i j) (f : V.X i ⟶ V.X j) (f' : V'.X i ⟶ V'.X j) (c : ∀ v, (b.η j).f (f.hom v) = f'.hom ((b.η i).f v)) :
      ∀ v, (u j).f ((f ▷ M).hom v) = (f' ▷ M').hom ((u i).f v) := by
    have := tensor_sq (a := f.hom.toLinearMap) (a' := f'.hom.toLinearMap) (b := .id) (b' := .id) (w := w.f) c fun _ => rfl
    rw [← e, ← e] at this; exact this
  refine ⟨⟨u, fun i j => left i j _ _ (b.d i j), k⟩, fun t t' c i => ?_, fun f f' c i => left i i _ _ (c i)⟩
  have := tensor_sq (a := .id) (a' := .id) (b := t.hom.toLinearMap) (b' := t'.hom.toLinearMap) (u := (b.η i).f) (v := (b.η i).f) (fun _ => rfl) c
  rw [← e] at this; exact this

theorem exists_baseChange_cones (Z : Kos ι (Rep.{0} R H)) (Z' : Kos ι (Rep.{0} R' H)) (b : ComplexBaseChangeData φ Z.C Z'.C) (h : ∀ a, Comm b b (Z.U a) (Z'.U a)) (l) :
    ∃ c : ComplexBaseChangeData φ ((Kos.cones l).obj Z).C ((Kos.cones l).obj Z').C, ∀ (t : Z ⟶ Z) (t' : Z' ⟶ Z'), Comm b b t.1 t'.1 →
      Comm c c ((Kos.cones l).map t).1 ((Kos.cones l).map t').1 := by
  induction l with
  | nil => exact ⟨b, fun _ _ => id⟩
  | cons a l ih =>
    obtain ⟨c, k⟩ := ih
    have := k (opU Z a) (opU Z' a) (h a)
    rw [cones_opU, cones_opU] at this
    obtain ⟨d, e⟩ := An.KosBC.cone this
    exact ⟨d, fun t t' c => An.KosBC.comm_map e e (k t t' c) (((Kos.cones l).map t).2 a) (((Kos.cones l).map t').2 a)⟩

theorem baseChange_ind {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (𝔅 : Set (G × H × R)) (𝔅' : Set (G × H × R')) {V V'} (b : ComplexBaseChangeData (G := H) φ V V')
    (h : ∀ i, ∃ w : Semi φ ((ind 𝔅).obj (V.X i)) ((ind 𝔅').obj (V'.X i)), (IsBC (b.η i).f → IsBC w.f) ∧ ∀ f a, (w.f f).1 a = (b.η i).f (f.1 a)) :
    ∃ c : ComplexBaseChangeData φ ((onComplexes (ind 𝔅)).obj V) ((onComplexes (ind 𝔅')).obj V'), ∀ f f', Comm b b f f' → Comm c c ((onComplexes (ind 𝔅)).map f) ((onComplexes (ind 𝔅')).map f') := by
  choose w k e using h
  have nat (i j) (f : V.X i ⟶ V.X j) (f' : V'.X i ⟶ V'.X j) (c : ∀ v, (b.η j).f (f.hom v) = f'.hom ((b.η i).f v)) (v) :
      (w j).f (indMap 𝔅 f v) = indMap 𝔅' f' ((w i).f v) :=
    Subtype.ext (funext fun g => (e j _ g).trans ((c (v.1 g)).trans (congrArg f'.hom (e i v g).symm)))
  exact ⟨⟨w, fun i j => nat i j _ _ (b.d i j), fun i => k i (b.bc i)⟩, fun f f' c i => nat i i _ _ (c i)⟩

end PatchedBaseChange

set_option maxHeartbeats 1000000

namespace Num
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {ι : Type} {R R' : ℕ → Type} [∀ j, CommRing (R j)]
  [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, IsSt p (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1)

variable (S) in
def StageOver (A : Set (Pos D.K)) (V : Tower N D.K R) (V' : Tower N D.K R') (f : ι → (V ⟶ V)) (f' : ι → (V' ⟶ V')) : Prop := ∃ top, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
  IsOver (φ i) top ((tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A)).obj (V i)) ((tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) A)).obj (V' i))
    (Sum.elim (fun T : Oper N (R i.1) D.X (D.lev S i.2) => (totMap (T.nat _ A)).app (V i)) fun a => (tot _).map (f a i))
    (Sum.elim (fun T => (totMap ((T.push (φ i) (D.lev S i.2)).nat _ A)).app (V' i)) fun a => (tot _).map (f' a i))

variable {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {A : Set (Pos D.K)} (hA : A = ∅ ∨ A = .univ)
include ok hA

theorem isOver_sharp (V : Tower N D.K R) (V' : Tower N D.K R') (h : IsTower (wild p _) V) (b : ∀ i, ComplexBaseChangeData (φ i) (V i) (V' i)) (f : ι → (V ⟶ V)) (f' : ι → (V' ⟶ V'))
    (c : ∀ a i, Comm (b i) (b i) (f a i) (f' a i)) :
    D.StageOver S φ A _ _ (fun a => (D.sharp y).map (f a)) fun a => (D.sharp (y.map (sqMap φ))).map (f' a) := by
  refine (below_charted D ok h).imp fun top bd => ?_
  filter_upwards [bd, D.isChart ok, PatchedBaseChange.symMod_eq D ok, PatchedBaseChange.symMod_eq D (ok.change φ)] with i bd h e e'
  have st := ok.ring
  obtain ⟨w, k, -, t⟩ := h.bc (N := N) D.X.odd (φ i) (η' := ((y.map (sqMap φ)).at_ i).poly) fun j => by simp [Datum.poly, Polynomial.map_sum]; rfl
  obtain ⟨d, h₁, h₂⟩ := baseChange_tensor_maps (b i) w k
  let Z := Kos.ofNat (D.symAt y i) (D.symAt_comm y i) fun a => y.s a.1 a.2 i
  let Z' := Kos.ofNat (D.symAt (y.map (sqMap φ)) i) (D.symAt_comm _ i) fun a => (y.map (sqMap φ)).s a.1 a.2 i
  obtain ⟨B, hB⟩ := exists_baseChange_cones (Z.obj (V i)) (Z'.obj (V' i)) d
    (fun a => comm_sub (h₁ (D.symMod y i a) (D.symMod (y.map (sqMap φ)) i a) (by rw [e, e']; exact t _ _)) (y.s a.1 a.2 i)) Finset.univ.toList
  have bd := Below.cones (Z := Z.obj (V i)) bd Finset.univ.toList
  exact isOver_tot D.X hA ExactFreeChains.off_id ExactFreeChains.off_id (fun _ h => ⟨1, h.2.symm⟩) B (fun a => isInducedBaseChange_idRel _ (B.bc a) (bd.1 a)) bd.2 _ _
    fun a => hB (Z.map (f a i)) (Z'.map (f' a i)) (h₂ _ _ (c a i))

theorem isOver_blk {B : Blk N M D.K} (le : B.V ⊆ wild p _) {π : Tower M D.K R} {π' : Tower M D.K R'} (h : IsTower B.V π) (b : ∀ i, ComplexBaseChangeData (φ i) (π i) (π' i))
    (f : ι → (π ⟶ π)) (f' : ι → (π' ⟶ π')) (c : ∀ a i, Comm (b i) (b i) (f a i) (f' a i)) :
    D.StageOver S φ A _ _ (fun a => (D.sharp y).map ((D.blkWild y B).map (f a)))
      fun a => (D.sharp (y.map (sqMap φ))).map ((D.blkWild (y.map (sqMap φ)) B).map (f' a)) := by
  choose d k using fun i => baseChange_ind (parRel D.X (wild p _) (D.stageCharacter₂ y i) B) (parRel D.X (wild p _) (D.stageCharacter₂ (y.map (sqMap φ)) i) B) (b i) fun a =>
    parabolicInduction_baseChange D.X (fin_wild D S) (ok.ring i.1).nil (smooth_wild D ok i) (φ i) (wild_map D φ ok i) le (h.mod i a).smooth ((b i).η a)
  exact D.isOver_sharp φ ok hA ((D.blkWild y B).obj π) ((D.blkWild (y.map (sqMap φ)) B).obj π')
    ⟨h.within.imp fun _ w i a l => (par D.X (wild p _) (D.stageCharacter₂ y i) B).map_isZero (w i a l),
      fun i a => isMod_par D.X (fin_wild D S) (ok.ring i.1).nil (smooth_wild D ok i) le (h.mod i a)⟩ d _ _ fun a i => k i _ _ (c a i)

end ArtinAllFields.EF.Sh.Num
