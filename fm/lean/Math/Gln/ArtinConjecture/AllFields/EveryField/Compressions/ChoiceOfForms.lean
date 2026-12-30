import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorZeta
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormsOfDoubles
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.PureFirstLeg
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.SegmentForms
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W]

theorem JetComparison.exists_forms {X : Ctx W A} (ok : X.Ok) {𝔷 k} (bd : X.Bounded 𝔷 k) (main : X.Main 𝔷 k) (faces : X.Faces 𝔷 k) (pos : 0 < m) (r) :
    ∀ᶠ S in high A, ∀ a₀ : X.OperatorForm (2 * D.b) S, X.Free 0 m a₀ → ∃ a : ∀ n, ℕ → X.OperatorForm n S, a _ 0 = a₀ ∧ ∀ n < r, ∀ b, IsSeg D 0 n b →
      Spot b S (X.B.Z 0 n b S) X ∧ Rat.Near (X.B.Z 0 n b S) fun _ z => SegmentFormTriple 𝔷 k b m (a n b) (a _ b) (a _ (n + 1 + b)) z := by
  filter_upwards [eventually_forall_isSeg r fun _ _ s => ok.exists_free s, eventually_forall_isSeg r fun _ _ s => ok.exists_pair s, eventually_forall_isSeg r fun _ _ s => faces s m pos,
    eventually_forall_isSeg r fun _ _ s => near_sixPartsOrZero ok s pos bd main] with S free pair faces sixPartsOrZero a₀ f₀
  choose! c hc using fun n l b s => free n l b s m pos
  refine (exists_tower (F := (X.OperatorForm · S)) (s := fun n b => n < r ∧ IsSeg D 0 n b) (fun _ _ s => le_of_add_le_left s.2.le) (P := fun _ b a => X.Free b m a)
    (Φ := fun n b a a₁ a₂ => Rat.Near (X.B.Z 0 n b S) fun _ z => SegmentFormTriple 𝔷 k b m a a₁ a₂ z) (Function.update c (2 * D.b) fun _ => a₀) ?_ ?_ r).imp
    fun a h => ⟨by rw [h.1, Function.update_self], fun n l b s => ⟨(sixPartsOrZero n l b s).1, h.2.2 n l b ⟨l, s⟩⟩⟩
  · rintro n b ⟨l, s⟩
    obtain rfl | ne := eq_or_ne n (2 * D.b)
    · obtain rfl : b = 0 := by have := s.le; omega
      rwa [Function.update_self]
    · rw [Function.update_of_ne ne]; exact hc n l b s
  · rintro n b ⟨l, s⟩ a f
    obtain ⟨c₂, F, fr, un, c₁⟩ := faces n l b s a f
    obtain ⟨g, a₁, a₂, h₁, h₂, sw, f₁, f₂⟩ := pair n l b s m pos F fr un
    exact ⟨a₁, a₂, f₁, f₂, (sixPartsOrZero n l b s).2 f ⟨_, h₁⟩ h₂ (c₁ g _ h₁) (c₂ _ h₂) sw⟩

open JetComparison in
theorem Ctx.Ok.isFun {X : Ctx W A} (ok : X.Ok) {𝔷 k} (bd : X.Bounded 𝔷 k) (main : X.Main 𝔷 k) (faces : X.Faces 𝔷 k) 
    {f : ∀ S, X.Ops (2 * D.b) S} (hf : ∀ᶠ S in high A, X.Picks (f S)) : (X.zeta 𝔷 k f).IsFun X.B X.V := by
  intro m pos r ge
  filter_upwards [hf, exists_forms ok bd main faces pos r, eventually_forall_isSeg r fun _ _ s => (X.B.sub_Z s).filter_mono high_le] with S hf H sub
  have lt : 2 * D.b < r := by have : 2 * (2 * D.b + 1) ≤ r := ge; omega
  obtain ⟨a₀, fr, own, -⟩ := hf m pos
  obtain ⟨a, rfl, H⟩ := H a₀ fr
  obtain ⟨sp, N⟩ := H _ lt 0 JetComparison.seg_one
  obtain ⟨u, ne, N⟩ := near_and sp.prime N (near_comap (subSolutionHom _ D _ 0 _) (sub _ lt 0 JetComparison.seg_one) own)
  refine ⟨u, ne, fun z x o e l => ?_, fun τ χ ⟨sm, all, pr⟩ => ⟨fn (k := k) 𝔷 τ χ a,
    fun n l b s => sound (k := k) pr sm ok.loc.anti pos (H n l b s).1 (sub n l b s) (H n l b s).2 (all n l b s), fun {E} z α o fit rt => ?_⟩⟩
  · obtain ⟨val, h⟩ := ((N _ z o.1 o.2.1 o.2.2).2 _ x ⟨e, l⟩).1
    exact ⟨_, val, h, fun _ => rfl⟩
  obtain ⟨t, own⟩ := N _ z o.1 o.2.1 o.2.2
  have fit₁ := t.fits sm fit rt
  have tie := t.rootInFirstSummand_and_closed pr sm fit rt ok.loc.anti pos
  have ord {n} {z : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ} (h : AdmissibleNeighbourhood 𝔷 k 0 m (a n 0) z) (fit : τ.Fits χ z α) : (X.zeta 𝔷 k f).IsOrd τ χ (fn (k := k) 𝔷 τ χ a) z α :=
    fun x y e ab c => (h.good pr sm fit).has e (h.ord x y e ab c).1 fun i => (h.ord x y e ab c).2 _ (mem_polys (h.letter τ pr i))
  exact ⟨tie.1, tie.2, t.admissibleNeighbourhood₂.closed pr sm fit₁ ok.loc.anti, ord t.admissible_fst fit, ord t.admissibleNeighbourhood₂ fit₁, fun x e l θ ⟨val, h, v⟩ =>
    (t.admissibleNeighbourhood₂.good pr sm fit₁).has e l fun i => (congrFun (v _) i).trans ((own _ x ⟨e, l⟩).2 val h _ (mem_polys (t.admissibleNeighbourhood₂.letter τ pr i)))⟩

end ArtinAllFields.EF.Rat
