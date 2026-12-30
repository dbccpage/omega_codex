import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteStage
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.ExpansionSums
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryHecke
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryOrdinary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)

namespace Kunneth₂
variable {y : Datum N (StageRingProduct R) S} {z : Datum n (StageRingProduct R) S} (ι : Fin n ↪ Fin N) (e : ∀ k, y.δ (ι k) = z.δ k)
include e

theorem chrs_comp_eq (i) : D.stageCharacter₂ y i ∘ ι = D.stageCharacter₂ z i := funext fun k => by simp only [Function.comp_apply, Num.stageCharacter₂, Datum.at_, Datum.map, e]

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem perf_disc {Y} (h : Perf (p * x z.disc) Y) : Perf (x (p * y.disc)) Y := by
  obtain ⟨c, k⟩ : z.disc ∣ y.disc := by
    unfold Datum.disc Sh.disc
    refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ => dvd_trans ?_
      (Finset.prod_dvd_prod_of_subset (Finset.univ.offDiag.map (ι.prodMap ι)) _ _ (Finset.subset_iff.2 (Finset.forall_mem_map.2 (by simp))))
    rw [Finset.prod_map]; simp [e]
  rw [k, ← mul_assoc, mul_comm, map_mul, map_mul, map_natCast]
  exact h.imp fun r B j => (B j).imp fun k h => by rw [mul_pow, mul_smul]; exact h.smul _

variable (ok : z.Ok) (nb : z.Numbered)
include ok nb

theorem isPerf_ord : IsPerf (R := R) ((p : StageRingProduct R) * y.disc) fun i => functionChainComplex D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ z i)) ∅ :=
  ⟨⟨0, fun _ _ => Tot.isZero_cx_X_of_pos _⟩, fun _ _ _ ae => perf_disc ι e (D.betti_and_perf_ocx ok ae (.inl rfl) nb).2⟩

theorem isPerf_blk {B : Blk n M D.K} {V} (hV : V = B.V) (le : V ⊆ wild p _) {π : Tower M D.K R} (h : IsTower V π) {c : ℕ} (sl : IsSlope p V (p ^ c) π) :
    IsPerf (R := R) ((p : StageRingProduct R) * y.disc) fun i => (tot (chains D.X (D.lev S i.2) (parRel D.X (D.lev S i.2) (D.stageCharacter₂ z i) B) ∅)).obj (π i) := by
  subst hV
  obtain ⟨b, w⟩ := h.within
  exact ⟨⟨b, fun i j l => isZero_tot fun a c e => (lt_or_ge (b : ℤ) a).elim (fun m => Tot.isZero_obj (w i a (by omega))) fun m => Tot.isZero_cx_X_of_pos _ (by omega)⟩,
    fun _ _ _ ae => perf_disc ι e (D.perf_bcx_of_isSlope ok ae (.inl rfl) nb le h sl)⟩
end Kunneth₂

namespace Num
theorem faces_mono {𝔈 𝔈' : Set Bool} (le : 𝔈 ⊆ 𝔈') : D.faces n n' S 𝔈 ≤ D.faces n n' S 𝔈' := fun _ => Face.allow_mono le

theorem isBd_hecke {v : F.Prime} (hv : v ∉ S.primes) (k : ℕ) (b 𝒵₁ 𝒵₂) :
    (⟨fun _ => k + 1, D.hecke n S R v, fun a => D.hecke n' S R v (k - a)⟩ : D.OperatorTensorSum n n' S R).IsBd b 𝒵₁ 𝒵₂ (D.hecke _ S R v k) := PatchedKunneth.Bd.isBd_hecke D hv k b _ _

variable [NeZero n] [NeZero n'] {y : Datum (n + n') (StageRingProduct R) S} {y₁ : Datum n (StageRingProduct R) S} {y₂ : Datum n' (StageRingProduct R) S} (ok : y.Ok)
include ok

theorem _root_.ArtinAllFields.EF.Sh.Datum.Ok.exists_sum (nb : y.Numbered) : ∃ y₁ y₂, y.IsSum y₁ y₂ ∧ y₁.Ok ∧ y₂.Ok := by
  obtain ⟨y₁, e₁, n₁, o₁⟩ := ok.exists_roots nb (Fin.castAdd n')
  obtain ⟨y₂, e₂, n₂, o₂⟩ := ok.exists_roots nb (Fin.natAdd n)
  exact ⟨y₁, y₂, ⟨by rw [e₁, e₂]; exact Fin.append_castAdd_natAdd.symm, nb, n₁, n₂⟩, o₁, o₂⟩

theorem bcx_ordBlk_iso_patchRes (ae : FactorsThroughGerm x) {B : Blk (n + n') M D.K} (le : B.V ⊆ wild p _) :
    ∃ e : ∀ 𝒜, (∀ m, B.Inv D.X (𝒜 m)) → ((D.bcx x 𝒜 y B).obj (D.ordBlk y B) ≅ D.patchedFlagComplex x 𝒜 y), ∀ 𝒜 h,
      (Carries (e 𝒜 h).hom (fun T : D.Ops _ S R => (D.blockPatchedOperator x 𝒜 T y B).app (D.ordBlk y B)) fun T => D.patchedOperatorEnd x 𝒜 T y) ∧
      ∀ 𝒜' h' (l : 𝒜' ≤ 𝒜), (e 𝒜 h).hom ≫ D.ordinaryRestriction x y 𝒜 𝒜' = (patchRes _ _ x _ l).app (D.ordBlk y B) ≫ (e 𝒜' h').hom :=
  D.exists_blockComplex_iso ok x le _ rfl

section
variable (ok₁ : y₁.Ok) (ok₂ : y₂.Ok) (δ : y.δ = Fin.append y₁.δ y₂.δ) (nb₁ : y₁.Numbered) (nb₂ : y₂.Numbered) (b : Bool)
include l ok₁ ok₂ δ nb₁ nb₂
set_option maxHeartbeats 800000
attribute [local irreducible] patchingFunctor tot

theorem face_ordAt' : ∃ e, D.IsFace x (p * x y.disc) b (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (D.patchedOperatorEnd x _ · y) (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂)
    (D.ordinaryCentralChars y₁) (D.ordinaryCentralChars y₂) e ∧ D.IsFaceOf x (p * x y.disc) (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (D.patchedOperatorEnd x _ · y) (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂)
    (fun T t => t.IsBdAt b y y₁ y₂ T) e := by
  have := ok.ring
  have e₁ (k) : y.δ (Fin.castAddEmb n' k) = y₁.δ k := by simp [δ]
  have e₂ (k) : y.δ (Fin.natAddEmb n k) = y₂.δ k := by simp [δ]
  have st (i : StageIndex₂) := PatchedKunneth.stage_ord (n := n) (n' := n') (R := R i.1) D.X b (D.isChar ok i) (Kunneth₂.chrs_comp_eq (R := R) D _ e₁ i) (Kunneth₂.chrs_comp_eq (R := R) D _ e₂ i)
  have eu : x ((p : StageRingProduct R) * y.disc) = p * x y.disc := by rw [map_mul, map_natCast]
  obtain ⟨e, k⟩ := Kunneth₂.isFaceOf (R := R) (S := S) D l eu (Kunneth₂.isPerf_ord (R := R) (y := y) D _ e₁ ok₁ nb₁) (Kunneth₂.isPerf_ord (R := R) (y := y) D _ e₂ ok₂ nb₂) st
  exact ⟨e, k⟩

theorem face_ord' : ∃ e, D.IsFace x (p * x y.disc) b (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (D.patchedOperatorEnd x _ · y) (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂)
    (D.ordinaryCentralChars y₁) (D.ordinaryCentralChars y₂) e := (D.face_ordAt' l ok ok₁ ok₂ δ nb₁ nb₂ b).imp fun _ => And.left

variable {B : Blk (n + n') M D.K} (le : B.V ⊆ wild p _) {π : Tower M D.K R} (h : IsTower B.V π) {c : ℕ} (sl : IsSlope p B.V (p ^ c) π)
include le h sl

theorem face_left' {B' : Blk n M D.K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) :
    ∃ e, D.IsFace (Y := (D.bcx x (D.faces n n' S {b}) y B).obj π) x (p * x y.disc) b ((patchRes _ _ x _ (D.faces_mono (Set.empty_subset {b}))).app π)
      (fun T => (D.blockPatchedOperator x _ T y B).app π) (fun T => (D.blockPatchedOperator x ⊥ T y₁ B').app π) (D.patchedOperatorEnd x ⊥ · y₂) (D.blockCentralChars y₁ B' π) (D.ordinaryCentralChars y₂) e := by
  have := ok.ring
  have e₁ (k) : y.δ (Fin.castAddEmb n' k) = y₁.δ k := by simp [δ]
  have e₂ (k) : y.δ (Fin.natAddEmb n k) = y₂.δ k := by simp [δ]
  have st (i : StageIndex₂) := PatchedKunneth.stage_left (n := n) (n' := n') (R := R i.1) D.X b (D.isChar ok i) (Kunneth₂.chrs_comp_eq (R := R) D _ e₁ i) (Kunneth₂.chrs_comp_eq (R := R) D _ e₂ i)
    (le.trans (D.isLev S _).wild) (h.within.choose_spec i) (h.mod i) hV ho
  have eu : x ((p : StageRingProduct R) * y.disc) = p * x y.disc := by rw [map_mul, map_natCast]
  obtain ⟨e, k⟩ := Kunneth₂.isFaceOf (R := R) (S := S) D l eu (Kunneth₂.isPerf_blk (R := R) (y := y) D _ e₁ ok₁ nb₁ hV le h sl) (Kunneth₂.isPerf_ord (R := R) (y := y) D _ e₂ ok₂ nb₂) st
  exact ⟨e, k.1⟩

theorem face_right' {B' : Blk n' M D.K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v) :
    ∃ e, D.IsFace (Y := (D.bcx x (D.faces n n' S {b}) y B).obj π) x (p * x y.disc) b ((patchRes _ _ x _ (D.faces_mono (Set.empty_subset {b}))).app π)
      (fun T => (D.blockPatchedOperator x _ T y B).app π) (D.patchedOperatorEnd x ⊥ · y₁) (fun T => (D.blockPatchedOperator x ⊥ T y₂ B').app π) (D.ordinaryCentralChars y₁) (D.blockCentralChars y₂ B' π) e := by
  have := ok.ring
  have e₁ (k) : y.δ (Fin.castAddEmb n' k) = y₁.δ k := by simp [δ]
  have e₂ (k) : y.δ (Fin.natAddEmb n k) = y₂.δ k := by simp [δ]
  have st (i : StageIndex₂) := PatchedKunneth.stage_right (n := n) (n' := n') (R := R i.1) D.X b (D.isChar ok i) (Kunneth₂.chrs_comp_eq (R := R) D _ e₁ i) (Kunneth₂.chrs_comp_eq (R := R) D _ e₂ i)
    (le.trans (D.isLev S _).wild) (h.within.choose_spec i) (h.mod i) hV ho
  have eu : x ((p : StageRingProduct R) * y.disc) = p * x y.disc := by rw [map_mul, map_natCast]
  obtain ⟨e, k⟩ := Kunneth₂.isFaceOf (R := R) (S := S) D l eu (Kunneth₂.isPerf_ord (R := R) (y := y) D _ e₁ ok₁ nb₁) (Kunneth₂.isPerf_blk (R := R) (y := y) D _ e₂ ok₂ nb₂ hV le h sl) st
  exact ⟨e, k.1⟩

end

variable (ok₁ : y₁.Ok) (ok₂ : y₂.Ok) (sum : y.IsSum y₁ y₂) (b : Bool)
include l ok₁ ok₂ sum

theorem face_ordAt : ∃ e, D.IsFace x (p * x y.disc) b (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (D.patchedOperatorEnd x _ · y) (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂)
    (D.ordinaryCentralChars y₁) (D.ordinaryCentralChars y₂) e ∧ D.IsFaceOf x (p * x y.disc) (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (D.patchedOperatorEnd x _ · y) (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂)
    (fun T t => t.IsBdAt b y y₁ y₂ T) e :=
  D.face_ordAt' l ok ok₁ ok₂ sum.δ sum.nb₁ sum.nb₂ b

theorem face_ord : ∃ e, D.IsFace x (p * x y.disc) b (D.ordinaryRestriction x y (D.faces n n' S {b}) (D.faces n n' S ∅)) (D.patchedOperatorEnd x _ · y) (D.patchedOperatorEnd x ⊥ · y₁) (D.patchedOperatorEnd x ⊥ · y₂)
    (D.ordinaryCentralChars y₁) (D.ordinaryCentralChars y₂) e := (D.face_ordAt l ok ok₁ ok₂ sum b).imp fun _ => And.left

variable {B : Blk (n + n') M D.K} (le : B.V ⊆ wild p _) {π : Tower M D.K R} (h : IsTower B.V π) {c : ℕ} (sl : IsSlope p B.V (p ^ c) π)
include le h sl

theorem face_left {B' : Blk n M D.K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) :
    ∃ e, D.IsFace (Y := (D.bcx x (D.faces n n' S {b}) y B).obj π) x (p * x y.disc) b ((patchRes _ _ x _ (D.faces_mono (Set.empty_subset {b}))).app π)
      (fun T => (D.blockPatchedOperator x _ T y B).app π) (fun T => (D.blockPatchedOperator x ⊥ T y₁ B').app π) (D.patchedOperatorEnd x ⊥ · y₂) (D.blockCentralChars y₁ B' π) (D.ordinaryCentralChars y₂) e :=
  D.face_left' l ok ok₁ ok₂ sum.δ sum.nb₁ sum.nb₂ b le h sl hV ho

theorem face_right {B' : Blk n' M D.K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v) :
    ∃ e, D.IsFace (Y := (D.bcx x (D.faces n n' S {b}) y B).obj π) x (p * x y.disc) b ((patchRes _ _ x _ (D.faces_mono (Set.empty_subset {b}))).app π)
      (fun T => (D.blockPatchedOperator x _ T y B).app π) (D.patchedOperatorEnd x ⊥ · y₁) (fun T => (D.blockPatchedOperator x ⊥ T y₂ B').app π) (D.ordinaryCentralChars y₁) (D.blockCentralChars y₂ B' π) e :=
  D.face_right' l ok ok₁ ok₂ sum.δ sum.nb₁ sum.nb₂ b le h sl hV ho

end ArtinAllFields.EF.Sh.Num
