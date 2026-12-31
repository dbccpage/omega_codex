import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Duality.ChainDuality
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Duality.DualCharts
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Duality.EmptyBlock
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.DiscFunctors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.BlockFaces
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.DualDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]

def Apart (D : Num F) {S : F.Lev} (y : Datum (n + 1) A S) (B : Blk (n + 1) M D.K) (i : Fin (n + 1)) : Prop :=
  ∀ I : S.Fam (n + 1), (∀ v, (I v).card = 1) ∨ (∀ v, (I v).card = n) → (∃ u v, i ∈ I u ∧ i ∉ I v) → D.Negligible y B I

variable (C : Ctx F W) {𝔯 : Rings p W} {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (pos : n ≠ 0) (ok : y.Ok) (nb : y.Numbered)
include pos ok nb
attribute [local irreducible] Oper.flip Oper.nat Num.chr Num.lev chains parRel tot totMap

theorem exists_dual (tors : ∀ a, IsOfFinOrder a → y.δ 0 a = 1) {B : Blk (n + 1) M C.D.K} (out : ∀ v ∈ B.V, 0 < B.o v) (fits : M ≤ n) (w : B.V ⊆ wild p _)
    {π : Tower M C.D.K 𝔯.R} (test : IsTest p B.V π) (slope : ∃ c, IsSlope p B.V (p ^ c) π) : ∃ P : Step C 𝔯 n M, (∀ i, P.y.δ i = (y.δ i.rev)⁻¹) ∧
    (∀ (k : Type) [Field k] (f : 𝔯.Λ →+* k), (∀ a ∈ C.S.U, ∏ i, f (𝔯.x (y.δ i a)) = 1) → Apart C.D (y.map (f.comp 𝔯.x)) B 0 → Apart C.D (P.at_ f) (up P.B) (.last n)) ∧
    ∀ (A : Type) [CommRing A] (f : 𝔯.Λ →+* A), ∃ (e₀ : (C.D.bcx (f.comp 𝔯.x) ⊥ y B).obj π ≅ P.cx f ⊥) (σ : Equiv.Perm Bool)
      (e : ∀ 𝔈, (C.D.bcx (f.comp 𝔯.x) (C.D.faces 1 n C.S (σ '' 𝔈)) y B).obj π ≅ P.cx f (C.D.faces n 1 C.S 𝔈)),
      (∀ T : C.D.Ops (n + 1) C.S 𝔯.R, (C.D.blockPatchedOperator _ _ (fun i => MC.dualOp (T i)) y B).app π ≫ e₀.hom = e₀.hom ≫ P.op f _ T) ∧
      (∀ 𝔈 (T : C.D.Ops (n + 1) C.S 𝔯.R), (C.D.blockPatchedOperator _ _ (fun i => MC.dualOp (T i)) y B).app π ≫ (e 𝔈).hom = (e 𝔈).hom ≫ P.op f _ T) ∧
      ∀ 𝔈 𝔈' le le', (e 𝔈).hom ≫ P.res f _ _ le = (patchRes _ _ _ _ le').app π ≫ (e 𝔈').hom := by
  obtain ⟨z, ok', nb', hz⟩ := DualCharts.exists_datum ok nb
  have lev := C.D.isLev C.S
  let B' : Sh.Blk n M C.D.K := ⟨B.V, fun v => n - M - (B.o v - 1), fun _ => by omega⟩
  have op : DualCharts.Opp B (up B') := ⟨rfl, fun v m => by have := out v m; have := B.le v; simp only [B']; omega, (lev 0).1.subset (w.trans (lev 0).2)⟩
  let χ (i : StageIndex₂) : GA C.D.K M →* (𝔯.R i.1)ˣ := (MC.OperatorDuality.tw _ C.D.X B.V)⁻¹
  have sm (i) : ∀ᶠ x in nhds 1, χ i x = 1 := (MC.OperatorDuality.tw_one C.D.X B.V (lev 0) (𝔯.st i.1).nil).mono fun _ => inv_eq_one.2
  have at_ (i g) : χ i (part B.V g) = χ i g := by simp only [χ, MonoidHom.inv_apply, MC.OperatorDuality.tw_eq, part_part, Set.inter_self]
  refine ⟨⟨z, B', _, pos, ok', nb', fun a h => by simp [hz, tors a h], w, DualCharts.isTest sm at_ test fun i g => DualCharts.dvd_pow C.D.X _ _, slope.imp fun _ => DualCharts.isSlope sm at_⟩, hz,
    fun k _ f _ h I c e => ?_, fun A _ f => ?_⟩
  · obtain ⟨a, m, u, h⟩ := h (fun v => (I v).map Fin.revPerm.toEmbedding) (by simpa using c) (by simpa using e)
    refine ⟨a, m, u, ?_⟩
    rw [isUnit_iff_ne_zero, sub_ne_zero, ← Units.coe_prod, Ne, Units.val_eq_one] at h ⊢
    rw [← inv_eq_one, ← Finset.prod_inv_distrib, ← Equiv.prod_comp Fin.revPerm] at h
    refine fun e => h (.trans (Finset.prod_congr rfl fun i _ => ?_) e)
    simp [-Fin.val_rev, Datum.map, hz, op.has]
  have e (i k) : C.D.stageCharacter₂ z i k = (C.D.stageCharacter₂ y i k.rev)⁻¹ :=
    .trans (by simp only [Num.stageCharacter₂, Datum.map, hz]; rfl) (PatchedFunctors.chr_map C.D invMonoidHom invMonoidHom inv_inv ((y.at_ i).δ k.rev) i.2)
  choose G h using fun i : StageIndex₂ => op.exists_tot C.D.X (lev i.2) (𝔯.st _).nil (w.trans (lev _).2) (e i) (π i)
  have k₀ (m) : DualCharts.Opp.Pair (n + 1) C.D.X (C.D.lev C.S m) ((⊥ : ℕ → Set _) m) ((⊥ : ℕ → Set _) m) := ⟨EF.Op.DualOperator.supp_empty _ _, fun _ h => h.elim, fun _ h => h.elim⟩
  have k (𝔈 m) : DualCharts.Opp.Pair (n + 1) C.D.X (C.D.lev C.S m) (C.D.faces 1 n C.S (Equiv.refl Bool '' 𝔈) m) (C.D.faces n 1 C.S 𝔈 m) := by
    have c {N N'} (h : N = N') {A A'} (k : EF.Op.DualOperator.Supp h C.D.X A A') : EF.Op.DualOperator.Supp (N := N') rfl C.D.X A A' := by subst h; exact k
    rw [Equiv.coe_refl, Set.image_id]
    exact ⟨c _ (EF.Op.DualOperator.supp_types (Nat.add_comm 1 n) (lev m) 𝔈), C.D.X.isSupp_allow (lev m), C.D.X.isSupp_allow (lev m)⟩
  exact ⟨(patchingFunctor (f.comp 𝔯.x)).mapIso (Pi.isoMk fun i => G i (k₀ i.2)), .refl _, fun 𝔈 => (patchingFunctor (f.comp 𝔯.x)).mapIso (Pi.isoMk fun i => G i (k 𝔈 i.2)),
    fun T => PatchedFunctors.sq_pi (patchingFunctor (f.comp 𝔯.x)) fun i => (h i (k₀ i.2)).1 (T i), fun 𝔈 T => PatchedFunctors.sq_pi (patchingFunctor (f.comp 𝔯.x)) fun i => (h i (k 𝔈 i.2)).1 (T i),
    fun 𝔈 𝔈' l l' => PatchedFunctors.sq_pi (patchingFunctor (f.comp 𝔯.x)) fun i => (h i (k 𝔈 i.2)).2 (k 𝔈' i.2) (l' i.2) (l i.2)⟩

theorem exists_ord (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) : ∃ (M : ℕ) (P : Step C 𝔯 n M), P.y = y ∧ P.B.V = ∅ ∧
    ∀ (A : Type) [CommRing A] (f : 𝔯.Λ →+* A), ∃ e : ∀ 𝒜, C.D.patchedFlagComplex (f.comp 𝔯.x) 𝒜 y ≅ P.cx f 𝒜, (∀ 𝒜 T, C.D.patchedOperatorEnd _ 𝒜 T y ≫ (e 𝒜).hom = (e 𝒜).hom ≫ P.op f 𝒜 T) ∧
      ∀ 𝒜 𝒜' le, (e 𝒜).hom ≫ P.res f _ _ le = C.D.ordinaryRestriction _ y 𝒜 𝒜' ≫ (e 𝒜').hom := by
  let B : Sh.Blk n 0 C.D.K := ⟨∅, fun _ => 0, by simp⟩
  have t : IsTest p ∅ (C.D.ordBlk y (up B)) ∧ IsSlope p ∅ (p ^ 0) (C.D.ordBlk y (up B)) := DualCharts.test_zero C.D.X _
  refine ⟨0, ⟨y, B, _, pos, ok, nb, tors, Set.empty_subset _, t.1, 0, t.2⟩, rfl, rfl, fun A _ f => ?_⟩
  obtain ⟨e, h⟩ := C.D.exists_blockComplex_iso ok (f.comp 𝔯.x) (B := up B) (Set.empty_subset _) (C.D.ordBlk y (up B)) rfl
  have inv (𝒜 : ℕ → _) (m) : (up B).Inv C.D.X (𝒜 m) := DualCharts.inv_zero _ _ _
  exact ⟨fun 𝒜 => (e 𝒜 (inv 𝒜)).symm, fun 𝒜 T => (CommSq.vert_inv ⟨(h 𝒜 (inv 𝒜)).1 T⟩).w, fun 𝒜 𝒜' l => (CommSq.horiz_inv ⟨(h 𝒜 (inv 𝒜)).2 𝒜' (inv 𝒜') l⟩).w⟩

end ArtinAllFields.EF.BlockStep₂
