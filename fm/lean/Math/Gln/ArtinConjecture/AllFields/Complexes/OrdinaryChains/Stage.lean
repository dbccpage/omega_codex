import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.Units
noncomputable section
open scoped Classical
namespace ArtinAllFields.Fld
open ArtinSoluble NumberField Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (F : Fld E) {A : Type} [CommGroup A]

variable {F} (v : F.Prime) (S T : F.Lev)

namespace Lev

theorem isRecCl : S.IsRecCl S.recCl := Cx.GlobalReciprocity.isRecCl S
theorem recCl_surjective : Surjective S.recCl := fun c => let ⟨_, _, e⟩ := Cx.GlobalReciprocity.exists_frob S c; ⟨_, (DFunLike.congr_fun (Cx.GlobalReciprocity.recCl_eq S) _).trans e⟩

theorem ideleSequence_hom_ext [TopologicalSpace A] [IsFiniteZpModule p A] {r r' : F.IdeleSequence →* A}
    (pr : ∀ u : ∀ m, (F.StageField m)ˣ, r (fun m => Cx.princ (u m)) = r' fun m => Cx.princ (u m))
    (su : ∀ T ≥ S, ∀ x : F.IdeleSequence, (∀ᶠ m in NatHyperfilter, Cx.IsSUnit (T.st m) (x m)) → r x = r' x) : r = r' :=
  Cx.GlobalReciprocity.hom_ext S pr (su S le_rfl) fun w _ => su _ (S.le_add w) (fun m => Cx.unif ((F.prime w).st m)) (.of_forall (Cx.GlobalReciprocity.unif_mem S w))

theorem _root_.ArtinAllFields.Fld.exists_artin (x : F.IdeleSequence) : ∃ g : F.G, (∀ S : F.Lev, S.recCl x = S.toCl g) ∧
    Filter.Tendsto (fun m => Cx.eps p .univ ℤ_[p] (x m)) NatHyperfilter (nhds (F.ε g)) :=
  ⟨Cx.GlobalReciprocity.artin x, fun S => by rw [Cx.GlobalReciprocity.recCl_eq, Cx.GlobalReciprocity.rc_apply], Cx.GlobalReciprocity.tendsto_eps x⟩

theorem recCl_pow (j : ℕ) (x : F.IdeleSequence) : (∃ c, c ^ p ^ j = S.recCl x) ↔
    ∀ᶠ m in NatHyperfilter, ∃ (y u : (Cx.Af (F.StageField m))ˣ) (a : (F.StageField m)ˣ), Cx.IsSUnit (S.st m) u ∧ x m = y ^ p ^ j * Cx.princ a * Cx.part (S.st m)ᶜ u := by
  rw [Cx.GlobalReciprocity.recCl_eq, Cx.GlobalReciprocity.rc_pow]

theorem isChrCl {f : S.LevelClassGroup →* A} (h : IsLocallyConstant f) : S.IsChrCl f fun m => S.chrCl f m :=
  let ⟨χ, c, e, _⟩ := Cx.GlobalReciprocity.exists_chr S h
  Classical.epsilon_spec (p := fun χ : ∀ m, (Cx.Af (F.StageField m))ˣ →* A => S.IsChrCl f fun m => χ m) ⟨χ, c, by rw [Cx.GlobalReciprocity.recCl_eq]; exact e⟩

theorem pic_st (h : Surjective S.art) : ∀ᶠ m in NatHyperfilter, ∃ n, ¬ p ∣ n ∧ ∀ x : (Cx.Af (F.StageField m))ˣ, ∃ a : (F.StageField m)ˣ, Cx.IsSUnit (S.st m) (x ^ n / Cx.princ a) :=
  Cx.GlobalReciprocity.pic_st S h

theorem mem_U_iff_st (h : S.art.toMonoidHom.range.FiniteIndex) (a : S.H) :
    a ∈ S.U ↔ ∃ u : ∀ m, (F.StageField m)ˣ, (∀ m, Cx.IsSUnit (S.st m) (Cx.princ (u m))) ∧ S.localArtinSymbol (fun m => Cx.princ (u m)) = a := Cx.GlobalReciprocity.mem_U_iff_st S h a

theorem HasSplitArtinAndInjectiveUnits.units_st {S : F.Lev} (h : S.HasSplitArtinAndInjectiveUnits) (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ u : (F.StageField m)ˣ, Cx.IsSUnit (S.st m) (Cx.princ u) →
    (∃ y, y ^ p ^ j = Cx.part (S.st m) (Cx.princ u)) → ∃ a, a ^ p ^ j = u := Cx.GlobalReciprocity.units_st S h j

end ArtinAllFields.Fld.Lev
