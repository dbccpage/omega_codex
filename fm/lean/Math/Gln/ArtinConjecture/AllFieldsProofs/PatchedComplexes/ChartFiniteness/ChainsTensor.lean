import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.ChainsTensor.Basic
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.ChainsBaseChange.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R']
  (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)}

theorem chains_tensor [IsSt p R] (lev : IsLev p S) (hA : A = ∅ ∨ A = .univ) :
    ∃ e : ∀ (M : ModuleCat.{0} R) (V : Rep.{0} R (GA K N)), IsAt S V →
      ((chains X S (idRel N R S) A).obj (V ⊗ Rep.trivial R (GA K N) M) ≅
        ((tensorRight M).mapHomologicalComplex _).obj ((chains X S (idRel N R S) A).obj V)),
      (∀ (M : ModuleCat.{0} R) (V : Rep.{0} R (GA K N)) (h : IsAt S V) (n : ℤ) (x : ((chains X S (idRel N R S) A).obj V).X n) (m : M),
        ((e M V h).inv.f n).hom (x ⊗ₜ[R] m) =
          (((chains X S (idRel N R S) A).map (lin V (V ⊗ Rep.trivial R (GA K N) M) fun v => v ⊗ₜ[R] m)).f n).hom x) ∧
      ∀ M V h, Carries (e M V h).hom (fun Z : Oper N R X S => (Z.nat (idRel N R S) A).app _)
        fun Z => ((tensorRight M).mapHomologicalComplex _).map ((Z.nat (idRel N R S) A).app V) := by
  refine ⟨fun M V h => (ArtinAllFieldsProofs.ChainsTensorComparison.thIso X S A M h).symm, fun M V h n x m => ?_, fun M V h Z => ?_⟩
  · have hx : ∃ φ : V ⟶ V ⊗ Rep.trivial R (GA K N) M, ⇑φ.hom = fun v => v ⊗ₜ[R] m := ⟨ArtinAllFieldsProofs.ChainsTensorComparison.io M V m, rfl⟩
    have hl : lin V (V ⊗ Rep.trivial R (GA K N) M) (fun v => v ⊗ₜ[R] m) = ArtinAllFieldsProofs.ChainsTensorComparison.io M V m := by
      unfold lin
      rw [dif_pos hx]
      ext v
      exact congrFun hx.choose_spec v
    rw [hl]
    exact ArtinAllFieldsProofs.ChainsTensorComparison.th_tmul X S A V n x m
  · exact ArtinAllFieldsProofs.ChainsTensorComparison.inv_square _ _ (by rw [ArtinAllFieldsProofs.ChainsTensorComparison.thIso_hom]; exact ArtinAllFieldsProofs.ChainsTensorComparison.thHom_carries X S A M V Z)

theorem chains_baseChange [IsSt p R] [IsSt p R'] (lev : IsLev p S) (hA : A = ∅ ∨ A = .univ) (φ : R →+* R') :
    ∃ e : ∀ (V : RepCochainComplex R (GA K N)) (V' : RepCochainComplex R' (GA K N)), ComplexBaseChangeData φ V V' → (∀ n, IsMod S (V.X n)) →
      ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj ((tot (chains X S (idRel N R S) A)).obj V) ≅ (tot (chains X S (idRel N R' S) A)).obj V'),
      (∀ (V W : RepCochainComplex R (GA K N)) (V' W' : RepCochainComplex R' (GA K N)) (b : ComplexBaseChangeData φ V V') (c : ComplexBaseChangeData φ W W') hV hW (f : V ⟶ W) (f' : V' ⟶ W'),
        (∀ n v, (c.η n).f ((f.f n).hom v) = (f'.f n).hom ((b.η n).f v)) →
        (ArtinAllFields.OperatorCalculus.tens φ).cx.map ((tot (chains X S (idRel N R S) A)).map f) ≫ (e W W' c hW).hom =
          (e V V' b hV).hom ≫ (tot (chains X S (idRel N R' S) A)).map f') ∧
      ∀ V V' b h, Carries (e V V' b h).hom
        (fun Z : Oper N R X S => (ArtinAllFields.OperatorCalculus.tens φ).cx.map ((totMap (Z.nat (idRel N R S) A)).app V))
        fun Z => (totMap ((Z.push φ S).nat (idRel N R' S) A)).app V' := by
  obtain ⟨e, nat, ops⟩ := ArtinAllFieldsProofs.ChainsBaseChange.exists_baseChange_totalMap (φ := φ) X hA (S := S)
  exact ⟨fun V V' b h => e V V' b fun n => ⟨(h n).smooth, (h n).at_⟩,
    fun V W V' W' b c hV hW f f' k => nat V W V' W' b c _ _ f f' k, fun V V' b h => ops V V' b _⟩

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
