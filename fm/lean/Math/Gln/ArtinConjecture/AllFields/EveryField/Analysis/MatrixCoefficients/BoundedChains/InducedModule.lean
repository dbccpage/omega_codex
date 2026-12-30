import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Value
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory MonoidalCategory Sh _root_.ArtinAllFields.Cx HomologicalComplex
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At)
variable {p N M : ℕ} [Fact p.Prime] [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A G : Type} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A} {𝔲 : Set (Pl D.K)} {L : At N G 𝔲}
  {J : Subgroup G} {B : StageIndex₂ → Type} [∀ i, Ring (B i)] [∀ i : StageIndex₂, Algebra (R i.1) (B i)] {σ : ∀ i, G → B i} (odd : p ≠ 2) (ok : y.Ok)
include odd ok

theorem sharp_tame {τ : Tower N D.K R} {V : ∀ i : StageIndex₂, Rep.{0} (R i.1) (GA D.K N)} (η : ∀ i, one.obj (V i) ≅ τ i) :
    ∃ (C : Tower N D.K R) (e : ∀ i, (onComplexes (tensorLeft (V i))).obj (C i) ≅ (D.sharp y).obj τ i), (∀ᶠ i in StageUltrafilter₃, ∀ a, IsMod (wild p D.K)ᶜ ((C i).X a)) ∧
      ∀ (f : τ ⟶ τ) (T : ∀ i, V i ⟶ V i), (∀ i, one.map (T i) ≫ (η i).hom = (η i).hom ≫ f i) → ∀ i, left (T i) (C i) ≫ (e i).hom = (e i).hom ≫ (D.sharp y).map f i := by
  have := exists_tame D y V
  generalize D.sharp y = Φ at this
  choose C ε mod comm using this
  let τ' : Tower N D.K R := fun i => one.obj (V i)
  let e : τ' ≅ τ := Pi.isoMk η
  refine ⟨C, fun i => ε i ≪≫ Pi.isoApp (Φ.mapIso e) i, (D.isChart ok).mono fun i c => mod i _ ?_, fun f T h i => ?_⟩
  · have := ok.ring i.1
    have m : IsMod (D.lev S i.2 \ wild p _) (D.chartMod y i) := D.lev_diff S i.2 ▸ c.isMod odd
    exact ⟨m.1, m.2, fun g => by rw [← m.3, part_part, Set.inter_eq_left.2 (Set.diff_subset_compl _ _), m.3]⟩
  have sq : CommSq (W := τ') (X := τ') (fun i => one.map (T i)) e.hom e.hom f := ⟨funext h⟩
  exact (((CommSq.mk (comm i T)).vert_comp ((sq.map Φ).map (Pi.eval _ i))).w :)

theorem val_sharp (ae : FactorsThroughGerm x) (le : 𝔲 ⊆ wild p D.K) (I : ∀ i : StageIndex₂, EF.Op.TestVectors₂.Ind (R i.1) L J (σ i)) {V : ∀ i : StageIndex₂, Rep.{0} (R i.1) (GA D.K N)} (hV : ∀ i, V i = (I i).V)
    (ret : ∀ i : StageIndex₂, HasRet D.X (D.lev S i.2) M (V i)) (Ψ : Tower N D.K R ⥤ Tower N D.K R) (τ) (η : ∀ i, one.obj (V i) ≅ Ψ.obj τ i) 
    (Φ) (hΦ : D.sharp y = Φ) (P : Tower N D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx A) (O : D.Ops N S R → End P) (hP : P = patch D.X (D.lev S) x (fun i => idRel N _ (D.lev S i.2)) ⊥)
    (hO : HEq O (patchOp D.X (D.lev S) x (fun i => idRel N _ (D.lev S i.2)) ⊥)) (k) :
    ∀ (v : ((Ψ ⋙ Φ ⋙ P).obj τ).homology k) (φ : ((Ψ ⋙ Φ ⋙ P).obj τ).homology k →ₗ[A] A),
    ∃ Val, IsVal (X := D.X) (S := D.lev S) (L := L) (J := J) (σ := σ) M x
      (fun T => φ ((homologyMap (NatTrans.app (F := Ψ ⋙ Φ ⋙ P) (G := Ψ ⋙ Φ ⋙ P) (Functor.whiskerLeft (Ψ ⋙ Φ) (O T)) τ) k).hom v))
      (fun H n b => ∃ f : τ ⟶ τ, (∀ h, n * φ ((homologyMap ((Ψ ⋙ Φ ⋙ P).map f) k).hom h) = b * φ h) ∧ ∀ i, ∃ T T', HEq T T' ∧
        (IsHeckeEndomorphism (H i) (I i) T ∧ (Function.support fun q : G ⧸ J => H i q.out).Finite) ∧ one.map T' ≫ (η i).hom = (η i).hom ≫ Ψ.map f i) Val := by
  obtain rfl := funext hV
  have := sharp_tame D odd ok η
  rw [hΦ] at this
  obtain ⟨C, e, mod, comm⟩ := this
  have key (τ : Tower N D.K R) (e : ∀ i, (onComplexes (tensorLeft (I i).V)).obj (C i) ≅ τ i) : ∀ (v : (P.obj τ).homology k) (φ : (P.obj τ).homology k →ₗ[A] A),
      ∃ Val, IsVal (X := D.X) (S := D.lev S) (L := L) (J := J) (σ := σ) M x (fun T => φ ((homologyMap ((O T).app τ) k).hom v))
      (fun H n b => ∃ f : τ ⟶ τ, (∀ h, n * φ ((homologyMap (P.map f) k).hom h) = b * φ h) ∧
        ∀ i, ∃ T, IsHeckeEndomorphism (H i) (I i) T ∧ (Function.support fun q : G ⧸ J => H i q.out).Finite ∧ left T (C i) ≫ (e i).hom = (e i).hom ≫ f i) Val := by
    subst hP; obtain rfl := eq_of_heq hO
    exact exists_val D.X (S := D.lev S) (M := M) ae le I ret (τ := τ) mod e (k := k)
  intro v φ
  obtain ⟨Val, h⟩ := key (Φ.obj (Ψ.obj τ)) e v φ
  refine ⟨Val, h.1, h.2, h.3, h.4, h.5, ?_⟩
  rintro H m b a Z Z' ⟨f, eig, ex⟩
  choose T T' q hk c using ex
  obtain rfl : T = T' := funext fun i => eq_of_heq (q i)
  exact h.6 ⟨Φ.map (Ψ.map f), eig, fun i => ⟨_, (hk i).1, (hk i).2, comm _ T c i⟩⟩

end ArtinAllFields.EF.An.Core
