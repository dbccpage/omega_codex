import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedLaws.FibreReduction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.TwistedQuotient
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.TwistedBound
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.PatchedLaws
open CategoryTheory _root_.ArtinAllFields.Cx Sh ArtinAllFields.Zeta ArtinAllFieldsProofs.StepFrameModP ArtinAllFieldsProofs.FineGroupModule
variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B)

theorem exists_bound (pos : n ≠ 0) (s : ℕ) : ∃ b : ℕ, ∀ (R k : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] [CommRing k] [Algebra ℤ_[p] k] (φ : R →+* k) (S) (δ : Fin n → (Af K)ˣ →* Rˣ) (V),
    Function.Surjective φ → (p : k) = 0 → IsChar p S δ → S.ncard ≤ s → 𝔫.IsBasic S V → ∀ j < -(b : ℤ), ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj ((lowChainFunctor X S B δ).obj V)).ExactAt j := by
  refine (exists_bound_low_tw X 𝔫 s).imp fun b h R k _ _ _ _ _ φ S δ V su ch hδ le ⟨ι, ⟨e⟩⟩ j lt => ?_
  have cl : IsClassFn S ⇑(1 : (Af K)ˣ →* Rˣ) := ⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have g := (quo_core_gen X 𝔫 pos hδ.lev le_rfl hδ cl ι φ su (χ := 1) (.of_constant _ fun _ _ => rfl) fun _ => by simp).goodLow
  obtain ⟨a⟩ := red_of_same X (same X 𝔫 δ e hδ hδ.lev le_rfl pos) (A := X.allow S (⟨∅, ∅⟩ : Types)) (by ext I; simp [Side.allow]) (piTw_one ..) g.good.1
  obtain ⟨a, -⟩ := a.exists_over g.hom g.good.2 g.tgt.dg (have := IsSt.artinian p (R := R); IsNoetherian.noetherian _)
  exact exactAt_of_red su a (h k _ S S _ _ ch hδ.lev hδ.lev le_rfl le (FrameConstruction.cls_map cl (Units.map (φ : R →* k))) _ (by omega))

theorem fibre_exact (pos : n ≠ 0) (s : ℕ) : ∃ b : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] [IsLocalRing R] (S) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ j < -(b : ℤ), ((ArtinAllFields.OperatorCalculus.tens (IsLocalRing.residue R)).cx.obj ((lowChainFunctor X S B (Fin.init δ)).obj (𝔫.basic R S R))).ExactAt j :=
  (exists_bound X 𝔫 pos s).imp fun _ h R _ _ _ _ S _ hδ le => h R _ _ S _ _ IsLocalRing.residue_surjective
    (by simpa using (IsSt.nil (p := p) (R := R)).map (IsLocalRing.residue R)) ⟨hδ.1, hδ.2, fun _ => hδ.3 _⟩ le ⟨Unit, isBasic_one 𝔫⟩

end ArtinAllFields.EF.BlockStep₂.PatchedLaws
