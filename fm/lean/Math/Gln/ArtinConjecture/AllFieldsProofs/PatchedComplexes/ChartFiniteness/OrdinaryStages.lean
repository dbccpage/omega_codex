import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.OrdinaryChartComplex.FreeTerms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem stage_ord (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) : ∃ r : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n,
    ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1)) (𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj (D.ordWild y) i))) n (r n) := by
  obtain ⟨A₀, hA, h₀⟩ : ∃ A₀ : Set (Pos D.K), (A₀ = ∅ ∨ A₀ = .univ) ∧ ∀ m, 𝒜 m = A₀ := by
    rcases h𝒜 with rfl | rfl
    exacts [⟨_, .inl rfl, fun _ => rfl⟩, ⟨_, .inr rfl, fun _ => rfl⟩]
  obtain ⟨r, hr⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.fibre_const (N := N) D.X A₀ hA
  refine ⟨r, ?_⟩
  filter_upwards [ArtinAllFieldsProofs.BlockStagewiseFiniteness.fibre_ord_iso D ok h𝒜, ArtinAllFieldsProofs.OrdinaryStageTerms.terms D (𝒜 := 𝒜) ok] with i hf ht n
  have := (ok.ring i.1).isLocal
  have := (ok.ring i.1).artinian
  let _ : Algebra ℤ_[p] (ResidueField (R i.1)) := ((residue (R i.1)).comp (algebraMap ℤ_[p] (R i.1))).toAlgebra
  have : CharP (ResidueField (R i.1)) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using ((ok.ring i.1).nil.map (residue (R i.1))).eq_zero)
  obtain ⟨e⟩ := hf
  refine ArtinAllFieldsProofs.BlockStagewiseFiniteness.rankAt_of_fibre _ ht.1 ⟨0, ht.2⟩ r (fun j => ?_) n
  rw [h₀] at e ⊢
  obtain ⟨fin, le⟩ := hr (ResidueField (R i.1)) j
  let eH := (HomologicalComplex.homologyMapIso e j).toLinearEquiv
  exact ⟨Module.Finite.equiv eH.symm, eH.finrank_eq.le.trans le⟩

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
