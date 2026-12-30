import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.SphericalCuspForm
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnipotentCharpolySatake
open NumberField DworkFamily.St
open LocalCorrespondence (lf)

theorem model (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (P : Ideal Zb) (hP : P.IsMaximal)
    (hu : P.under (𝓞 F) = v.asIdeal) :
    ∃ (i : Qb →+* (lf v).Kb) (θ : (lf v).W ≃* WeilDeligneTheory.WW F P), RegularReciprocity.St.Over v i ∧
      (∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1) ∧ (∀ w, WeilDeligneTheory.deg F P (θ w).1 = LocalCorrespondence.LF.deg w) ∧
      ∀ z : Zb, z ∈ P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1 := by
  let pt : WeilDeligneTheory.Pt := ⟨F, inferInstance, v, P, hP, hu⟩
  let c : pt.K ≃+* (LocalCorrespondence.lf v).K := RingEquiv.refl _
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) pt c ⟨fun _ => rfl, rfl⟩
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  exact ⟨ι', θ', fun a => alg' a, fun w z => eq' w z, fun w => deg' w, ind'⟩

theorem deg_mul {x : LocalCorrespondence.LF} (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow {x : LocalCorrespondence.LF} (a : x.W) (m : ℤ) : LocalCorrespondence.LF.deg (a ^ m) = m * LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem exists_weilDeligne_relation {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n}
    {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {V : LocalCorrespondence.WD (lf v) n} (hN : V.N = 0) (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) :
    ∃ u X : GL (Fin n) ℂ, IsNilpotent (u.val - 1) ∧ (∀ w, Commute u.val (V.ρ w)) ∧
      ∀ w g, RegularReciprocity.St.IsWeilGroupImage i w g → (ρ g).val.map ι * X.val = X.val * (V.ρ w * (u ^ (-LocalCorrespondence.LF.deg w)).val) := by
  obtain ⟨Φ, t, u, X, hΦ, -, -, -, hu, hcomm, -, hmain⟩ := h
  refine ⟨u, X, hu, hcomm, fun w g hg => ?_⟩
  have ha : LocalCorrespondence.LF.deg (Φ ^ (LocalCorrespondence.LF.deg w) * w) = 0 := by
    rw [deg_mul, deg_zpow, hΦ]; ring
  have hw : Φ ^ (-LocalCorrespondence.LF.deg w) * (Φ ^ (LocalCorrespondence.LF.deg w) * w) = w := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have := hmain (-LocalCorrespondence.LF.deg w) _ g ha (hw.symm ▸ hg)
  rw [hw] at this
  simpa [LocalCorrespondence.LF.nrm, hN] using this

end ArtinGaloisProofs.UnipotentCharpolySatake
