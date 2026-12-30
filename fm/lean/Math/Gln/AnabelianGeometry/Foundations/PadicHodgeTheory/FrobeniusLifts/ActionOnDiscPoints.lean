import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ExistenceStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FrobeniusLiftPushPlace : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y) σ, IsIsometryFixingField k σ → (∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) →
  ∀ s : ∀ i, ConstantPreservingAut₃ B (U.L i), (∀ i, IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ (2 * f)) (s i) ∧ ∀ x, (s i).σ (algebraMap _ _ (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x))) →
  ∀ j (z : B), ‖z‖ < 1 → HPlace.push (s (X.w j).1) (U.Q j z) = U.Q j (z ^ l ^ (2 * f))
def CoverFrobeniusOnPoints : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∃ φ : U.C.toCe.Q →+ U.C.toCe.Q, (∀ g ∈ U.C.toCe.G 1, φ g ∈ U.C.toCe.G 1) ∧
    (∀ j (y : B), ‖y‖ < 1 → φ (U.C.toCe.cl (U.C.pt j y)) = U.C.toCe.cl (U.C.pt j (y ^ l ^ (2 * f)))) ∧
    ∀ z n, U.C.toCe.at (U.ψ (S.V.π z)) n = φ (U.C.toCe.at (U.ψ z) n)

theorem pic_push_df {K L : Type} [Field K] [Field L] [Algebra K L] (s : ConstantPreservingAut₃ K L) (Q Q' : HPlace K L) :
    Pic.push s (df Q Q') = df (HPlace.push s Q) (HPlace.push s Q') := by
  simp only [Pic.push, df, QuotientAddGroup.map_mk, HDiv.push, map_sub, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single]

theorem frobeniusLiftPushClasses_of_pushPlace (hW1 : W1) (hN : N1) (hPq : FrobeniusLiftPushPlace) (hPc : CoverFrobeniusOnPoints) : FrobeniusLiftPushClasses := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq s hs z n i
  obtain ⟨φ, hφG, hφpt, hφψ⟩ := hPc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  have hq : l ^ (2 * f) ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  let H : AddSubgroup U.C.toCe.Q := AddSubgroup.closure {x | ∃ j y, ‖y‖ < 1 ∧ x = U.C.toCe.cl (U.C.pt j y)}
  have hHG : H ≤ U.C.toCe.G 1 := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨j, y, hy, rfl⟩
    have hU : U1 (U.C.pt j y) := principalUnit_pt U.C j hy
    exact AddSubgroup.subset_closure ⟨_, ⟨hU, hU.le⟩, rfl⟩
  let φ' : U.C.toCe.G 1 →+ U.C.toCe.G 1 := (φ.comp (U.C.toCe.G 1).subtype).codRestrict _ (fun g => hφG g.1 g.2)
  let F1 : U.C.toCe.G 1 →+ Pic B (U.L i) := (Pi.evalAddMonoidHom _ i).comp (U.m.comp φ')
  let F2 : U.C.toCe.G 1 →+ Pic B (U.L i) := (Pic.push (s i)).comp ((Pi.evalAddMonoidHom _ i).comp U.m)
  have hgen : H ≤ (AddMonoidHom.eqLocus F1 F2).map (U.C.toCe.G 1).subtype := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x ⟨j, y, hy, rfl⟩
    have hmem : U.C.toCe.cl (U.C.pt j y) ∈ U.C.toCe.G 1 := hHG (AddSubgroup.subset_closure ⟨j, y, hy, rfl⟩)
    refine ⟨⟨_, hmem⟩, ?_, rfl⟩
    have hyq : ‖y ^ l ^ (2 * f)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hq
    have hmq : U.C.toCe.cl (U.C.pt j (y ^ l ^ (2 * f))) ∈ U.C.toCe.G 1 := by
      rw [← hφpt j y hy]; exact hφG _ hmem
    have e1 : φ' ⟨_, hmem⟩ = ⟨_, hmq⟩ := Subtype.ext (hφpt j y hy)
    show F1 _ = F2 _
    simp only [F1, F2, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
    rw [e1, (U.pt j _ hyq).1, (U.pt j y hy).1]
    by_cases hi : i = (X.w j).1
    · subst hi
      rw [Pi.single_eq_same, Pi.single_eq_same, pic_push_df, hPq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs j y hy,
        hPq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs j 0 (by simp), zero_pow hq]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  have key : ∀ g : U.C.toCe.G 1, g.1 ∈ H → U.m (φ' g) i = Pic.push (s i) (U.m g i) := by
    intro g hg
    obtain ⟨g', hg', hgg⟩ := hgen hg
    have : g' = g := Subtype.ext hgg
    subst this
    exact hg'
  have hgH : ((U.ψ z).1 n).1 ∈ H := classes_le_closure_point_classes hW1 hN U.C ((U.ψ z).1 n).2
  have e2 : (U.ψ (S.V.π z)).1 n = φ' ((U.ψ z).1 n) := Subtype.ext (hφψ z n)
  unfold TiltedModelCover.mu
  rw [e2]
  exact key _ hgH
end PadicSections.G.LocalCurveModels
