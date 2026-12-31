import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SplittingStatement

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Glue_Cut : Prop := ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h R : ℕ) (β : (Fin h → ℤ_[p]) → CC)
    (T C : Matrix (Fin R) (Fin R) (PowerSeries CC)) (XX : Finset CC), (∀ a, ‖io a‖ = ‖a‖) →
    (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) → (∀ i j, Hol β (T i j) ∧ Hol β (C i j)) →
    (1 - T) * T = (PowerSeries.X : PowerSeries CC) • C →
    (∀ r0 : ℝ, ∃ r : ℝ, r0 ≤ r ∧ ∀ v : Fin R → PowerSeries CC,
      (∃ k, v = (fun i => T i k) ∨ v = Pi.single k PowerSeries.X) →
      ∃ (n : ℕ) (f : Fin n → PowerSeries CC) (y : Fin n → CC) (u : Fin n → Fin R → PowerSeries CC),
        (∀ j, IsHolomorphicOverRadius β r (f j) ∧ y j ∈ XX ∧ ∀ i, IsHolomorphicOverRadius β r (u j i) ∧
          ThetaConnection T (u j) i = (1 + PowerSeries.C (y j) * PowerSeries.X) * u j i) ∧ v = ∑ j, f j • u j) →
    ∃ x w, Split p β T x w

def SenBundleRestrictionSplitsEmb : Prop := ∀ (Fr : completeAlgClosedFieldWithAction p) (S : W4Base p Fr.Cp Fr.G) (io : ℂ_[p] →+* Fr.Cp), (∀ a, ‖io a‖ = ‖a‖) →
    (∀ a, S.ι a = io (GaussFieldAbelConverse.zc p a)) → W4Norm S → S.sDom →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
      (N : leafBundle S L Y), leafBundleRealizesSenData D C C' N → leafBundleDecomposes N →
    ∃ ξ : Fin S.g → PowerSeries Fr.Cp, (∀ i, PowerSeries.constantCoeff (ξ i) = 0) ∧
      MvPowerSeries.subst ξ Y.sF = (PowerSeries.X : PowerSeries Fr.Cp) ∧
      (∀ l, MvPowerSeries.subst ξ (Y.uF l) = (0 : PowerSeries Fr.Cp)) ∧
      (∀ a : Fin S.h → ℤ_[p], MvPowerSeries.subst ξ (Y.ua (toV p a)) = es (S.be (toV p a))) ∧
      ∃ x w, Split p (fun a : Fin S.h → ℤ_[p] => S.be (toV p a))
        (D.T.map fun f => (MvPowerSeries.subst ξ f : PowerSeries Fr.Cp)) x w

end
end AbsoluteGrothendieck.W71
