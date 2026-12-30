import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.CoefficientVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypotheses

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem et_closed (apply_eq_root_pow_mul : KummerStatement) {S : gaussFieldSetting p CC} {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC}
    (hK : isKummerData S ε r κ) (hD : isLogDerivations S D) {P : isometricAutFixing S.FF → ℤ_[p]} (hP : Hom S.FF P)
    (j l : Fin S.g) : D l (eta S ε D P j) = D j (eta S ε D P l) := by
  obtain ⟨β, x', hβ, he⟩ := et_beta hK hP
  obtain ⟨f, rf, κf, hf⟩ := apply_eq_root_pow_mul p CC S ε P hK.1 hP
  have hd : isKummerApproxData S ε (h := 1) (fun _ => P) (fun _ => f) (fun _ => rf) (fun _ => κf)
      (fun _ _ => 0) :=
    ⟨fun _ k => hf k, fun _ _ => ⟨S.C'.zero_mem, by simp⟩⟩
  have hM := logDerivLimitTheoremOfKummerData_thm p CC S ε r κ D 1 _ _ _ _ _ hK hD hd
  have hl : isLogDerivLimit (h := 1) D (fun _ => f) (fun (_ : Fin 1) i => eta S ε D P i) := by
    intro _ i
    rw [et_eta_eq apply_eq_root_pow_mul hK hD hP hβ he]
    exact et_tendsto_beta hK hD hβ he ⟨rf, κf, hf⟩ i
  exact (hM.2 _ hl).1 0 j l

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
