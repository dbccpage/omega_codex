import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.IntegralVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.CosetRepresentatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.SeriesOnBand
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.LinearCombinations
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IntertwiningMaps.Invariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandEigenformPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem sat_sum (hc : AdelicGLComponentProperties k n) (hcos : St_cos) (hh : SphericalHeckeGeneratorsCommute) {w : Pl k} {a : Multiset ℂ} {φ : G k n → ℂ} (h : Sat w φ a) {N : ℕ} (c : ℂ)
    (z : Fin N → G k n) (hz : ∀ j, gv w (z j) ∈ KO w n) : Sat w (fun g => ∑ j, c * φ (g * z j)) a := by
  have : ∀ s : Finset (Fin N), Sat w (fun g => ∑ j ∈ s, c * φ (g * z j)) a := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨h.1, fun _ _ _ => by simp, fun ϖ _ i _ g => by simp [hecke]⟩
    | insert j s hj ih =>
      have := GeneralLinearForms.GodementJacquet.DescentByCuspPairing.sat_lin hcos c (GeneralLinearForms.GodementJacquet.ConvolutionCommutation.satake_right_translate hc hh w a φ h (z j) (hz j)) ih
      convert this using 1
      funext g
      simp [Finset.sum_insert hj]
  exact this Finset.univ

theorem main : AdelicBasicFactsHold → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → ConverseTheoremPreliminaries.St_pure → SphericalFormNonzeroSatake → SphericalBandIntegrablePairing := by
  intro K _ _ _ hP hE k _ _ _ _ m h0 T D a b cD iD lD
  induction T using Finset.induction_on with
  | empty => exact fun _ H φ hφ p => H φ hφ (fun _ => 0) p (by simp)
  | insert u T hu ih =>
    intro hinv H
    refine ih (fun w hw => hinv w (Finset.mem_insert_of_mem hw)) fun φ hφ β p hs => ?_
    have C := K.cmp k m
    have := SupportCuttingStep.proper (K.bas k) u
    let U : Subgroup (GL (Fin m) (u.adicCompletion k)) :=
      { carrier := {y | ∀ g, φ (g * finitePlaceEmbedding u y) = φ g}
        mul_mem' := fun {x y} hx hy g => by rw [map_mul, ← mul_assoc, hy, hx]
        one_mem' := fun g => by rw [map_one, mul_one]
        inv_mem' := fun {x} hx g => by
          have := hx (g * finitePlaceEmbedding u x⁻¹)
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
          exact this.symm }
    obtain ⟨N, x, N0, xK, hx⟩ := ScalarMatricesCentral.reps (KO u m) U (ZonalSphericalFunction.isCompact_integralGL₈ C u)
      (hP k m h0 φ hφ u (Fin 0) ∅ (fun _ => 0) (fun _ => 1) p).1
    have Nc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
    set ψ : G k m → ℂ := fun g => ∑ j, (N : ℂ)⁻¹ * φ (g * finitePlaceEmbedding u (x j)) with hψd
    have fixed : ∀ y ∈ KO u m, ∀ g, ψ (g * finitePlaceEmbedding u y) = ψ g := fun y hy g => by
      have := hx (fun a => (N : ℂ)⁻¹ * φ (g * finitePlaceEmbedding u a)) (fun a _ b hb => by
        show _ * φ (g * finitePlaceEmbedding u (a * b)) = _
        rw [map_mul, ← mul_assoc, hb (g * finitePlaceEmbedding u a)]) y hy
      simpa only [hψd, map_mul, mul_assoc] using this
    have hI := fun j => VanishingFromTranslateRelation.itg {g | lnd g ∈ Set.Icc a b} D φ (lD a b) hφ (finitePlaceEmbedding u (x j))
    refine VanishingFromTranslateRelation.sums {g | lnd g ∈ Set.Icc a b} D φ (r := 1) N0 (fun _ => 1) (fun j => finitePlaceEmbedding u (x j)) (fun _ => ψ) (fun g => ?_) (fun j => ?_) hI
      (fun _ => ?_) (fun _ => ?_)
    · simp only [hψd, one_mul, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, Finset.mul_sum, mul_inv_cancel_left₀ Nc]
    · have l0 : lnd (finitePlaceEmbedding u (x j) : G k m) = 0 := by
        rw [BandIdentitySeriesBounds.logDet_localEmbed K.cmp K.ln, EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (K.bas k) u _ (xK j), Real.log_one]
      have := BandIdentityComparison.bshift K (fun h => D h * φ h) (cD.mul hφ.cont).measurable (fun γ g hγ => by
        simp only [iD γ g hγ]; rw [show rat γ * g = GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g from rfl, hφ.inv]) (finitePlaceEmbedding u (x j)) a b
      rw [l0, add_zero, add_zero] at this
      simp only [hinv u (Finset.mem_insert_self u T) _ (xK j)] at this
      rw [one_mul]
      exact this
    · have e : (fun g => D g * ψ g) = fun g => ∑ j, (N : ℂ)⁻¹ * (D g * φ (g * finitePlaceEmbedding u (x j))) := funext fun g => by
        rw [hψd, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact integrable_finsetSum _ fun j _ => (hI j).const_mul _
    · by_cases z : ψ = 0
      · simp [z]
      obtain ⟨hψ, pψ⟩ := (hP k m h0 φ hφ u (Fin N) Finset.univ (fun _ => (N : ℂ)⁻¹) x p).2 ψ (fun g => rfl) z
      obtain ⟨β', s1, s2⟩ := hE k u ⟨m, h0, ψ, hψ⟩ ψ ⟨hψ, pψ.1.mono fun v ⟨a, h⟩ => ⟨a, h, h⟩, pψ.2.1⟩ fixed
      refine H ψ hψ (Function.update β u β') pψ fun w hw => ?_
      by_cases e : w = u
      · subst e; rw [Function.update_self]; exact ⟨s1, s2⟩
      · rw [Function.update_of_ne e]
        have hw' := (Finset.mem_insert.1 hw).resolve_left e
        exact ⟨sat_sum C K.cos K.hcm (hs w hw').1 _ _ fun j => by rw [(C.jF u _).2.2 w e]; exact one_mem _, (hs w hw').2⟩

end GeneralLinearForms.Proofs₂.BandEigenformPairing
