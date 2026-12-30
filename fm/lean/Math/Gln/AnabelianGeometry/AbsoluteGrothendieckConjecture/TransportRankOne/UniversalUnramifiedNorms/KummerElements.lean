import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.WedgeRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.KummerLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.ContinuousHomomorphisms

namespace AbsoluteGrothendieck.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.GaussFieldAbelConverse
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem sz_eta_sum (hEta : EtaFormProperties) (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) {D : Fin S.g → CC → CC}
    (hD : isLogDerivations S D) {h : ℕ} (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (hP : ∀ i, Hom S.FF (P i))
    (l : Fin h → ℤ_[p]) (s : Finset (Fin h)) :
    Hom S.FF (fun σ => ∑ i ∈ s, l i * P i σ) ∧
      ∀ k, eta S ε D (fun σ => ∑ i ∈ s, l i * P i σ) k = ∑ i ∈ s, S.zp (l i) * eta S ε D (P i) k := by
  obtain ⟨r, κ, hK⟩ := Ch.exists_isKummerData_of_compatibleRoots S hε
  have hE := (hEta p CC S ε r κ D hK hD).2.1
  have h0 : Hom S.FF (fun _ => (0 : ℤ_[p])) :=
    ⟨fun _ _ => by simp, fun k => ⟨∅, fun s hs => by simp at hs, fun _ _ _ => rfl⟩⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using h0, fun k => ?_⟩
    have := (hE _ _ 0 0 h0 h0).2 k
    simpa using this
  | insert i s hi ih =>
    have := hE _ _ (l i) 1 (hP i) ih.1
    simp only [one_mul, map_one] at this
    simp only [Finset.sum_insert hi]
    exact ⟨this.1, fun k => by rw [this.2 k, ih.2 k]⟩

theorem norm_eta_le_of_kummer_element (hEta : EtaFormProperties) (S : gaussFieldSetting p CC) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) {D : Fin S.g → CC → CC}
    (hD : isLogDerivations S D) (Q : isometricAutFixing S.FF → ℤ_[p]) (hQ : Hom S.FF Q) (n : ℕ) (a γ : CC) (k : Fin S.g)
    (ha : a ≠ 0) (haF : a ^ p ^ n ∈ S.FF)
    (hσ : ∀ σ : isometricAutFixing S.FF, σ.1 a = ε n ^ (PadicInt.toZModPow n (Q σ)).val * a)
    (hd : D k (a ^ p ^ n) = (p : CC) ^ n * γ * a ^ p ^ n) :
    ‖eta S ε D Q k‖ ≤ ((p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1)) + ‖γ‖) * ((p : ℝ)⁻¹) ^ n := by
  obtain ⟨r, κ, hK⟩ := Ch.exists_isKummerData_of_compatibleRoots S hε
  obtain ⟨hE1, hE2, hE3, -⟩ := hEta p CC S ε r κ D hK hD
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hrt : ∀ b : CC, ∃ c : CC, c ^ p = b := fun b => IsAlgClosed.exists_pow_nat_eq b hp
  choose rt hrt using hrt
  have hR := KummerKrasner.isCompatiblePowRoots_rootFamily p rt hrt a n
  have hf0 : a ^ p ^ n ≠ 0 := pow_ne_zero _ ha
  obtain ⟨κf, hκ⟩ := (kummerDataExists_thm p CC S).2.2.1 ε hε _ haF hf0 _ hR
  obtain ⟨hH, hη⟩ := hE3 _ _ κf haF hf0 hR hκ
  have hc : ∀ σ, PadicInt.toZModPow n (κf σ) = PadicInt.toZModPow n (Q σ) := by
    intro σ
    have h1 := hκ σ n
    have h2 : KummerKrasner.compatibleRootSystem₂ p rt a n n = a := by simp [KummerKrasner.compatibleRootSystem₂]
    rw [h2, hσ σ] at h1
    exact (HiggsFieldBound.et_eps_inj hε n (mul_right_cancel₀ ha h1)).symm
  obtain ⟨hH2, hη2⟩ := hE2 Q κf 1 (-1) hQ hH
  have hb := (hE1 _ hH2).2.2.2.2.2 n (fun σ => by
    simp only [one_mul, neg_mul, map_add, map_neg, hc, add_neg_cancel]) k
  rw [hη2 k, hη k, hd, mul_div_assoc, div_self hf0, mul_one, map_one, map_neg, map_one, one_mul] at hb
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e1 : (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1) - n) =
      (p : ℝ) ^ (9 * ((S.F.natDegree : ℝ) - 1)) * ((p : ℝ)⁻¹) ^ n := by
    rw [Real.rpow_sub hp', Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have e2 : ‖(p : CC) ^ n * γ‖ = ‖γ‖ * ((p : ℝ)⁻¹) ^ n := by
    rw [norm_mul, norm_pow, S.norm_p, mul_comm]
  have e3 : eta S ε D Q k = (eta S ε D Q k + -1 * ((p : CC) ^ n * γ)) + (p : CC) ^ n * γ := by ring
  rw [e3, add_mul, ← e1, ← e2]
  exact (norm_add_le _ _).trans (add_le_add hb le_rfl)

end
end AbsoluteGrothendieck.TransportRankOne.S0
