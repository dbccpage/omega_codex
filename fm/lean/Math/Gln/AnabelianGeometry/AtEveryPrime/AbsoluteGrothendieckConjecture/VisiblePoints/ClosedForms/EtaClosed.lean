import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.EtaClosed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement

namespace AbsoluteGrothendieck.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W72.Eta

noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem eq_zero_of_weight_one_zero_forms_vanish_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (z : PtAtEveryPrime M) (y : Fin M.h → z.G.CC) (hy1 : ∀ j, z.G.frm (z.c j) y = 0)
    (hy0 : ∀ c, M.FormHasWeight 0 c → z.G.frm c y = 0) : y = 0 := by
  classical
  obtain ⟨-, act, c, up, U, hP, -, hB, hcz, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have hHT := hB.1
  let u : Fin M.e → Fin M.h → ℂ_[p] := fun l i => up l (Pi.single i 1)
  have hu : ∀ l, M.FormHasWeight 0 (u l) := fun l =>
    form_mem_weight_zero_of_equivariant hP (up l) (hHT.2.2.2.1 l) fun σ hσ a => hHT.2.2.2.2.2.2.1 σ hσ l a
  let A : Fin (M.d + 1) ⊕ Fin M.e → Fin M.h → ℂ_[p] := Sum.elim z.c u
  have hcs : ∀ j i, c j (Pi.single i 1) = z.c j i := fun j i => by
    rw [← toV_single_one₄, hcz, form_single_one₃]
  have hA : LinearIndependent ℂ_[p] A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∀ i, ∑ j, g (Sum.inl j) * z.c j i + ∑ l, g (Sum.inr l) * u l i = 0 := fun i => by
      have := congrFun hg i
      simpa [Finset.sum_apply, Fintype.sum_sum_type, A] using this
    obtain ⟨h1, h2⟩ := hHT.2.2.2.2.2.2.2 (fun j => g (Sum.inl j)) (fun l => g (Sum.inr l)) fun a => by
      simp only [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c _) (hHT.2.2.1 _) a,
        AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (up _) (hHT.2.2.2.1 _) a, hcs, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin M.e))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have e3 : ∑ j, g (Sum.inl j) * (algebraMap ℚ_[p] ℂ_[p] (a i) * z.c j i) =
          algebraMap ℚ_[p] ℂ_[p] (a i) * ∑ j, g (Sum.inl j) * z.c j i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have e4 : ∑ l, g (Sum.inr l) * (algebraMap ℚ_[p] ℂ_[p] (a i) * up l (Pi.single i 1)) =
          algebraMap ℚ_[p] ℂ_[p] (a i) * ∑ l, g (Sum.inr l) * u l i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e3, e4, ← mul_add, hg' i, mul_zero]
    intro r
    cases r with
    | inl j => exact congrFun h1 j
    | inr l => exact congrFun h2 l
  refine GaussFieldAbelConverse.GaloisRestriction.re_lin z.G.io A (eq_zero_of_linearIndependent_rows A hA (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])) y
    fun r => ?_
  cases r with
  | inl j => exact hy1 j
  | inr l => exact hy0 (u l) (hu l)

theorem exists_derivation_eta_closed_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.Cl x) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
      (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D ∧
      F.natDegree ≤ M.R ∧ (∀ i k, z.eta x i k ∈ L) ∧
      ∀ i k l, D l (z.eta x i k) / z.G.θ l = D k (z.eta x i l) / z.G.θ k := by
  obtain ⟨-, ⟨c0, c00, hl⟩, -⟩ := hC X M z
  obtain ⟨hG, -, -, -, L, x0, F, hL, hdeg, hfix, hmem⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  have hEq : ∀ τ : isometricAutFixing L, Eqv z.β x (τ.1 x) := fun τ => (hfix (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)).mp τ.2.2
  have h2 := hom_comp_fixingAutInclusion (baseField_le_of_genOver hL) hG fun σ τ => et_P_mul_atEveryPrime z (et_inj_atEveryPrime z c00 hl) (hEq σ) (hEq τ)
  obtain ⟨⟨D, hD⟩, h3⟩ := (hH _ M.h z.G).2.2 _ _ _ hL
  have h4 : ∀ i k, z.eta x i k * z.G.θ k = GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D
      (fun σ => z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) i) k := (h3 _ _ (fun _ => rfl) h2).2 D hD
  have hsym := fun i => ((GaussFieldAbelConverse.etaFormProperties_holds₂ p z.G.CC (z.G.ext hL) _ _ _ D (isKummerData_ext hEx.1 hL) hD).1 _ (h2 i)).2.2.2.2.1
  have dθ : ∀ l k : Fin (M.d + 1), D l (z.G.θ k) = if l = k then z.G.θ k else 0 := fun l k =>
    (hD l).2.2.2.2.1 k
  have dm : ∀ l : Fin (M.d + 1), ∀ a ∈ L, ∀ b ∈ L, D l (a * b) = a * D l b + b * D l a := fun l => (hD l).2.2.1
  have hθ : ∀ k, z.G.θ k ∈ L := fun k => baseField_le_of_genOver hL (et_θ_mem z.G k)
  refine ⟨L, x0, F, hL, D, hD, hdeg.le, hmem, fun i k l => ?_⟩
  by_cases hkl : l = k
  · subst hkl; rfl
  · have e1 : D l (z.eta x i k * z.G.θ k) = D k (z.eta x i l * z.G.θ l) := by
      rw [h4, h4]; exact hsym i k l
    rw [dm l _ (hmem i k) _ (hθ k), dm k _ (hmem i l) _ (hθ l), dθ, dθ, if_neg hkl,
      if_neg (Ne.symm hkl), mul_zero, mul_zero, zero_add, zero_add] at e1
    rw [div_eq_div_iff (gaussField_theta_ne_zero₂ l) (gaussField_theta_ne_zero₂ k)]
    linear_combination e1

end

theorem closedFormSeparationReduction_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : ClosedFormSeparationReductionAtEveryPrime p := fun hEx hH hC _ _ z =>
  ⟨eq_zero_of_weight_one_zero_forms_vanish_atEveryPrime hEx z, fun x hx => exists_derivation_eta_closed_atEveryPrime hEx hH hC z x hx⟩

end

end AbsoluteGrothendieck.W80.Clo
