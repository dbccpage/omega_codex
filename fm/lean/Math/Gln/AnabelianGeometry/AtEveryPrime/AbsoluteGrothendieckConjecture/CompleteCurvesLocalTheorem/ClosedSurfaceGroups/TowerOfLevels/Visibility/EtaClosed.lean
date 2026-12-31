import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.EtaClosed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.BasisMultiplicityAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.ClassStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta

noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem eq_zero_of_weight_one_zero_forms₂_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (z : PtAtEveryPrime M) (y : Fin M.h → z.G.CC) (hy1 : ∀ j, z.G.frm (z.c j) y = 0)
    (hy0 : ∀ c, M.ClosedFormHasWeight 0 c → z.G.frm c y = 0) : y = 0 := by
  classical
  obtain ⟨-, act, c, up, U, hP, -, hB, hcz, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have hHT := hB.1
  let u : Fin M.e → Fin M.h → ℂ_[p] := fun l i => up l (Pi.single i 1)
  have hu : ∀ l, M.ClosedFormHasWeight 0 (u l) := fun l =>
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

theorem exists_extension_eta_closed₂_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.Cl x) :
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

theorem gaussPointClosednessProperty_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : GaussPointClosednessPropertyAtEveryPrime p := fun hEx hH hC _ _ z =>
  ⟨eq_zero_of_weight_one_zero_forms₂_atEveryPrime hEx z, fun x hx => exists_extension_eta_closed₂_atEveryPrime hEx hH hC z x hx⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta

noncomputable section

theorem gaussPointSecondAuxiliaryProperty_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : GaussPointSecondAuxiliaryPropertyAtEveryPrime p := by
  intro hC1 hR1 hCLO hII n
  classical
  obtain ⟨la, hla, hIIn⟩ := hII n
  refine ⟨la, hla, fun X M M' z z' s x' j0 hRn hfull hlev hx' hE0 hsmall γ hγn hγφ hγE i => ?_⟩
  obtain ⟨L, x0, F, hL, D, hD, hdeg, hmem, hclo⟩ := (hCLO X M' z').2 x' hx'
  obtain ⟨r, Y, -, hη⟩ := (hR1 X M' z' hfull hlev x' hx').1
  have hEf : ∀ m k, z'.E x' m k = r * z'.G.frm (z'.c m) Y * z'.G.frm (z'.c k) Y := fun m k => by
    show ∑ i, z'.G.io (z'.c m i) * z'.eta x' i k = r * (∑ i, z'.G.io (z'.c m i) * Y i) * z'.G.frm (z'.c k) Y
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hη]; ring
  have hioL : ∀ a, z'.G.io a ∈ L := fun a => baseField_le_of_genOver hL (gaussField_constant_mem_subfield z'.G a)
  have hEL : ∀ m k, z'.E x' m k ∈ L := fun m k =>
    show ∑ i, z'.G.io (z'.c m i) * z'.eta x' i k ∈ L from L.sum_mem fun i _ => L.mul_mem (hioL _) (hmem i k)
  let o := s.ι j0
  let e := z'.E x' o o
  have e0 : e ≠ 0 := hE0
  let ys : Fin (M'.d + 1) → z'.G.CC := fun l => z'.E x' l o / e
  have hysL : ∀ l, ys l ∈ L := fun l => L.div_mem (hEL l o) (hEL o o)
  have hyso : ys o = 1 := div_self e0
  have hQ : ∀ (a b c : z'.G.CC), a * e = b * c → a = b * (c / e) := fun a b c h => by
    field_simp
    linear_combination h
  have hEm : ∀ m l, z'.E x' m l = z'.E x' m o * ys l := fun m l =>
    hQ _ _ _ (by simp only [e, hEf]; ring)
  have hηm : ∀ l, z'.eta x' i l = z'.eta x' i o * ys l := fun l =>
    hQ _ _ _ (by simp only [e, hEf, hη]; ring)
  let dd : Fin (M'.d + 1) → z'.G.CC → z'.G.CC := fun l a => D l a / z'.G.θ l
  have hadd : ∀ l, ∀ a ∈ L, ∀ b ∈ L, dd l (a + b) = dd l a + dd l b := fun l a ha b hb => by
    simp only [dd]; rw [(hD l).2.1 a ha b hb, add_div]
  have hmul : ∀ l, ∀ a ∈ L, ∀ b ∈ L, dd l (a * b) = a * dd l b + b * dd l a := fun l a ha b hb => by
    simp only [dd]; rw [(hD l).2.2.1 a ha b hb]; ring
  have hc0 : ∀ l a, dd l (z'.G.io a) = 0 := fun l a => by
    simp only [dd]; rw [(hD l).2.2.2.1 _ ((z'.G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩), zero_div]
  have hcloE : ∀ m k l, dd l (z'.E x' m k) = dd k (z'.E x' m l) := fun m k l => by
    show dd l (∑ i, z'.G.io (z'.c m i) * z'.eta x' i k) = dd k (∑ i, z'.G.io (z'.c m i) * z'.eta x' i l)
    rw [subfield_derivation_sum_const_mul L (dd l) (hadd l) (hmul l) _ _ (fun _ => hioL _) (fun _ => hc0 _ _) (fun i => hmem i k),
      subfield_derivation_sum_const_mul L (dd k) (hadd k) (hmul k) _ _ (fun _ => hioL _) (fun _ => hc0 _ _) (fun i => hmem i l)]
    exact Finset.sum_congr rfl fun i _ => by rw [show dd l (z'.eta x' i k) = dd k (z'.eta x' i l) from hclo i k l]
  have hE00 : ∀ l, dd l e = dd o (e * ys l) := fun l => by
    rw [← hEm o l, hcloE o o l]
  have hcore : ∀ (w : z'.G.CC), w ∈ L → (∀ l, dd l w = dd o (w * ys l)) → ∀ l,
      dd l (w / e) = ys l * dd o (w / e) := fun w hw h l =>
    deriv_div_eq_mul_of_closed_forms L dd hadd hmul o ys hysL hyso w e hw (hEL o o) e0 h hE00 l
  let S : Finset (Fin (M'.d + 1)) := Finset.univ.filter fun l => l ∉ Set.range s.ι
  have hS : ∀ l, l ∈ S ↔ l ∉ Set.range s.ι := fun l => by simp [S]
  have htot : ∑ l, z'.G.θ l * ys l = 0 := by
    have h1 := ((hC1 X M' z').2.2.2.2.2.2.2.2 x' hx').2.1 o
    simp only [ys, mul_div_assoc']
    rw [← Finset.sum_div, h1, zero_div]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ∉ Set.range s.ι)
    (fun l => z'.G.θ l * ys l)
  have hfix : γ (∑ l ∈ Finset.univ.filter (fun l => ¬ l ∉ Set.range s.ι), z'.G.θ l * ys l) =
      ∑ l ∈ Finset.univ.filter (fun l => ¬ l ∉ Set.range s.ι), z'.G.θ l * ys l := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨j, rfl⟩ := not_not.mp (Finset.mem_filter.mp hl).2
    rw [map_mul]
    congr 1
    · rw [← s.φ_θ j, hγφ]
    · exact hγE j
  have hsum : γ (∑ l ∈ S, z'.G.θ l * ys l) = ∑ l ∈ S, z'.G.θ l * ys l := by
    have h2 : ∑ l ∈ S, z'.G.θ l * ys l =
        -∑ l ∈ Finset.univ.filter (fun l => ¬ l ∉ Set.range s.ι), z'.G.θ l * ys l :=
      eq_neg_of_add_eq_zero_left (hsplit.trans htot)
    rw [h2, map_neg, hfix]
  refine hIIn (M.d + 1) (M'.d + 1) z.G z'.G s.ι s.φ s.φ_norm s.mapCompEmbedding s.φ_θ L x0 F hL D hD
    (hdeg.trans hRn) j0 ys S hS (fun l _ => ⟨hysL l, ?_, fun l' _ => ?_⟩) γ hγn hγφ hsum _
    (L.div_mem (hmem i o) (hEL o o)) fun l' _ => ?_
  · show ‖z'.E x' l o / e‖ ≤ la
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr e0)]
    exact hsmall l ((hS l).mp ‹_›)
  · exact hcore _ (hEL l o) (fun l2 => by rw [← hEm l l2, hcloE l o l2]) l'
  · exact hcore _ (hmem i o) (fun l2 => by rw [← hηm l2]; exact hclo i o l2) l'

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_arithmetic_form_torsor_cocycle_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hAr : W71.ArithmeticFormsExistDense p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariantsAtEveryPrime) (z : PtAtEveryPrime M)
    {c0 : ℝ} (c00 : 0 < c0) (hl : ∀ a, c0 * ‖a‖ ≤ ‖z.β a‖)
    (y : z.G.CC) (U0 : Subgroup (padicInertiaSubgroup p)) (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) {ε : ℝ} (ε0 : 0 < ε)
    (hy : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U0 → z.G.IsIsometricAutomorphismOver σ u → ‖z.G.io (chi p u) * σ y - y‖ < ε →
      Eqv z.β y (z.G.io (chi p u) * σ y)) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) (res : isometricAutFixing A.H →* A.U) (ρ : GaussFieldAbelConverse.Rep A.U M.h) (P : isometricAutFixing A.H → M.B),
      A.io = z.G.io ∧ A.U ≤ U0 ∧ A.U ≤ X.H0 ∧ GaussFieldAbelConverse.IsRes A res ∧ (∀ a, Continuous fun u : A.U => ρ u a) ∧ GaussFieldAbelConverse.Clean ρ ∧
      GaussFieldAbelConverse.Coc A res ρ P ∧ (∀ τ : isometricAutFixing L, P (GaussFieldAbelConverse.inc A τ) = z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)) ∧
      (∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y)) ∧
      ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V, X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := by
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a h => et_inj_atEveryPrime z c00 hl (h.trans (et_zero_atEveryPrime z).symm)
  obtain ⟨-, act, c, up, U, hP, -, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨L, x0, F, hL, A, hio, hU, hn⟩ := hAr _ z.G (U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity))
    ((hU0.inter act.G_open).inter (isOpen_cyclotomicNearOneSubgroup _ _)) {y} ε ε0
  obtain ⟨ya, hya, hyd⟩ := hn y (Finset.mem_singleton_self y)
  obtain ⟨⟨res, hres⟩, -, -, hden, hrs⟩ := hR p z.G.CC (z.G.ext hL) A
  obtain ⟨-, hker, -, -, hcont, -⟩ := hrs res hres
  have hm : ∀ u : A.U, (u : padicInertiaSubgroup p) ∈ U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity) := fun u => hU ▸ u.2
  obtain ⟨ρ, hρ⟩ := exists_rep_toV_eq_act act hB.1.1 A.U fun u hu => (hm ⟨u, hu⟩).1.2
  have hov : ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) := fun σ =>
    ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this,
      fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩
  have hab : ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V,
      X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := fun u u' e v hv =>
    ⟨(hP.2.1 u' (e ▸ (hm u).1.2) v).mpr hv, toV_inj (by
      rw [hρ, ← e]
      exact funext fun i => (hP.2.2.2.2 u' (e ▸ (hm u).1.2) v hv i).symm)⟩
  have hβ : ∀ (σ : isometricAutFixing A.H) a, z.β (ρ (res σ) a) = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 (z.β a) := by
    intro σ a
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    rw [(hab (res σ) ⟨_, hP.1 (hm _).1.2⟩ rfl v hv).2]
    exact (chi_mul_apply_beta_ab_atEveryPrime z hG ⟨_, hP.1 (hm _).1.2⟩ (hm _).1.2 (hov σ) hv).symm
  have hE : ∀ σ : isometricAutFixing A.H, ∃ a, z.β a = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 y - y := fun σ => by
    obtain ⟨a, ha⟩ := hy σ.1 _ (hm _).1.1 (hov σ) (norm_chi_mul_map_sub_lt σ.2.1 (σ.2.2 ya hya) ε0 hyd (hm _).2)
    exact ⟨a, by rw [ha]; ring⟩
  choose P hPP using hE
  have hcoc : ∀ σ τ : isometricAutFixing A.H, P (σ * τ) = P σ + ρ (res σ) (P τ) := fun σ τ => et_inj_atEveryPrime z c00 hl (by
    rw [et_add_atEveryPrime, hβ, hPP, hPP, hPP, map_mul res, map_sub, map_mul σ.1, (hov σ).2.1, smul_chi_eq_chi]
    simp only [Subgroup.coe_mul, chi_map_mul, map_mul]
    change _ * σ.1 (τ.1 y) - y = _
    ring)
  have hinc : ∀ τ : isometricAutFixing L, z.β (P (GaussFieldAbelConverse.inc A τ)) = τ.1 y - y := fun τ => by
    rw [hPP, (hker (GaussFieldAbelConverse.inc A τ)).mpr τ.2.2]
    simp only [OneMemClass.coe_one, chi_map_one, map_one, one_mul]
    rfl
  have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => ⟨_, by rw [hinc τ]; ring⟩
  refine ⟨L, x0, F, hL, A, res, ρ, P, hio, fun u hu => (hm ⟨u, hu⟩).1.1, fun u hu => hP.1 (hm ⟨u, hu⟩).1.2, hres,
    fun a => ?_, fun V hV a ha => ?_, ⟨hcoc, fun i k => ?_⟩,
    fun τ => et_inj_atEveryPrime z c00 hl ((hinc τ).trans (beta_PP_eq_sub (σ := fixingAutInclusion₂ (baseField_le_of_genOver hL) τ) (hEq τ)).symm), hEq, hab⟩
  · refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    have h1 := (continuous_apply i).comp ((hB.1.2.1 (toV p a)).comp (continuous_subtype_val (p := (· ∈ A.U))))
    exact h1.congr fun u => (congrFun (hρ u a) i).symm
  · refine hi a (((hX1 p z.G.CC (z.G.ext hL) A res (two_le_prime_of_context_atEveryPrime X) hres).2.2 V hV).1 1 _ one_ne_zero fun σ hσ => ?_)
    have h1 := hβ σ a
    rw [ha _ hσ] at h1
    rw [zpow_one]
    exact h1.symm
  · have p0 : (0 : ℝ) < c0 * (p : ℝ) ^ (-(k : ℤ)) :=
      mul_pos c00 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (hden ▸ Set.mem_univ y) _ p0
    obtain ⟨T, hT, e⟩ := hcont _ (isOpen_cyclotomicNearOneSubgroup (c0 * (p : ℝ) ^ (-(k : ℤ)) / (‖y‖ + 1)) (by positivity))
    classical
    refine ⟨insert a T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ ha) (hT s), fun σ τ hστ => ?_⟩
    have h0 : ∀ s ∈ insert a T, (σ⁻¹ * τ).1 s = s := fun s hs => by
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs, RingEquiv.symm_apply_apply]
    have h1 := norm_chi_mul_map_sub_lt (σ⁻¹ * τ).2.1 (h0 a (Finset.mem_insert_self _ _)) p0 (by rwa [← dist_eq_norm])
      (e _ fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    rw [← hPP] at h1
    have h2 := pow_dvd_apply_of_norm_le (le_of_mul_le_mul_left ((hl _).trans h1.le) c00)
    choose t ht using h2
    have h3 := hcoc σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, show P (σ⁻¹ * τ) = (p : ℤ_[p]) ^ k • t from funext ht, map_smul] at h3
    have h5 : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton_self _
    simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, h5, zero_mul, add_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta

noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem exists_eqv_of_norm_sub_lt_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y y', z.Cl y → z.Cl y' → ‖y' - y‖ < ε → Eqv z.β y y' := by
  obtain ⟨-, ⟨c0, c00, hl⟩, hβ, ⟨XX, hX⟩, -⟩ := hC X M z
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a h => et_inj_atEveryPrime z c00 hl (h.trans (et_zero_atEveryPrime z).symm)
  have hcont := (continuous_and_exists_norm_lower_bound z.G.io_norm hβ hi).1
  obtain ⟨ε, ε0, hε⟩ := exists_pos_eqv_of_norm_sub_lt₂ hcont (fun i : Fin XX.card => (XX.equivFin.symm i : z.G.CC))
  refine ⟨ε, ε0, fun y y' hy hy' hd => ?_⟩
  obtain ⟨x0, hx0, a, rfl⟩ := hX.2.2 y hy
  obtain ⟨x1, hx1, b, rfl⟩ := hX.2.2 y' hy'
  have h4 := hε (XX.equivFin ⟨x0, hx0⟩) (XX.equivFin ⟨x1, hx1⟩) (a - b) (by
    simp only [Equiv.symm_apply_apply, et_sub_atEveryPrime]
    convert hd using 2
    ring)
  simp only [Equiv.symm_apply_apply] at h4
  exact et_trans_atEveryPrime z (et_symm_atEveryPrime z ⟨a, rfl⟩) (et_trans_atEveryPrime z h4 ⟨b, rfl⟩)

end

theorem gaussPointAuxiliaryProperty_holds₂_atEveryPrime (p : ℕ) [Fact p.Prime] : GaussPointAuxiliaryProperty₂AtEveryPrime p := by
  intro hEx hH hC hFl hAr X M z x e H hx hHo hcomm hη σ hσ
  obtain ⟨-, ⟨c0, c00, hl⟩, -, -, -, -, -, ⟨U, hU, hm⟩, hlast⟩ := hC X M z
  obtain ⟨ε, ε0, hnear⟩ := exists_eqv_of_norm_sub_lt_atEveryPrime hC z
  obtain ⟨-, act, -, -, -, hP, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨L, x0, F, hL, A, res, ρ, P, -, hAU, hA0, hres, hρ, hcn, hco, hPP, hEq, hab⟩ :=
    exists_arithmetic_form_torsor_cocycle_atEveryPrime hEx hAr GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂_atEveryPrime z c00 hl x (U ⊓ H) (hU.1.inter hHo) ε0
      fun σ' u hu hσ' h1 => hnear x _ hx (by rw [PtAtEveryPrime.Cl, hm σ' u hu.1 hσ']; exact hx) h1
  have hcm : ∀ (τ : isometricAutFixing A.H) (b : M.B), e (ρ (res τ) b) = ρ (res τ) (e b) := by
    intro τ b
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
    obtain ⟨w, hw, hw'⟩ := hP.2.2.2.1 (e (M.ab v))
    have hu := hAU (res τ).2
    rw [(hab (res τ) ⟨_, hA0 (res τ).2⟩ rfl v hv).2, ← hw', (hab (res τ) ⟨_, hA0 (res τ).2⟩ rfl w hw).2]
    exact (hcomm ⟨_, hA0 (res τ).2⟩ hu.2 v hv w hw hw').symm
  have hco' := cocycle_map_of_equivariant A res ρ P hco e hcm
  have hG : z.G.IsContinuousHomOnOpenSubgroup (z.P x) := (hlast x hx).1
  obtain ⟨-, -, -, hlin, -⟩ := (hH _ M.h z.G).2.1 _ hG
  obtain ⟨hG', hlin'⟩ := hlin M.h e
  have hmul : ∀ τ1 τ2 : isometricAutFixing L, e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ1 * fixingAutInclusion₂ (baseField_le_of_genOver hL) τ2)) =
      e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ1)) + e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ2)) := fun τ1 τ2 => by
    rw [et_P_mul_atEveryPrime z (et_inj_atEveryPrime z c00 hl) (hEq τ1) (hEq τ2), map_add]
  have hHom := hom_comp_fixingAutInclusion (baseField_le_of_genOver hL) hG' hmul
  obtain ⟨⟨D, hD⟩, h3⟩ := (hH _ M.h z.G).2.2 _ _ _ hL
  have h4 := (h3 _ (fun σ => e (z.P x σ)) (fun _ => rfl) hHom).2 D hD
  have hK := (GaussFieldAbelConverse.eigenvectorSumsEqKernel_holds₂_atEveryPrime p z.G.CC (z.G.ext hL) A res _ D M.h ρ (fun τ => e (P τ)) (two_le_prime_of_context_atEveryPrime X) hres
    (isKummerData_ext hEx.1 hL).1 hD hρ hcn hco').1 (fun i k => by
      have h5 := h4 i k
      rw [hlin' i k] at h5
      have h6 : ∑ i', z.G.zp (e (Pi.single i' 1) i) * z.G.hy (z.P x) i' k = 0 := hη i k
      rw [h6, zero_mul] at h5
      have e7 : GaussFieldAbelConverse.geometricComponent A (fun τ => e (P τ)) i = fun τ => e (z.P x (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)) i :=
        funext fun τ => by simp only [GaussFieldAbelConverse.geometricComponent, hPP τ]
      rw [e7]
      exact h5.symm)
  let W' : Subgroup z.G.De := (MulAction.stabilizer (RingAut z.G.CC) x0).comap (isometricAutFixing z.G.FF).subtype
  have h5 := (hFl.1 _ z.G W' ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸
    ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun τ hτ => hτ x0 (Finset.mem_singleton_self _)⟩).1
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h5 σ
  have h6 : ∀ a ∈ L, (σ ^ n).1 a = a := fun a ha => by
    rw [hL.2.2.2.2] at ha
    exact RingHom.eqOn_field_closure (f := ((σ ^ n).1 : z.G.CC →+* z.G.CC)) (g := RingHom.id _)
      (fun b hb => hb.elim ((σ ^ n).2.2 b) fun e' => e' ▸ hn) ha
  have h7 : e (z.P x (σ ^ n)) = 0 :=
    (congrArg e (hPP ⟨(σ ^ n).1, (σ ^ n).2.1, h6⟩)).symm.trans (hK _)
  have h8 : ∀ m : ℕ, z.P x (σ ^ m) = m • z.P x σ := fun m => by
    induction m with
    | zero => exact et_inj_atEveryPrime z c00 hl (by
        rw [zero_smul, et_zero_atEveryPrime, pow_zero, et_P_atEveryPrime z (et_St_atEveryPrime z x).one_mem]
        exact sub_self x)
    | succ m ih =>
      rw [pow_succ, succ_nsmul, ← ih]
      exact et_P_mul_atEveryPrime z (et_inj_atEveryPrime z c00 hl) ((et_St_atEveryPrime z x).pow_mem hσ m) hσ
  have h9 : n • e (z.P x σ) = 0 := by rw [← map_nsmul, ← h8, h7]
  exact (smul_eq_zero.mp h9).resolve_left n0.ne'

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Clo

end
