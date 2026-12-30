import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.SenOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Cap IsQuotientJetFunctional)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isContinuousPadicRep_cyclotomic_character : isContinuousPadicRep p ⊤ fun (σ : padicInertiaSubgroup p) (_ _ : Unit) => inertiaCyclotomicCharVal p σ := by
  refine ⟨fun σ _ τ _ => ?_, fun k => ?_⟩
  · ext i j
    show _ = ∑ _k : Unit, inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ
    simp [inertiaCyclotomicCharVal]
  · have hc : Continuous fun σ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p σ := inertiaCyclotomicChar_cont
    have h1 : Tendsto (fun σ : padicInertiaSubgroup p => ‖inertiaCyclotomicCharVal p σ - 1‖) (𝓝 1) (𝓝 0) := by
      have := ((hc.sub continuous_const (g := fun _ => 1)).norm).tendsto 1
      simpa [inertiaCyclotomicCharVal] using this
    have hp : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    filter_upwards [h1.eventually (eventually_le_nhds hp)] with σ hσ _ i j
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hσ
    simpa using hσ

theorem cuspDifferenceLowersWeight_of_jetSpacesBasicFacts (hZ : JetSpacesBasicFacts p) : CuspProperties p := by
  classical
  intro B c _ hx T hT hC W hW f hf i
  have p2 := hC.1.1
  have hAct := hC.1.2.2.2.2.1
  have hNn : (ClosedSurfaceGroupGalois.Up.L0.Rad c.x).Normal := Subgroup.is_normal_topologicalClosure _
  have hNc : IsClosed (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F) := Subgroup.isClosed_topologicalClosure _
  have hci : c.x i ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  obtain ⟨-, hE, -, -⟩ := hZ B.H0 c.F c.ρ hC T hT W hW
  constructor
  · obtain ⟨e, he, he1, hσe⟩ := hx i
    have hec : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := he.comp continuous_ofAdd
    have hen : ∀ (m : ℕ) (a : ℤ_[p]), e (Multiplicative.ofAdd (a * m)) = e (Multiplicative.ofAdd a) ^ m :=
      fun m a => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
    have hρe : ∀ (σ : B.H0) a, c.ρ σ (e (Multiplicative.ofAdd a)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) :=
      fun σ a => PadicInt.denseRange_natCast.induction_on a (isClosed_eq
        ((hAct.comp (continuous_const.prodMk continuous_id)).comp hec) (hec.comp (continuous_const_mul _)))
        fun m => by rw [hen, ← hσe, ← one_mul (m : ℤ_[p]), hen, he1, map_pow]
    let m : c.F → ℂ_[p] := fun w => f (w * c.x i) - f w
    have hm : m ∈ W := hf.2.2 _
    have hio : Continuous (padicIntToComplexPadic p) := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
    have hlin : ∀ w a, f (w * e (Multiplicative.ofAdd a)) - f w = padicIntToComplexPadic p a * m w := fun w a =>
      PadicInt.denseRange_natCast.induction_on a (isClosed_eq
        ((hf.1.comp (continuous_const.mul hec)).sub continuous_const) (hio.mul continuous_const)) fun n => by
        rw [← one_mul (n : ℤ_[p]), hen, he1, one_mul,
          show padicIntToComplexPadic p (n : ℤ_[p]) = n from map_natCast (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι n]
        induction n with
        | zero => simp
        | succ n ih =>
          have := hW.factorsThroughCuspQuotientOfMem m hm w _ (pow_mem hci n)
          simp only [m] at this ih ⊢
          rw [pow_succ, ← mul_assoc]
          push_cast
          linear_combination this + ih
    let a' : padicInertiaSubgroup p → c.F × ℤ_[p] → c.F × ℤ_[p] := fun σ q => (ac p c.ρ σ q.1, inertiaCyclotomicCharVal p σ * q.2)
    obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p p2 _ a'
    obtain ⟨⟨A, hA⟩, -, hder⟩ := Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 _ a' T' hT'
    have nat := fun ι hι => FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 c.F _ _ a' T T' ι B.H0 hC.1.2.1 hι hT hT'
    have n1 := nat (fun q => q.1 * e (Multiplicative.ofAdd q.2)) (fun σ hσ q => by
      simp only [a', ac, dif_pos hσ, map_mul, hρe]) f (hE f hf).1
    have n2 := nat Prod.fst (fun _ _ _ => rfl)
    have hmF : m ∈ Fn p (ac p c.ρ) := by
      obtain ⟨V, j, hV, hVo, hP⟩ := hW.pol
      exact ((U.poly_difference_finite_dim p B.H0 c.F c.ρ hC T hT V hV hVo j).1 m (hP m hm)).1
    have h3 : (fun q : c.F × ℤ_[p] => padicIntToComplexPadic p q.2) ∈ Fn p a' :=
      ⟨Unit, inferInstance, inferInstance, ⊤, fun q _ => q.2, fun σ _ _ => inertiaCyclotomicCharVal p σ, fun _ => 1,
        ⟨isOpen_univ, isContinuousPadicRep_cyclotomic_character, fun σ _ y _ => by simp [a']⟩, by funext q; simp [co]⟩
    have h4 := Top.weightVectorIsEigenvector_holds p p2 _ a' T' hT' _ h3 ⊤ 1 (by simp) fun σ _ q => by
      rw [SenSplittingMarkedGroup.Top.inertia_smul_padicIntToComplexPadic₂, chiPow_eq, zpow_one]; exact map_mul _ _ _
    have e1 : (f ∘ fun q : c.F × ℤ_[p] => q.1 * e (Multiplicative.ofAdd q.2)) - f ∘ Prod.fst =
        (fun q : c.F × ℤ_[p] => padicIntToComplexPadic p q.2) * (m ∘ Prod.fst) := funext fun q => hlin q.1 q.2
    have e2 := congrArg T' e1
    rw [map_sub, n1.2, (n2 f (hE f hf).1).2, hder _ h3 _ (n2 m hmF).1, h4, (n2 m hmF).2] at e2
    funext w
    have e3 := congrFun e2 (w, 1)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Function.comp_apply, he1,
      show padicIntToComplexPadic p 1 = 1 from map_one (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι,
      Int.cast_one, smul_eq_mul, one_mul] at e3
    rw [Pi.add_apply, e3, add_comm]
  · intro h0
    let S : Subgroup c.F :=
      { carrier := {r | ∀ y, f (y * r) = f y}
        one_mem' := fun y => by rw [mul_one]
        mul_mem' := fun {r s} hr hs y => by rw [← mul_assoc, hs, hr]
        inv_mem' := fun {r} hr y => by rw [← hr (y * r⁻¹), inv_mul_cancel_right] }
    have hS : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ S := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun r hr => by
      obtain ⟨_, ⟨k, rfl⟩, hi⟩ := Group.mem_conjugatesOfSet_iff.1 hr
      obtain ⟨u, rfl⟩ := isConj_iff.1 hi
      obtain rfl : k = i := Fin.ext (by omega)
      intro y
      have := hW.factorsThroughCuspQuotientOfMem _ (hf.2.2 u⁻¹) (y * u) _ hci
      have h2 := h0 (y * u)
      simp only [mul_inv_cancel_right] at this
      rw [← mul_assoc, ← mul_assoc]
      linear_combination this + h2) (by
        have : (S : Set c.F) = ⋂ y, {r | f (y * r) = f y} := by ext r; simp [S]
        rw [this]
        exact isClosed_iInter fun y => isClosed_eq (hf.1.comp (continuous_const_mul y)) continuous_const)
    exact fun y r hr => hS hr y

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
