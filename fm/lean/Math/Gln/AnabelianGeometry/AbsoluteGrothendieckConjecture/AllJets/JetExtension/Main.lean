import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetExtension.UniformVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmDerivative

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
  (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))

theorem leibniz_thetaOperator_smul (f : padicComplexPowerSeries p (d + 1 + e)) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) :
    Thc p c t T 0 (f • v) = senDerivation₂ p d e c t f • v + f • Thc p c t T 0 v := by
  funext r
  simp only [Thc, senDerivation₂, zero_smul, add_zero, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Derivation.leibniz, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have key : ∀ a b c a' b' c' : padicComplexPowerSeries p (d + 1 + e), a = a' → b = b' → c = c' → b + a + c = a' + (b' + c') := by
    rintro a b c _ _ _ rfl rfl rfl; ring
  exact key _ _ _ _ _ _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring) (Finset.sum_congr rfl fun i _ => by ring)

def thetaOperatorEnd : Module.End ℂ_[p] (Fin R → padicComplexPowerSeries p (d + 1 + e)) where
  toFun := Thc p c t T 0
  map_add' a b := by
    funext r
    simp only [Thc, senDerivation₂, zero_smul, add_zero, Pi.add_apply, Pi.zero_apply, Matrix.mulVec_add, map_add, mul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' a v := by
    have h0 : senDerivation₂ p d e c t (MvPowerSeries.C a) = 0 := by
      unfold senDerivation₂
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show (MvPowerSeries.C a : padicComplexPowerSeries p (d + 1 + e)) = algebraMap ℂ_[p] _ a from rfl,
        Derivation.map_algebraMap, mul_zero]
    rw [RingHom.id_apply, ← as_Csmul, ← as_Csmul, leibniz_thetaOperator_smul, h0, zero_smul, zero_add]
end

variable (p) in
theorem jetExtensionToWholeModule_holds : JetExtensionToWholeModule p := by
  intro hJS B c T0 hSt hJF M
  obtain ⟨lam, hlam, hJ⟩ := hJS B c T0 hSt hJF M
  refine ⟨lam, hlam, fun t u hL n ζ hζ => ?_⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Module.End ℂ_[p] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e)),
    ∀ v, Θ v = Thc p M.cc t (M.T.map (shift p ζ)) 0 v := ⟨thetaOperatorEnd _ _ _, fun _ => rfl⟩
  obtain ⟨W, y, hWn, hWo, -, hW⟩ := hJ t u hL n ζ hζ Θ hΘ
  obtain ⟨S, hS⟩ : ∃ S, S = M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F) := ⟨_, rfl⟩
  rw [← hS] at hW ⊢
  choose L0 hW using hW
  have hW' := fun k φ (hφ : ∀ z ∈ (as_Z S ζ k).restrictScalars ℂ_[p], φ z = 0) =>
    hW k φ fun v hv => hφ v (as_iff.1 hv)
  choose N hN using fun k => exists_isNilpotentPartModulo Θ ((as_Z S ζ k).restrictScalars ℂ_[p])
    (fun v hv => mem_of_forall_dual_eq_zero fun φ hφ => (hW' k φ hφ).1 v (as_iff.2 hv)) (k + 1) (L0 k)
    fun v => mem_of_forall_dual_eq_zero fun φ hφ => (hW' k φ hφ).2.1 v
  have hE := O.log_derivation_E_th_eq_and_u_eq_zero M.bare.1 hL
  have hB : ∀ k f, f ∈ commutingScalarsModulo (as_Z S ζ k) (N k) := fun k => mem_subalgebra_of_log_mem (k := k) _ (fun i => by
      rw [hL i]
      refine add_mem (sum_mem fun j _ => mul_mem (Subalgebra.algebraMap_mem _ _) (mem_commutingScalarsModulo_of_leibniz (hN k) (a := 1) fun v => ?_))
        (sum_mem fun l _ => mul_mem (Subalgebra.algebraMap_mem _ _) (mem_commutingScalarsModulo_of_leibniz (hN k) (a := 0) fun v => ?_))
      · rw [hΘ, hΘ, leibniz_thetaOperator_smul, hE.1, one_smul]
      · rw [hΘ, hΘ, leibniz_thetaOperator_smul, hE.2, zero_smul, zero_smul])
    fun f hf v => sub_mem ((hN k).mem _ (mem_vanishing_of_mem_highOrder fun r _ => Ideal.mul_mem_right _ _ hf))
      (mem_vanishing_of_mem_highOrder fun r _ => Ideal.mul_mem_right _ _ hf)
  have : Finite (c.F ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  obtain ⟨y', hy'⟩ := exists_uniform_vector_nilpotentPart (foxCrossedHomAtTorsionPoint M.pair M.isFoxDerivationMatrix₃ ⟨n, hζ⟩) (la := OpenSubgroupModule.lg p lam) (y := y) hN hB
    (W.index_ne_zero_of_finite) fun k v => by
      obtain ⟨L, hd⟩ := (hN k).dual
      exact hd _ _ fun φ hφ w hw => (hW' k φ hφ).2.2 w L hw _ (W.pow_index_mem (v : c.F))
  refine ⟨y', fun k m π H A Θ' J hM w L x hx => ?_⟩
  have hP : ∀ a b, a - b ∈ as_P p _ M.R k → Θ a - Θ b ∈ as_P p _ M.R k := fun a b hab => by
    rw [hΘ, hΘ]; exact as_Th M.bare.1 hL _ hab
  have h1 : ∀ z v, J z - v ∈ as_P p _ M.R k →
      J ((TT p Θ' - (w : Module.End ℂ_[p] (Fin M.R × Fin m → ℂ_[p]))) z) - (Θ v - (w : ℂ_[p]) • v) ∈
        as_P p _ M.R k := fun z v hz => by
    have a1 := mem_highOrder_of_jet_vanishing_empty (hM.2.2.2.2.2.2.2.2.2 z)
    rw [← hΘ] at a1
    have a2 := Submodule.smul_mem _ (MvPowerSeries.C (w : ℂ_[p]) : padicComplexPowerSeries p (M.d + 1 + M.e)) hz
    convert sub_mem (add_mem a1 (hP _ _ hz)) a2 using 1
    rw [as_Csmul, LinearMap.sub_apply, map_sub, Module.End.intCast_apply, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ_[p],
      smul_sub]
    abel
  have h2 : ∀ i : ℕ, J (((TT p Θ' - (w : Module.End ℂ_[p] (Fin M.R × Fin m → ℂ_[p]))) ^ i) x) -
      ((Θ - (w : ℂ_[p]) • 1) ^ i) (J x) ∈ as_P p _ M.R k := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact h1 _ _ ih
  have h3 : HasWeightModulo Θ ((as_Z S ζ k).restrictScalars ℂ_[p]) (w : ℂ_[p]) (J x) := ⟨L, by
    have := neg_mem (h2 L)
    rw [hx, map_zero, zero_sub, neg_neg] at this
    exact mem_vanishing_of_mem_highOrder this⟩
  refine ⟨as_iff.2 ?_, fun hw => as_iff.2 ((hN k).out _ _ h3 fun a ha e => ?_)⟩
  · have a1 : N k (J x) - (Θ (J x) - (w : ℂ_[p]) • J x) ∈ as_Z S ζ k := (hN k).wt _ _ h3
    convert add_mem (sub_mem (mem_vanishing_of_mem_highOrder (h1 x (J x) (by simp))) a1) (hy' k (J x)) using 1
    abel
  · have : w = a := by exact_mod_cast e
    omega

end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
