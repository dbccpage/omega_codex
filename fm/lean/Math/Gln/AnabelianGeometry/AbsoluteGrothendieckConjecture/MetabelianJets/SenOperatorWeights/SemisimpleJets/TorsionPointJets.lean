import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.OperatorProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ScalarModule

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

def torsionPointJetMap (R : ℕ) (ζ : Fin h → ℂ_[p]) (k : ℕ) : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) where
  toFun x rK := (∏ i, ζ i ^ rK.2.1 i)⁻¹ * coeff rK.2.1 (x rK.1)
  map_add' x y := funext fun rK => by simp only [Pi.add_apply, map_add, mul_add]
  map_smul' a x := funext fun rK => by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm]

variable {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (k : ℕ)
include hζ

theorem torsion_point_coord_ne_zero (i : Fin h) : ζ i ≠ 0 := by
  obtain ⟨n, hn⟩ := hζ
  intro h0
  have := hn i
  rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
  exact zero_ne_one this

theorem prod_torsion_point_pow_ne_zero (I : Fin h →₀ ℕ) : ∏ i, ζ i ^ I i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (torsion_point_coord_ne_zero hζ i)

theorem torsionPointJetMap_shift (v : Fin R → padicComplexPowerSeries p h) :
    torsionPointJetMap R ζ k (fun r => shift p ζ (v r)) = jetCoeffsAt (fun i => ζ i - 1) k v := funext fun rK => by
  show _ * coeff _ (shift p ζ _) = _
  rw [AbsoluteGrothendieck.W71.TorsionTranslateSplitting.cg_shift_coeff, inv_mul_cancel_left₀ (prod_torsion_point_pow_ne_zero hζ _)]
  rfl

theorem torsionPointJetMap_eq_zero_iff {x : Fin R → padicComplexPowerSeries p h} : torsionPointJetMap R ζ k x = 0 ↔ ∀ r, x r ∈ seriesOrderGeIdeal p h (k + 1) := by
  refine ⟨fun hx r I hI => ?_, fun hx => funext fun rK => ?_⟩
  · have := congrFun hx (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 (Nat.lt_succ_iff.1 hI)⟩)
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (prod_torsion_point_pow_ne_zero hζ _))
  · show _ * coeff rK.2.1 (x rK.1) = 0
    rw [hx rK.1 _ (Nat.lt_succ_iff.2 (mem_multiIndicesDegreeLe_iff.1 rK.2.2)), mul_zero]

theorem torsionPointJetMap_surjective : Function.Surjective (torsionPointJetMap R ζ k) := fun y =>
  ⟨fun r => (fun I => (∏ i, ζ i ^ I i) * extendByZeroMultiIndex y r I : padicComplexPowerSeries p h), funext fun rK => by
    show _ * (_ * extendByZeroMultiIndex y rK.1 rK.2.1) = _
    rw [inv_mul_cancel_left₀ (prod_torsion_point_pow_ne_zero hζ _), extendByZeroMultiIndex, dif_pos rK.2.2]⟩

theorem exists_mem_span_groupElem_sub_mem_seriesOrderGeIdeal (j : ℕ) (c : padicComplexPowerSeries p h) :
    ∃ d ∈ Submodule.span ℂ_[p] (Set.range fun a : Fin h → ℤ_[p] => iwasawaShiftRingHom hζ (th p a)), c - d ∈ seriesOrderGeIdeal p h j := by
  set S := Submodule.span ℂ_[p] (Set.range fun a : Fin h → ℤ_[p] => iwasawaShiftRingHom hζ (th p a)) with hS
  have h1 : (1 : padicComplexPowerSeries p h) ∈ S := Submodule.subset_span ⟨0, by simp only [OpenGroupFoxCalculus.binomialMonomial_zero, map_one]⟩
  have hm : ∀ f ∈ S, ∀ i, f * X i ∈ S := fun f hf i => by
    obtain ⟨n, e, he⟩ := exists_rootOfUnity_shift_groupElement hζ
    obtain ⟨he1, he2, -⟩ := he (Pi.single i 1)
    have he0 : e (Pi.single i 1) ≠ 0 := fun h0 => by
      rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at he1
      exact zero_ne_one he1
    rw [← shZ_apply hζ, zA_th_single_eq_one_add_X] at he2
    have e1 : f * X i = (e (Pi.single i 1))⁻¹ • (f * iwasawaShiftRingHom hζ (th p (Pi.single i 1))) - f := by
      rw [he2, smul_eq_C_mul, mul_left_comm f, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he0, map_one]
      ring
    rw [e1]
    refine sub_mem (S.smul_mem _ ?_) hf
    clear e1
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a + Pi.single i 1, by simp only [OpenGroupFoxCalculus.binomialMonomial_add, map_mul]⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact S.smul_mem _ hx
  have hP : ∀ P : MvPolynomial (Fin h) ℂ_[p], (P : padicComplexPowerSeries p h) ∈ S := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, ← mul_one (C a), ← smul_eq_C_mul]; exact S.smul_mem _ h1
    | add P Q hP hQ => rw [MvPolynomial.coe_add]; exact add_mem hP hQ
    | mul_X P i hP => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact hm _ hP i
  refine ⟨_, hP (truncTotal j c), fun I hI => ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hI, sub_self]

def translatedVector (x : Fin R → padicIntMvPowerSeries p h) : Fin R → padicComplexPowerSeries p h := fun r => iwasawaShiftRingHom hζ (x r)

theorem translatedVector_add (x y : Fin R → padicIntMvPowerSeries p h) : translatedVector hζ (x + y) = translatedVector hζ x + translatedVector hζ y :=
  funext fun _ => map_add (iwasawaShiftRingHom hζ) _ _
theorem translatedVector_smul (f : padicIntMvPowerSeries p h) (x : Fin R → padicIntMvPowerSeries p h) : translatedVector hζ (f • x) = iwasawaShiftRingHom hζ f • translatedVector hζ x :=
  funext fun _ => map_mul (iwasawaShiftRingHom hζ) _ _

theorem torsionPointJetMap_smul_translatedVector_mem (G : Submodule ℂ_[p] (Fin R × multiIndexDegLe h k → ℂ_[p])) (x : Fin R → padicIntMvPowerSeries p h)
    (hx : ∀ a : Fin h → ℤ_[p], torsionPointJetMap R ζ k (translatedVector hζ (th p a • x)) ∈ G) (c : padicComplexPowerSeries p h) : torsionPointJetMap R ζ k (c • translatedVector hζ x) ∈ G := by
  obtain ⟨d, hd, hc⟩ := exists_mem_span_groupElem_sub_mem_seriesOrderGeIdeal hζ (k + 1) c
  have h0 : torsionPointJetMap R ζ k ((c - d) • translatedVector hζ x) = 0 := (torsionPointJetMap_eq_zero_iff hζ k).2 fun r => Ideal.mul_mem_right _ _ hc
  rw [sub_smul, map_sub, sub_eq_zero] at h0
  rw [h0]
  clear h0 hc
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨a, rfl⟩ := hd
    rw [← translatedVector_smul]
    exact hx a
  | zero => rw [zero_smul, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_smul, map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_assoc, map_smul]; exact G.smul_mem _ hx

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
