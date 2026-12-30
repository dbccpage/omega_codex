import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.AdditiveFormsLinear
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.BinomialUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.FormalExponential

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem norm_padicIntEmbedding (x : ℤ_[p]) : ‖S.ι x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [PadicInt.unitCoeff_spec hx, map_mul, norm_mul, norm_mul, norm_iota_unit_eq_one, PadicInt.norm_units,
    map_pow, map_natCast, norm_pow, norm_pow, S.norm_p, PadicInt.norm_p]

theorem padicIntEmbedding_injective : Function.Injective S.ι := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← norm_eq_zero, ← norm_padicIntEmbedding S, hx, norm_zero]

def padicEmbeddingExtension : ℚ_[p] →+* Cp := IsFractionRing.lift (A := ℤ_[p]) (padicIntEmbedding_injective S)

theorem padicEmbedding_coe_padicInt (x : ℤ_[p]) : padicEmbeddingExtension S (x : ℚ_[p]) = S.ι x :=
  IsFractionRing.lift_algebraMap (padicIntEmbedding_injective S) x

theorem norm_padicEmbedding (x : ℚ_[p]) : ‖padicEmbeddingExtension S x‖ = ‖x‖ := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
  show ‖padicEmbeddingExtension S ((a : ℚ_[p]) / (b : ℚ_[p]))‖ = ‖(a : ℚ_[p]) / (b : ℚ_[p])‖
  rw [map_div₀, padicEmbedding_coe_padicInt, padicEmbedding_coe_padicInt, norm_div, norm_div, norm_padicIntEmbedding, norm_padicIntEmbedding]
  rfl

def linearMapRowBasis (i : Fin S.g) (l : Fin S.h) : Cp := S.lin (Pi.single l 1) i

theorem coeffs_eq_zero_of_sum_c_add_sum_up_eq_zero (lc : Fin (S.d + 1) → Cp) (lu : Fin S.e → Cp)
    (h : ∀ m : Fin S.h, ∑ j, lc j * S.c j (Pi.single m 1) + ∑ l, lu l * S.up l (Pi.single m 1) = 0) :
    lc = 0 ∧ lu = 0 := by
  have key : ∀ φ : Module.Dual S.C Cp, (fun j => ((φ (lc j) : S.C) : Cp)) = 0 ∧
      (fun l => ((φ (lu l) : S.C) : Cp)) = 0 := by
    intro φ
    refine S.ht_indep _ _ (fun j => (φ (lc j)).2) (fun l => (φ (lu l)).2) ?_
    let F : padicRationalSpace p S.h →+ Cp :=
      ∑ j, ((φ (lc j) : S.C) : Cp) • S.c j + ∑ l, ((φ (lu l) : S.C) : Cp) • S.up l
    have hF : ∀ a, F a = ∑ j, ((φ (lc j) : S.C) : Cp) * S.c j a +
        ∑ l, ((φ (lu l) : S.C) : Cp) * S.up l a := by
      intro a
      simp [F]
    have hc : Continuous F := by
      rw [show (F : padicRationalSpace p S.h → Cp) = _ from funext hF]
      exact (continuous_finsetSum _ fun j _ => continuous_const.mul (S.c_cont j)).add
        (continuous_finsetSum _ fun l _ => continuous_const.mul (S.up_cont l))
    intro a
    rw [← hF]
    refine addMonoidHom_eq_zero_of_apply_single_eq_zero S F hc (fun m => ?_) a
    have e : ∀ (x y : Cp) (hy : y ∈ S.C), ((φ (x * y) : S.C) : Cp) = ((φ x : S.C) : Cp) * y := by
      intro x y hy
      have : x * y = (⟨y, hy⟩ : S.C) • x := mul_comm _ _
      rw [this, map_smul, smul_eq_mul, mul_comm]
      rfl
    have h2 := congrArg (fun x => ((φ x : S.C) : Cp)) (h m)
    simp only [map_add, map_sum, map_zero] at h2
    push_cast at h2
    rw [hF, ← h2]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => (e _ _ (S.c_mem j _)).symm
    · exact Finset.sum_congr rfl fun l _ => (e _ _ (S.up_mem l _)).symm
  constructor
  · funext j
    exact (Module.forall_dual_apply_eq_zero_iff S.C (lc j)).1 fun φ =>
      Subtype.ext (congrFun (key φ).1 j)
  · funext l
    exact (Module.forall_dual_apply_eq_zero_iff S.C (lu l)).1 fun φ =>
      Subtype.ext (congrFun (key φ).2 l)

theorem linearIndependent_linearMapRowBasis : LinearIndependent Cp (linearMapRowBasis S) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have h := coeffs_eq_zero_of_sum_c_add_sum_up_eq_zero S (fun j => v 0 * S.ta j) (fun l => v l.succ) (fun m => by
    have := congrFun hv m
    rw [Finset.sum_apply, Fin.sum_univ_succ] at this
    simp only [Pi.smul_apply, smul_eq_mul, linearMapRowBasis, W4Base.lin, Fin.cons_zero, Fin.cons_succ,
      W4Base.be, Pi.zero_apply, Finset.mul_sum] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring)
  intro i
  induction i using Fin.cases with
  | zero => simpa [S.auxiliary_zero_case] using congrFun h.1 0
  | succ l => exact congrFun h.2 l

theorem exp_subst_linearForm_eq_expLin (lam : Fin S.g → Cp) :
    (PowerSeries.exp Cp).subst (∑ i : Fin S.g, C (lam i) * X i : S.PS) = S.expLin lam := by
  classical
  set φ : S.PS := ∑ i : Fin S.g, C (lam i) * X i with hφ
  have h0 : constantCoeff φ = 0 := by simp [hφ]
  have hd : ∀ i, pderiv (R := Cp) i φ = C (lam i) := by
    intro i
    rw [hφ, map_sum, Finset.sum_eq_single i]
    · simp [Derivation.leibniz, pderiv_C]
    · intro j _ hj
      simp [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h1 : S.expLin (-lam) * S.expLin lam = 1 := by
    rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add, neg_add_cancel, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero]
  have h2 : AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1.formalExp φ * S.expLin (-lam) = 1 := by
    apply pderiv.ext
    · intro i
      rw [Derivation.leibniz, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_pderiv_exp, AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty.cleanQuotient_lemma7 i h0, hd,
        pderiv_one, Pi.neg_apply, map_neg, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty.cleanQuotient_lemma4 h0, cc_expLin, map_one, one_mul]
  calc _ = AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1.formalExp φ * (S.expLin (-lam) * S.expLin lam) := by rw [h1, mul_one]; rfl
    _ = _ := by rw [← mul_assoc, h2, one_mul]

theorem exp_linearMapRowBasis_eq_expLin (a : Fin S.h → ℤ_[p]) :
    ex p (padicEmbeddingExtension S) (linearMapRowBasis S) (fun i : Fin S.h => (a i : ℚ_[p])) =
      S.expLin (S.lin fun i : Fin S.h => (a i : ℚ_[p])) := by
  classical
  rw [← exp_subst_linearForm_eq_expLin, ex]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  have e : (fun i : Fin S.h => (a i : ℚ_[p])) =
      ∑ l : Fin S.h, (a l : ℚ_[p]) • (Pi.single l 1 : padicRationalSpace p S.h) := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply]
  have := map_sum (linearCoordAddHom S i)
    (fun l : Fin S.h => (a l : ℚ_[p]) • (Pi.single l 1 : padicRationalSpace p S.h)) Finset.univ
  simp only [linearCoordAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [e, this]
  exact Finset.sum_congr rfl fun l _ => by rw [lin_padicInt_smul, padicEmbedding_coe_padicInt, linearMapRowBasis]

theorem logarithmOverBase_holds (p : ℕ) [Fact p.Prime] : LogarithmOverBase p := by
  intro hI hC Fr S
  obtain ⟨l, hl, hs0, hs1, hint, hcl⟩ :=
    hC Fr.Cp (padicEmbeddingExtension S) S.h S.g (linearMapRowBasis S) (norm_padicEmbedding S) (linearIndependent_linearMapRowBasis S)
  obtain ⟨li, h0, h1, h2⟩ := hI Fr.Cp S.g l hl
  refine ⟨⟨l, li, hl, h0, h1, h2, hs0, ?_, fun a ha => ?_, fun τ _ z hz hi => hcl τ z hz fun a => ?_⟩⟩
  · refine ⟨∑ j, ∑ k, ‖coeff (Finsupp.single k 1) (l j)‖, fun i j n => ?_⟩
    obtain ⟨o, ho, he⟩ := hs1 i n
    have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
    have h3 := congrArg norm (he j)
    rw [norm_mul, norm_pow, S.norm_p, inv_pow, inv_mul_eq_div, div_eq_iff hp.ne'] at h3
    rw [h3]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) hp.le
    refine le_trans (Finset.sum_le_sum fun k _ => ?_)
      (Finset.single_le_sum (f := fun j => ∑ k, ‖coeff (Finsupp.single k 1) (l j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ho k)
  · have := hint fun i => ⟨a i, by simpa using ha i⟩
    rw [exp_linearMapRowBasis_eq_expLin S fun i => ⟨a i, by simpa using ha i⟩] at this
    exact this
  · rw [exp_linearMapRowBasis_eq_expLin]
    exact hi _ fun i => by simpa using (a i).2

end

end AbsoluteGrothendieck.TiltCurvesLeaf
