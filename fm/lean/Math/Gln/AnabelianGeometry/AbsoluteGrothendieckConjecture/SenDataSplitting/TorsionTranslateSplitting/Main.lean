import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.PullbackRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.HolomorphyLatticePullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.QuotientWeight
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GluingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.Rescaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem rescale_onS {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (l : CC)
    (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    PowerSeries.rescale l (onS io β f) = onS io (fun a => l * β a) f := by
  unfold onS
  rw [AbsoluteGrothendieck.W71.Ti.rescale_subst l _ (fun i => AbsoluteGrothendieck.W71.Sn.constantCoeff_es_sub_one _)]
  congr 1
  funext i
  rw [map_sub, map_one, AbsoluteGrothendieck.W71.Ti.rescaling_rescale_es]

theorem splittingOnTorsionTranslates_of_leafExists (hQ : 3 ≤ p → hodgeTateQuotientExists p) (hP : cosetSenDataViaQuotient p) (hLf : LeafExists p) (hB : BaseStatement p)
    (hT : SenBundleRestrictionSplitsEmb p) (hS : SplittingProperty p) : SplittingOnTorsionTranslates p := by
  classical
  intro hp3 d e R act c up U T hBare d0 g G ι0 ι hla ζ hζ
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hBare
  obtain ⟨m, hm⟩ := hζ
  obtain ⟨e0, actB, cb, upB, q, hHTB, hql, hqo, hqe, hcq, hup⟩ := hQ hp3 d e act c up hHT d0 ι hla
  obtain ⟨Γ, iG, iT, iTG, iM, S, O, hio, hW4, hsD, htM, -, hta, -, -⟩ := hB hp3 d0 e0 actB cb upB hHTB g G ι0
  let Fr : completeAlgClosedFieldWithAction p := ⟨G.CC, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Γ, iG, iT, iTG, iM⟩
  obtain ⟨L, Y, C0, hC0⟩ := hLf Fr S hW4 hsD
  set t : Fin (d0 + 1) → G.CC := fun j => G.θ (ι0 j) / G.θ (ι0 0) with ht
  choose nu hnu using hup
  let lam : Fin (d + 1) → G.CC := fun l => ∑ j, if ι j = l then t j else 0
  let mu : Fin e → Fin S.e → G.CC := fun k l => O.io (nu (Fin.cast O.he l) k)
  have hW : cg_Wt O c up q lam mu := by
    refine ⟨fun i => ?_, fun i l => ?_⟩
    · unfold cg_b
      rw [weight_cast_eq_sum_coordinates O t hta]
      simp only [lam, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hcq]
    · unfold cg_b
      rw [cg_up_eq, hnu, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_comm]
  obtain ⟨D, ⟨hR, hDT⟩, C, C', N, hReal⟩ :=
    hP hp3 Fr S d0 e0 actB cb upB O hW4 hsD htM L Y C0 hC0 d e act c up hHT q hql hqe lam mu hW
      R H0 H1 U T n1 c' hGal hSen m ζ hm
  have hLC : leafBundleDecomposes N := (((unramifiedTowerGroupOpen_holds₂ p hp3 d0 e0 actB cb upB hHTB).2 Fr S O hW4 hsD).2 L Y C0 hC0).1 N
  obtain ⟨ξ, hξ0, -, -, hua, x, w, hsp⟩ :=
    hT Fr S O.io O.io_norm (fun a => O.ι_eq a) hW4 hsD L Y D C C' N hReal hLC
  let κ : (Fin (d + 1 + e) → ℤ_[p]) → (Fin S.h → ℤ_[p]) := fun a k =>
    ⟨q (toV p a) (Fin.cast O.hh k), hql _ (fun i => (a i).2) _⟩
  have hκ : ∀ a, toV p (κ a) = q (toV p a) ∘ Fin.cast O.hh := fun a => rfl
  choose A hA1 hA2 using fun b : Fin S.h → ℤ_[p] => hqo (toV p b ∘ Fin.cast O.hh.symm) (fun i => (b _).2)
  let κ' : (Fin S.h → ℤ_[p]) → (Fin (d + 1 + e) → ℤ_[p]) := fun b i => ⟨A b i, hA1 b i⟩
  have hκκ : ∀ b, κ (κ' b) = b := fun b => by
    funext k
    apply Subtype.ext
    show q (A b) (Fin.cast O.hh k) = (b k : ℚ_[p])
    rw [hA2 b]
    rfl
  have hθ : G.θ (ι0 0) ≠ 0 := by
    intro h0
    have h1 := hta 0
    have h2 : Fin.cast (congrArg (· + 1) O.hd).symm (0 : Fin (d0 + 1)) = 0 := Fin.ext rfl
    rw [h2, S.auxiliary_zero_case, h0, div_zero] at h1
    exact one_ne_zero h1
  have h1 := AbsoluteGrothendieck.W71.Ti.split_castR hR hsp
  have h2 := cg_split_comp κ κ' hκκ h1
  have h3 := AbsoluteGrothendieck.W71.Ti.split_rescale hθ h2
  have hβ : (fun a => G.θ (ι0 0) * S.be (toV p (κ a))) =
      beta p G.io (fun j => G.θ (ι0 j)) fun j => c (ι j) := by
    funext a
    rw [hκ, weight_cast_eq_sum_coordinates O t hta, Finset.mul_sum]
    unfold beta
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcq, hio, ht]
    field_simp
  have hM : (Matrix.map (Matrix.of fun i j : Fin R =>
      (D.T.map fun f => (MvPowerSeries.subst ξ f : PowerSeries G.CC)) (Fin.cast hR.symm i) (Fin.cast hR.symm j))
      (PowerSeries.rescale (G.θ (ι0 0)))) =
      T.map fun f => onS G.io (fun a => G.θ (ι0 0) * S.be (toV p (κ a))) (shift p ζ f) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [hDT i j, cg_subst_pull O Y q hql ξ hξ0 hua κ hκ ζ (T i j), hio, rescale_onS]
  rw [hM, hβ] at h3
  exact ⟨_, _, hS G.CC G.io (d + 1 + e) R _ _ _ _ G.io_norm
    (cg_beta_lin G.io _ _ fun j => hHT.2.2.1 (ι j)) h3⟩

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
