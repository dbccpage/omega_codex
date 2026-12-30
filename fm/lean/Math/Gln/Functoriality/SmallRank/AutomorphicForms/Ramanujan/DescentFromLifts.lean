import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.ExponentSymmetry
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
theorem tGx (t2 : TensorProductLocalParameters.T2) (t1 : TotallyRealFunctoriality.SatakeTensorOverCMFields) : TGx := by
  intro k _ tr
  by_cases hr : IsTotallyReal k
  · refine ⟨id, ⟨fun _ => rfl, fun X Z uX uZ => ?_⟩, fun _ => rfl⟩
    obtain ⟨B, r, a, b⟩ := t2 k X Z uX uZ
    exact ⟨B, r, fun v _ => a v trivial, b⟩
  · have := tr.resolve_left hr
    exact ⟨AutomorphicTensorProduct.cv, ⟨AutomorphicTensorProduct.conjPlace_conjPlace₂, fun X Z uX uZ => t1 k X Z uX uZ⟩, fun h => absurd h hr⟩
theorem t4S (H : TotallyRealFunctoriality.TemperednessDescent.Hy) : T4S := fun _ _ tr π ae =>
  TotallyRealFunctoriality.TemperednessDescent.core H π tr ∅ fun _ _ _ Lf σ hσ => TotallyRealFunctoriality.TemperednessDescent.satake_norm_one_of_weakBaseChange H.hIn (ofUnitaryCusp π) Lf.1 ae σ hσ
theorem bdDn (H : TotallyRealFunctoriality.TemperednessDescent.Hy) : BdDn := by
  intro F _ tr π δ u hyp
  have fr : {v | ¬ (π.f.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev H.hIn {π})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  obtain ⟨Q, A', -, -, W, X, uA, R⟩ := TotallyRealFunctoriality.TemperednessDescent.lift_ex H tr π u fr.toFinset fun v hv => fr.mem_toFinset.2 hv
  have hσ := hyp Q A' W X uA R
  have e1 : ∀ᶠ w in cofinite, ∀ σ ∈ A', Bd {σ} w δ := by
    have := (Filter.eventually_all_finset A'.toFinset).2 fun σ hm => hσ σ (Multiset.mem_toFinset.1 hm)
    exact this.mono fun w hw σ m => hw σ (Multiset.mem_toFinset.2 m)
  have G := W.and e1
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 G).image (und Q.le)).subset fun u' hu' => ?_)
  by_contra c
  obtain ⟨w, rfl⟩ := AutomorphicTensorProduct.exists_placeUnder_eq Q.le u'
  have gw : satI A' w = (satI {π} (und Q.le w)).map (· ^ fd Q.le w) ∧ ∀ σ ∈ A', Bd {σ} w δ := by
    by_contra g
    exact c ⟨w, g, rfl⟩
  refine hu' fun α m => ?_
  have m2 : α ^ fd Q.le w ∈ satI A' w := by
    rw [gw.1]
    exact Multiset.mem_map_of_mem _ m
  obtain ⟨σ, hσ', m3⟩ := Multiset.mem_bind.1 m2
  have b := gw.2 σ hσ' (α ^ fd Q.le w) (by simpa [satI] using m3)
  have hq := AutomorphicTensorProduct.one_lt_q (und Q.le w)
  have f0 := AutomorphicTensorProduct.fd_pos Q.le w
  have e : (SymplecticTransfer.qv w : ℝ) ^ δ = ((SymplecticTransfer.qv (und Q.le w) : ℝ) ^ δ) ^ fd Q.le w := by
    rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree Q.le w]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
  rw [norm_pow, e] at b
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg (by linarith) _) f0.ne').1 b
end CyclicBaseChange.ExponentSymmetry
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
theorem CyclicBaseChange.symS (I : AutomorphicTensorProduct.In) : CyclicBaseChange.Sym := CyclicBaseChange.ExponentSymmetry.sym I
theorem CyclicBaseChange.sh (h0 : CyclicBaseChange.ExtremalShiftBound) (hs : CyclicBaseChange.Sym) : CyclicBaseChange.Sh := CyclicBaseChange.ExponentSymmetry.sh h0 hs
theorem CyclicBaseChange.tGx (t2 : TensorProductLocalParameters.T2) (t1 : TotallyRealFunctoriality.SatakeTensorOverCMFields) : CyclicBaseChange.TGx := CyclicBaseChange.ExponentSymmetry.tGx t2 t1
theorem CyclicBaseChange.t4S (H : TotallyRealFunctoriality.TemperednessDescent.Hy) : CyclicBaseChange.T4S := CyclicBaseChange.ExponentSymmetry.t4S H
theorem CyclicBaseChange.bdDn (H : TotallyRealFunctoriality.TemperednessDescent.Hy) : CyclicBaseChange.BdDn := CyclicBaseChange.ExponentSymmetry.bdDn H
theorem CyclicBaseChange.cls (I : AutomorphicTensorProduct.In) (hs : CyclicBaseChange.Sym) (h : CyclicBaseChange.Sh) (d : CyclicBaseChange.ExponentBelowHalfExists) (p : CyclicBaseChange.Pow) : CyclicBaseChange.Cls := CyclicBaseChange.ExponentSymmetry.cls I hs h d p
end
end
