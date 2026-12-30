import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.UnipotentDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.LocalZetaIntegralConvergence
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open UnramifiedZetaComputation₂ (UnitaryZetaIntegrand Fz_inv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem rightTranslate_zetaIntegrand {W : LocalOddUnitary n v → ℂ} {f : LocalEvenUnitary n v → FnL n v} {j : LocalEvenUnitary n v} (h1 : rt (emb j) W = W) (h2 : rt j f = f) :
    rt j (UnitaryZetaIntegrand W f) = UnitaryZetaIntegrand W f := funext fun h => by
  have e1 := congrFun h1 (emb h)
  have e2 := congrFun h2 h
  simp only [rt] at e1 e2
  simp only [rt, UnitaryZetaIntegrand, map_mul, e1, e2]
theorem localZetaRationality_of_iwasawa (hI : IwasawaProperties n v) {𝔉 : FamilyOverPlaces n v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hG : StMatG ψ 𝒲) (hL : StMatL ψ 𝔉) :
    LocalZetaRationality ψ 𝔉 𝒲 := by
  intro θ _ h1 h2 Λ hΛ hA du W hW f hf
  have sec := fun z => (hA du).2.mem f hf z
  have hwl : ∀ z h, WhL ψ (f z h) := fun z h => ((hA du).1.good z).wh _ ((sec z).1 h)
  have hWh : IsUnitaryWhittakerFunction ψ W := h1.2.1 W hW
  have sW : FSmooth W := h1.1.2.2.1 W hW
  let J : Subgroup (LocalEvenUnitary n v) := (stab W).comap emb ⊓ ⨅ z, stab (f z)
  have hJ : IsOpen (J : Set (LocalEvenUnitary n v)) := by
    have o := (IsOpen.preimage emb_cont sW).inter hf.2.2
    convert o using 1
    ext h
    simp [J, Subgroup.mem_iInf, mem_stab]
  obtain ⟨N, k, w, H⟩ := red hI (fun z => UnitaryZetaIntegrand W (f z)) J hJ
    (fun z j hj => rightTranslate_zetaIntegrand hj.1 (Subgroup.mem_iInf.1 hj.2 z))
    (fun z x hx h => Fz_inv hWh (sec z) (hwl z) x hx h)
  have co := fun j => core hG hL h1 h2 hΛ du hW (k j) (hf.2.1 _ (k j).2)
  choose P Q hP hQ co using co
  have te := fun z j μ => term (sec z) W μ (k j).1
  simp only [te] at H
  have H' := fun z hz => H (sgn 𝔉 du z) fun j => (co j z hz).2.1
  have R : ∃ P Q : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) P ∧ Laurent (residueCardAbove v) Q ∧ ∀ z ∈ shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z)) * Q z = P z := by
    refine ⟨fun z => ∑ j, w j * (P j z * ∏ i ∈ Finset.univ.erase j, Q i z), fun z => ∏ j, Q j z,
      LC.lsum _ fun j _ => (Laurent.const _).mul ((hP j).mul (LC.laurent_finset_prod₂ _ fun i _ => hQ i)),
      LC.laurent_finset_prod₂ _ fun i _ => hQ i, fun z hz => ⟨Finset.prod_ne_zero_iff.2 fun j _ => (co j z hz).1, ?_⟩⟩
    refine (congrArg (· * _) (H' z hz).2).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [← (co j z hz).2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [mul_assoc]
  refine ⟨fun z hz => ?_, ?_, R⟩
  · have := (H' _ hz).1
    rw [sgn_sgn] at this
    exact this
  · obtain ⟨P, Q, hP, hQ, h⟩ := R
    exact ((hP.cont (one_lt_placeResidueCard v)).continuousOn.div (hQ.cont (one_lt_placeResidueCard v)).continuousOn
      fun z hz => (h z hz).1).congr fun z hz => eq_div_of_mul_eq (h z hz).1 (h z hz).2
theorem rightTranslate_sphericalSection_eq (hI : IwasawaProperties n v) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) {j : LocalEvenUnitary n v} (hj : j ∈ EvenUnitaryIntegralPoints n v) :
    rt j f = f := funext fun x => by
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [rightTranslate_apply₂, mul_assoc, UnramifiedZetaComputation₂.sph_at hf a b (mul_mem hk hj), UnramifiedZetaComputation₂.sph_at hf a b hk]
theorem zetaIntegralSphericalSection_of_iwasawa (hI : IwasawaProperties n v) (hn : 1 ≤ n) {𝔉 : FamilyOverPlaces n v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hG : StMatG ψ 𝒲) :
    ZetaIntegralSphericalSection ψ 𝔉 𝒲 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro θ _ ho h1 h2 hU χ hχ du W' f hf W hW
  have hwl : ∀ z h, WhL ψ (f z h) := fun z => UnramifiedZetaComputation₂.whittaker_sphericalSection_apply hI (UnramifiedZetaComputation₂.tensorCasselmanShalika_whittaker hI (hf z).1) (hf z).2
  have hWh : IsUnitaryWhittakerFunction ψ W := h1.2.1 W hW
  have sW : FSmooth W := h1.1.2.2.1 W hW
  let J : Subgroup (LocalEvenUnitary (m + 1) v) := (stab W).comap emb ⊓ EvenUnitaryIntegralPoints (m + 1) v
  have hJ : IsOpen (J : Set (LocalEvenUnitary (m + 1) v)) := (IsOpen.preimage emb_cont sW).inter isOpen_evenIntegralSubgroup
  obtain ⟨N, k, w, H⟩ := red hI (fun z => UnitaryZetaIntegrand W (f z)) J hJ
    (fun z j hj => rightTranslate_zetaIntegrand hj.1 (rightTranslate_sphericalSection_eq hI (hf z).2 hj.2))
    (fun z x hx h => Fz_inv hWh (hf z).2.1 (hwl z) x hx h)
  have te := fun z j μ => (term (hf z).2.1 W μ (k j).1).trans (by rw [(hf z).2.2 _ (k j).2])
  simp only [te] at H
  have b := fun j η hη Y => bd hG h1 h2 hχ du (fun z => (hf z).1) hW (k j) (η := η) hη Y
  have nb : ∀ z₀ ∈ shiftedOrthantTubeDomain (FamilyBlockIndex 𝔉) θ, ∃ η > 0, ∃ Y,
      {z : ZZ 𝔉 | ∀ i, (z i).re + 1 / 2 - θ ∈ Set.Ioo η Y} ∈ nhds z₀ := fun z₀ hz => by
    obtain ⟨η, η0, hη⟩ := Pi.exists_forall_pos_add_lt hz
    obtain ⟨Y, hY⟩ := (Set.finite_range fun i => (z₀ i).re + 1 / 2 - θ).bddAbove
    refine ⟨η, η0, Y + 1, eventually_all.2 fun i => ContinuousAt.eventually_mem
      (f := fun z : ZZ 𝔉 => (z i).re + 1 / 2 - θ) (Continuous.continuousAt (by fun_prop)) (Ioo_mem_nhds ?_ ?_)⟩
    · linarith [hη i]
    · linarith [hY ⟨i, rfl⟩]
  have H' := fun z hz => H (sgn 𝔉 du z) fun j => by
    obtain ⟨η, η0, Y, h⟩ := nb z hz
    obtain ⟨u, hu, hu'⟩ := b j η η0 Y
    exact hu.of_norm_bounded fun μ => hu' μ z (mem_of_mem_nhds h)
  refine ⟨fun z hz => ?_, ContinuousOn.congr ?_ fun z hz => (H' z hz).2⟩
  · have := (H' _ hz).1
    rw [sgn_sgn] at this
    exact this
  refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul fun z hz => ?_
  obtain ⟨η, η0, Y, h⟩ := nb z hz
  obtain ⟨u, hu, hu'⟩ := b j η η0 Y
  refine ((continuousOn_tsum (fun μ => Continuous.continuousOn (continuous_const.mul ?_)) hu
    hu').continuousAt h).continuousWithinAt
  simp only [fun z => UnramifiedZetaComputation₂.tensorCasselmanShalika_apply_tA (hf z).1 μ]
  refine continuous_finsetProd _ fun u _ => ?_
  split_ifs
  · exact continuous_const.mul (cont_term 𝔉 hχ du u (μ u))
  · exact continuous_const
end UnitaryLift.LocalZetaIntegralConvergence
namespace UnitaryLift
theorem localZetaIntegralRationalAll_of_TIwa_TMatG_TMatL : IwasawaPropertiesAll → OddUnitaryMatrixExpansionAll → LeviMatrixExpansionAll → LocalZetaIntegralRationalAll := by
  intro hI hG hL E _ _ _ n v ψ hn hok 𝔉 𝒲
  exact LocalZetaIntegralConvergence.localZetaRationality_of_iwasawa (hI E n v ψ hn hok) (hG E n v ψ hn hok 𝔉 𝒲) (hL E n v ψ hn hok 𝔉 𝒲)
theorem T22c_of_casselmanShalikaFamiliesAll : IwasawaPropertiesAll → OddUnitaryMatrixExpansionAll → CasselmanShalikaFamiliesAll → ZetaSphericalSectionAll := by
  intro hI hG _ E _ _ _ n v ψ hn hok 𝔉 𝒲
  exact LocalZetaIntegralConvergence.zetaIntegralSphericalSection_of_iwasawa (hI E n v ψ hn hok) hn (hG E n v ψ hn hok 𝔉 𝒲)
end UnitaryLift
