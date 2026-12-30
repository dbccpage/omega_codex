import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.UnramifiedCharacterValues
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameter
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF}

theorem core {N : ℕ} (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) (hL : IsLocalLanglandsData a ε r) (e : Fin N → ℂ) (he : ∀ i, ‖e i‖ = 1)
    (χ : Fin N → Irr x 1) (c : Fin N → x.Kˣ →* ℂˣ) (hc1 : ∀ i (z : x.Kˣ), ‖(z : x.K)‖ = 1 → c i z = 1)
    (hcϖ : ∀ i (ϖ : x.Kˣ), RamanujanSelberg.Unif x.v ϖ → ((c i ϖ : ℂˣ) : ℂ) = e i) (hcc : ∀ i, (χ i).IsCentralCharacter (c i))
    (σ : Irr x N) (hQ : IsQuotientOfInduced χ 0 σ) :
    (r x N σ).Unr ∧ (∀ (w : x.W) (m : ℕ), deg w = -m → 0 < m → (r x N σ).tr w = ∑ i, e i ^ m) ∧
      (r x N σ).IsTemperedParameter ∧ ArtinGalois.Par.SmallF (r x N σ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif x
  have hcv : ∀ i (w : x.W), ((c i (a x w) : ℂˣ) : ℂ) = e i ^ (-(deg w)) := fun i w =>
    unr_val (c i) (e i) ϖ hϖ (hc1 i) (hcϖ i ϖ hϖ) (a x w) (deg w) ((hL.1 x).2.1 w)
  have hdet : ∀ i (w : x.W), ((r x 1 (χ i)).ρ w).det = e i ^ (-(deg w)) := fun i w => by
    rw [hL.2.2.cc x 1 (χ i) (c i) (hcc i) w, hcv]
  have hval : ∀ i (w : x.W), (r x 1 (χ i)).ρ w = (e i ^ (-(deg w))) • (1 : Mat 1) := fun i w => by
    rw [one_eq ((r x 1 (χ i)).ρ w), hdet]
  have hEss : ∀ i, (r x 1 (χ i)).IsEssentiallyDiscreteParameter ((fun _ : Fin N => (0 : ℝ)) i) := fun i =>
    ess_zero_of_norm_det_eq_one _ (fun w => by rw [hdet, norm_zpow, he i, _root_.one_zpow])
  have hS : WD.IsSum (fun i => r x 1 (χ i)) 0 (r x N σ) :=
    hL.2.2.lang x N N (fun _ => 1) χ (fun _ => 0) σ antitone_const hEss hQ
  refine ⟨?_, fun w m hd hm => ?_, ⟨N, fun _ => 1, fun i => r x 1 (χ i), hEss, hS⟩,
    ⟨N, fun _ => 1, fun i => r x 1 (χ i), fun _ => 0, fun i => ⟨hEss i, by norm_num⟩, ?_, ?_⟩⟩
  · obtain ⟨_, j, hj, hr⟩ := hS
    refine ⟨zero_of j hj _ fun i => ?_, ?_⟩
    · rw [(hr i).1, nil_one _ (r x 1 (χ i)).nil, Matrix.mul_zero]
    · refine eq_top_iff.2 fun v _ => ?_
      simp only [WD.inv, Submodule.mem_iInf]
      intro w hw
      have h1 : (r x N σ).ρ w - 1 = 0 := zero_of j hj _ fun i => by
        rw [Matrix.sub_mul, (hr i).2 w, hval, hw]
        simp [nrm]
      rw [LinearMap.mem_ker, h1]
      simp
  · rw [ArtinGaloisProofs.e_e53.sumTr hS w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WD.tr, hval, hd]
    simp [nrm]
  · convert hS using 1
    skip
  · convert hS using 1
    funext i; simp

end ArtinGaloisProofs.UnramifiedParameter
