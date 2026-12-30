import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.CosetSums
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureLocalStep
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nondeg {σ σ' : LocalCorrespondence.Irr x n} {B : σ.V →ₗ[ℂ] σ'.V →ₗ[ℂ] ℂ} (hB0 : B ≠ 0)
    (hB : ∀ g a b, B (σ.π g a) (σ'.π g b) = B a b) (z : σ'.V) (hz : ∀ a, B a z = 0) : z = 0 := by
  have hi := ArtinGaloisProofs.JacquetAdmissibility.irred' σ'
  rcases hi.2 (LinearMap.ker B.flip) (fun g ξ hξ => by
    rw [LinearMap.mem_ker] at hξ ⊢
    refine LinearMap.ext fun a => ?_
    have e := hB g (σ.π g⁻¹ a) ξ
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
    rw [LinearMap.flip_apply, LinearMap.zero_apply, e]
    exact LinearMap.congr_fun hξ _) with h | h
  · exact (Submodule.mem_bot ℂ).1 (h ▸ (LinearMap.mem_ker.2 (LinearMap.ext hz)))
  · exfalso; refine hB0 (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
    have : b ∈ LinearMap.ker B.flip := h ▸ Submodule.mem_top
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 this) a

theorem small_sub (U : Set (x.G n)) (hU : U ∈ nhds (1 : x.G n)) : ∃ J : Subgroup (x.G n),
    IsOpen (J : Set (x.G n)) ∧ IsCompact (J : Set (x.G n)) ∧ (J : Set (x.G n)) ⊆ U := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (F := x.F) (v := x.v) (ι := Fin n) hU
  exact ⟨SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, SymplecticTransfer.principalCongruenceSubgroupGL_open m, SymplecticTransfer.principalCongruenceSubgroupGL_compact m, fun g hg => hm g hg⟩

theorem avg (σ : LocalCorrespondence.Irr x n) (a : σ.V) {V0 : Subgroup (x.G n)} (ho : IsOpen (V0 : Set (x.G n)))
    (hc : IsCompact (V0 : Set (x.G n))) :
    ∃ (ab : σ.V) (κ : ℂ), κ ≠ 0 ∧ ab ∈ SymplecticTransfer.LB.fx σ.π V0 ∧ ∀ Ψ : σ.V →ₗ[ℂ] ℂ,
      ∫ s, (if s ∈ V0 then Ψ (σ.π s a) else 0) ∂(Measure.haar : Measure (x.G n)) = κ * Ψ ab := by
  let μ : Measure (x.G n) := Measure.haar
  have hn : {g : x.G n | σ.π g a = a} ∩ (V0 : Set (x.G n)) ∈ nhds (1 : x.G n) :=
    Filter.inter_mem ((σ.smooth a).mem_nhds (by simp)) (ho.mem_nhds V0.one_mem)
  obtain ⟨W, Wo, Wc, Ws⟩ := small_sub _ hn
  have WV : W ≤ V0 := fun g hg => (Ws hg).2
  have Wa : ∀ g ∈ W, σ.π g a = a := fun g hg => (Ws hg).1
  obtain ⟨Q, hQ, hcov, hd⟩ := exists_reps hc Wo WV
  have key : ∀ F : x.G n → ℂ, (∀ v ∈ W, ∀ y, F (y * v) = F y) →
      ∫ s, (if s ∈ V0 then F s else 0) ∂μ = (μ.real W : ℂ) * ∑ q ∈ Q, F q := fun F hF => by
    rw [← integral_sum_leftCoset_ite μ Wo Wc Q F]
    congr 1; funext s
    exact (sum_leftCoset_ite_eq (Ω := (V0 : Set (x.G n))) hQ hcov hd (fun v hv y hy => V0.mul_mem hy (WV hv)) F hF s).symm
  have hF : ∀ Ψ : σ.V →ₗ[ℂ] ℂ, ∀ u : x.G n, ∀ v ∈ W, ∀ y, Ψ (σ.π (u * (y * v)) a) = Ψ (σ.π (u * y) a) :=
    fun Ψ u v hv y => by rw [← mul_assoc, map_mul, Module.End.mul_apply, Wa v hv]
  have κ0 : (μ.real W : ℂ) ≠ 0 := by
    have a1 : μ W ≠ 0 := (Wo.measure_pos μ ⟨1, W.one_mem⟩).ne'
    have a2 : μ W ≠ ⊤ := Wc.measure_lt_top.ne
    exact_mod_cast (ENNReal.toReal_pos a1 a2).ne'
  have e : ∀ Ψ : σ.V →ₗ[ℂ] ℂ, ∫ s, (if s ∈ V0 then Ψ (σ.π s a) else 0) ∂μ =
      (μ.real W : ℂ) * Ψ (∑ q ∈ Q, σ.π q a) := fun Ψ => by
    rw [key (fun s => Ψ (σ.π s a)) (fun v hv y => by simpa using hF Ψ 1 v hv y), map_sum]
  refine ⟨∑ q ∈ Q, σ.π q a, μ.real W, κ0, fun u hu => ?_, e⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro Ψ
  rw [map_sub, sub_eq_zero]
  have e1 := e (Ψ ∘ₗ σ.π u)
  have e2 : ∫ s, (if s ∈ V0 then (Ψ ∘ₗ σ.π u) (σ.π s a) else 0) ∂μ =
      ∫ s, (if s ∈ V0 then Ψ (σ.π s a) else 0) ∂μ := by
    have : (fun s => if s ∈ V0 then (Ψ ∘ₗ σ.π u) (σ.π s a) else 0) =
        fun s => (fun s => if s ∈ V0 then Ψ (σ.π s a) else 0) (u * s) := funext fun s => by
      simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul]
      by_cases h : s ∈ V0
      · rw [if_pos h, if_pos (V0.mul_mem hu h)]
      · rw [if_neg h, if_neg fun h' => h (by simpa using V0.mul_mem (V0.inv_mem hu) h')]
    rw [this, integral_mul_left_eq_self (fun s => if s ∈ V0 then Ψ (σ.π s a) else 0) u]
  rw [e2, e Ψ] at e1
  exact (mul_left_cancel₀ κ0 e1).symm

theorem core_rep {σ σ' : LocalCorrespondence.Irr x n} {B : σ.V →ₗ[ℂ] σ'.V →ₗ[ℂ] ℂ} (hB0 : B ≠ 0)
    (hB : ∀ g a b, B (σ.π g a) (σ'.π g b) = B a b) {V0 V2 : Subgroup (x.G n)} (ho0 : IsOpen (V0 : Set (x.G n)))
    (hc0 : IsCompact (V0 : Set (x.G n))) (ho2 : IsOpen (V2 : Set (x.G n))) (hc2 : IsCompact (V2 : Set (x.G n)))
    {ι : Type} (S : Finset ι) (c : ι → ℂ) (g : ι → x.G n) (T : ι → Finset (x.G n))
    (hT : ∀ i ∈ S, ∀ t ∈ T i, (g i)⁻¹ * t ∈ V0)
    (hcov : ∀ i ∈ S, ∀ y, (g i)⁻¹ * y ∈ V0 → ∃ t ∈ T i, y * t⁻¹ ∈ V2)
    (hd : ∀ i ∈ S, ∀ t ∈ T i, ∀ t' ∈ T i, t * t'⁻¹ ∈ V2 → t = t')
    (hconj : ∀ i ∈ S, ∀ v ∈ V2, (g i)⁻¹ * v * g i ∈ V0)
    (hc : ∀ a ∈ SymplecticTransfer.LB.fx σ.π V0, ∑ i ∈ S, c i • σ.π (g i) a = 0)
    (y : σ'.V) (hy : y ∈ SymplecticTransfer.LB.fx σ'.π V2) :
    ∑ i ∈ S, c i • ∑ t ∈ T i, σ'.π t⁻¹ y = 0 := by
  refine nondeg hB0 hB _ fun a => ?_
  obtain ⟨ab, κ, κ0, hab, hint⟩ := avg σ a ho0 hc0
  let μ : Measure (x.G n) := Measure.haar
  have hμ2 : (μ.real V2 : ℂ) ≠ 0 := by
    have a1 : μ V2 ≠ 0 := (ho2.measure_pos μ ⟨1, V2.one_mem⟩).ne'
    have a2 : μ V2 ≠ ⊤ := hc2.measure_lt_top.ne
    exact_mod_cast (ENNReal.toReal_pos a1 a2).ne'
  let F : x.G n → ℂ := fun s => B (σ.π s a) y
  have hFl : ∀ v ∈ V2, ∀ s, F (v * s) = F s := fun v hv s => by
    show B (σ.π (v * s) a) y = B (σ.π s a) y
    conv_lhs => rw [← hy v hv]
    rw [map_mul, Module.End.mul_apply, hB]
  have hBt : ∀ t, B a (σ'.π t⁻¹ y) = F t := fun t => by
    have := hB t a (σ'.π t⁻¹ y)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
    exact this.symm
  have E : ∀ i ∈ S, (μ.real V2 : ℂ) * ∑ t ∈ T i, F t = κ * B (σ.π (g i) ab) y := fun i hi => by
    rw [← CyclicBaseChange.E.FreeActionSection.int_cosets μ ho2 hc2 (T i) F]
    have p1 : (fun s => ∑ t ∈ T i, (if s * t⁻¹ ∈ V2 then 1 else 0) * F t) =
        fun s => if (g i)⁻¹ * s ∈ V0 then F s else 0 := funext fun s => by
      have h := sum_rightCosetClass (Ω := {s | (g i)⁻¹ * s ∈ V0}) (hT i hi) (hcov i hi) (hd i hi) (fun v hv s hs => by
        show (g i)⁻¹ * (v * s) ∈ V0
        rw [show (g i)⁻¹ * (v * s) = ((g i)⁻¹ * v * g i) * ((g i)⁻¹ * s) by group]
        exact V0.mul_mem (hconj i hi v hv) hs) F hFl s
      simp only [Set.mem_setOf_eq] at h
      rw [← h]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [p1, ← integral_mul_left_eq_self (fun s => if (g i)⁻¹ * s ∈ V0 then F s else 0) (g i)]
    have p2 : (fun s => (fun s => if (g i)⁻¹ * s ∈ V0 then F s else 0) (g i * s)) =
        fun s => if s ∈ V0 then (B.flip y ∘ₗ σ.π (g i)) (σ.π s a) else 0 := funext fun s => by
      simp only [inv_mul_cancel_left, LinearMap.comp_apply, LinearMap.flip_apply, F, map_mul,
        Module.End.mul_apply]
    rw [p2, hint]
    simp
  have h1 : B a (∑ i ∈ S, c i • ∑ t ∈ T i, σ'.π t⁻¹ y) = ∑ i ∈ S, c i * ∑ t ∈ T i, F t := by
    simp only [map_sum, map_smul, smul_eq_mul, hBt]
  have h0 := congrArg (B.flip y) (hc ab hab)
  simp only [map_sum, map_smul, LinearMap.flip_apply, smul_eq_mul, map_zero] at h0
  have : (μ.real V2 : ℂ) * B a (∑ i ∈ S, c i • ∑ t ∈ T i, σ'.π t⁻¹ y) = 0 := by
    rw [h1, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi => show (μ.real V2 : ℂ) * (c i * ∑ t ∈ T i, F t) =
      κ * (c i * B (σ.π (g i) ab) y) by rw [mul_left_comm, E i hi]; ring]
    rw [← Finset.mul_sum, h0, mul_zero]
  exact (mul_eq_zero.1 this).resolve_left hμ2

end ArtinGaloisProofs.SpectralMeasureLocalStep
