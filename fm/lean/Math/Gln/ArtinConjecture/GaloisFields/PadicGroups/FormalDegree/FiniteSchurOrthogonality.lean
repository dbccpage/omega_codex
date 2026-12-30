import Mathlib
set_option autoImplicit false
set_option linter.all false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant

variable {H : Type} [Group H] [Fintype H] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (r : H →* Module.End ℂ V)

theorem schur_fin [Nontrivial V] (hi : ∀ S : Submodule ℂ V, (∀ g, ∀ a ∈ S, r g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (P : Module.Dual ℂ V) (w a : V) :
    ∑ h, P (r h a) • r h⁻¹ w = ((Fintype.card H : ℂ) * P w / (Module.finrank ℂ V : ℂ)) • a := by
  classical
  let Φ : Module.End ℂ V := ∑ h, (P ∘ₗ r h).smulRight (r h⁻¹ w)
  have hv : ∀ v, Φ v = ∑ h, P (r h v) • r h⁻¹ w := fun v => by simp [Φ, LinearMap.sum_apply]
  have hc : ∀ g v, Φ (r g v) = r g (Φ v) := fun g v => by
    simp only [hv, map_sum, map_smul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply, mul_inv_rev]
    rw [← Module.End.mul_apply (r g) (r g⁻¹), ← map_mul r g g⁻¹, mul_inv_cancel, map_one, Module.End.one_apply]
  obtain ⟨c, hcv⟩ : ∃ c : ℂ, ∀ v, Φ v = c • v := by
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue Φ
    refine ⟨c, ?_⟩
    rcases hi (Module.End.eigenspace Φ c) (fun g v hv' => by
      rw [Module.End.mem_eigenspace_iff] at hv' ⊢
      rw [hc, hv', map_smul]) with h | h
    · exact absurd h hc'
    · exact fun v => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)
  have ht : LinearMap.trace ℂ V Φ = (Fintype.card H : ℂ) * P w := by
    rw [map_sum, Finset.sum_congr rfl fun h _ => (LinearMap.trace_smulRight _ _)]
    have e : ∀ h, P (r h (r h⁻¹ w)) = P w := fun h => by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp [e]
  have ht' : LinearMap.trace ℂ V Φ = c * (Module.finrank ℂ V : ℂ) := by
    rw [show Φ = c • LinearMap.id from LinearMap.ext fun v => hcv v, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  rw [← hv, hcv, ← ht, ht', mul_div_cancel_right₀ _ hd]

theorem inv_form [Nontrivial V] (P : Module.Dual ℂ V) (hP : P ≠ 0) :
    ∃ a : V, P a = 1 ∧ (∀ h, conj (P (r h a)) = P (r h⁻¹ a)) ∧
      ∀ h (c : ℂ), c * conj c = 1 → (∀ v, P (r h v) = c * P v) → r h a = c • a := by
  classical
  let b := Module.finBasis ℂ V
  let H0 : V → V → ℂ := fun v w => ∑ h, ∑ i, b.repr (r h v) i * conj (b.repr (r h w) i)
  have hadd : ∀ v v' w, H0 (v + v') w = H0 v w + H0 v' w := fun v v' w => by
    simp [H0, add_mul, Finset.sum_add_distrib]
  have hsm : ∀ (c : ℂ) v w, H0 (c • v) w = c * H0 v w := fun c v w => by
    simp [H0, Finset.mul_sum, mul_assoc]
  have hsm' : ∀ (c : ℂ) v w, H0 v (c • w) = conj c * H0 v w := fun c v w => by
    simp [H0, Finset.mul_sum, mul_left_comm]
  have hadd' : ∀ v w w', H0 v (w + w') = H0 v w + H0 v w' := fun v w w' => by
    simp [H0, mul_add, Finset.sum_add_distrib]
  have hcj : ∀ v w, conj (H0 v w) = H0 w v := fun v w => by simp [H0, mul_comm]
  have hinv : ∀ g v w, H0 (r g v) (r g w) = H0 v w := fun g v w => by
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply]
  have hmv : ∀ g v w, H0 (r g v) w = H0 v (r g⁻¹ w) := fun g v w => by
    conv_rhs => rw [← hinv g, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hdef : ∀ v, H0 v v = 0 → v = 0 := fun v hv => by
    have e : H0 v v = ((∑ h, ∑ i, Complex.normSq (b.repr (r h v) i) : ℝ) : ℂ) := by
      simp [H0, Complex.mul_conj]
    rw [e, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg
      (fun h _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)] at hv
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).1 (hv 1 (Finset.mem_univ _))
    refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
    simpa [map_one] using Complex.normSq_eq_zero.1 (h1 i (Finset.mem_univ _))
  let J : V → V := fun w => b.equivFun.symm fun i => conj (b.equivFun w i)
  have hJa : ∀ w w', J (w + w') = J w + J w' := fun w w' => by
    simp only [J, ← map_add]; congr 1; funext i; simp
  have hJs : ∀ (c : ℂ) w, J (c • w) = conj c • J w := fun c w => by
    simp only [J, ← map_smul]; congr 1; funext i; simp
  have hJ0 : ∀ w, J w = 0 → w = 0 := fun w hw => by
    refine b.equivFun.map_eq_zero_iff.1 (funext fun i => ?_)
    have := congrFun ((b.equivFun.apply_symm_apply _).symm.trans (congrArg b.equivFun hw)) i
    rw [map_zero, Pi.zero_apply] at this
    exact (map_eq_zero _).1 this
  let S : V →ₗ[ℂ] Module.Dual ℂ V := LinearMap.mk₂ ℂ (fun w v => H0 v (J w))
    (fun w w' v => by rw [hJa, hadd']) (fun c w v => by rw [hJs, hsm', Complex.conj_conj, smul_eq_mul])
    (fun w v v' => hadd v v' _) (fun c w v => hsm c v _)
  have hinj : Function.Injective S := (injective_iff_map_eq_zero S).2 fun w hw =>
    hJ0 w (hdef _ (LinearMap.congr_fun hw (J w)))
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj P
  set y := J w with hy
  have hPy : ∀ v, P v = H0 v y := fun v => by rw [← hw]; rfl
  have hy0 : H0 y y ≠ 0 := fun h => hP (LinearMap.ext fun v => by
    rw [hPy, hdef y h, ← zero_smul ℂ (0 : V), hsm']; simp)
  refine ⟨(H0 y y)⁻¹ • y, by rw [map_smul, hPy, smul_eq_mul, inv_mul_cancel₀ hy0], fun h => ?_, fun h c hc hh => ?_⟩
  · simp only [map_smul, hPy, hsm, map_mul, map_inv₀, hcj]
    rw [hmv h⁻¹, inv_inv]
  · have e1 : ∀ v, H0 v (r h⁻¹ y - conj c • y) = 0 := fun v => by
      have : r h⁻¹ y - conj c • y = r h⁻¹ y + ((-1 : ℂ) * conj c) • y := by simp [sub_eq_add_neg]
      rw [this, hadd', hsm', ← hmv, ← hPy, hh, hPy]
      simp
    have e2 := sub_eq_zero.1 (hdef _ (e1 _))
    have e3 := congrArg (fun z => c • r h z) e2
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, map_smul, smul_smul,
      hc, one_smul] at e3
    rw [map_smul, ← e3, smul_comm]

theorem coset_int {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {S N : Subgroup G} (hN : IsOpen (N : Set G))
    (hS : IsCompact (S : Set G)) (hle : N ≤ S) [Fintype (↥S ⧸ N.subgroupOf S)] (f : G → ℂ) (h0 : ∀ g, g ∉ S → f g = 0)
    (hr : ∀ s ∈ S, ∀ k ∈ N, f (s * k) = f s) :
    ∫ g, f g ∂μ = (μ.real (N : Set G) : ℂ) * ∑ q : ↥S ⧸ N.subgroupOf S, f (q.out : G) := by
  classical
  let A : (↥S ⧸ N.subgroupOf S) → Set G := fun q => {g | (q.out : G)⁻¹ * g ∈ N}
  have hA : ∀ q, MeasurableSet (A q) := fun q => (hN.preimage (continuous_const_mul _)).measurableSet
  have hsub : ∀ q, A q ⊆ (S : Set G) := fun q g hg => by
    have := S.mul_mem q.out.2 (hle hg)
    rwa [mul_inv_cancel_left] at this
  have hvol : ∀ q, μ (A q) = μ (N : Set G) := fun q => measure_preimage_mul μ _ _
  have key : f = fun g => ∑ q, (A q).indicator (fun _ => f (q.out : G)) g := by
    funext g
    by_cases hg : g ∈ S
    · rw [Finset.sum_eq_single ((⟨g, hg⟩ : S) : ↥S ⧸ N.subgroupOf S)]
      · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf S) (⟨g, hg⟩ : S)
        have e : ((QuotientGroup.mk (s := N.subgroupOf S) (⟨g, hg⟩ : S)).out : G) = g * (k : S) := by rw [hk]; rfl
        have hkN : ((k : S) : G) ∈ N := k.2
        rw [Set.indicator_of_mem, e, hr g hg _ hkN]
        show _⁻¹ * g ∈ N
        rw [e, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact inv_mem hkN
      · intro q _ hq
        refine Set.indicator_of_notMem (fun h => hq ?_) _
        rw [← QuotientGroup.out_eq' q]
        exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf, A] using h)
      · simp
    · rw [h0 g hg, Finset.sum_eq_zero fun q _ => Set.indicator_of_notMem (fun h => hg (hsub q h)) _]
  have hfin : ∀ q, μ (A q) ≠ ⊤ := fun q => ((measure_mono (hsub q)).trans_lt hS.measure_lt_top).ne
  conv_lhs => rw [key]
  rw [integral_finsetSum _ fun q _ => (integrable_indicator_iff (hA q)).2 (integrableOn_const (hfin q)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_indicator_const _ (hA q), Complex.real_smul, measureReal_def, measureReal_def, hvol]

end ArtinGaloisProofs.SchurOrthogonalityConstant
