import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.OpenStabilisers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.PureFormTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ} (v : Pl k) {ι : Type} (s : Finset ι) (c : ι → ℂ)
  (x : ι → GL (Fin m) (v.adicCompletion k))

def tr (φ : G k m → ℂ) : G k m → ℂ := fun g => ∑ j ∈ s, c j * φ (g * finitePlaceEmbedding v (x j))

theorem cuspidal_sum_translates [AdeleTopologyProperties k] (A : St_avg) (φ : G k m → ℂ) (hc : Continuous φ) (hφ : IsCuspidalFunction₂ φ) : IsCuspidalFunction₂ (tr v s c x φ) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hi' g => ?_⟩
  · simp only [tr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hφ.1 γ _ hγ]
  · simp only [tr]
    have hj : ∀ j, Continuous fun y : Blk m i → Ad k => φ (uni y * g * finitePlaceEmbedding v (x j)) := fun j =>
      hc.comp ((cont_uni.mul continuous_const).mul continuous_const)
    unfold avg
    rw [integral_finset_sum s fun j _ => ((A k _).int _ (hj j)).const_mul (c j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    have := hφ.2 i hi hi' (g * finitePlaceEmbedding v (x j))
    unfold avg at this
    simp only [mul_assoc] at this ⊢
    rw [this, mul_zero]

theorem cusp_tr [AdeleTopologyProperties k] (A : St_avg) (hC : St_cusp) (φ : G k m → ℂ) (hφ : IsCuspForm φ) (hne : tr v s c x φ ≠ 0) :
    IsCuspForm (tr v s c x φ) := by
  have hcu := (hC k m φ).1 hφ
  refine (hC k m _).2 ?_ (cuspidal_sum_translates v s c x A φ hφ.cont hcu) ?_ ?_ hne
  · exact continuous_finset_sum s fun j _ => continuous_const.mul (hφ.cont.comp (continuous_mul_const _))
  · intro z
    obtain ⟨c0, hc0⟩ := hφ.cen z
    refine ⟨c0, fun g => ?_⟩
    simp only [tr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hc0]; ring
  · obtain ⟨C0, hC0⟩ := hφ.bdd
    refine ⟨∑ j ∈ s, ‖c j‖ * C0, fun g => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC0 _) (norm_nonneg _)

theorem orbit_fin (hcos : St_cos) (w : Pl k) (i : ℕ) (ϖ : (w.adicCompletion k)ˣ) (hϖ : Unif w ϖ) (hi : i ≤ m) :
    (MulAction.orbit (KO w m) ((blockScalarDiagonal i ϖ : GL (Fin m) (w.adicCompletion k)) : _ ⧸ KO w m)).Finite := by
  obtain ⟨U, -, hbij⟩ := hcos k w m i ϖ hϖ hi
  rw [← hbij.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I : Finset (Fin m) =>
    (Set.finite_singleton I).prod (U I).finite_toSet) fun p hp => Set.mem_iUnion.2 ⟨p.1, ⟨rfl, hp.2⟩⟩)

theorem sat_tr (C : AdelicGLComponentProperties k m) (hcos : St_cos) {w : Pl k} (hw : w ≠ v) (φ : G k m → ℂ) (a : Multiset ℂ)
    (h : Sat w φ a) : Sat w (tr v s c x φ) a := by
  refine ⟨h.1, fun y hy g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [tr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, comm_fin C hw, ← mul_assoc, h.2.1 y hy]
  · have hfin := orbit_fin hcos w i ϖ hϖ hi
    calc hecke w (blockScalarDiagonal i ϖ) (tr v s c x φ) g = ∑ j ∈ s, c j * hecke w (blockScalarDiagonal i ϖ) φ (g * finitePlaceEmbedding v (x j)) := by
          simp only [hecke, tr]
          rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc g, comm_fin C hw, ← mul_assoc]
      _ = ∑ j ∈ s, c j * (√(q w) ^ (i * (m - i)) * a.esymm i * φ (g * finitePlaceEmbedding v (x j))) :=
          Finset.sum_congr rfl fun j _ => by rw [h.2.2 ϖ hϖ i hi]
      _ = _ := by
          simp only [tr, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

theorem archComponent_eq_one_of_norm_le_zero {y : G k m} (hy : ‖(glInfiniteComponent y).val - 1‖ ≤ 0) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy))

theorem lev_tr (C : AdelicGLComponentProperties k m) (φ : G k m → ℂ) (M : (Ad k)ˣ) (hL : Lev Set.univ M φ) :
    ∃ M', IsModulus₂ Set.univ M' ∧ Lev Set.univ M' (tr v s c x φ) := by
  have hU : {y : G k m | ∀ j ∈ s, Near Set.univ 1 M ((finitePlaceEmbedding v (x j))⁻¹ * y * finitePlaceEmbedding v (x j))} ∈ 𝓝 (1 : G k m) := by
    refine (Filter.eventually_all_finset s).2 fun j _ => ?_
    have hcont : Continuous fun y : G k m => (finitePlaceEmbedding v (x j))⁻¹ * y * finitePlaceEmbedding v (x j) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (hcont.tendsto' 1 1 (by simp)).eventually (C.opn 1 M one_pos)
  obtain ⟨ε, M', hε, hM', hN⟩ := C.nhd' _ hU
  refine ⟨M', hM', fun y g hy => ?_⟩
  have hyU := hN y ⟨hy.1.trans hε.le, hy.2⟩
  have hg := archComponent_eq_one_of_norm_le_zero hy.1
  simp only [tr]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hz := hyU j hj
  have hz0 : Near Set.univ 0 M ((finitePlaceEmbedding v (x j))⁻¹ * y * finitePlaceEmbedding v (x j)) :=
    ⟨by simp [map_mul, map_inv, (C.jF v _).1, hg], hz.2⟩
  rw [show g * y * finitePlaceEmbedding v (x j) = g * finitePlaceEmbedding v (x j) * ((finitePlaceEmbedding v (x j))⁻¹ * y * finitePlaceEmbedding v (x j)) by group, hL _ _ hz0]

theorem fd_tr (C : AdelicGLComponentProperties k m) (φ : G k m → ℂ)
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ {ψ : G k m → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => φ (g * jE o)})) :
    FiniteDimensional ℂ (Submodule.span ℂ {ψ : G k m → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => tr v s c x φ (g * jE o)}) := by
  let L : (G k m → ℂ) →ₗ[ℂ] (G k m → ℂ) := ∑ j ∈ s, c j • LinearMap.funLeft ℂ ℂ (fun g : G k m => g * finitePlaceEmbedding v (x j))
  have hL : ∀ F g, L F g = ∑ j ∈ s, c j * F (g * finitePlaceEmbedding v (x j)) := by
    intro F g; simp [L, LinearMap.funLeft_apply]
  have le : Submodule.span ℂ {ψ : G k m → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => tr v s c x φ (g * jE o)} ≤
      (Submodule.span ℂ {ψ : G k m → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => φ (g * jE o)}).map L := by
    refine Submodule.span_le.2 fun f ⟨o, ho, hf⟩ => ⟨fun g => φ (g * jE o), Submodule.subset_span ⟨o, ho, rfl⟩, ?_⟩
    funext g
    rw [hf, hL]
    simp only [tr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc g, ← comm_inf C, ← mul_assoc]
  exact Submodule.finiteDimensional_of_le le

end GeneralLinearForms.Proofs₂.PureFormTranslates
