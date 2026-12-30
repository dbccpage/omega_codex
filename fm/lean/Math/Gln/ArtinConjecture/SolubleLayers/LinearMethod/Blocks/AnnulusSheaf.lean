import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FontaineMap
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {R S : Type} {J J' : Ivl}

section
variable [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S}

theorem Ann.exists_glue {I : Ivl} (h : I ≤ J) (h' : I ≤ J') {x : Ann p R J} {y : Ann p R J'} (e : Ann.res h x = Ann.res h' y) :
    ∃ z : Ann p R (J ⊔ J'), Ann.res le_sup_left z = x ∧ Ann.res le_sup_right z = y := by
  exact AnnulusFontaineMap.exists_sup fun b => by simpa using congrArg (Ann.coef b) e
theorem Ann.exists_split {I : Ivl} (h : I ≤ J) (h' : I ≤ J') (e : I.snd = J.snd) (e' : I.fst = J'.fst) :
    ∃ (a : Ann p R I →L[R] Ann p R J) (b : Ann p R I →L[R] Ann p R J'),
      ∀ x, Ann.res h (a x) + Ann.res h' (b x) = x ∧ ‖a x‖ ≤ ‖x‖ ∧ ‖b x‖ ≤ ‖x‖ := by
  obtain ⟨a, a1, a2⟩ := Ann.exists_clm (p := p) (R := R) (J := I) (M := 1) (fun y => if ‖y.1‖ ≤ 1 then 0 else Ann.tch R J y.1) fun y => by
    split_ifs with k
    exacts [by simp [gaussWeight_nonneg₂], (Ann.norm_teichmuller_le_gw _).trans (by simp [gw_eq_of_one_le_norm (not_le.1 k).le, e])]
  obtain ⟨b, b1, b2⟩ := Ann.exists_clm (p := p) (R := R) (J := I) (M := 1) (fun y => if ‖y.1‖ ≤ 1 then Ann.tch R J' y.1 else 0) fun y => by
    split_ifs with k
    exacts [(Ann.norm_teichmuller_le_gw _).trans (by simp [gw_eq_of_norm_le_one k, e']), by simp [gaussWeight_nonneg₂]]
  refine ⟨a, b, fun x => ⟨Ann.clm_ext ((Ann.res h).toLinearMap ∘ₗ a.toLinearMap + (Ann.res h').toLinearMap ∘ₗ b.toLinearMap) .id
    (((Ann.continuous_res h).comp a.2).add ((Ann.continuous_res h').comp b.2)) continuous_id (fun y => ?_) x, by simpa using a2 x, by simpa using b2 x⟩⟩
  by_cases k : ‖y.1‖ ≤ 1 <;> simp [a1, b1, k]

theorem Ann.exists_map (h : IsHom p f) {M e : ℝ} (b : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ (p : ℝ) ^ e) (k : ∀ s ∈ J', s - e ∈ J) :
    ∃ F : Ann p R J →+* Ann p S J', Continuous F ∧ ∀ x, F (Per.res J x) = Per.res J' (Per.map h x) := by
  exact AnnulusFontaineMap.exists_map h (abs_nonneg M) (fun x => by grw [b, ← le_abs_self]) k

unseal Per Per.of in
theorem Per.isUniformEmbedding : IsUniformEmbedding fun (x : Per p R) J => Per.res J x := by
  have h : IsUniformInducing fun (u : Pre p R) J => Ann.of J u := ⟨rfl⟩
  obtain ⟨F, i, e⟩ : ∃ F : Per p R → ∀ J, Ann p R J, IsUniformInducing F ∧ ∀ u, F (Per.of u) = fun J => Ann.of J u :=
    ⟨_, UniformSpace.Completion.isUniformInducing_extension h, UniformSpace.Completion.extension_coe h.uniformContinuous⟩
  exact Per.dense.equalizer i.uniformContinuous.continuous (continuous_pi Per.continuous_res) (funext fun u => by simp [e]) ▸ i.isUniformEmbedding
theorem Per.res_injective (J : Ivl) : Function.Injective (Per.res (p := p) (R := R) J) := by
  refine fun x y e => Per.isUniformEmbedding.injective (funext fun J' => ?_)
  simpa using congrArg (Ann.res le_sup_right) (Ann.res_injective le_sup_left (a₁ := Per.res (J ⊔ J') x) (a₂ := Per.res _ y) (by simpa))
theorem Per.exists_of_compatible (x : ∀ J, Ann p R J) (h : ∀ J J' (k : J' ≤ J), Ann.res k (x J) = x J') :
    ∃ y : Per p R, ∀ J, Per.res J y = x J := by
  choose u hu using fun q : Ivl × ℕ => Ann.dense_res.exists_dist_lt (x q.1) (Nat.one_div_pos_of_nat (n := q.2))
  refine Exists.imp (fun _ => congrFun) (Per.isUniformEmbedding.isClosedEmbedding.isClosed_range.mem_of_tendsto (b := atTop ×ˢ atTop)
    (f := fun q J => Per.res J (u q)) (x := x) (tendsto_pi_nhds.2 fun J => ?_) (.of_forall fun q => ⟨u q, rfl⟩))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (((eventually_ge_atTop J).prod_inl _).mono
    fun q k => le_trans ?_ (hu q).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd))
  rw [dist_eq_norm', dist_eq_norm, ← h _ _ k, ← Ann.res_res k, ← map_sub]; exact Ann.norm_mor_le ..
theorem Per.isClosedEmbedding_algebraMap : IsClosedEmbedding (algebraMap R (Per p R)) := by
  exact Function.LeftInverse.isClosedEmbedding (f := fun x : Per p R => Ann.coef 1 (Per.res 0 x)) (fun x => by simp) (by fun_prop)
    (Per.isUniformEmbedding.isInducing.continuous_iff.2 (continuous_pi fun J => by simpa using continuous_algebraMap R (Ann p R J)))
instance : ContinuousSMul R (Per p R) := continuousSMul_of_algebraMap _ _ Per.isClosedEmbedding_algebraMap.continuous
instance : ContinuousSMul (Weil p) (Per p R) := ⟨continuous_iff_continuousAt.2 fun q => by
  have : Tendsto (fun q : Weil p × Per p R => q.1 • q.2) (𝓝 1 ×ˢ 𝓝 q.2) (𝓝 q.2) :=
    Per.isUniformEmbedding.isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun _ => AnnulusFontaineMap.tendsto_smul _)
  simpa [ContinuousAt, mul_smul] using
    (this.comp (((continuous_fst.const_mul q.1⁻¹).tendsto' q 1 (by simp)).prodMk (continuous_snd.tendsto q))).const_smul q.1⟩

theorem cob_mem {K : PField p} {n : Type} [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (x) : cob ρ x ∈ Z1 ρ := by
  refine ⟨continuous_pi fun i => (continuous_finsetSum _ fun j _ => (ρ.continuous.matrix_elem i j).smul
    (continuous_subtype_val.smul (continuous_const (y := x j)))).sub (continuous_const (y := x i)), fun v w => ?_⟩
  simp [cob_apply, tw_mul]

theorem IsHom.exists_renorm (h : IsHom p f) : ∃ (S' : Type) (_ : NormedCommRing S') (_ : Algebra (Unr p) S') (_ : Coef p S')
    (e : S ≃+* S'), IsHom p e.toRingHom ∧ IsHom p e.symm.toRingHom ∧ ∀ x, ‖e (f x)‖ ≤ ‖x‖ := by
  exact AnnulusFontaineMap.exists_renorm h
end

variable [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] {f : R →+* S}

theorem fontaineMap_mul (x y : Per p R) : fontaineMap (x * y) = fontaineMap x * fontaineMap y := by
  obtain ⟨G, -, e, -⟩ := AnnulusFontaineMap.exists_algHom_eq_fontaineMap p R
  simp only [e, map_mul]
theorem fontaineMap_inf_eq_theta (a : Ainf p) : fontaineMap (Per.inf R a) = cp p R (θ p a) := by
  exact (AnnulusFontaineMap.exists_algHom_eq_fontaineMap p R).choose_spec.2.2 a
theorem fontaineMap_one : fontaineMap (1 : Per p R) = 1 := by
  simpa using fontaineMap_inf_eq_theta (p := p) (R := R) 1
theorem norm_fontaineMap_le (x : Per p R) : ‖fontaineMap x‖ ≤ ‖Per.res (.pure 0) x‖ := by
  obtain ⟨G, b, e, -⟩ := AnnulusFontaineMap.exists_algHom_eq_fontaineMap p R
  exact e x ▸ b _
theorem fontaineMap_map (h : IsHom p f) (l : IsLin p f) (x : Per p R) : fontaineMap (Per.map h x) = f (fontaineMap x) := by
  refine AnnulusFontaineMap.hom_ext_inf ((AlgHom.ofLinearMap fontaineMap.toLinearMap fontaineMap_one fontaineMap_mul).toRingHom.comp (Per.map h))
    (f.comp (AlgHom.ofLinearMap fontaineMap.toLinearMap fontaineMap_one fontaineMap_mul).toRingHom) (fontaineMap.continuous.comp (Per.continuous_map h))
    (h.cont.comp fontaineMap.continuous) (by simp) (fun a => ?_) x
  have (z : ℂ_[p]) : cp p S z = f (cp p R z) :=
    UniformSpace.Completion.induction_on z (isClosed_eq (isHom_scalarMap p S).cont (h.cont.comp (isHom_scalarMap p R).cont)) fun a => by simp [l a]
  simp [fontaineMap_inf_eq_theta, this]

end ArtinSoluble.L.Blk
