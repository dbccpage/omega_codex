import Gln.GaussianModel.Foundations.Ideles.Volume

noncomputable section
namespace Grand.Restrict
open GaussianFoundations.Ideles NumberField NumberField.mixedEmbedding Filter Topology Module
open scoped Classical
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

variable (K) in
def both : K × K →+* Adele K where
  toFun a := withArch (mixedEmbedding K a.1) (algebraMap K _ a.2)
  map_one' := by apply Adele.ext <;> simp
  map_zero' := by apply Adele.ext <;> simp
  map_mul' _ _ := by apply Adele.ext <;> simp
  map_add' _ _ := by apply Adele.ext <;> simp

@[simp] theorem arch_both (a) : arch (both K a) = mixedEmbedding K a.1 := arch_withArch ..
@[simp] theorem ev_both (v a) : ev v (both K a) = algebraMap K _ a.2 := rfl
theorem both_self (a : K) : both K (a, a) = algebraMap K _ a := Adele.ext (by simp) fun _ => rfl

theorem dense_both : DenseRange (both K) := fun z => mem_closure_iff_nhds.2 fun V o => by
  obtain ⟨N, n, sub⟩ := exists_small_subset ((continuous_sub_left z).tendsto' 0 z (sub_zero z) o)
  obtain ⟨a, d⟩ := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).surjective.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap K)
    (continuous_arch.comp (Continuous.prodMk_left 0))).exists_dist_lt (arch z) (ε := (N : ℝ)⁻¹) (by positivity)
  obtain ⟨b, m⟩ := exists_add_integral (algebraMap K _ (N : K)⁻¹ * z)
  refine ⟨both K (a, -(N * b)), sub_sub_cancel z (both K _) ▸ sub ⟨?_, fun v => ?_⟩, _, rfl⟩
  · rw [map_sub, arch_both, ← dist_eq_norm, ← arch_algebraMap]; exact d.le
  · refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (m v))
    simp only [← norm_mul, map_sub, map_add, map_mul, map_neg, ev_both, ev_algebraMap]
    rw [map_inv₀, map_natCast, mul_add, mul_inv_cancel_left₀ (mod_cast n), sub_neg_eq_add]

theorem ext_both {T : Type} [TopologicalSpace T] [T2Space T] {f g : Adele K → T} (h : ∀ a b, f (both K (a, b)) = g (both K (a, b)))
    (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) : ∀ x, f x = g x := congrFun (dense_both.equalizer c d (funext fun _ => h ..))

theorem isIntegral_iff {a : K} : IsIntegral ℤ a ↔ ∀ v : Place K, ‖algebraMap K (v.adicCompletion K) a‖ ≤ 1 := by
  refine ⟨fun h => algebraMap_mem_integral (⟨a, h⟩ : 𝓞 K), fun h => ?_⟩
  obtain ⟨b, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K a fun v =>
    (v.valuedAdicCompletion_eq_valuation' a).symm.trans_le (mem_integers.2 (h v))
  exact b.2

theorem both_multiples {a} {N : ℕ} (n : N ≠ 0) : both K a ∈ multiples K N ↔ IsIntegral ℤ ((N : ℚ)⁻¹ • a.2) := by
  rw [isIntegral_iff, inv_natCast_smul_eq ℚ K, smul_eq_mul]
  exact forall_congr' fun v => by rw [ev_both, map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast n))]

theorem exists_linear (f : K →ₗ[ℚ] E) : ∃ g : mixedSpace K →L[ℝ] mixedSpace E, ∀ a, g (mixedEmbedding K a) = mixedEmbedding E (f a) := by
  let g := (latticeBasis K).constr ℝ fun k => mixedEmbedding E (f (integralBasis K k))
  exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun <| (integralBasis K).ext (f₁ := (g.toAddMonoidHom.comp (mixedEmbedding K).toAddMonoidHom).toRatLinearMap)
    (f₂ := (mixedEmbedding E).toAddMonoidHom.toRatLinearMap.comp f) fun k => (congrArg g (latticeBasis_apply K k).symm).trans (Basis.constr_basis ..)⟩

theorem exists_additive (f : K →ₗ[ℚ] E) (int : ∀ a, IsIntegral ℤ a → IsIntegral ℤ (f a)) :
    ∃ Φ : Adele K →+ Adele E, Continuous Φ ∧ ∀ a, Φ (both K a) = both E (f a.1, f a.2) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele K)
  let := IsTopologicalAddGroup.rightUniformSpace (Adele E)
  have := isUniformAddGroup_of_addCommGroup (G := Adele K)
  have := isUniformAddGroup_of_addCommGroup (G := Adele E)
  have : CompleteSpace (Adele E) := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace _
  let : UniformSpace (K × K) := .comap (both K) inferInstance
  have : IsUniformAddGroup (K × K) := .comap (both K)
  have ind : IsUniformInducing (both K) := ⟨rfl⟩
  obtain ⟨g, e⟩ := exists_linear f
  have u := uniformContinuous_of_tendsto_zero (f := (both E).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) <| hasBasis_small.tendsto_right_iff.2 fun N n => by
    filter_upwards [ind.uniformContinuous.continuous.tendsto' 0 0 (map_zero _) (inter_mem ((isOpen_multiples n).mem_nhds (zero_mem _))
      ((g.continuous.comp continuous_arch).tendsto' 0 0 (by simp) (Metric.closedBall_mem_nhds _ (ε := (N : ℝ)⁻¹) (by positivity))))] with a ⟨m, l⟩
    exact ⟨by simpa [e] using l, (both_multiples n).2 (map_smul f .. ▸ int _ ((both_multiples n).1 m))⟩
  have c := (uniformContinuous_uniformly_extend ind dense_both u).continuous
  have eq := uniformly_extend_of_ind ind dense_both u
  generalize (ind.isDenseInducing dense_both).extend ((both E).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) = Φ at c eq
  exact ⟨.mk' Φ (dense_both.induction_on₂ (isClosed_eq (c.comp continuous_add) (c.fst'.add c.snd')) fun a b => by rw [← map_add, eq, eq, eq, map_add]), c, eq⟩

variable (f : K →+* E)

theorem exists_adeleMap₂ : ∃ Φ : Adele K →+* Adele E, Continuous Φ ∧ ∀ a, Φ (both K a) = both E (f a.1, f a.2) := by
  obtain ⟨Φ, c, (e : ∀ a, _ = (both E).comp (f.prodMap f) a)⟩ := exists_additive f.toRatAlgHom.toLinearMap fun _ => map_isIntegral_int f
  exact ⟨.mk' ⟨⟨Φ, by simpa only [map_one] using e 1⟩, dense_both.induction_on₂ (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd'))
    fun a b => show Φ _ = Φ _ * Φ _ by rw [← map_mul, e, e, e, map_mul]⟩ Φ.map_add, c, e⟩

def adeleMap₂ : Adele K →+* Adele E := (exists_adeleMap₂ f).choose

@[fun_prop] theorem continuous_adeleMap₂ : Continuous (adeleMap₂ f) := (exists_adeleMap₂ f).choose_spec.1
@[simp] theorem adeleMap_both (a) : adeleMap₂ f (both K a) = both E (f a.1, f a.2) := (exists_adeleMap₂ f).choose_spec.2 a
theorem adeleMap_algebraMap₂ (a) : adeleMap₂ f (algebraMap K _ a) = algebraMap E _ (f a) := by simp [← both_self]

theorem arch_adeleMap₂ {x : Adele K} {r : ℝ} (h : arch x = algebraMap ℝ _ r) : arch (adeleMap₂ f x) = algebraMap ℝ _ r := by
  obtain ⟨g, e⟩ := exists_linear f.toRatAlgHom.toLinearMap
  have : ∀ x, arch (adeleMap₂ f x) = g (arch x) := ext_both (by simp [e])
  simp only [this, h, Algebra.algebraMap_eq_smul_one, map_smul, show g 1 = 1 by simpa using e 1]

theorem norm_ev_adeleMap [Algebra K E] (v : Place E) : ∃ e ≠ 0, ∀ x, ‖ev v (adeleMap₂ (algebraMap K E) x)‖ = ‖ev (v.under (𝓞 K)) x‖ ^ e := by
  have : v.1.LiesOver (v.under (𝓞 K)).1 := ⟨rfl⟩
  obtain ⟨e, h⟩ : ∃ e : ℕ, ∀ x, ‖ev v (adeleMap₂ (algebraMap K E) x)‖ = ‖ev (v.under (𝓞 K)) x‖ ^ e := by
    have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (v.under (𝓞 K)) v
    generalize (_ * _ : ℕ) = e at h
    exact ⟨e, ext_both fun _ b => by rw [adeleMap_both]; exact h b⟩
  exact ⟨e, by rintro rfl; simpa using h 0, h⟩

variable {F : Type} [Field F] [NumberField F]

theorem exists_adeleLinear (l : F →ₗ[ℚ] K) : ∃ Φ : Adele F → Adele K, Continuous Φ ∧ ∀ a, Φ (both F a) = both K (l a.1, l a.2) := by
  classical
  obtain ⟨d, n, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun k => l (integralBasis F k))
  obtain ⟨Φ, c, e⟩ := exists_additive (d • l) fun a i => by
    have m : a ∈ Submodule.span ℤ (Set.range (integralBasis F)) := (mem_span_integralBasis F).2 ⟨⟨a, i⟩, rfl⟩
    exact (Submodule.span_le (p := (integralClosure ℤ K).toSubmodule.comap (d • l).toAddMonoidHom.toIntLinearMap)).2
      (Set.range_subset_iff.2 fun k => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) m
  exact ⟨fun x => both K ((d : K)⁻¹, (d : K)⁻¹) * Φ x, by fun_prop, fun a => by simp only [e, ← map_mul]; simp [n]⟩

variable [Algebra K F] {ι : Type} [Fintype ι] (b : Basis ι K F)

theorem exists_adeleCoords : ∃ e : Adele F ≃ₜ+ (ι → Adele K), (∀ u, e.symm u = ∑ i, adeleMap₂ (algebraMap K F) (u i) * algebraMap F _ (b i)) ∧
    ∀ a i, e (both F a) i = both K (b.repr a.1 i, b.repr a.2 i) := by
  choose Φ c e using fun i => exists_adeleLinear ((b.coord i).restrictScalars ℚ)
  let s (u : ι → Adele K) := ∑ i, adeleMap₂ (algebraMap K F) (u i) * algebraMap F _ (b i)
  have cs : Continuous s := continuous_finsetSum _ fun i _ => ((continuous_adeleMap₂ _).comp (continuous_apply i)).mul continuous_const
  have k (a : ι → K × K) : s (fun i => both K (a i)) = both F (∑ i, (a i).1 • b i, ∑ i, (a i).2 • b i) := by
    simp only [s, adeleMap_both, ← both_self, ← map_mul, ← map_sum]
    congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Algebra.smul_def]
  refine ⟨.symm { toFun := s, invFun := fun x i => Φ i x, left_inv := fun u => funext fun i => ?_, right_inv := ?_, map_add' := ?_
                  continuous_toFun := cs, continuous_invFun := continuous_pi c }, fun _ => rfl, fun a i => e i a⟩
  · refine (DenseRange.piMap fun _ : ι => dense_both (K := K)).induction_on u
      (isClosed_eq ((c i).comp cs) (continuous_apply i)) fun a => ?_
    refine (congrArg (Φ i) (k a)).trans ((e i _).trans ?_)
    simp only [LinearMap.restrictScalars_apply, Basis.coord_apply, Basis.repr_sum_self]; rfl
  · refine ext_both (fun x y => ?_) (cs.comp (continuous_pi c)) continuous_id
    simp only [e, k, LinearMap.restrictScalars_apply, Basis.coord_apply, Basis.sum_repr]
  · simp [s, add_mul, Finset.sum_add_distrib]

end Grand.Restrict
