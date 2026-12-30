import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

variable {S : Surf} {g : ℕ} {φ : Fin g → S.C → ℂ}

private lemma cl_zero_of_holAt {a : S.C → ℂ} (h : ∀ P, S.HolAt 1 a P) : S.IsClosedForm a 0 := by
  refine ⟨fun P => (h P).smoothAt, fun P => Surf.SmoothAt.zero, ?_⟩
  funext P
  have hr : S.rd 0 1 (0 : S.C → ℂ) P = fun _ => 0 := by
    funext z
    simp [Surf.rd, Surf.pull]
  rw [(h P).delBar_eq_zero_of_holAt, Surf.del, hr, wirtingerDz_const]

private lemma exists_local_primitives (hL : LocalPrim) (hφ : S.IsBasis φ) (P : S.C) :
    ∃ r > 0, ∃ F : Fin g → ℂ → ℂ, (∀ j, HasStrictDerivAt (F j) (φ j P) (S.pt P)) ∧
      ∀ w ∈ ball (S.pt P) r, S.Joins P (S.loc P w) (S.seg (S.loc P) (S.pt P) w) ∧
        ∀ j, S.seg (S.loc P) (S.pt P) w (φ j) 0 = F j w - F j (S.pt P) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt ℂ P).open_target _ (S.pt_mem P)
  have hpar : S.Param (S.loc P) (ball (S.pt P) r) := (S.param_loc P).mono isOpen_ball hsub
  have hF := fun j => hL S (φ j) 0 (S.loc P) (S.pt P) r (cl_zero_of_holAt (hφ.hol j)) hpar
  choose F hFs hF using hF
  have hc : S.pt P ∈ ball (S.pt P) r := mem_ball_self hr
  refine ⟨r, hr, F, fun j => ?_, fun w hw => ⟨?_, fun j => (hF j _ hc).2.2 w hw⟩⟩
  · have han : AnalyticAt ℂ (F j) (S.pt P) := by
      apply analyticAt_of_dzBar_eq_zero
      filter_upwards [isOpen_ball.mem_nhds hc] with u hu
      refine ⟨((hFs j).contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp), ?_⟩
      rw [(hF j u hu).2.1]
      simp [Surf.pull]
    have hd : deriv (F j) (S.pt P) = φ j P := by
      rw [← dz_eq_deriv_of_holomorphic han.differentiableAt, (hF j _ hc).1]
      exact S.chartCoeff_center 1 0 (φ j) P
    simpa [hd] using han.hasStrictDerivAt
  · have := Surf.Joins.step (S := S) hpar hc hw
    rwa [Surf.loc_pt] at this

private lemma span_values_eq_top (hφ : S.IsBasis φ) :
    Submodule.span ℂ (range fun P j => φ j P) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  set c : Fin g → ℂ := fun i => f fun j => if i = j then 1 else 0 with hc_def
  have hzero : ∀ P, ∑ i, φ i P * c i = 0 := by
    intro P
    have := hle (Submodule.subset_span ⟨P, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [hc_def, smul_eq_mul] using this
  have hc : ∀ k, c k = 0 := by
    intro k
    have hint : ∀ i, S.AreaIntegrable fun P => c i * (φ i P * conj (φ k P)) := fun i =>
      (Surf.areaIntegrable_of_surfaceContDiffAt fun P => by
        have h1 : S.SurfaceContDiffAt 0 1 0 (φ i) P := (hφ.hol i P).smoothAt.surfaceContDiffAt_of_smoothAt 0
        have h2 : S.SurfaceContDiffAt 0 0 1 (fun Q => conj (φ k Q)) P := ((hφ.hol k P).smoothAt.surfaceContDiffAt_of_smoothAt 0).conj
        simpa only [add_zero, zero_add] using h1.mul h2).const_mul (c i)
    have e1 : (fun P => ∑ i, c i * (φ i P * conj (φ k P))) = fun _ => 0 := by
      funext P
      calc ∑ i, c i * (φ i P * conj (φ k P)) = (∑ i, φ i P * c i) * conj (φ k P) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hzero P, zero_mul]
    have e2 := S.int_sum Finset.univ (fun i P => c i * (φ i P * conj (φ k P))) (fun i _ => hint i)
    simp only [e1, Surf.int_zero, Surf.int_const_mul, hφ.on] at e2
    simpa using e2.symm
  apply hf0
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [smul_eq_mul, show ∀ i, (f fun j => if i = j then (1 : ℂ) else 0) = 0 from hc, mul_zero,
    Finset.sum_const_zero, LinearMap.zero_apply]

theorem Abel.onto_proof [UptoEnergy] : LocalPrim → JoinLaws → Onto := by
  intro hL _ S g φ x hφ
  set s : Set (Fin g → ℂ) := {y | ∃ P Q I, S.Joins P Q I ∧ y = fun j => I (φ j) 0}
  set M := AddSubmonoid.closure s
  have hM : (M : Set (Fin g → ℂ)) ∈ 𝓝 0 := by
    obtain ⟨b, hbsub, hbspan, hbli⟩ :=
      exists_linearIndependent ℂ (range fun P (j : Fin g) => φ j P)
    have : Fintype b := hbli.setFinite.fintype
    choose Pk hPk using fun u : b => hbsub u.2
    choose r hr F hFd hFj using fun P => exists_local_primitives hL hφ P
    let G : (b → ℂ) → Fin g → ℂ := fun w j =>
      ∑ u, (F (Pk u) j (S.pt (Pk u) + w u) - F (Pk u) j (S.pt (Pk u)))
    let L : (b → ℂ) →L[ℂ] Fin g → ℂ :=
      ∑ u, (ContinuousLinearMap.proj u).smulRight fun j => φ j (Pk u)
    have hG : HasStrictFDerivAt G L 0 := by
      refine hasStrictFDerivAt_pi'' fun j => ?_
      have hterm : ∀ u ∈ (Finset.univ : Finset b), HasStrictFDerivAt
          (fun w : b → ℂ => F (Pk u) j (S.pt (Pk u) + w u) - F (Pk u) j (S.pt (Pk u)))
          (φ j (Pk u) • (ContinuousLinearMap.proj u : (b → ℂ) →L[ℂ] ℂ)) 0 := by
        intro u _
        have h1 : HasStrictFDerivAt (fun w : b → ℂ => S.pt (Pk u) + w u)
            (ContinuousLinearMap.proj u : (b → ℂ) →L[ℂ] ℂ) 0 :=
          (hasStrictFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : b => ℂ) u 0).const_add _
        have h2 : HasStrictDerivAt (F (Pk u) j) (φ j (Pk u)) (S.pt (Pk u) + (0 : b → ℂ) u) := by
          simpa using hFd (Pk u) j
        exact (HasStrictDerivAt.comp_hasStrictFDerivAt (f := fun w : b → ℂ => S.pt (Pk u) + w u) 0
          h2 h1).sub_const _
      convert HasStrictFDerivAt.fun_sum hterm using 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp [L, mul_comm]
    have hrange : L.range = ⊤ := by
      rw [eq_top_iff, ← span_values_eq_top hφ, ← hbspan, Submodule.span_le]
      intro y hy
      refine ⟨Pi.single ⟨y, hy⟩ 1, ?_⟩
      simp [L, Pi.single_apply, hPk]
    have hmap := hG.map_nhds_eq_of_surj hrange
    have hG0 : G 0 = 0 := by
      funext j
      simp [G]
    rw [hG0] at hmap
    have hW : ∀ᶠ w in 𝓝 (0 : b → ℂ), ∀ u, S.pt (Pk u) + w u ∈ ball (S.pt (Pk u)) (r (Pk u)) := by
      refine Filter.eventually_all.2 fun u => ?_
      have hc : ContinuousAt (fun w : b → ℂ => S.pt (Pk u) + w u) 0 :=
        (continuous_const.add (continuous_apply u)).continuousAt
      exact hc.preimage_mem_nhds (by simpa using ball_mem_nhds (S.pt (Pk u)) (hr (Pk u)))
    rw [← hmap]
    refine mem_of_superset (image_mem_map hW) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hGw : G w = ∑ u, fun j => F (Pk u) j (S.pt (Pk u) + w u) - F (Pk u) j (S.pt (Pk u)) := by
      funext j
      simp [G, Finset.sum_apply]
    rw [SetLike.mem_coe, hGw]
    refine AddSubmonoid.sum_mem _ fun u _ => AddSubmonoid.subset_closure ?_
    obtain ⟨hJ, hI⟩ := hFj (Pk u) _ (hw u)
    exact ⟨_, _, _, hJ, funext fun j => (hI j).symm⟩
  have hall : ∀ y, y ∈ M := by
    intro y
    have ht : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) • y) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y
    obtain ⟨N, hN, hN1⟩ := ((ht.eventually hM).and (eventually_ge_atTop 1)).exists
    have hy : y = N • ((N : ℝ)⁻¹ • y) := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul]
    rw [hy]
    exact AddSubmonoid.nsmul_mem _ hN N
  obtain ⟨l, hl, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure (hall (WithLp.ofLp x))
  choose P Q I hJ hI using fun k : Fin l.length => hl l[k] (List.getElem_mem _)
  refine ⟨l.length, P, Q, I, hJ, ?_⟩
  have hl' : l.sum = ∑ k : Fin l.length, l[k] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    exact List.sum_ofFn
  have he : ∀ y : Fin g → ℂ, WithLp.toLp 2 y = (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).symm y :=
    fun _ => rfl
  show WithLp.toLp 2 (WithLp.ofLp x) = _
  rw [← hsum, hl', he, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← he, hI k]
  rfl

end AbcNumberFields.Torelli
