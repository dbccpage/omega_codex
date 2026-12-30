import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.LocalElementsCommute

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lev_d (hc : AdelicGLComponentProperties k n) (hR : RightTranslationProperties k n) {v : Pl k} {φ : AdelicBoundedContinuous k n} (h : ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g)
    {d : G k n} (h1 : glInfiniteComponent d = 1) (h2 : ∀ w ≠ v, gv w d = 1) : ∃ M, IsModulus₂ {v} M ∧ Lev {v} M (RightTranslationOperator₂ d φ) := by
  have hW := hc.opn 1 1 one_pos
  have hcont : Continuous fun y : G k n => d⁻¹ * y * d := by fun_prop
  have hU : {y : G k n | Near Set.univ 1 1 (d⁻¹ * y * d)} ∈ 𝓝 (1 : G k n) := by
    have : (fun y : G k n => d⁻¹ * y * d) ⁻¹' {y : G k n | Near Set.univ 1 1 y} ∈ 𝓝 (1 : G k n) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hW)
    exact this
  obtain ⟨ε, M, hε, hM, hy⟩ := hc.nhd _ hU {v}
  refine ⟨M, by simpa using hM, fun y g hn => ?_⟩
  have hn' : Near (({v} : Finset (Pl k)) : Set (Pl k)) ε M y := by
    rw [Finset.coe_singleton]; exact ⟨hn.1.trans hε.le, hn.2⟩
  have hk : Near Set.univ 1 1 (d⁻¹ * y * d) := hy y hn'
  have e : d⁻¹ * y * d = finitePlaceEmbedding v (gv v (d⁻¹ * y * d)) := by
    refine eq_finiteEmbedding_of_components_eq_one hc (by simp [h1, TestFunctionUnits.near_inf hn]) fun w hw => ?_
    simp [h2 w hw, hn.2.1 w (by simpa using hw)]
  rw [hR.app, hR.app, show g * y * d = g * d * (d⁻¹ * y * d) by group, e]
  exact h _ (hk.2.2 v).1 _

variable [AdeleTopologyProperties k]

theorem lin_in (ha : AdelicAnalysis.St_avg) (η : (Ad k)ˣ →* ℂ) (a : Sys k) : SmoothVectorInvariantSpace.Lin fun φ : AdelicBoundedContinuous k n => In η Set.univ a φ := by
  unfold In IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow
  refine SmoothVectorInvariantSpace.lin_and (SmoothVectorInvariantSpace.lin_and ?_ ?_) (SmoothVectorInvariantSpace.lin_and ?_ ?_)
  · exact SmoothVectorInvariantSpace.lin_all fun γ => SmoothVectorInvariantSpace.lin_all fun g => SmoothVectorInvariantSpace.lin_all fun _ =>
      SmoothVectorInvariantSpace.lin_eq (SmoothVectorInvariantSpace.e (rat γ * g)) (SmoothVectorInvariantSpace.e g)
  · refine SmoothVectorInvariantSpace.lin_all fun i => SmoothVectorInvariantSpace.lin_all fun _ => SmoothVectorInvariantSpace.lin_all fun _ => SmoothVectorInvariantSpace.lin_all fun g => ?_
    obtain ⟨L, hL⟩ := SmoothVectorInvariantSpace.av (n := n) (ha k (Blk n i)) (fun x => uni x * g) (SmoothVectorInvariantSpace.cont_uni.mul continuous_const)
    exact SmoothVectorInvariantSpace.lin_congr (fun φ => by rw [← hL]; rfl) (SmoothVectorInvariantSpace.lin_eq L 0)
  · exact SmoothVectorInvariantSpace.lin_all fun z => SmoothVectorInvariantSpace.lin_all fun g => SmoothVectorInvariantSpace.lin_eq (SmoothVectorInvariantSpace.e (blockScalarDiagonal n z * g)) (η z • SmoothVectorInvariantSpace.e g)
  · exact SmoothVectorInvariantSpace.lin_all fun v => SmoothVectorInvariantSpace.lin_all fun hv => absurd (Set.mem_univ v) hv

theorem in_sum (ha : AdelicAnalysis.St_avg) (hc : AdelicGLComponentProperties k n) (hR : RightTranslationProperties k n) {η : (Ad k)ˣ →* ℂ} {φ : AdelicBoundedContinuous k n} (h1 : IsCuspidalFunction₂ φ)
    (h2 : ∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g) {J : Type} [Fintype J] (y : J → G k n) (c : J → ℂ) :
    IsCuspidalFunction₂ ((∑ j, c j • RightTranslationOperator₂ (y j) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) φ) ∧
      ∀ z g, (∑ j, c j • RightTranslationOperator₂ (y j) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) φ (blockScalarDiagonal n z * g) = η z * (∑ j, c j • RightTranslationOperator₂ (y j) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) φ g := by
  obtain ⟨V, -, hV⟩ := lin_in (n := n) ha η (fun _ => 0)
  have h0 : In η Set.univ (fun _ => 0) φ := ⟨h1, h2, fun v hv => absurd (Set.mem_univ v) hv⟩
  have : (∑ j, c j • RightTranslationOperator₂ (y j) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) φ ∈ V := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [_root_.smul_apply]
    exact Submodule.smul_mem _ _ ((hV _).2 (SmoothVectorInvariantSpace.mem_invariantSpace_rightTranslation hc hR (fun v hv => absurd (Set.mem_univ v) hv) h0))
  have := (hV _).1 this
  exact ⟨this.1, this.2.1⟩

theorem kfS (hkf : St_kf) (hdat : AdelicAnalysis.TrivialExtensionDatumExists) (hmat : St_mat) (hn : 0 < n) : ∃ e : ℕ, 0 < e ∧ ∀ (v : Pl k) (Ma D : (Ad k)ˣ), IsDif D →
    IsModulus₂ {v} Ma → ‖pv v Ma.val‖ < 1 → ‖pv v (Ma * D).val‖ ≤ 1 → ∃ T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n,
      (∃ (J : Type) (_ : Fintype J) (y : J → G k n) (c : J → ℂ), T = ∑ j, c j • RightTranslationOperator₂ (y j)) ∧
      ∀ φ : AdelicBoundedContinuous k n, IsInvariantRationalUnipotentFromRow n φ → Lev {v} Ma φ → Lev {v} (Ma ^ e) (T φ) ∧ (∀ x, gv v x = 1 → co 1 0 (T φ) x = co 1 0 φ x) ∧
        ∀ g : G k n, glInfiniteComponent g = 1 → IsTrivialOff {v} g → IsUnipotentFromRow (n - 1) g → (∀ x, gv v x = 1 → co 1 0 (T φ) (g * x) = 0) ∨
          ∃ u σ, Uni u ∧ Near {v} 0 Ma σ ∧ g = u * σ ∧ ∀ x, gv v x = 1 → co 1 0 (T φ) (σ * x) = co 1 0 φ x := by
  obtain ⟨e, he, H⟩ := hkf (n - 1)
  refine ⟨e, he, fun v Ma D hD hMd hlt hle => ?_⟩
  obtain ⟨X, hι, hc, hθ⟩ := hdat k
  have hov : placesOver₉ k ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := by rw [L_c69.placesOver_self₂, Finset.coe_singleton]
  have hoff : ∀ x : G k n, gv v x = 1 → Off ((({v} : Finset (Pl k)) : Set (Pl k))) x := fun x hx w hw => by
    rw [hov] at hw; rw [Set.mem_singleton_iff.1 hw]; exact hx
  obtain ⟨T, ⟨J, iJ, y, c, hT, -⟩, hT2⟩ := H k k n n X le_rfl {v} Ma D (Nat.sub_le _ _) (Nat.sub_lt hn one_pos) hD
    (by rw [Finset.coe_singleton]; exact hMd) (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hlt)
    (fun w hw => by
      rw [hov] at hw; rw [Set.mem_singleton_iff.1 hw, hθ, hι]; simpa using hle)
  refine ⟨T, ⟨J, iJ, y, c, hT⟩, fun φ h1 h2 => ?_⟩
  have := hT2 φ h1 (by rw [hov, L_c69.unitsMap_eq_id X.toExt hι]; exact h2)
  rw [hov, L_c69.unitsMap_eq_id X.toExt hι, hc, Finset.coe_singleton] at this
  simp only [L_c69.j_id hmat X.toExt hι, MonoidHom.id_apply] at this
  obtain ⟨t1, t2, t3⟩ := this
  have hoff' : ∀ x : G k n, gv v x = 1 → Off ({v} : Set (Pl k)) x := fun x hx => by
    have := hoff x hx; rwa [Finset.coe_singleton] at this
  refine ⟨t1, fun x hx => t2 x (hoff' x hx), fun g g1 g2 g3 => ?_⟩
  rcases t3 g g1 g2 g3 with t | ⟨u, σ, u1, u2, u3, u4⟩
  · exact Or.inl fun x hx => t x (hoff' x hx)
  · exact Or.inr ⟨u, σ, u1, u2, u3, fun x hx => u4 x (hoff' x hx)⟩

end GeneralLinearForms.Proofs₂.JacquetShalikaComparison
