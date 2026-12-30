import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.OnePlaceStage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinAllFields.EF.Op
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Witt Idx)
open ArtinSoluble.C.Rec (Pole)

variable {p : ℕ} [Fact p.Prime]

theorem big_neBot : (big p).NeBot := by
  have e : big p = ⨅ m : {m : ℕ // ¬ p ∣ m}, 𝓟 {n | m.1 ∣ n ∧ ¬ p ∣ n} := by
    unfold big; rw [iInf_subtype']
  rw [e]
  have : Nonempty {m : ℕ // ¬ p ∣ m} := ⟨⟨1, (Fact.out : p.Prime).not_dvd_one⟩⟩
  refine Filter.iInf_neBot_of_directed' ?_ fun m => principal_neBot_iff.2 ⟨m.1, dvd_rfl, m.2⟩
  rintro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
  exact ⟨⟨m₁ * m₂, fun d => ((Fact.out : p.Prime).dvd_mul.1 d).elim h₁ h₂⟩,
    principal_mono.2 fun n hn => ⟨(dvd_mul_right _ _).trans hn.1, hn.2⟩,
    principal_mono.2 fun n hn => ⟨(dvd_mul_left _ _).trans hn.1, hn.2⟩⟩

theorem norm_unit {w : Witt p} (h : IsUnit w) : ‖(w : ℂ_[p])‖ = 1 := by
  obtain ⟨v, rfl⟩ := h
  have h1 : ‖((v : Witt p) : ℂ_[p])‖ ≤ 1 := ArtinSoluble.L.Op.Ker.witt_le (v : Witt p).2
  have h2 : ‖((↑v⁻¹ : Witt p) : ℂ_[p])‖ ≤ 1 := ArtinSoluble.L.Op.Ker.witt_le (↑v⁻¹ : Witt p).2
  have h3 : ‖((v : Witt p) : ℂ_[p])‖ * ‖((↑v⁻¹ : Witt p) : ℂ_[p])‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, norm_one]
  nlinarith [norm_nonneg ((v : Witt p) : ℂ_[p]), norm_nonneg ((↑v⁻¹ : Witt p) : ℂ_[p])]

theorem bdd_of_null {X : Type} {f : X → ℂ_[p]} (h : Tendsto f cofinite (𝓝 0)) : ∃ C, 1 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  have hS : {x | ¬ ‖f x‖ < 1}.Finite := eventually_cofinite.1 (h.norm.eventually (gt_mem_nhds (by simp)))
  refine ⟨1 + ∑ x ∈ hS.toFinset, ‖f x‖, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun x => ?_⟩
  by_cases hx : ‖f x‖ < 1
  · exact hx.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (hS.mem_toFinset.2 hx)).trans (le_add_of_nonneg_left zero_le_one)

theorem null_mul {X Y : Type} {f : X → ℂ_[p]} {g : Y → ℂ_[p]} (hf : Tendsto f cofinite (𝓝 0)) (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun β : X × Y => f β.1 * g β.2) cofinite (𝓝 0) := by
  obtain ⟨Cf, hCf, bf⟩ := bdd_of_null hf
  obtain ⟨Cg, hCg, bg⟩ := bdd_of_null hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have S₁ : {x | ¬ ‖f x‖ < ε / Cg}.Finite := eventually_cofinite.1 (hf.norm.eventually (gt_mem_nhds (by simpa using div_pos hε (by linarith))))
  have S₂ : {y | ¬ ‖g y‖ < ε / Cf}.Finite := eventually_cofinite.1 (hg.norm.eventually (gt_mem_nhds (by simpa using div_pos hε (by linarith))))
  refine eventually_cofinite.2 ((S₁.prod S₂).subset fun β hβ => ?_)
  simp only [Set.mem_ofPred_eq, dist_zero_right, norm_mul] at hβ
  refine ⟨fun h1 => hβ ?_, fun h2 => hβ ?_⟩
  · calc ‖f β.1‖ * ‖g β.2‖ ≤ ‖f β.1‖ * Cg := mul_le_mul_of_nonneg_left (bg _) (norm_nonneg _)
      _ < ε / Cg * Cg := by
          exact mul_lt_mul_of_pos_right h1 (by linarith)
      _ = ε := div_mul_cancel₀ _ (by linarith)
  · calc ‖f β.1‖ * ‖g β.2‖ ≤ Cf * ‖g β.2‖ := mul_le_mul_of_nonneg_right (bf _) (norm_nonneg _)
      _ < Cf * (ε / Cf) := by
          exact mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)

variable {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)

theorem null_vec {N : ℕ} (T : DominantFunction F N) (s : Bool) : Tendsto (T.vec s) cofinite (𝓝 0) := by
  unfold DominantFunction.vec
  rw [← Filter.cocompact_eq_cofinite]
  exact ZeroAtInftyContinuousMapClass.zero_at_infty _

variable {F} in
theorem null_of_isTerm {s : Bool} {a b : ℕ} {t : Pole p (F.Idx (a + b)) → ℂ_[p]} {t' : Pole p (F.Idx a) × Pole p (F.Idx b) → ℂ_[p]}
    (ht : IsTerm F s t t') : Tendsto t cofinite (𝓝 0) ∧ Tendsto t' cofinite (𝓝 0) := by
  obtain ⟨T, ι, _, T₁, T₂, -, rfl, h', -⟩ := ht
  refine ⟨null_vec F T s, ?_⟩
  rw [show t' = fun β => ∑ n, (T₁ n).vec s β.1 * (T₂ n).vec s β.2 from funext h']
  simpa using tendsto_finset_sum Finset.univ fun n _ => null_mul (null_vec F (T₁ n) s) (null_vec F (T₂ n) s)

def toOne (N : ℕ) : Pole p (F.Idx N) ≃ Pole p (Idx (fun _ : Unit => F) N) where
  toFun α := ⟨fun x => α.e x.2, fun x => α.pos x.2⟩
  invFun α := poleAt (F := fun _ : Unit => F) () α
  left_inv _ := rfl
  right_inv _ := rfl

variable {F} in
theorem row_of_const {s : Bool} {a b : ℕ} {D : Dual (fun _ : Unit => F) (a + b)}
    {D' : Pole p (Idx (fun _ : Unit => F) a) × Pole p (Idx (fun _ : Unit => F) b) → Witt p} (h : Const s D D')
    {t : Pole p (F.Idx (a + b)) → ℂ_[p]} {t' : Pole p (F.Idx a) × Pole p (F.Idx b) → ℂ_[p]} (ht : IsTerm F s t t') :
    ∑' α, (D (toOne F (a + b) α) : ℂ_[p]) * t α = ∑' β, (D' (toOne F a β.1, toOne F b β.2) : ℂ_[p]) * t' β := by
  have := h (fun _ => t) (fun _ => t') (fun _ => ht)
  simp only [Finset.univ_unique, Finset.prod_singleton] at this
  rw [← (toOne F (a + b)).tsum_eq, ← ((toOne F a).prodCongr (toOne F b)).tsum_eq] at this
  exact this

end ArtinAllFieldsProofs.GammaKernelAssembly
