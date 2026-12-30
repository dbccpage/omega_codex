import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Matrix Fintype
open scoped Kronecker

noncomputable section
namespace MumfordTateTateForms.N
variable {ι κ μ ν β k : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype β]

variable {E E' h h' : ℝ}

lemma vecNormSq_nonneg (v : ι → ℂ) : 0 ≤ n2 v := Finset.sum_nonneg fun _ _ => by positivity

lemma vecNormSq_zero : n2 (0 : ι → ℂ) = 0 := by simp [n2]

lemma eq_zero_of_vecNormSq_eq_zero {v : ι → ℂ} (hv : n2 v = 0) : v = 0 := by
  unfold n2 at hv
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hv
  funext a
  simpa using hv a (Finset.mem_univ a)

lemma vecNormSq_add_le (v w : ι → ℂ) : n2 (v + w) ≤ 2 * n2 v + 2 * n2 w := by
  unfold n2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ‖v a + w a‖ ≤ ‖v a‖ + ‖w a‖ := norm_add_le _ _
  have h2 : ‖v a + w a‖ ^ 2 ≤ (‖v a‖ + ‖w a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖v a‖ - ‖w a‖)]

lemma vecNormSq_neg (v : ι → ℂ) : n2 (-v) = n2 v := by simp [n2]

lemma vecNormSq_comp_equiv {κ' : Type} [Fintype κ'] (x : κ → ℂ) (e : κ' ≃ κ) : n2 (x ∘ e) = n2 x := by
  unfold n2; exact Equiv.sum_comp e (fun a => ‖x a‖ ^ 2)

lemma finrank_submodule_le_card_real (V : Submodule ℂ (ι → ℂ)) : (Module.finrank ℂ V : ℝ) ≤ card ι := by
  have := Submodule.finrank_le V
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

lemma finrank_add_le_finrank_inf_add_card (V W : Submodule ℂ (ι → ℂ)) :
    (Module.finrank ℂ V : ℝ) + Module.finrank ℂ W ≤ Module.finrank ℂ ↥(V ⊓ W) + card ι := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h2 := Submodule.finrank_le (V ⊔ W)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have : Module.finrank ℂ V + Module.finrank ℂ W ≤ Module.finrank ℂ ↥(V ⊓ W) + card ι := by omega
  exact_mod_cast this

lemma card_add_finrank_le_finrank_comap_add_card (f : (ν → ℂ) →ₗ[ℂ] (ι → ℂ)) (V : Submodule ℂ (ι → ℂ)) :
    (card ν : ℝ) + Module.finrank ℂ V ≤ Module.finrank ℂ ↥(V.comap f) + card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (V.mkQ.comp f)
  have h2 := Submodule.finrank_quotient_add_finrank V
  have h3 := Submodule.finrank_le (LinearMap.range (V.mkQ.comp f))
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  have : card ν + Module.finrank ℂ V ≤ Module.finrank ℂ ↥(V.comap f) + card ι := by omega
  exact_mod_cast this

lemma rank_add_finrank_ker_eq_card (t : Matrix κ ι ℂ) :
    t.rank + Module.finrank ℂ (LinearMap.ker t.mulVecLin) = card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  exact h1

lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have := Real.exp_one_gt_d9
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]; nlinarith

lemma cauchy_schwarz_vecNormSq (a b : ι → ℂ) : ‖∑ i, a i * b i‖ ^ 2 ≤ n2 a * n2 b := by
  have h1 : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  calc _ ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma vecNormSq_mulVec_le_frobenius (M : Matrix κ ι ℂ) (w : ι → ℂ) :
    n2 (M *ᵥ w) ≤ (∑ a, ∑ b, ‖M a b‖ ^ 2) * n2 w := by
  unfold n2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  exact cauchy_schwarz_vecNormSq (M a) w

lemma vecNormSq_mulVec_le_of_relBound_zero {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel 0 h t s) (v : ι → ℂ) :
    n2 (t *ᵥ v) ≤ Real.exp (2 * h) * n2 (s *ᵥ v) := by
  obtain ⟨V, hV, hv⟩ := a
  have hT : V = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := finrank_submodule_le_card_real V
    rw [Module.finrank_fintype_fun_eq_card]
    have : (Module.finrank ℂ V : ℝ) = card ι := by linarith
    exact_mod_cast this
  exact hv v (by rw [hT]; exact Submodule.mem_top)

lemma relBound_zero_of_forall_vecNormSq_le {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ}
    (H : ∀ v, n2 (t *ᵥ v) ≤ Real.exp (2 * h) * n2 (s *ᵥ v)) : Rel 0 h t s :=
  ⟨⊤, by simp [finrank_top, Module.finrank_fintype_fun_eq_card], fun v _ => H v⟩

theorem Rel.nonneg {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) : 0 ≤ E := by
  obtain ⟨V, hV, -⟩ := a
  have := finrank_submodule_le_card_real V
  linarith

theorem Rel.mono {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) (hE : E ≤ E') (hh : h ≤ h') : Rel E' h' t s := by
  obtain ⟨V, hV, hv⟩ := a
  refine ⟨V, by linarith, fun v hv' => (hv v hv').trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (vecNormSq_nonneg _)

theorem Rel.refl (t : Matrix κ ι ℂ) : Rel 0 0 t t := relBound_zero_of_forall_vecNormSq_le fun v => by simp

theorem Rel.trans {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} {u : Matrix ν ι ℂ} (a : Rel E h t s) (b : Rel E' h' s u) :
    Rel (E + E') (h + h') t u := by
  obtain ⟨V, hV, hv⟩ := a
  obtain ⟨W, hW, hw⟩ := b
  refine ⟨V ⊓ W, ?_, fun v hvw => ?_⟩
  · have := finrank_add_le_finrank_inf_add_card V W
    linarith
  · have m := Submodule.mem_inf.1 hvw
    calc n2 (t *ᵥ v) ≤ Real.exp (2 * h) * n2 (s *ᵥ v) := hv v m.1
      _ ≤ Real.exp (2 * h) * (Real.exp (2 * h') * n2 (u *ᵥ v)) :=
          mul_le_mul_of_nonneg_left (hw v m.2) (Real.exp_pos _).le
      _ = Real.exp (2 * (h + h')) * n2 (u *ᵥ v) := by rw [mul_add, Real.exp_add]; ring

theorem Rel.mul {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) (u : Matrix ι ν ℂ) : Rel E h (t * u) (s * u) := by
  obtain ⟨V, hV, hv⟩ := a
  refine ⟨V.comap u.mulVecLin, ?_, fun v hv' => ?_⟩
  · have := card_add_finrank_le_finrank_comap_add_card u.mulVecLin V
    linarith
  · have := hv (u *ᵥ v) (by simpa using hv')
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this

theorem Rel.cancel {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} {u : Matrix ι ν ℂ} (a : Rel E h (t * u) (s * u)) :
    Rel (E + (card ι - u.rank)) h t s := by
  obtain ⟨V, hV, hv⟩ := a
  refine ⟨V.map u.mulVecLin, ?_, fun w hw => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker (u.mulVecLin.domRestrict V)
    rw [LinearMap.range_domRestrict] at h1
    have h2 := rank_add_finrank_ker_eq_card u
    let j : LinearMap.ker (u.mulVecLin.domRestrict V) →ₗ[ℂ] (ν → ℂ) :=
      V.subtype.comp (LinearMap.ker (u.mulVecLin.domRestrict V)).subtype
    have hj : Function.Injective j := fun a b hab => Subtype.ext (Subtype.ext hab)
    have h3 := LinearMap.finrank_range_of_inj hj
    have h4 : LinearMap.range j ≤ LinearMap.ker u.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      have hx : (x : V) ∈ LinearMap.ker (u.mulVecLin.domRestrict V) := x.2
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
      exact hx
    have h5 := Submodule.finrank_mono h4
    have h7 : (u.rank : ℝ) ≤ Module.finrank ℂ ↥(V.map u.mulVecLin) + E := by
      have : u.rank + Module.finrank ℂ V ≤ Module.finrank ℂ ↥(V.map u.mulVecLin) + card ν := by omega
      have : (u.rank : ℝ) + Module.finrank ℂ V ≤ Module.finrank ℂ ↥(V.map u.mulVecLin) + card ν := by exact_mod_cast this
      linarith
    linarith
  · obtain ⟨v, hvV, rfl⟩ := Submodule.mem_map.1 hw
    have := hv v hvV
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
    exact this

theorem Rel.add {t t' : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) (b : Rel E' h t' s) : Rel (E + E') (h + 1) (t + t') s := by
  obtain ⟨V, hV, hv⟩ := a
  obtain ⟨W, hW, hw⟩ := b
  refine ⟨V ⊓ W, ?_, fun v hvw => ?_⟩
  · have := finrank_add_le_finrank_inf_add_card V W
    linarith
  · have m := Submodule.mem_inf.1 hvw
    have h1 := hv v m.1
    have h2 := hw v m.2
    rw [Matrix.add_mulVec]
    have h3 := vecNormSq_add_le (t *ᵥ v) (t' *ᵥ v)
    have h4 : Real.exp (2 * (h + 1)) = Real.exp (2 * h) * Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    have hn := vecNormSq_nonneg (s *ᵥ v)
    have he := Real.exp_pos (2 * h)
    have h5 : 4 * (Real.exp (2 * h) * n2 (s *ᵥ v)) ≤ Real.exp 2 * (Real.exp (2 * h) * n2 (s *ᵥ v)) :=
      mul_le_mul_of_nonneg_right four_le_exp_two (mul_nonneg he.le hn)
    rw [h4]
    linarith

theorem Rel.neg {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) : Rel E h (-t) s := by
  obtain ⟨V, hV, hv⟩ := a
  exact ⟨V, hV, fun v hv' => by rw [Matrix.neg_mulVec, vecNormSq_neg]; exact hv v hv'⟩

theorem Rel.near {t s : Matrix κ ι ℂ} (a : Rel E h (t - s) s) (hh : h ≤ -1) : Rel E 1 t s ∧ Rel E 1 s t := by
  obtain ⟨V, hV, hv⟩ := a
  have hx : Real.exp (2 * h) * Real.exp 2 ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
  have h4 := four_le_exp_two
  have hxp := Real.exp_pos (2 * h)
  have h4x : 4 * Real.exp (2 * h) ≤ 1 := by nlinarith
  have e2 : Real.exp (2 * 1) = Real.exp 2 := by norm_num
  refine ⟨⟨V, hV, fun v hv' => ?_⟩, ⟨V, hV, fun v hv' => ?_⟩⟩
  · have hD := hv v hv'
    have e1 : t *ᵥ v = s *ᵥ v + (t - s) *ᵥ v := by rw [Matrix.sub_mulVec]; abel
    have hA := vecNormSq_add_le (s *ᵥ v) ((t - s) *ᵥ v)
    rw [← e1] at hA
    have hP := vecNormSq_nonneg (s *ᵥ v)
    have : Real.exp (2 * h) * n2 (s *ᵥ v) ≤ 1 * n2 (s *ᵥ v) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have : 4 * n2 (s *ᵥ v) ≤ Real.exp 2 * n2 (s *ᵥ v) := mul_le_mul_of_nonneg_right h4 hP
    rw [e2]
    linarith
  · have hD := hv v hv'
    have e1 : s *ᵥ v = t *ᵥ v + -((t - s) *ᵥ v) := by rw [Matrix.sub_mulVec]; abel
    have hA := vecNormSq_add_le (t *ᵥ v) (-((t - s) *ᵥ v))
    rw [← e1, vecNormSq_neg] at hA
    have hP := vecNormSq_nonneg (s *ᵥ v)
    have hQ := vecNormSq_nonneg (t *ᵥ v)
    have : 4 * Real.exp (2 * h) * n2 (s *ᵥ v) ≤ 1 * n2 (s *ᵥ v) := mul_le_mul_of_nonneg_right h4x hP
    have : 4 * n2 (t *ᵥ v) ≤ Real.exp 2 * n2 (t *ᵥ v) := mul_le_mul_of_nonneg_right h4 hQ
    rw [e2]
    linarith

theorem Rel.of_rank (t : Matrix κ ι ℂ) (s : Matrix μ ι ℂ) (h : ℝ) : Rel t.rank h t s := by
  refine ⟨LinearMap.ker t.mulVecLin, ?_, fun v hv => ?_⟩
  · have := rank_add_finrank_ker_eq_card t
    have : card ι ≤ Module.finrank ℂ (LinearMap.ker t.mulVecLin) + t.rank := by omega
    exact_mod_cast this
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [hv, vecNormSq_zero]
    exact mul_nonneg (Real.exp_pos _).le (vecNormSq_nonneg _)

theorem Rel.rank_le {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) : (t.rank : ℝ) ≤ s.rank + E := by
  obtain ⟨V, hV, hv⟩ := a
  have hle : LinearMap.ker s.mulVecLin ⊓ V ≤ LinearMap.ker t.mulVecLin := by
    intro v hvw
    have m := Submodule.mem_inf.1 hvw
    have h1 := hv v m.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at m
    have h0 := m.1
    rw [h0, vecNormSq_zero, mul_zero] at h1
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact eq_zero_of_vecNormSq_eq_zero (le_antisymm h1 (vecNormSq_nonneg _))
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_add_le_finrank_inf_add_card (LinearMap.ker s.mulVecLin) V
  have h3 := rank_add_finrank_ker_eq_card t
  have h4 := rank_add_finrank_ker_eq_card s
  have h1' : (Module.finrank ℂ ↥(LinearMap.ker s.mulVecLin ⊓ V) : ℝ) ≤ Module.finrank ℂ (LinearMap.ker t.mulVecLin) := by
    exact_mod_cast h1
  have h3' : (t.rank : ℝ) + Module.finrank ℂ (LinearMap.ker t.mulVecLin) = card ι := by exact_mod_cast h3
  have h4' : (s.rank : ℝ) + Module.finrank ℂ (LinearMap.ker s.mulVecLin) = card ι := by exact_mod_cast h4
  linarith

def familySlicesMap (V : Submodule ℂ (ι → ℂ)) (ν : Type) : (ν → V) →ₗ[ℂ] (ι × ν → ℂ) where
  toFun f p := (f p.2 : ι → ℂ) p.1
  map_add' f g := by ext p; simp
  map_smul' c f := by ext p; simp

lemma familySlicesMap_injective (V : Submodule ℂ (ι → ℂ)) (ν : Type) : Function.Injective (familySlicesMap V ν) := by
  intro f g hfg
  funext j
  apply Subtype.ext
  funext i
  exact congrFun hfg (i, j)

lemma kronecker_one_mulVec_apply [DecidableEq ν] (t : Matrix κ ι ℂ) (w : ι × ν → ℂ) (x : κ) (j : ν) :
    ((t ⊗ₖ (1 : Matrix ν ν ℂ)) *ᵥ w) (x, j) = (t *ᵥ fun i => w (i, j)) x := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]

lemma vecNormSq_kronecker_one_mulVec [DecidableEq ν] (t : Matrix κ ι ℂ) (w : ι × ν → ℂ) :
    n2 ((t ⊗ₖ (1 : Matrix ν ν ℂ)) *ᵥ w) = ∑ j, n2 (t *ᵥ fun i => w (i, j)) := by
  unfold n2
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [kronecker_one_mulVec_apply]

theorem Rel.kron_one [DecidableEq ν] {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) :
    Rel (E * card ν) h (t ⊗ₖ (1 : Matrix ν ν ℂ)) (s ⊗ₖ (1 : Matrix ν ν ℂ)) := by
  obtain ⟨V, hV, hv⟩ := a
  refine ⟨LinearMap.range (familySlicesMap V ν), ?_, fun w hw => ?_⟩
  · rw [LinearMap.finrank_range_of_inj (familySlicesMap_injective V ν), Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
    push_cast
    have : (0 : ℝ) ≤ card ν := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hw
    rw [vecNormSq_kronecker_one_mulVec, vecNormSq_kronecker_one_mulVec, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hv (f j) (f j).2

theorem Rel.reindex {κ' μ' ι' : Type} [Fintype κ'] [Fintype μ'] [Fintype ι'] {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s)
    (e : κ' ≃ κ) (f : μ' ≃ μ) (g : ι' ≃ ι) : Rel E h (t.submatrix e g) (s.submatrix f g) := by
  obtain ⟨V, hV, hv⟩ := a
  let L : (ι → ℂ) ≃ₗ[ℂ] (ι' → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ g
  refine ⟨V.map (L : (ι → ℂ) →ₗ[ℂ] (ι' → ℂ)), ?_, fun w hw => ?_⟩
  · rw [LinearEquiv.finrank_map_eq, Fintype.card_congr g]
    exact hV
  · obtain ⟨v, hvV, rfl⟩ := Submodule.mem_map.1 hw
    rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv, vecNormSq_comp_equiv, vecNormSq_comp_equiv]
    have : ((L : (ι → ℂ) →ₗ[ℂ] (ι' → ℂ)) v) ∘ g.symm = v := by
      funext i; simp [L, LinearEquiv.funCongrLeft_apply]
    rw [this]
    exact hv v hvV

theorem Rel.one_kron [DecidableEq ν] {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) :
    Rel (E * card ν) h ((1 : Matrix ν ν ℂ) ⊗ₖ t) ((1 : Matrix ν ν ℂ) ⊗ₖ s) := by
  have key : ∀ {κ₀ : Type} [Fintype κ₀] (t₀ : Matrix κ₀ ι ℂ),
      (1 : Matrix ν ν ℂ) ⊗ₖ t₀ = (t₀ ⊗ₖ (1 : Matrix ν ν ℂ)).submatrix (Equiv.prodComm ν κ₀) (Equiv.prodComm ν ι) := by
    intro κ₀ _ t₀
    ext ⟨j, x⟩ ⟨j', y⟩
    simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [key t, key s]
  exact (a.kron_one (ν := ν)).reindex _ _ _

def conjugateSubspace₂ (V : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {w | (fun i => starRingEnd ℂ (w i)) ∈ V}
  add_mem' := by
    intro a b ha hb
    show (fun i => starRingEnd ℂ ((a + b) i)) ∈ V
    convert V.add_mem ha hb using 1
    funext i; simp
  zero_mem' := by
    show (fun i => starRingEnd ℂ ((0 : ι → ℂ) i)) ∈ V
    convert V.zero_mem using 1
    funext i; simp
  smul_mem' := by
    intro c w hw
    show (fun i => starRingEnd ℂ ((c • w) i)) ∈ V
    convert V.smul_mem (starRingEnd ℂ c) hw using 1
    funext i; simp

lemma finrank_conjugateSubspace (V : Submodule ℂ (ι → ℂ)) :
    Module.finrank ℂ (conjugateSubspace₂ V) = Module.finrank ℂ V := by
  let j : V ≃+ conjugateSubspace₂ V :=
    { toFun := fun v => ⟨fun i => starRingEnd ℂ ((v : ι → ℂ) i), by
        show (fun i => starRingEnd ℂ (starRingEnd ℂ ((v : ι → ℂ) i))) ∈ V
        simpa using v.2⟩
      invFun := fun w => ⟨fun i => starRingEnd ℂ ((w : ι → ℂ) i), w.2⟩
      left_inv := fun v => by ext i; simp
      right_inv := fun w => by ext i; simp
      map_add' := fun v w => by ext i; simp }
  have hi : Function.Bijective (starRingEnd ℂ) :=
    Function.Involutive.bijective (fun x => by simp)
  have := rank_eq_of_equiv_equiv (starRingEnd ℂ) j hi (fun r v => by ext i; simp [j])
  unfold Module.finrank
  rw [this]

lemma vecNormSq_map_conj_mulVec (t : Matrix κ ι ℂ) (w : ι → ℂ) :
    n2 (t.map (starRingEnd ℂ) *ᵥ w) = n2 (t *ᵥ fun i => starRingEnd ℂ (w i)) := by
  unfold n2
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (t.map (starRingEnd ℂ) *ᵥ w) x = starRingEnd ℂ ((t *ᵥ fun i => starRingEnd ℂ (w i)) x) := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [this, Complex.norm_conj]

theorem Rel.star {t : Matrix κ ι ℂ} {s : Matrix μ ι ℂ} (a : Rel E h t s) :
    Rel E h (t.map (starRingEnd ℂ)) (s.map (starRingEnd ℂ)) := by
  obtain ⟨V, hV, hv⟩ := a
  refine ⟨conjugateSubspace₂ V, by rw [finrank_conjugateSubspace]; exact hV, fun w hw => ?_⟩
  rw [vecNormSq_map_conj_mulVec, vecNormSq_map_conj_mulVec]
  exact hv _ hw

open Classical in
lemma normSq_indexMatrix_mulVec_apply {e : ι → κ} (he : Function.Injective e) (v : ι → ℂ) (a : κ) :
    ‖(mx ℂ e *ᵥ v) a‖ ^ 2 = ∑ b, if a = e b then ‖v b‖ ^ 2 else 0 := by
  simp only [mx, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  by_cases hb : ∃ b, a = e b
  · obtain ⟨b0, rfl⟩ := hb
    have h1 : (∑ b, if e b0 = e b then v b else 0) = v b0 := by
      rw [Fintype.sum_eq_single b0 (fun b hb => by rw [if_neg (fun h => hb (he h).symm)])]
      simp
    have h2 : (∑ b, if e b0 = e b then ‖v b‖ ^ 2 else 0) = ‖v b0‖ ^ 2 := by
      rw [Fintype.sum_eq_single b0 (fun b hb => by rw [if_neg (fun h => hb (he h).symm)])]
      simp
    rw [h1, h2]
  · push_neg at hb
    simp [hb]

lemma vecNormSq_indexMatrix_mulVec {e : ι → κ} (he : Function.Injective e) (v : ι → ℂ) : n2 (mx ℂ e *ᵥ v) = n2 v := by
  unfold n2
  simp only [normSq_indexMatrix_mulVec_apply he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single (e b) (fun a ha => if_neg ha)]
  exact if_pos rfl

variable [DecidableEq ι]
theorem up_of_entries [Nonempty ι] [Nonempty κ] {t : Matrix κ ι ℂ} (a : ∀ x y, ‖t x y‖ ≤ Real.exp h) :
    Up 0 (h + Real.log (card ι) + Real.log (card κ)) t := by
  apply relBound_zero_of_forall_vecNormSq_le
  intro v
  rw [Matrix.one_mulVec]
  have hI : (1 : ℝ) ≤ card ι := by exact_mod_cast Fintype.card_pos
  have hK : (1 : ℝ) ≤ card κ := by exact_mod_cast Fintype.card_pos
  have hS : (∑ x, ∑ y, ‖t x y‖ ^ 2) ≤ card κ * card ι * Real.exp (2 * h) := by
    have : ∀ x y, ‖t x y‖ ^ 2 ≤ Real.exp (2 * h) := by
      intro x y
      have := pow_le_pow_left₀ (norm_nonneg _) (a x y) 2
      exact this.trans_eq (by rw [sq, ← Real.exp_add, two_mul])
    calc (∑ x, ∑ y, ‖t x y‖ ^ 2) ≤ ∑ _x : κ, ∑ _y : ι, Real.exp (2 * h) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => this x y
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hE : Real.exp (2 * (h + Real.log (card ι) + Real.log (card κ))) =
      Real.exp (2 * h) * ((card ι : ℝ) ^ 2 * (card κ : ℝ) ^ 2) := by
    rw [show 2 * (h + Real.log (card ι) + Real.log (card κ)) =
        2 * h + (Real.log (card ι) + Real.log (card ι)) + (Real.log (card κ) + Real.log (card κ)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by linarith), Real.exp_log (by linarith)]
    ring
  rw [hE]
  have hn := vecNormSq_nonneg v
  have hx := Real.exp_pos (2 * h)
  have hKI1 : (1 : ℝ) ≤ card κ * card ι := by nlinarith
  have hKI : (card κ : ℝ) * card ι ≤ (card ι : ℝ) ^ 2 * (card κ : ℝ) ^ 2 := by
    have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ card κ * card ι) hKI1
    nlinarith
  calc n2 (t *ᵥ v) ≤ (∑ x, ∑ y, ‖t x y‖ ^ 2) * n2 v := vecNormSq_mulVec_le_frobenius t v
    _ ≤ (card κ * card ι * Real.exp (2 * h)) * n2 v := mul_le_mul_of_nonneg_right hS hn
    _ ≤ Real.exp (2 * h) * ((card ι : ℝ) ^ 2 * (card κ : ℝ) ^ 2) * n2 v := by
        apply mul_le_mul_of_nonneg_right _ hn
        nlinarith

theorem entries_of_up {t : Matrix κ ι ℂ} (a : Up 0 h t) (x y) : ‖t x y‖ ≤ Real.exp h := by
  have H := vecNormSq_mulVec_le_of_relBound_zero a (Pi.single y 1)
  rw [Matrix.one_mulVec, Matrix.mulVec_single_one] at H
  have h1 : n2 (Pi.single y (1 : ℂ) : ι → ℂ) = 1 := by
    unfold n2
    rw [Fintype.sum_eq_single y (fun b hb => by simp [Pi.single_apply, hb])]
    simp
  rw [h1, mul_one] at H
  have h2 : ‖t x y‖ ^ 2 ≤ n2 (t.col y) := by
    unfold n2
    exact Finset.single_le_sum (f := fun a => ‖t.col y a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ x)
  have h3 : Real.exp (2 * h) = Real.exp h ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos h).le).1 (by rw [← h3]; linarith)

theorem up_transpose [DecidableEq κ] {t : Matrix κ ι ℂ} (a : Up 0 h t) : Up 0 h tᵀ := by
  apply relBound_zero_of_forall_vecNormSq_le
  intro w
  rw [Matrix.one_mulVec]
  set y := tᵀ *ᵥ w with hy
  set u : ι → ℂ := fun i => starRingEnd ℂ (y i) with hu
  have hnu : n2 u = n2 y := by
    unfold n2; refine Finset.sum_congr rfl fun i _ => ?_; simp [hu, Complex.norm_conj]
  have key : (∑ x, w x * (t *ᵥ u) x) = ((n2 y : ℝ) : ℂ) := by
    have e1 : (∑ x, w x * (t *ᵥ u) x) = w ⬝ᵥ (t *ᵥ u) := rfl
    rw [e1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hy]
    simp only [dotProduct, hu, n2, Complex.mul_conj']
    push_cast
    ring
  have hcs := cauchy_schwarz_vecNormSq w (t *ᵥ u)
  rw [key, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcs
  have ht := vecNormSq_mulVec_le_of_relBound_zero a u
  rw [Matrix.one_mulVec, hnu] at ht
  have hS := vecNormSq_nonneg y
  have hw := vecNormSq_nonneg w
  have h2 : n2 y ^ 2 ≤ n2 w * (Real.exp (2 * h) * n2 y) :=
    hcs.trans (mul_le_mul_of_nonneg_left ht hw)
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (Real.exp_pos _).le hw
  · nlinarith

theorem upper_and_lower_bound_indexMatrix {e : ι → κ} (a : Function.Injective e) : Up 0 0 (mx ℂ e) ∧ Lo 0 0 (mx ℂ e) := by
  constructor
  · exact relBound_zero_of_forall_vecNormSq_le fun v => by rw [Matrix.one_mulVec, vecNormSq_indexMatrix_mulVec a]; simp
  · exact relBound_zero_of_forall_vecNormSq_le fun v => by rw [Matrix.one_mulVec, vecNormSq_indexMatrix_mulVec a]; simp

theorem lo_of_inj {t : Matrix κ ι ℂ} : ∃ h, Lo (card ι - t.rank) h t := by
  classical
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (LinearMap.ker t.mulVecLin)
  let f : V →ₗ[ℂ] (κ → ℂ) := t.mulVecLin.comp V.subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h2 : (x : ι → ℂ) ∈ LinearMap.ker t.mulVecLin ⊓ V := Submodule.mem_inf.2 ⟨hx, x.2⟩
    rw [hV.inf_eq_bot, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let L : (κ → ℂ) →ₗ[ℂ] (ι → ℂ) := V.subtype.comp g
  set K := ∑ a, ∑ b, ‖LinearMap.toMatrix' L a b‖ ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Real.log (K + 1) / 2, V, ?_, fun v hv => ?_⟩
  · have h1 := Submodule.finrank_add_eq_of_isCompl hV
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 := rank_add_finrank_ker_eq_card t
    have : (card ι : ℝ) ≤ Module.finrank ℂ V + ((card ι : ℝ) - t.rank) := by
      have : Module.finrank ℂ V = t.rank := by omega
      rw [this]; linarith
    exact this
  · have hv' : LinearMap.toMatrix' L *ᵥ (t *ᵥ v) = v := by
      have e1 := LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) (t *ᵥ v)
      rw [Matrix.toLin'_apply] at e1
      rw [e1]
      have := LinearMap.congr_fun hg ⟨v, hv⟩
      simpa [L, f] using congrArg Subtype.val this
    rw [Matrix.one_mulVec]
    have hE : Real.exp (2 * (Real.log (K + 1) / 2)) = K + 1 := by
      rw [show 2 * (Real.log (K + 1) / 2) = Real.log (K + 1) by ring, Real.exp_log (by linarith)]
    rw [hE]
    have hn := vecNormSq_nonneg (t *ᵥ v)
    calc n2 v = n2 (LinearMap.toMatrix' L *ᵥ (t *ᵥ v)) := by rw [hv']
      _ ≤ K * n2 (t *ᵥ v) := vecNormSq_mulVec_le_frobenius _ _
      _ ≤ (K + 1) * n2 (t *ᵥ v) := by nlinarith

end MumfordTateTateForms.N
