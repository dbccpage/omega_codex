import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Filter Topology
namespace ArtinGaloisProofs.DeRhamCutoffFunction

variable {n : ℕ}

theorem norm_sq_sum_mulVec (Z : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    ∑ i, ‖(Z *ᵥ w) i‖ ^ 2 ≤ (∑ i, ∑ k, ‖Z i k‖ ^ 2) * ∑ k, ‖w k‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(Z *ᵥ w) i‖ ≤ ∑ k, ‖Z i k‖ * ‖w k‖ := by
    simp only [mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  calc ‖(Z *ᵥ w) i‖ ^ 2 ≤ (∑ k, ‖Z i k‖ * ‖w k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ k, ‖Z i k‖ ^ 2) * ∑ k, ‖w k‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem quad_conj (g p : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    star v ⬝ᵥ ((g * p * gᴴ) *ᵥ v) = star (gᴴ *ᵥ v) ⬝ᵥ (p *ᵥ (gᴴ *ᵥ v)) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

theorem acc_conj (g : GL (Fin n) ℂ) (p : Matrix (Fin n) (Fin n) ℂ) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (hK' : ∑ i, ∑ k, ‖((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) i k‖ ^ 2 ≤ K)
    (hp : ∀ v : Fin n → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (p *ᵥ v)).re) (v : Fin n → ℂ) :
    c / K * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (((↑g : Matrix (Fin n) (Fin n) ℂ) * p * (↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ v)).re := by
  rw [quad_conj]
  have hv : v = (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ ((↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v) := by
    rw [mulVec_mulVec, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mulVec]
  have h1 : ∑ i, ‖v i‖ ^ 2 ≤ K * ∑ k, ‖((↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v) k‖ ^ 2 := by
    calc ∑ i, ‖v i‖ ^ 2 = ∑ i, ‖((↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ
          ((↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v)) i‖ ^ 2 := by rw [← hv]
      _ ≤ _ := norm_sq_sum_mulVec _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' (Finset.sum_nonneg fun _ _ => by positivity)
  calc c / K * ∑ i, ‖v i‖ ^ 2
      ≤ c / K * (K * ∑ k, ‖((↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v) k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hc hK.le)
    _ = c * ∑ k, ‖((↑g : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v) k‖ ^ 2 := by field_simp
    _ ≤ _ := hp _

theorem diag_eq (A p : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (A * p * Aᴴ) k k = star (star (A k)) ⬝ᵥ (p *ᵥ star (A k)) := by
  simp only [star_star, Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_bound (d : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ i j, ‖d i j‖ ≤ ε)
    (v : Fin n → ℂ) : ‖star v ⬝ᵥ (d *ᵥ v)‖ ≤ ε * n * ∑ i, ‖v i‖ ^ 2 := by
  calc ‖star v ⬝ᵥ (d *ᵥ v)‖ ≤ ∑ i, ‖v i‖ * ∑ j, ε * ‖v j‖ := by
        simp only [dotProduct, mulVec]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
          (norm_nonneg _)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hε i j) (norm_nonneg _)
    _ = ε * (∑ i, ‖v i‖) ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ ε * (n * ∑ i, ‖v i‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hε0
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖)
    _ = _ := by ring

variable {T : Type} [Fintype T] {G : Type} [Group G]

abbrev MatrixTuple₃ (T : Type) (n : ℕ) : Type := T → Fin n → Fin n → ℂ

theorem of_mat (M : Matrix (Fin n) (Fin n) ℂ) : Matrix.of (M : Fin n → Fin n → ℂ) = M := rfl

def act (A : G →* (T → GL (Fin n) ℂ)) (δ : G) (p : MatrixTuple₃ T n) : MatrixTuple₃ T n :=
  fun t => ((A δ t : Matrix (Fin n) (Fin n) ℂ) * Matrix.of (p t) * (A δ t : Matrix (Fin n) (Fin n) ℂ)ᴴ)

theorem act_mul (A : G →* (T → GL (Fin n) ℂ)) (δ δ' : G) (p : MatrixTuple₃ T n) :
    act A (δ * δ') p = act A δ (act A δ' p) := by
  funext t
  simp only [act, map_mul, Pi.mul_apply, Units.val_mul, conjTranspose_mul, of_mat]
  simp only [Matrix.mul_assoc]
  rfl

theorem act_one (A : G →* (T → GL (Fin n) ℂ)) (p : MatrixTuple₃ T n) : act A 1 p = p := by
  funext t
  simp [act]
  rfl

theorem act_cont (A : G →* (T → GL (Fin n) ℂ)) (δ : G) : Continuous (act A δ) := by
  refine continuous_pi fun t => ?_
  exact (continuous_const.matrix_mul (continuous_apply t)).matrix_mul continuous_const

def Acc (p : MatrixTuple₃ T n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t (v : Fin n → ℂ), c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Matrix.of (p t) *ᵥ v)).re

theorem acc_conjT (g : T → GL (Fin n) ℂ) (p : MatrixTuple₃ T n) (hp : Acc p) :
    Acc (fun t => (((g t : Matrix (Fin n) (Fin n) ℂ) * Matrix.of (p t) *
      (g t : Matrix (Fin n) (Fin n) ℂ)ᴴ : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ)) := by
  obtain ⟨c, hc, h⟩ := hp
  have hK : 0 < ∑ t, ∑ i, ∑ k, ‖((↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) i k‖ ^ 2 + 1 := by positivity
  refine ⟨c / (∑ t, ∑ i, ∑ k, ‖((↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) i k‖ ^ 2 + 1), div_pos hc hK,
    fun t v => ?_⟩
  have hle : ∑ i, ∑ k, ‖((↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) i k‖ ^ 2 ≤
      ∑ t, ∑ i, ∑ k, ‖((↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun t => ∑ i, ∑ k, ‖((↑(g t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)ᴴ) i k‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ t)
  exact acc_conj (g t) (Matrix.of (p t)) hc.le hK (by linarith) (h t) v

theorem acc_act (A : G →* (T → GL (Fin n) ℂ)) (δ : G) (p : MatrixTuple₃ T n) (hp : Acc p) : Acc (act A δ p) :=
  acc_conjT (A δ) p hp

def fr (p : MatrixTuple₃ T n) : ℝ := ∑ t, ∑ k, (p t k k).re

theorem fr_cont : Continuous (fr (T := T) (n := n)) :=
  continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun k _ =>
    Complex.continuous_re.comp ((continuous_apply k).comp ((continuous_apply k).comp (continuous_apply t)))

theorem fr_act_ge (A : G →* (T → GL (Fin n) ℂ)) (δ : G) (p : MatrixTuple₃ T n) {c : ℝ}
    (h : ∀ t (v : Fin n → ℂ), c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Matrix.of (p t) *ᵥ v)).re) :
    c * ∑ t, ∑ k, ∑ j, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) k j‖ ^ 2 ≤ fr (act A δ p) := by
  unfold fr
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
  have e := diag_eq (A δ t : Matrix (Fin n) (Fin n) ℂ) (Matrix.of (p t)) k
  have h2 := h t (star ((A δ t : Matrix (Fin n) (Fin n) ℂ) k))
  have e2 : ∑ i, ‖(star ((A δ t : Matrix (Fin n) (Fin n) ℂ) k)) i‖ ^ 2 =
      ∑ j, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) k j‖ ^ 2 := by simp
  rw [e2] at h2
  have e3 : act A δ p t k k = (A δ t * Matrix.of (p t) * (A δ t : Matrix (Fin n) (Fin n) ℂ)ᴴ) k k := rfl
  rw [e3, e]
  exact h2

theorem pert {p₀ p : MatrixTuple₃ T n} {c : ℝ} (hc : 0 < c)
    (h : ∀ t (v : Fin n → ℂ), c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Matrix.of (p₀ t) *ᵥ v)).re)
    (hp : dist p p₀ < c / (2 * (n + 1))) (t : T) (v : Fin n → ℂ) :
    c / 2 * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Matrix.of (p t) *ᵥ v)).re := by
  have hd : ∀ i j, ‖(Matrix.of (p t) - Matrix.of (p₀ t)) i j‖ ≤ dist p p₀ := fun i j => by
    rw [Matrix.sub_apply, of_apply, of_apply, ← dist_eq_norm]
    exact (dist_le_pi_dist (p t i) (p₀ t i) j).trans
      ((dist_le_pi_dist (p t) (p₀ t) i).trans (dist_le_pi_dist p p₀ t))
  have hq := quad_bound _ dist_nonneg hd v
  have e : star v ⬝ᵥ (Matrix.of (p t) *ᵥ v) = star v ⬝ᵥ (Matrix.of (p₀ t) *ᵥ v) +
      star v ⬝ᵥ ((Matrix.of (p t) - Matrix.of (p₀ t)) *ᵥ v) := by
    rw [sub_mulVec, dotProduct_sub]; ring
  have hS : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsmall : dist p p₀ * n ≤ c / 2 := by
    have h1 : dist p p₀ * (2 * (n + 1)) < c := by
      rwa [lt_div_iff₀ (by positivity)] at hp
    nlinarith [dist_nonneg (x := p) (y := p₀)]
  have key : dist p p₀ * n * ∑ i, ‖v i‖ ^ 2 ≤ c / 2 * ∑ i, ‖v i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hsmall hS
  have hre := (abs_le.1 (Complex.abs_re_le_norm
    (star v ⬝ᵥ ((Matrix.of (p t) - Matrix.of (p₀ t)) *ᵥ v)))).1
  rw [e, Complex.add_re]
  nlinarith [h t v]

theorem loc_fin (A : G →* (T → GL (Fin n) ℂ)) (Γ : Subgroup G)
    (hfin : ∀ R : ℝ, {δ | δ ∈ Γ ∧ ∀ t a b, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ R}.Finite)
    (p₀ : MatrixTuple₃ T n) (hp₀ : Acc p₀) (M : ℝ) :
    ∃ s : Set G, s.Finite ∧ ∀ᶠ p in 𝓝 p₀, Acc p ∧ ∀ δ ∈ Γ, fr (act A δ p) ≤ M → δ ∈ s := by
  obtain ⟨c, hc, h⟩ := hp₀
  refine ⟨_, hfin (2 * M / c + 1), ?_⟩
  have hball : Metric.ball p₀ (c / (2 * (n + 1))) ∈ 𝓝 p₀ := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with p hp
  have hacc : ∀ t (v : Fin n → ℂ), c / 2 * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (Matrix.of (p t) *ᵥ v)).re :=
    fun t v => pert hc h (Metric.mem_ball.1 hp) t v
  refine ⟨⟨c / 2, by positivity, hacc⟩, fun δ hδ hM => ⟨hδ, fun t a b => ?_⟩⟩
  have h1 := fr_act_ge A δ p hacc
  have h2 : ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2 ≤
      ∑ t, ∑ k, ∑ j, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) k j‖ ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => ∑ k, ∑ j, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) k j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ t))
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ j, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) k j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun j => ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) a j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ b)
  have h3 : ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2 ≤ 2 * M / c := by
    rw [le_div_iff₀ hc]; nlinarith
  nlinarith [sq_nonneg (‖(A δ t : Matrix (Fin n) (Fin n) ℂ) a b‖ - 1)]

theorem cutoff (A : G →* (T → GL (Fin n) ℂ)) (Γ : Subgroup G)
    (hfin : ∀ R : ℝ, {δ | δ ∈ Γ ∧ ∀ t a b, ‖(A δ t : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ R}.Finite) :
    ∃ Ψ : MatrixTuple₃ T n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ (∀ p, 0 ≤ Ψ p) ∧
      (∀ p, Acc p → ∃ δ ∈ Γ, 0 < Ψ (act A δ p)) ∧
      ∀ p₀, Acc p₀ → ∃ s : Set G, s.Finite ∧ ∀ᶠ p in 𝓝 p₀, ∀ δ ∈ Γ, δ ∉ s → Ψ (act A δ p) = 0 := by
  let W : Set (MatrixTuple₃ T n) := {p | Acc p ∧ ∀ δ ∈ Γ, fr p < fr (act A δ p) + 1}
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro p₀ ⟨hacc, hlt⟩
    obtain ⟨s, hs, hev⟩ := loc_fin A Γ hfin p₀ hacc (fr p₀ + 2)
    have hfc : ∀ᶠ p in 𝓝 p₀, fr p < fr p₀ + 1 :=
      fr_cont.continuousAt.eventually_lt continuousAt_const (by linarith)
    have hfin2 : ∀ᶠ p in 𝓝 p₀, ∀ δ ∈ s ∩ Γ, fr p < fr (act A δ p) + 1 := by
      rw [Filter.eventually_all_finite (hs.inter_of_left _)]
      intro δ hδ
      exact fr_cont.continuousAt.eventually_lt
        (((fr_cont.comp (act_cont A δ)).add continuous_const).continuousAt) (hlt δ hδ.2)
    filter_upwards [hev, hfc, hfin2] with p hp hp1 hp2
    refine ⟨hp.1, fun δ hδ => ?_⟩
    by_cases hδs : δ ∈ s
    · exact hp2 δ ⟨hδs, hδ⟩
    · have : ¬ fr (act A δ p) ≤ fr p₀ + 2 := fun h => hδs (hp.2 δ hδ h)
      linarith [not_le.1 this]
  obtain ⟨Ψ, hsupp, hsm, hrange⟩ := hWo.exists_contDiff_support_eq (n := ⊤)
  have hnn : ∀ p, 0 ≤ Ψ p := fun p => (hrange ⟨p, rfl⟩).1
  have hpos : ∀ p ∈ W, 0 < Ψ p := fun p hp => by
    rw [← hsupp] at hp; exact lt_of_le_of_ne (hnn p) (Ne.symm hp)
  have hzero : ∀ p ∉ W, Ψ p = 0 := fun p hp => by
    rw [← hsupp] at hp; simpa using hp
  refine ⟨Ψ, hsm, hnn, fun p₀ hacc => ?_, fun p₀ hacc => ?_⟩
  · obtain ⟨s, hs, hev⟩ := loc_fin A Γ hfin p₀ hacc (fr p₀)
    obtain ⟨-, hps⟩ := hev.self_of_nhds
    let F : Set G := {δ | δ ∈ Γ ∧ fr (act A δ p₀) ≤ fr p₀}
    have hF : F.Finite := hs.subset fun δ hδ => hps δ hδ.1 hδ.2
    have h1 : (1 : G) ∈ F := ⟨Γ.one_mem, by rw [act_one]⟩
    obtain ⟨δ₀, hδ₀, hmin⟩ := Set.exists_min_image F (fun δ => fr (act A δ p₀)) hF ⟨1, h1⟩
    refine ⟨δ₀, hδ₀.1, hpos _ ⟨acc_act A δ₀ p₀ hacc, fun δ hδ => ?_⟩⟩
    rw [← act_mul]
    by_cases hm : δ * δ₀ ∈ F
    · linarith [hmin _ hm]
    · have : fr p₀ < fr (act A (δ * δ₀) p₀) := by
        by_contra hcon; exact hm ⟨Γ.mul_mem hδ hδ₀.1, not_lt.1 hcon⟩
      linarith [hδ₀.2]
  · obtain ⟨s, hs, hev⟩ := loc_fin A Γ hfin p₀ hacc (fr p₀ + 2)
    have hfc : ∀ᶠ p in 𝓝 p₀, fr p < fr p₀ + 1 :=
      fr_cont.continuousAt.eventually_lt continuousAt_const (by linarith)
    refine ⟨s, hs, ?_⟩
    filter_upwards [hev, hfc] with p hp hp1 δ hδ hδs
    apply hzero
    rintro ⟨-, hW⟩
    have := hW δ⁻¹ (Γ.inv_mem hδ)
    rw [← act_mul, inv_mul_cancel, act_one] at this
    exact hδs (hp.2 δ hδ (by linarith))

end ArtinGaloisProofs.DeRhamCutoffFunction
