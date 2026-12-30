import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SharpBoundStatement

open Matrix

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace Standard
variable {n : ℕ}

def ext (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun x := Fin.cons (-∑ i, x i) x
  map_add' x y := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Finset.sum_add_distrib, add_comm]
  map_smul' c x := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Finset.mul_sum]

def res (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := LinearMap.funLeft ℂ ℂ Fin.succ

def act (σ : Equiv.Perm (Fin (n + 1))) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) := LinearMap.funLeft ℂ ℂ σ.symm

theorem act_apply (σ : Equiv.Perm (Fin (n + 1))) (y : Fin (n + 1) → ℂ) (i) : act σ y i = y (σ.symm i) := rfl

theorem sum_ext (x : Fin n → ℂ) : ∑ i, ext n x i = 0 := by simp [ext, Fin.sum_univ_succ]

theorem res_ext (x : Fin n → ℂ) : res n (ext n x) = x := by funext i; simp [ext, res, LinearMap.funLeft_apply]

theorem ext_res {y : Fin (n + 1) → ℂ} (h : ∑ i, y i = 0) : ext n (res n y) = y := by
  funext i
  rw [Fin.sum_univ_succ] at h
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [ext, res, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, LinearMap.funLeft_apply]
    linear_combination -h
  · simp [ext, res, LinearMap.funLeft_apply]

theorem sum_act (σ : Equiv.Perm (Fin (n + 1))) (y : Fin (n + 1) → ℂ) : ∑ i, act σ y i = ∑ i, y i := Equiv.sum_comp σ.symm y

def lin (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* Module.End ℂ (Fin n → ℂ) where
  toFun σ := res n ∘ₗ act σ ∘ₗ ext n
  map_one' := LinearMap.ext fun x => res_ext x
  map_mul' σ τ := LinearMap.ext fun x => by
    show res n (act (σ * τ) (ext n x)) = res n (act σ (ext n (res n (act τ (ext n x)))))
    rw [ext_res (by rw [sum_act, sum_ext])]
    rfl

theorem ext_lin (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℂ) : ext n (lin n σ x) = act σ (ext n x) :=
  ext_res (y := act σ (ext n x)) (by rw [sum_act, sum_ext])

def mat (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* GL (Fin n) ℂ :=
  ((LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin n)).toMonoidHom.comp (lin n)).toHomUnits

theorem mat_mulVec (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℂ) : (mat n σ).val *ᵥ x = lin n σ x :=
  LinearMap.toMatrix'_mulVec (lin n σ) x

def w (a : Fin (n + 1)) : Fin (n + 1) → ℂ := fun i => (if i = a then (n + 1 : ℂ) else 0) - 1

theorem stable {Γ : Type} [Group Γ] [Finite Γ] (π : Γ →* Equiv.Perm (Fin (n + 1))) (h1 : ∀ a b, ∃ g, π g a = b)
    (h2 : ∀ a b c, b ≠ a → c ≠ a → ∃ g, π g a = a ∧ π g b = c) (V : Submodule ℂ (Fin (n + 1) → ℂ))
    (hV : ∀ g, ∀ x ∈ V, act (π g) x ∈ V) {x} (hx : x ∈ V) (hs : ∑ i, x i = 0) (h0 : x ≠ 0) {z} (hz : ∑ i, z i = 0) : z ∈ V := by
  classical
  have := Fintype.ofFinite Γ
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  let S : Finset Γ := Finset.univ.filter fun g => π g a = a
  let y := ∑ g ∈ S, act (π g⁻¹) x
  have yv : ∀ i, y i = ∑ g ∈ S, x (π g i) := fun i => by
    simp only [y, Finset.sum_apply, act_apply, map_inv]; rfl
  have yV : y ∈ V := V.sum_mem fun g _ => hV _ _ hx
  have ys : ∑ i, y i = 0 := by
    simp only [y, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun g _ => by rw [sum_act, hs]
  have ya : y a ≠ 0 := by
    rw [yv, Finset.sum_congr rfl (g := fun _ => x a) fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, ?_⟩)) ha
    simp [S]
  have yc : ∀ b c, b ≠ a → c ≠ a → y c = y b := fun b c hb hc => by
    obtain ⟨g, ga, gb⟩ := h2 a b c hb hc
    rw [yv, yv]
    refine Finset.sum_bijective (· * g) (Group.mulRight_bijective g) (fun k => ?_) fun k _ => ?_
    · simp [S, ga]
    · simp [gb]
  have yo : ∀ b, b ≠ a → y a + n * y b = 0 := fun b hb => by
    rw [← ys, Fin.sum_univ_succAbove _ a, Finset.sum_congr rfl (g := fun _ => y b) fun j _ => yc b _ hb (Fin.succAbove_ne a j)]
    simp
  have wa : w a ∈ V := by
    have : w a = ((n : ℂ) / y a) • y := by
      funext i
      simp only [w, Pi.smul_apply, smul_eq_mul]
      split_ifs with h
      · subst h; field_simp; ring
      · field_simp; linear_combination -yo i h
    rw [this]; exact V.smul_mem _ yV
  have wb : ∀ b, w b ∈ V := fun b => by
    obtain ⟨g, hg⟩ := h1 a b
    have : w b = act (π g) (w a) := by
      funext i
      simp only [w, act_apply, Equiv.symm_apply_eq, hg]
    rw [this]; exact hV _ _ wa
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have : z = (n + 1 : ℂ)⁻¹ • ∑ b, z b • w b := by
    funext i
    simp only [w, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_one, hz, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    field_simp
    ring
  rw [this]
  exact V.smul_mem _ (V.sum_mem fun b _ => V.smul_mem _ (wb b))

end Standard
open Standard

theorem s_standard : St_standard := by
  intro Γ _ _ n π h1 h2
  refine ⟨(mat n).comp π, fun V hV => ?_⟩
  by_cases hb : V = ⊥
  · exact Or.inl hb
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine Or.inr (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨z', hz', e⟩ : ext n z ∈ V.map (ext n) := by
    refine stable π h1 h2 _ ?_ (Submodule.mem_map_of_mem hx) (sum_ext x) (fun h => h0 ?_) (sum_ext z)
    · rintro g _ ⟨u, hu, rfl⟩
      rw [← ext_lin, ← mat_mulVec]
      exact Submodule.mem_map_of_mem (hV g u hu)
    · rw [← res_ext x, h, map_zero]
  have := congrArg (res n) e
  rw [res_ext, res_ext] at this
  exact this ▸ hz'

end GeneralLinearForms.Examples₂
