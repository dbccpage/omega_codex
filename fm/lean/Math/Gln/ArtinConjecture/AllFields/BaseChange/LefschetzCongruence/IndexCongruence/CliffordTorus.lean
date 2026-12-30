import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.NewtonInterpolation
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.FreeActionCover
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Act Multiplicative ZMod Finset

variable {m : ℕ} [NeZero m] {W : Type}

def chr (j : ZMod m) : Multiplicative (ZMod m) →* Circle := (toCircle.mulShift (-j)).toMonoidHom

theorem chr_apply (j : ZMod m) (g) : (chr j g : ℂ) = stdAddChar (-(j * g.toAdd)) := by simp [chr, stdAddChar_apply]

theorem chr_natCast (j : ℕ) : ⇑(chr (j : ZMod m)) = (⇑(chr (1 : ZMod m))) ^ j := by
  ext g; simp [chr_apply, ← AddChar.map_nsmul_eq_pow]

@[fun_prop] theorem cont_dft [TopologicalSpace W] {f : W → ZMod m → ℂ} (h : Continuous f) (k) : Continuous fun w => 𝓕 (f w) k := by
  simp only [dft_apply]; fun_prop

def momentMap (x : ZMod m → ℂ) : ZMod m → ℂ := 𝓕 fun k => (‖𝓕 x k‖ : ℂ)

theorem continuous_mom_sph (j : ZMod m) : Continuous fun x : Sph (ZMod m) => momentMap x.1 j :=
  cont_dft (continuous_pi fun k => Complex.continuous_ofReal.comp (cont_dft continuous_subtype_val k).norm) j

theorem dft_single (i k : ZMod m) : 𝓕 (Pi.single i (1 : ℂ)) k = toCircle (-(i * k)) := by
  simp [dft_apply, Pi.single_apply, stdAddChar_apply]

theorem momentMap_single_eq_zero (i : ZMod m) {j : ZMod m} (h : j ≠ 0) : momentMap (Pi.single i 1) j = 0 := by
  simp only [momentMap, dft_single, Circle.norm_coe]
  simpa [dft_apply, h] using AddChar.sum_mulShift (-j) (isPrimitive_stdAddChar m)

theorem dft_ne_zero {x : ZMod m → ℂ} (hx : x ≠ 0) (h : ∀ j < m / 2, momentMap x (j + 1 : ℕ) = 0) (k) : 𝓕 x k ≠ 0 := by
  have h₁ (j : ZMod m) (h0 : j ≠ 0) (hj : j.val ≤ m / 2) : momentMap x j = 0 := by
    have := val_pos.2 h0
    simpa only [Nat.sub_add_cancel this, natCast_zmod_val] using h (j.val - 1) (by omega)
  have h₂ j (h0 : j ≠ 0) : momentMap x j = 0 := by
    by_cases hj : j.val ≤ m / 2; · exact h₁ j h0 hj
    have := congrArg star (h₁ (-j) (neg_ne_zero.2 h0) (by rw [neg_val, if_neg h0]; omega))
    rw [momentMap, dft_apply] at this ⊢
    simpa [AddChar.map_neg_eq_conj] using this
  have h₃ k : (‖𝓕 x k‖ : ℂ) = (m : ℂ)⁻¹ * momentMap x 0 := by
    have := invDFT_apply (momentMap x) k
    rw [Fintype.sum_eq_single 0 fun j hj => by simp [h₂ j hj]] at this
    simpa [momentMap] using this
  exact fun h0 => hx (dft.map_eq_zero_iff.1 (funext fun l => by simpa [← h₃ k, h0] using h₃ l))

variable (m) in
theorem exists_eps : ∃ ε > 0, ∀ x : Sph (ZMod m), (∀ j ∈ range (m / 2), ‖momentMap x.1 (j + 1 : ℕ)‖ ≤ ε) → ∀ k, 𝓕 x.1 k ≠ 0 := by
  have hc : IsClosed (⋃ k, {x : Sph (ZMod m) | 𝓕 x.1 k = 0}) :=
    isClosed_iUnion_of_finite fun k => isClosed_eq (cont_dft continuous_subtype_val k) continuous_const
  obtain ⟨δ, hδ, h⟩ := hc.isCompact.exists_forall_le' (a := 0)
    (continuous_pi fun j : Fin (m / 2) => continuous_mom_sph (m := m) (j + 1 : ℕ)).norm.continuousOn fun x hx => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      exact norm_pos_iff.2 fun h => dft_ne_zero x.ne_zero (fun j hj => congrFun h ⟨j, hj⟩) k hk
  refine ⟨δ / 2, by positivity, fun x hx k hk => (h x (Set.mem_iUnion.2 ⟨k, hk⟩)).not_gt ((pi_norm_lt_iff hδ).2 fun j => ?_)⟩
  exact (hx j (mem_range.2 j.2)).trans_lt (by linarith)

section
variable [TopologicalSpace W] (a : Act (Multiplicative (ZMod m)) W)

theorem dft_act (g y k) : 𝓕 ((pb a chr).act g y).2.1 k = g.2 * 𝓕 y.2.1 (k - g.1.toAdd) := by
  simp only [dft_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [pb, rot, chr_apply, mul_sub, AddChar.map_neg_eq_inv, AddChar.map_sub_eq_div]; ring

theorem mom_act_eq_chr_mul (j g y) : momentMap ((pb a chr).act g y).2.1 j = chr j g.1 * momentMap y.2.1 j := by
  rw [momentMap, momentMap, dft_apply, dft_apply, mul_sum]
  refine Fintype.sum_equiv (.subRight g.1.toAdd) _ _ fun k => ?_
  simp only [dft_act, norm_mul, Circle.norm_coe, one_mul, smul_eq_mul, Equiv.subRight_apply, chr_apply, ← mul_assoc,
    ← AddChar.map_add_eq_mul]
  congr 2; ring

theorem exists_tube [CompactSpace W] [T2Space W] (h : a.Has (chr 1)) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : CompactSpace A) (_ : T2Space A) (ι : C(A, (pb a chr).Orb)) (σ : ZMod m → C(a.Orb, A)),
      (∀ i b, ι (σ i b) = (sec a chr i).map b) ∧ (∀ x y, ι x = (pb a chr).π y → ∀ k, 𝓕 y.2.1 k ≠ 0) ∧
      ∀ Θ, ∃ f : Polynomial _, ∀ i : ℕ,
        f.eval (a.line (chr 1) ^ i) = (∏ j ∈ range (m / 2), (a.line (chr 1) ^ (j + 1) - 1)) * pull (σ i) Θ := by
  have h₁ j : a.Has (chr j) := by rw [← natCast_zmod_val j, chr_natCast]; exact (h.pow _).1
  have h₂ (j : ℕ) : a.line (chr (j : ZMod m)) = a.line (chr 1) ^ j := by rw [chr_natCast]; exact (h.pow _).2
  obtain ⟨ε, h0, hε⟩ := exists_eps m
  let r (j : ℕ) := (pb a chr).lift (fun y => ‖momentMap y.2.1 (j + 1 : ℕ)‖) (continuous_mom_sph _).norm.snd' fun g y => by simp [mom_act_eq_chr_mul, Circle.norm_coe]
  have hr j y : r j ((pb a chr).π y) = ‖momentMap y.2.1 (j + 1 : ℕ)‖ := rfl
  have hσ i : ∀ b, ∀ j ∈ range (m / 2), r j ((sec a chr i).map b) ≤ ε := a.surj.forall.2 fun w j hj => by
    refine (norm_eq_zero.2 (momentMap_single_eq_zero i ?_)).trans_le h0.le
    rw [Ne, natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt j.succ_pos (by rw [mem_range] at hj; omega)
  refine ⟨{x // ∀ j ∈ range (m / 2), r j x ≤ ε}, inferInstance, ?_, inferInstance, ⟨Subtype.val, continuous_subtype_val⟩,
    fun i => ⟨fun b => ⟨_, hσ i b⟩, by fun_prop⟩, fun _ _ => rfl, fun x y e => hε _ fun j hj => ?_, fun Θ => ?_⟩
  · refine (isCompact_iff_compactSpace (s := {x | ∀ j ∈ range (m / 2), r j x ≤ ε})).1 (IsClosed.isCompact ?_)
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (r j).2 continuous_const
  · rw [← hr, ← e]; exact x.2 j hj
  obtain ⟨ξ, hξ⟩ := thom r (fun j => pull (base a chr).map (a.line (chr 1) ^ (j + 1) - 1)) ε (fun j Z _ f hf => by
    rw [map_sub, map_sub, map_one, map_one, sub_eq_zero, ← h₂, (h₁ _).pull_line]
    exact ((h₁ _).comap (base a chr)).pull_eq_one _ (continuous_mom_sph (m := m) (j + 1 : ℕ)).snd' (mom_act_eq_chr_mul a _) f fun z y e =>
      norm_pos_iff.1 (h0.trans_le (by simpa only [e, hr] using hf z))) _ Θ
  obtain ⟨f, hf, -⟩ := newton a chr h₁ ξ univ
  refine ⟨f, fun i => ?_⟩
  have := congrArg (pull ⟨fun b => ⟨_, hσ i b⟩, by fun_prop⟩) hξ
  rw [← map_prod, map_mul, pull_pull, pull_pull, pull_pull] at this
  rw [← h₂, ← hf _ (mem_univ _)]
  refine this.trans (congrArg (· * _) (Eq.trans ?_ (pull_id _)))
  congr 2
  exact a.ext fun _ => rfl
end

theorem val_pred (k : ZMod m) : (k - 1).val + 1 = k.val + if k = 0 then m else 0 := by
  have h : k = ((k - 1).val + 1 : ℕ) := by simp
  obtain h' | h' := (Nat.add_one_le_of_lt (k - 1).val_lt).eq_or_lt
  · rw [h', natCast_self] at h; rw [h']; simp [h]
  · have := (congrArg ZMod.val h).trans (val_cast_of_lt h')
    rw [if_neg (val_pos.1 (by omega))]; omega

def ex (θ : ℝ) : Circle := Circle.exp (θ * (2 * Real.pi))

theorem exists_ex (z : ℂ) : ∃ θ ∈ Set.Icc (0 : ℝ) 1, z = ‖z‖ * ex θ :=
  ⟨Int.fract (z.arg / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
    rw [ex, Int.fract, sub_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi]; simp⟩

theorem ex_eq {x c y : ℝ} (h : ex x = ex c * ex y) : ∃ v : ℤ, x - y = c + v := by
  rw [ex, ex, ex, ← Circle.exp_add, Circle.exp_eq_exp] at h
  exact h.imp fun v h => mul_right_cancel₀ Real.two_pi_pos.ne' (by linear_combination h)

theorem exists_cover [MetricSpace W] [CompactSpace W] (a : Act (Multiplicative (ZMod m)) W)
    (hf : ∀ g h w, a.act g w = a.act h w → g = h) {A Γ : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] [Group Γ]
    (ι : C(A, (pb a chr).Orb)) (σ : ZMod m → C(a.Orb, A)) (hσ : ∀ i b, ι (σ i b) = (sec a chr i).map b)
    (hι : ∀ x y, ι x = (pb a chr).π y → ∀ k, 𝓕 y.2.1 k ≠ 0) {s : Multiplicative (ZMod m) →* Γ} {Λ} (hΛ : IsLattice s Λ) :
    ∃ c : Cocycle Γ A, ∀ (i : ZMod m) (s' : Multiplicative (ZMod m) →* Γ), s' (ofAdd 1) = Λ (Pi.single 0 1) ^ i.val * s (ofAdd 1) →
      ∃ z : Cocycle _ a.Orb, (z.map s').IsPull (σ i) c ∧ z.line stdAddChar.toMonoidHom = a.line (chr 1) := by
  obtain ⟨ζ, hζ, d⟩ := exists_desc a hf
  let θ (i k : ZMod m) : ℝ := -(i.val * k.val / m)
  let T := Set.Icc 0 1 ∪ Set.range θ
  have : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_Icc.union (Set.finite_range θ).isCompact)
  let Y := {u : A × (W × Sph (ZMod m)) × T | ι u.1 = (pb a chr).π u.2.1 ∧ ∀ k, 𝓕 u.2.1.2.1 k = ‖𝓕 u.2.1.2.1 k‖ * ex (u.2.2.1 k)}
  have : CompactSpace Y := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact (IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) ?_))
    simp only [Set.setOf_forall, ex]
    refine isClosed_iInter fun k => ?_
    have h₁ := cont_dft (f := fun u : A × (W × Sph (ZMod m)) × T => u.2.1.2.1) (by fun_prop) k
    have h₂ : Continuous fun u : A × (W × Sph (ZMod m)) × T => u.2.2.1 k := (continuous_apply k).comp continuous_snd.snd.subtype_val
    exact isClosed_eq h₁ ((Complex.continuous_ofReal.comp h₁.norm).mul (Circle.exp.continuous.comp (h₂.mul_const _)).subtype_val)
  have hP (x y : Y) (h : x.1.1 = y.1.1) : (pb a chr).π x.1.2.1 = (pb a chr).π y.1.2.1 := by rw [← x.2.1, ← y.2.1, h]
  have hB (x y : Y) (h : x.1.1 = y.1.1) : a.π x.1.2.1.1 = a.π y.1.2.1.1 := congrArg (base a chr).map (hP x y h)
  have dY : IsDesc (fun y : Y => y.1.1) fun x y => ζ x.1.2.1.1 y.1.2.1.1 := by
    refine ⟨by fun_prop, fun x => ?_, fun x y h => ?_, fun x y z h h' => d.mul _ _ _ (hB _ _ h) (hB _ _ h')⟩
    · obtain ⟨y, hy⟩ := (pb a chr).surj (ι x)
      choose t ht h using fun k => exists_ex (𝓕 y.2.1 k)
      exact ⟨⟨(x, y, ⟨t, .inl ⟨fun k => (ht k).1, fun k => (ht k).2⟩⟩), hy.symm, h⟩, rfl⟩
    · have : Continuous fun u : Y × Y => (u.1.1.2.1.1, u.2.1.2.1.1) := by fun_prop
      exact (this.tendsto (x, y)).eventually (d.loc _ _ (hB x y h))
  obtain ⟨Z, dZ, hZ⟩ := hΛ.exists_desc dY (fun y => y.1.2.2.1) (by fun_prop) fun x y h => by
    obtain ⟨g, hg⟩ := (π_eq _).1 (hP x y h).symm
    obtain ⟨c, -, hc⟩ := exists_ex g.2
    have : ζ x.1.2.1.1 y.1.2.1.1 = g.1 := by rw [← hg]; exact hζ _ _
    simp only [this]
    have (k : ZMod m) : ex (x.1.2.2.1 k) = ex c * ex (y.1.2.2.1 (k - g.1.toAdd)) := by
      have h₁ := x.2.2 k
      rw [← hg, dft_act, hc] at h₁
      simp only [norm_mul, Circle.norm_coe, one_mul, Complex.ofReal_one] at h₁
      refine Circle.ext (mul_left_cancel₀ (a := (‖𝓕 y.1.2.1.2.1 (k - g.1.toAdd)‖ : ℂ)) (by simpa using hι _ _ y.2.1 _) ?_)
      rw [Circle.coe_mul]
      linear_combination (ex c : ℂ) * y.2.2 (k - g.1.toAdd) - h₁
    choose v hv using fun k => ex_eq (this k)
    exact ⟨c, v, hv⟩
  obtain ⟨c, hc⟩ := dZ.exists_cocycle d
  refine ⟨c, fun i s' hs => ?_⟩
  have hθ k : 𝓕 (Pi.single i (1 : ℂ)) k = ‖𝓕 (Pi.single i (1 : ℂ)) k‖ * ex (θ i k) := by
    rw [dft_single, Circle.norm_coe, Complex.ofReal_one, one_mul, show -(i * k) = ((-(i.val * k.val) : ℤ) : ZMod m) by simp,
      toCircle_intCast, ex, Circle.coe_exp]
    congr 1; simp only [θ]; push_cast; ring
  let F : C(W, Y) := ⟨fun w => ⟨(σ i (a.π w), (sec a chr i).F w, ⟨θ i, .inr ⟨i, rfl⟩⟩), hσ i _, hθ⟩,
    (((σ i).2.comp a.π.2).prodMk ((sec a chr i).cont.prodMk continuous_const)).subtype_mk _⟩
  have h₁ w : Z (F (a.act (ofAdd 1) w)) (F w) = s' (ofAdd 1) := by
    rw [hZ _ _ (-(i.val / m)) (i.val • Pi.single 0 1), hs, Λ.map_nsmul_eq_pow]
    · congr 2; exact hζ _ _
    intro k
    show θ i k - θ i (k - (ζ (a.act _ w) w).toAdd) = _
    have h := congrArg (Nat.cast (R := ℝ)) (val_pred k)
    have := NeZero.ne (m : ℝ)
    simp only [hζ, toAdd_ofAdd, θ, Pi.smul_apply, Pi.single_apply]
    split_ifs at h ⊢ <;> push_cast [nsmul_eq_mul] at h ⊢ <;> rw [eq_sub_of_add_eq h] <;> field_simp <;> ring
  have h₂ w (j : ℕ) : Z (F (a.act (ofAdd j) w)) (F w) = s' (ofAdd j) := by
    induction j with
    | zero => simpa using dZ.mul (F w) (F w) (F w) rfl rfl
    | succ j ih =>
      rw [Nat.cast_succ, add_comm, ofAdd_add, map_mul, ← ih, ← h₁ (a.act (ofAdd j) w), dZ.mul, a.mul] <;>
        exact congrArg (σ i) (a.π_act _ _)
  obtain ⟨z, β, hz, ht, hβ⟩ := hc s' (σ i) F (fun _ => rfl) fun x w h => by
    obtain ⟨g, rfl⟩ := a.π_eq.1 h.symm
    simpa [hζ] using h₂ w g.toAdd.val
  exact ⟨z, hz, cocycle_line hζ ht hβ fun g => by simp [chr_apply, AddChar.map_neg_eq_inv]⟩

end ArtinAllFields.ComplexKTheory.IndexCongruence
