import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Cohomology.Field.Defs

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Matrix
variable {k R N B ι κ : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Norm N] [Neumann N] [Fintype ι] [Fintype κ] {S : Set Site}

theorem lies_linear [AddCommGroup B] [Module k B] [Module.Finite k B] {α : B →ₗ[k] R} (h : ∀ b, Lies S (α b)) : Lies S ⇑α := by
  refine (lies_pi.2 fun i => h (Module.finBasis k B i)).of fun g e => funext fun b => ?_
  rw [← (Module.finBasis k B).sum_repr b]
  simp only [Pi.smul_apply, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Algebra.smul_def, smul_mul', RamanujanBound.smul_algebraMap]; exact congrArg _ (congrFun e i)

theorem mrank_sandwich_le (A : Matrix ι κ N) (u v : N) : mrank (A.map (u * · * v)) ≤ mrank A := by
  classical
  rw [show A.map (u * · * v) = diagonal (fun _ : ι => u) * A * diagonal fun _ : κ => v by ext; simp]
  exact (mrank_mul_le_left ..).trans (mrank_mul_le_right ..)

theorem exists_copies {e : R} {n : ℕ} (i : e * e = e) (h : n * ‖e‖ = 1) :
    ∃ u v : Fin n → R, ∑ s, u s * v s = 1 ∧ (∀ s, u s * e = u s) ∧ ∀ s t, v s * u t = if s = t then e else 0 := by
  have : NeZero n := ⟨by rintro rfl; simp at h⟩
  obtain ⟨E, m, s, r⟩ := exists_matrix_units R (Fin n)
  have (s : Fin n) := exists_equivalent (e := E s s) (by simp [m]) i (by rw [r, Fintype.card_fin]; exact inv_eq_of_mul_eq_one_right h)
  choose u v uv vu l r _ r' using this
  refine ⟨u, v, by simpa only [uv], r, fun s t => ?_⟩
  split_ifs with c
  · rw [c, vu]
  · rw [← r', ← l t, mul_assoc, ← mul_assoc (E s s), m]; simp [c]

def Scaled (t : ℝ) (α β : B → R) : Prop := ∃ f u v : R, ‖f‖ = t ∧ f ⫫ β ∧ (∀ b, u * α b * v = f * β b) ∧ ∀ b, v * (f * β b) * u = α b

theorem exists_scaled [Ring B] [Algebra k B] [Module.Finite k B] (α : B →ₗ[k] R) (left : ∀ b, α 1 * α b = α b) (right : ∀ b, α b * α 1 = α b) (pos : 0 < ‖α 1‖) :
    ∃ β : B →ₗ[k] R, β 1 = 1 ∧ (∀ a b, ‖α 1‖ * ‖β (a * b) - β a * β b‖ ≤ ‖α (a * b) - α a * α b‖) ∧ Scaled ‖α 1‖ α β := by
  obtain ⟨S, c, lα⟩ := (lies_linear (α := α) fun _ => Nominal.lies _).exists_countable.imp fun _ => And.right
  have fresh {γ : Type} [MulAction Laurent.Sym γ] [Nominal γ] {S : Set Site} (c : S.Countable) (x : γ) : ∃ g : Laurent.Sym, Lies Sᶜ (g • x) :=
    ((Lies.of_fixed (S := Sᶜ) (x := (1 : R)) smul_one).exists_copy c (Nominal.lies x)).imp fun _ => And.right
  have space {S : Set Site} (c : S.Countable) {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : ∃ e : R, e * e = e ∧ ‖e‖ = t ∧ Lies Sᶜ e := by
    obtain ⟨e, i, r⟩ := exists_idempotent R a b
    obtain ⟨g, l⟩ := fresh c e
    exact ⟨_, by rw [← smul_mul', i], by rwa [rank_smul], l⟩
  have ap {x : R} (l : Lies Sᶜ x) (b) : α b ⫫ x := ⟨S, lα.apply b, l⟩
  obtain ⟨n, big⟩ := exists_nat_ge ‖α 1‖⁻¹
  replace big := (inv_le_iff_one_le_mul₀ pos).1 big
  obtain ⟨g, ig, rg, lg⟩ := space c (t := (n * ‖α 1‖)⁻¹) (by positivity) (inv_le_one_of_one_le₀ big)
  have one : n * (‖α 1‖ * ‖g‖) = 1 := by rw [rg, ← mul_assoc, mul_inv_cancel₀ (by positivity)]
  have mg (a b) : α a * g * (α b * g) = α a * α b * g := by rw [(ap lg b).commute.symm.mul_mul_mul_comm, ig]
  obtain ⟨u, v, uv, ue, vu⟩ := exists_copies (n := n) ((mg 1 1).trans (by rw [left])) (by rwa [(ap lg 1).rank_mul])
  let β : B →ₗ[k] R := ∑ s, LinearMap.mulRight k (v s) ∘ₗ LinearMap.mulLeft k (u s) ∘ₗ LinearMap.mulRight k g ∘ₗ α
  have eβ (b) : β b = ∑ s, u s * (α b * g) * v s := by simp [β]
  have βu (b s) : β b * u s = u s * (α b * g) := by
    simp only [eβ, Finset.sum_mul, mul_assoc _ (v _), vu, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc (u s), mg, right]
  clear_value β
  obtain ⟨T, t, lT⟩ := exists_lies (g, u, v)
  simp only [lies_prod] at lT
  obtain ⟨f, jf, rf, lf⟩ := space (c.union t) pos.le (rank_le_one _)
  have fS := lf.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  have fT {x : R} (l : Lies T x) : x ⫫ f := ⟨T, l, lf.mono (Set.compl_subset_compl.2 Set.subset_union_right)⟩
  obtain ⟨u', v', uv', ue', vu', lu⟩ : ∃ u v : Fin n → R, ∑ s, u s * v s = 1 ∧ (∀ s, u s * (g * f) = u s) ∧
      (∀ s t, v s * u t = if s = t then g * f else 0) ∧ Lies Sᶜ u := by
    obtain ⟨u, v, a, b, d⟩ := exists_copies (e := g * f) (n := n) (by rw [(fT lT.1).commute.symm.mul_mul_mul_comm, ig, jf])
      (by rwa [(fT lT.1).rank_mul, rf, mul_comm ‖g‖])
    obtain ⟨h, e, l⟩ := Lies.exists_copy (x := g * f) ((lying R Sᶜ).mul_mem lg fS) c (Nominal.lies u)
    refine ⟨h • u, h • v, ?_, fun s => ?_, fun s t => ?_, l⟩
    · simpa [Finset.smul_sum] using congr(h • $a)
    · rw [← e, Pi.smul_apply, ← smul_mul', b]
    · simp only [Pi.smul_apply, ← smul_mul', d, smul_ite, e, smul_zero]
  have fβ : f ⫫ ⇑β := Apart.symm ⟨S ∪ T, lies_linear fun b => eβ b ▸ (lying R _).sum_mem fun s _ => mul_mem (mul_mem
    ((lT.2.1.apply s).mono Set.subset_union_right) (mul_mem ((lα.apply b).mono Set.subset_union_left) (lT.1.mono Set.subset_union_right)))
      ((lT.2.2.apply s).mono Set.subset_union_right), lf⟩
  have fu (b s) : f * β b * u s = u s * (g * f * α b) := by
    rw [mul_assoc, βu, (fT (lT.2.1.apply s)).commute.symm.left_comm, (ap lg b).commute.eq, ← mul_assoc f, (fT lT.1).commute.eq]
  refine ⟨β, by simpa only [eβ, ue], fun a b => ?_, f, ∑ s, u s * v' s, ∑ s, u' s * v s, rf, fβ, fun b => ?_, fun b => ?_⟩
  · have : β (a * b) - β a * β b = ∑ s, u s * ((α (a * b) - α a * α b) * g) * v s := by
      rw [eβ b, eβ (a * b), Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [← mul_assoc (β a) _ (v _), ← mul_assoc (β a) (u _), βu, mul_assoc (u _) (α a * g), mg, sub_mul, mul_sub]
    have l := this ▸ (norm_sum_le ..).trans (Finset.sum_le_sum fun s _ => rank_mul_le_mid ..)
    rw [((ap lg _).sub ((ap lg a).mul (ap lg b))).rank_mul] at l
    refine (mul_le_mul_of_nonneg_left l pos.le).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linear_combination ‖α (a * b) - α a * α b‖ * one
  · calc _ = ∑ s, ∑ t, u t * (v' t * u' s * α b) * v s := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, (ap (lu.apply _) b).commute.left_comm]
      _ = ∑ s, f * β b * u s * v s := by simp [vu', fu]
      _ = _ := by simp only [mul_assoc (f * β b), ← Finset.mul_sum, uv, mul_one]
  · have : α 1 * g * (g * f * α b) = g * f * α b := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ g g, ig, mul_assoc _ g f, (ap ((lying R Sᶜ).mul_mem lg fS) 1).commute.eq, mul_assoc, left]
    calc _ = ∑ s, ∑ t, u' t * (v t * (f * β b * u s)) * v' s := by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ s, u' s * (g * f * α b) * v' s := by simp only [fu, ← mul_assoc (v _) (u _), vu]; simp [this]
      _ = _ := by simp only [← mul_assoc (u' _) (g * f), ue', ← (ap (lu.apply _) b).commute.eq, mul_assoc (α b), ← Finset.mul_sum, uv', mul_one]

end GaussianCohomology.State
