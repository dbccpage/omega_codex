import Gln.GaussianModel.AllRanks.Descent.CountGap
import Gln.GaussianModel.MaassForms.Curve.Hom.Jets

noncomputable section
namespace Grand.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Maass.Line (Problem sol count excess MarksOn)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {T : Frame Ω G P} {E D : Divisor G P} {S X A : Ω.Sub Unit} {w : ℝ}

theorem rankExcess_le_unit_mul_mass (m : T ∈ v.frames) (a : v.dom T A) (o : On T.sitesᶜ X) (l : S ≤ v.Γ T A) (l' : S ≤ T.mark E X)
    (h : ∀ y, E y * rk (v.val y A ⊓ X) ≤ D y) : exc S (T.K E) ≤ T.unit * D.mass := by
  have t : Tendsto (fun ε : ℝ => T.unit * (D.mass + 2 * ε * E.mass)) (𝓝[>] 0) (𝓝 (T.unit * D.mass)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  obtain ⟨n, α, x, thin, e⟩ := E.exists_cells ((v.jets_Γ_val_sub a.1 p).and (thin_support (v.dist_val_smul a.1 p)))
  have key (s : Finset (Fin n)) : exc S (T.K (∑ i ∈ s, (α i).about (x i))) ≤ T.unit * ∑ i ∈ s, (rk (v.val (x i) A ⊓ X) + ε) * (α i).mass := by
    induction s using Finset.induction with
    | empty => simpa using (excess_eq_zero₂.2 (l.trans (v.Γ_le T A))).le
    | insert i s n ih =>
      have le : ∑ i ∈ insert i s, (α i).about (x i) ≤ E := e ▸ sum_le_sum_of_subset (subset_univ _)
      rw [sum_insert n, add_comm] at le ⊢
      generalize ∑ i ∈ s, (α i).about (x i) = B at *
      have y := (v.val (x i)).on a.1 a.2
      have h₁ := (thin i).1.1 T m a.2 B (x i)
      have h₂ : S ⊓ T.K B ≤ (T.sub B).mark ((α i).about (x i)) X := by
        rw [mark_unit] at l' ⊢
        exact inf_le_inf (l'.trans (inf_le_of_left_le (sup_le_sup_right (T.K_anti le) _))) (by simp)
      have h₃ := (T.sub B).jets_triangle ((On _).inf y o) (Class.bot _) ((α i).about (x i)) (S ⊓ T.K B)
      have h₄ : (T.sub B).jets ((α i).about (x i)) (S ⊓ T.K B) (v.val (x i) A ⊓ X) ≤ ε * (α i).mass := by
        refine le_trans (div_le_div_of_nonneg_right ?_ T.unit_pos.le) h₁
        rw [(T.sub B).mark_inf y o]
        refine (excess_inf_le₂ ..).trans ?_
        rw [excess_eq_zero₂.2 h₂, add_zero, pow_unit]; gcongr
      have h₅ := (div_le_iff₀' T.unit_pos).1 (h₃.trans (add_le_add h₄ le_rfl))
      have h₆ := excess_triangle₄ S (S ⊓ T.K B) (T.K (B + (α i).about (x i)))
      rw [excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at h₆
      simp only [Frame.mark, pow_unit, bot_inf_eq, sup_bot_eq, Frame.sub_K, excess_bot₂, Divisor.mass_about] at h₅
      rw [sum_insert n]; linarith
  refine (e ▸ key univ).trans (mul_le_mul_of_nonneg_left ?_ T.unit_pos.le)
  have nonneg i : max (rk (v.val (x i) A ⊓ X) + ε) 0 = rk (v.val (x i) A ⊓ X) + ε := max_eq_left (add_nonneg (rk_nonneg _) p.le)
  have : ∑ i, (rk (v.val (x i) A ⊓ X) + ε) • (α i).about (x i) ≤ D + (2 * ε) • E := Divisor.le_def.2 fun y => by
    refine le_trans (b := E y * (rk (v.val y A ⊓ X) + 2 * ε)) ?_ (by simp [p.le]; linarith [h y])
    rw [← e, Divisor.sum_apply, Divisor.sum_apply, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Divisor.smul_apply, nonneg, mul_comm]
    obtain z | z := (((α i).about (x i)).nonneg y).eq_or_lt
    · simp [← z]
    obtain ⟨u, q, rfl⟩ := Divisor.about_pos.1 z
    have := (abs_rk_sub_le ..).trans ((dist_inf_inf _ X _ X).trans (add_le_add ((thin i).1.2 (subset_tsupport _ q.ne') (x i)) (dist_self X).le))
    exact mul_le_mul_of_nonneg_left (by linarith [abs_le.1 this]) z.le
  simpa [nonneg, p.le] using Divisor.mass_mono this

abbrev periodic (γ : G) (β : Divisor G P) (s : Finset ℕ) (X : ℕ → Ω.Sub Unit) : Problem Ω G P := .range fun i : s => (γ ^ i.1 • β, X i)

theorem count_le_of_tr {γ : G} {β : Divisor G P} {s : Finset ℕ} {X : ℕ → Ω.Sub Unit} {ρ δ : ℝ} (k : v.IsMarking (periodic γ β s X)) (r : v.Div β)
    (d : (s : Set ℕ).PairwiseDisjoint fun i => γ ^ i • β) (pρ : 0 ≤ ρ) (pδ : 0 ≤ δ) (bal : ∀ Y, v.const Y → ∑ i ∈ s, rk (Y ⊓ X i) ≤ ρ * rk Y + δ)
    (l : w ≤ (#s - ρ) * β.mass) (e : v.tr γ (v.markedStep (periodic γ β s X) ⊤ w) = v.markedStep (periodic γ β s X) ⊤ w) :
    count C (periodic γ β s X) w ≤ δ * β.mass := by
  obtain ⟨T, m, width, o⟩ := exists_frame_off k (#s * β.mass)
  have a := dom_step k o w
  have h := v.rk_Γ_marks k m o a
  rw [h0m_step k (by nlinarith [β.mass_nonneg]), width] at h
  generalize v.markedStep (periodic γ β s X) ⊤ w = A at *
  have inv (i : ℕ) y : v.val (γ ^ i • y) A = v.val y A := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_smul, ← v.val_tr γ _ a.1, e, ih]
  let D i : Divisor G P := ⟨fun y => β y * rk (v.val y A ⊓ X i), fun y => mul_nonneg (β.nonneg y) (rk_nonneg _),
    fun y => (β.continuous_orbit y).mul (continuous_rk.comp ((v.continuous_val a.1 y).inf continuous_const)), β.eventually_zero.mono (by simp +contextual)⟩
  have h₁ := Morphisms.excess_inf_finsetInf_le (S := v.Γ T A ⊓ T.marks (periodic γ β s X)) (Y := T.K 0) (inf_le_of_left_le (by simpa using v.Γ_le T A)) s
    fun i => T.K (γ ^ i • β)
  rw [← T.K_sum d, T.K_eq_bot.2 (by simp [width]), excess_bot₂, h] at h₁
  have h₂ := h₁.trans (sum_le_sum fun i n => rankExcess_le_unit_mul_mass (D := γ ^ i • D i) m a (o _ ⟨⟨i, n⟩, rfl⟩) inf_le_left (inf_le_of_right_le (by
    rw [marks_eq, mark_unit]; exact le_inf (Line.sol_le_mark (m := (_, _)) ⟨⟨i, n⟩, rfl⟩) Line.sol_le)) fun y => by
    simp [D, ← inv i ((γ ^ i)⁻¹ • y)])
  have z : 0 ≤ ρ * rk A + δ := add_nonneg (mul_nonneg pρ (rk_nonneg _)) pδ
  have h₃ : (∑ i ∈ s, D i).mass ≤ ((ρ * rk A + δ) • β).mass := Divisor.mass_mono (Divisor.le_def.2 fun y => by
    by_cases n : β y = 0
    · simp [D, n]
    simp only [Divisor.sum_apply, D, Divisor.coe_mk, ← mul_sum, Divisor.smul_apply, max_eq_left z]
    rw [mul_comm, ← (v.val y).rk_eq a.1]
    exact mul_le_mul_of_nonneg_right (bal _ (v.const_val (r y n) a.1)) (β.nonneg y))
  simp only [Divisor.mass_sum, Divisor.mass_smul, max_eq_left z, Divisor.mass_translate, ← mul_sum, mul_le_mul_iff_right₀ T.unit_pos] at h₂ h₃
  nlinarith [rk_nonneg A]

end Grand.Descent
