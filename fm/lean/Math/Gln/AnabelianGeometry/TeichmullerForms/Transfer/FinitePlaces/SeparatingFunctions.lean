import Gln.AnabelianGeometry.TeichmullerForms.Transfer.DivisionStatement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Norms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open Filter Topology
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {v : AbsoluteValue Qbar ℝ} {K : IntermediateField Qbar F}
  {u : Set F} {z : Point F} {S : Set (Point F)} {c : ℝ}

theorem abs_sum_le (hv : IsNonarchimedean v) {ι : Type*} {s : Finset ι} {f : ι → Qbar} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c :=
  Finset.sum_induction f (v · ≤ c) (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simpa) h

theorem abs_sub_le (hv : IsNonarchimedean v) {a b : Qbar} (ha : v a ≤ c) (hb : v b ≤ c) : v (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact (hv _ _).trans (max_le ha (by simpa))

theorem finite_pow {M : Type*} [Monoid M] {u : Set M} (hu : u.Finite) (j : ℕ) : (u ^ j).Finite := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact ih.mul hu

theorem pow_subset {B : Subalgebra Qbar F} (h : u ⊆ B) (j : ℕ) : u ^ j ⊆ B := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact Set.mul_subset_iff.2 fun a ha b hb => B.mul_mem (ih ha) (h hb)

theorem domain_pow {p : ℕ} [Fact p.Prime] (A : PeriodMap p F) (h : 1 ∈ u) {j : ℕ} (hj : j ≠ 0) :
    A.domain (u ^ j) = A.domain u :=
  Set.ext fun z => ⟨(Set.subset_pow h hj).trans, fun hz => pow_subset (B := z.localRing A.isLinearSystem) hz j⟩

theorem dominated_pow_trans {t t' : Set F} {R : ℝ} (h : ∀ s ∈ t, Dominated v t' R s) {j : ℕ} {f : F}
    (hf : Dominated v (t ^ j) c f) : Dominated v (t' ^ j) (c * R ^ j) f := by
  refine hf.trans ?_
  clear hf
  induction j with
  | zero => exact fun s hs => by simpa using Dominated.of_mem (v := v) hs
  | succ j ih =>
    simp only [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).mul (h b hb)

theorem separates_mono {c' : ℝ} (h : Separates v u c K z S) (hc : c ≤ c') : Separates v u c' K z S :=
  h.imp fun _ h => ⟨h.1, h.2.1.mono hc, h.2.2⟩

theorem separates_absorb (hu : u.Finite) (h₁ : 1 ∈ u) (hK : u ⊆ K) (hS : ∀ z' ∈ S, u ⊆ z'.ring) {j k : ℕ}
    (h : ∀ R, (∀ ρ ∈ u, v (z ρ) ≤ R) → Separates v (u ^ j) (c * R ^ k) K z S) :
    Separates v (u ^ (j + k)) c K z S := by
  obtain ⟨ρ, hρ, hmax⟩ := Set.exists_max_image u (fun ρ => v (z ρ)) hu ⟨1, h₁⟩
  have hpos : 0 < v (z ρ) := lt_of_lt_of_le (by simp) (hmax 1 h₁)
  have hne : z ρ ≠ 0 := v.pos_iff.1 hpos
  obtain ⟨f, hf, hd, hz, h₀⟩ := h _ hmax
  refine ⟨f * ((z ρ)⁻¹ • ρ) ^ k, mul_mem hf (pow_mem (K.smul_mem (hK hρ)) _), ?_, ?_, fun z' hz' => ?_⟩
  · rw [pow_add]
    refine (hd.mul (((Dominated.of_mem hρ).smul (z ρ)⁻¹).pow k)).mono (le_of_eq ?_)
    rw [map_inv₀, mul_one, inv_pow, mul_inv_cancel_right₀ (by positivity)]
  · rw [z.value_mul (z.mem_of_value_ne_zero (by simp [hz]))
      (pow_mem (z.smul_mem _ (z.mem_of_value_ne_zero hne)) _)]
    simp [hz, hne]
  · rw [z'.value_mul (hd.mem_ring (pow_subset (B := z'.subalgebra) (hS z' hz') j))
      (pow_mem (z'.smul_mem _ (hS z' hz' hρ)) _), h₀ z' hz', zero_mul]

theorem separates_of_small (hv : IsNonarchimedean v) (hu : u.Finite) (hc : 0 < c) (hfin : S.Finite)
    (hz : u ⊆ z.ring) (hS : ∀ z' ∈ S, u ⊆ z'.ring)
    (h : ∀ ε > 0, ∃ f ∈ K, Dominated v u c f ∧ z f = 1 ∧ ∀ z' ∈ S, v (z' f) ≤ ε) :
    Separates v u c K z S := by
  classical
  have := hfin.fintype
  have hne : u.Nonempty := by obtain ⟨f, -, hf, -⟩ := h 1 one_pos; exact hf.nonempty
  have hdom (f : sections K u) : ∃ M, Dominated v u M f.1 := by
    obtain ⟨n, -, hn⟩ := exists_dominated hu hne f.2
    exact ⟨_, (hn v).1 hv⟩
  choose M hM using hdom
  let E : sections K u →ₗ[Qbar] S → Qbar :=
    { toFun := fun f z' => z'.1 f
      map_add' := fun f g => funext fun z' =>
        z'.1.value_add ((hM f).mem_ring (hS _ z'.2)) ((hM g).mem_ring (hS _ z'.2))
      map_smul' := fun a f => funext fun z' => z'.1.value_smul a f }
  obtain ⟨σ₀, hσ₀⟩ := E.rangeRestrict.exists_rightInverse_of_surjective E.range_rangeRestrict
  obtain ⟨σ, hσ⟩ := σ₀.exists_extend
  have hE (f) : E (σ (E f)) = E f := by
    have := congrArg Subtype.val (DFunLike.congr_fun hσ₀ (E.rangeRestrict f))
    rwa [← hσ] at this
  let g (i : S) := σ fun j => if i = j then 1 else 0
  have hsmall (a b : ℝ) (hb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * a ≤ b :=
    (((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).mono_left nhdsWithin_le_nhds).eventually_le_const hb
  obtain ⟨ε, hε, hεg⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
    (hsmall (M (g i)) c hc).and (hsmall (v (z (g i))) 2⁻¹ (by norm_num)))).exists
  obtain ⟨f, hf, hd, hzf, hfε⟩ := h ε hε
  let f₁ := σ (E ⟨f, hd.mem_sections hf⟩)
  have e : f₁.1 = ∑ i : S, i.1 f • (g i).1 := by
    simp only [f₁, σ.pi_apply_eq_sum_univ (E _), Submodule.coe_sum, Submodule.coe_smul]
    rfl
  have hd₁ : Dominated v u c f₁.1 := e ▸ Dominated.sum_of_isNonarchimedean hv hne hc.le _ fun i _ =>
    ((hM (g i)).smul _).mono ((mul_le_mul_of_nonneg_right (hfε _ i.2) (hM _).nonneg).trans (hεg i).1)
  have hz₁ : v (z f₁) ≤ 2⁻¹ := by
    rw [e, z.value_sum _ fun i _ => z.smul_mem _ ((hM _).mem_ring hz)]
    refine abs_sum_le hv (by norm_num) fun i _ => ?_
    rw [z.value_smul, map_mul]
    exact (mul_le_mul_of_nonneg_right (hfε _ i.2) (v.nonneg _)).trans (hεg i).2
  have hone : 1 ≤ v (z (f - f₁)) := by
    have := hv (z f - z f₁) (z f₁)
    rw [sub_add_cancel, ← z.value_sub (hd.mem_ring hz) (hd₁.mem_ring hz), hzf, map_one] at this
    exact (le_max_iff.1 this).resolve_right (by linarith)
  refine ⟨(z (f - f₁))⁻¹ • (f - f₁), K.smul_mem (sub_mem hf (mem_of_mem_sections f₁.2)), ?_, ?_, fun z' hz' => ?_⟩
  · refine ((sub_eq_add_neg f f₁ ▸ hd.add_of_isNonarchimedean hv hd₁.neg).smul _).mono ?_
    rw [map_inv₀]
    exact mul_le_of_le_one_left hc.le (inv_le_one_of_one_le₀ hone)
  · rw [z.value_smul, inv_mul_cancel₀ (v.pos_iff.1 (one_pos.trans_le hone))]
  · rw [z'.value_smul, z'.value_sub (hd.mem_ring (hS _ hz')) (hd₁.mem_ring (hS _ hz')),
      show z' f₁ = z' f from congrFun (hE _) ⟨z', hz'⟩, sub_self, mul_zero]

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
