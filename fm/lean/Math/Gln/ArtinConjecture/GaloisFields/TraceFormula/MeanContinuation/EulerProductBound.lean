import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_l6h
open ArtinGalois.AW ArtinGalois.AW.Places

theorem prod_sub_one_le {ι : Type} (s : Finset ι) (x : ι → ℂ) :
    ‖∏ i ∈ s, (1 + x i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖x i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    set P := ∏ i ∈ s, (1 + x i)
    set Q := ∏ i ∈ s, (1 + ‖x i‖)
    have hP : ‖P‖ ≤ Q := by
      have : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := by
        calc ‖P‖ = ‖(P - 1) + 1‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      simp at this; linarith
    have e : (1 + x a) * P - 1 = (P - 1) + x a * P := by ring
    rw [e]
    calc ‖(P - 1) + x a * P‖ ≤ ‖P - 1‖ + ‖x a‖ * ‖P‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (Q - 1) + ‖x a‖ * Q := by gcongr
      _ = (1 + ‖x a‖) * Q - 1 := by ring

theorem prod_le_exp {ι : Type} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∏ i ∈ s, (1 + c i) ≤ Real.exp (∑ i ∈ s, c i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _; linarith [hc i]
  · intro i _; have := Real.add_one_le_exp (c i); linarith

theorem tprod_sub_one_le {ι : Type} (h : ι → ℂ) (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : Summable c)
    (hh : ∀ i, ‖h i - 1‖ ≤ c i) : ‖(∏' i, h i) - 1‖ ≤ Real.exp (∑' i, c i) - 1 := by
  have hpos : 0 ≤ Real.exp (∑' i, c i) - 1 := by
    have h0 : (0 : ℝ) ≤ ∑' i, c i := tsum_nonneg hc0
    have := Real.add_one_le_exp (∑' i, c i); linarith
  by_cases hm : Multipliable h
  · have ht := hm.hasProd
    have hfin : ∀ s : Finset ι, ‖(∏ i ∈ s, h i) - 1‖ ≤ Real.exp (∑' i, c i) - 1 := by
      intro s
      have e : ∏ i ∈ s, h i = ∏ i ∈ s, (1 + (h i - 1)) := by
        refine Finset.prod_congr rfl fun i _ => by ring
      rw [e]
      refine (prod_sub_one_le s _).trans ?_
      have h1 : ∏ i ∈ s, (1 + ‖h i - 1‖) ≤ ∏ i ∈ s, (1 + c i) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by linarith [hh i])
      have h2 := prod_le_exp s c hc0
      have h3 : Real.exp (∑ i ∈ s, c i) ≤ Real.exp (∑' i, c i) :=
        Real.exp_le_exp.mpr (hc.sum_le_tsum s (fun i _ => hc0 i))
      linarith
    have ht' : Tendsto (fun s : Finset ι => ∏ i ∈ s, h i) atTop (𝓝 (∏' i, h i)) := ht
    have hl : Tendsto (fun s : Finset ι => ‖(∏ i ∈ s, h i) - 1‖) atTop (𝓝 ‖(∏' i, h i) - 1‖) :=
      (ht'.sub tendsto_const_nhds).norm
    exact le_of_tendsto hl (Eventually.of_forall hfin)
  · rw [tprod_eq_one_of_not_multipliable hm]; simpa using hpos

theorem summable_q (B : Places) (hAx : B.HasBoundedNormMultiplicity) (x : ℝ) (hx : 1 < x) :
    Summable fun v : B.V => ((B.q v : ℕ) : ℝ) ^ (-x) := by
  classical
  obtain ⟨h2, M, hM⟩ := hAx
  have hsn : Summable fun b : ℕ => ((b : ℕ) : ℝ) ^ (-x) := Real.summable_nat_rpow.mpr (by linarith)
  refine summable_of_sum_le (c := M * ∑' b : ℕ, ((b : ℕ) : ℝ) ^ (-x)) (fun v => by positivity) fun s => ?_
  rw [Finset.sum_comp (fun b : ℕ => ((b : ℕ) : ℝ) ^ (-x)) (fun v => B.q v)]
  have hcard : ∀ b : ℕ, ((s.filter fun v => B.q v = b).card : ℝ) ≤ M := by
    intro b
    let p0 : B.V → B.P := fun v => ⟨(v, false, 1), by simp⟩
    have hinj : Function.Injective p0 := by
      intro v w hvw; simpa [p0] using congrArg (fun p : B.P => p.1.1) hvw
    have hsub : (((s.filter fun v => B.q v = b).image p0 : Finset B.P) : Set B.P) ⊆ {p : B.P | nm p = b} := by
      intro p hp
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨v, ⟨_, hv⟩, rfl⟩ := hp
      show B.q v ^ ((1 : ℕ+) : ℕ) = b
      simpa using hv
    have := Set.ncard_le_ncard hsub (hM b).1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj] at this
    exact_mod_cast this.trans (hM b).2
  calc ∑ b ∈ s.image (fun v => B.q v), (s.filter fun v => B.q v = b).card • ((b : ℕ) : ℝ) ^ (-x)
      ≤ ∑ b ∈ s.image (fun v => B.q v), (M : ℝ) * ((b : ℕ) : ℝ) ^ (-x) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hcard b) (by positivity)
    _ = M * ∑ b ∈ s.image (fun v => B.q v), ((b : ℕ) : ℝ) ^ (-x) := by rw [Finset.mul_sum]
    _ ≤ M * ∑' b : ℕ, ((b : ℕ) : ℝ) ^ (-x) := by
        gcongr; exact hsn.sum_le_tsum _ (fun b _ => by positivity)
end ArtinGaloisProofs.a12_l6h
