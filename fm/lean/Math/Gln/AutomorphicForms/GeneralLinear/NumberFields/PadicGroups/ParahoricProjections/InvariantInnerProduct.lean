import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.BraidRelations

open NumberField IsDedekindDomain RamanujanSelberg Matrix MeasureTheory
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.Steinberg.Braid
open GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriMatrixBounds Layer
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k} {H : Type} [Group H]

theorem parahoricProjection_eq_smul_sum (hm : 4 ≤ m) (i : Fin m) : ∃ x : Option (Res v) → AdicGeneralLinear v m, (∀ o, x o ∈ MinimalParahoricGroup v i) ∧ ∀ (H : Type) [Group H] (j : AdicGeneralLinear v m →* H) φ,
    eP v j i φ = (q v + 1 : ℂ)⁻¹ • ∑ o, fun g => φ (g * j (x o)) := by
  obtain ⟨a, l, R⟩ := ex_root (v := v) hm i
  exact ⟨fun o => Classical.epsilon (· ∈ rp a i l o • iwahoriSet₅ v m), fun o => (mul_mem_cancel_left (inv_mem (R.rp_mem_parahoric o))).1 (I_le hm i (eps_mem _)),
    fun H _ j φ => funext fun g => by rw [eP, R.sum, div_eq_inv_mul]; simp⟩
def E (hm : 4 ≤ m) (j : AdicGeneralLinear v m →* H) (i : Fin m) : Module.End ℂ (H → ℂ) where
  toFun := eP v j i
  map_add' φ ψ := by obtain ⟨x, -, h⟩ := parahoricProjection_eq_smul_sum (v := v) hm i; ext g; simp [h, Finset.sum_add_distrib, mul_add, -Fintype.sum_option]
  map_smul' c φ := by obtain ⟨x, -, h⟩ := parahoricProjection_eq_smul_sum (v := v) hm i; ext g; simp [h, Finset.mul_sum, mul_left_comm, -Fintype.sum_option]
theorem layer_eq₂ (hm : 4 ≤ m) (j : AdicGeneralLinear v m →* H) (t φ) : lay v j t φ = L (E hm j) t φ := L_apply (E hm j) t φ

theorem ex_lp {X : Type} [MeasurableSpace X] (μ : Measure X) : ∃ Θ : (X → ℂ) →ₗ[ℂ] Lp ℂ 2 μ, ∀ f, MemLp f 2 μ → Θ f =ᵐ[μ] f := by
  let U : Submodule ℂ (X → ℂ) := ⟨⟨⟨{f | MemLp f 2 μ}, MemLp.add⟩, MemLp.zero⟩, fun c _ h => MemLp.const_smul h c⟩
  obtain ⟨Θ, h⟩ := LinearMap.exists_extend (p := U) (V' := Lp ℂ 2 μ) ⟨⟨fun f => MemLp.toLp f.1 f.2, fun f g => MemLp.toLp_add f.2 g.2⟩, fun c f => MemLp.toLp_const_smul c f.2⟩
  exact ⟨Θ, fun f hf => (congr($h ⟨f, hf⟩) : Θ f = hf.toLp f) ▸ hf.coeFn_toLp⟩

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
structure Spc (j : AdicGeneralLinear v m →* H) (V : Submodule ℂ (H → ℂ)) (Θ : (H → ℂ) →ₗ[ℂ] F) : Prop where
  big : Even m ∧ 4 ≤ m ∧ 256 ≤ q v
  fix : ∀ f ∈ V, Fix v j (iwahoriSet₅ v m) f
  mem : ∀ f ∈ V, ∀ i, eP v j i f ∈ V
  inv : ∀ f ∈ V, ∀ g ∈ V, ∀ x, inner ℂ (Θ fun y => f (y * j x)) (Θ fun y => g (y * j x)) = inner ℂ (Θ f) (Θ g)

namespace Spc
variable {j : AdicGeneralLinear v m →* H} {V : Submodule ℂ (H → ℂ)} {Θ : (H → ℂ) →ₗ[ℂ] F} (S : Spc j V Θ)
include S
theorem half {f g} (hf : f ∈ V) (hg : g ∈ V) (i) : inner ℂ (Θ (eP v j i f)) (Θ (eP v j i g)) = inner ℂ (Θ (eP v j i f)) (Θ g) := by
  obtain ⟨x, hx, h⟩ := parahoricProjection_eq_smul_sum (v := v) S.big.2.1 i
  have this (o) : inner ℂ (Θ (eP v j i f)) (Θ fun y => g (y * j (x o))) = inner ℂ (Θ (eP v j i f)) (Θ g) := by
    rw [← S.inv _ (S.mem f hf i) g hg (x o), funext (parahoricMean_fixed_parahoric (S.fix f hf) _ (hx o))]
  have q1 := q1 (v := v)
  rw [h H j g, map_smul, map_sum, inner_smul_right, inner_sum]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_succ, Braid.card]; field_simp
theorem main {f} (hf : f ∈ V) (t : ℕ) : lay v j t f ∈ V ∧ ‖Θ (lay v j t f)‖ ≤ ‖Θ f‖ ∧ (∀ i, ‖Θ (eP v j i f)‖ ≤ ‖Θ f‖) ∧
    ((∀ i : Fin m, Odd i.val → eP v j i f = 0) → ∑ i, ‖Θ (eP v j i (lay v j t f))‖ ≤ q v ^ (-t / 4 : ℝ) * ∑ i, ‖Θ (eP v j i f)‖ ∧
      ∀ t' ≥ t, ‖Θ (lay v j t' f) - Θ (lay v j t f)‖ ≤ 2 * q v ^ (-t / 4 : ℝ) * ∑ i, ‖Θ (eP v j i f)‖) := by
  obtain ⟨he, hm, h256⟩ := S.big
  let _ := SeminormedAddCommGroup.induced V F (Θ ∘ₗ V.subtype)
  let _ : InnerProductSpace ℂ V := InnerProductSpace.induced (Θ ∘ₗ V.subtype)
  let e (i) : Module.End ℂ V := (E hm j i).restrict fun f hf => S.mem f hf i
  have hL (t) : lay v j t f = (L e t ⟨f, hf⟩).1 := (layer_eq₂ hm j t f).trans (L_map V.subtype (fun _ _ => rfl) t ⟨f, hf⟩).symm
  have hp (i) : (e i).IsSymmetric ∧ e i * e i = e i := ⟨fun x y => ((S.half x.2 y.2 i).symm.trans (by
    rw [← inner_conj_symm, S.half y.2 x.2 i, inner_conj_symm]; rfl)), LinearMap.ext fun x => Subtype.ext (idem hm (parahoricMean_fixed_parahoric (S.fix _ x.2)))⟩
  simp only [hL]
  refine ⟨Subtype.prop _, L_le hp t _, fun i => norm_projection_le₂ (hp i) ⟨f, hf⟩, fun ho => ?_⟩
  have q0 := q0 (v := v)
  have h4 : 4 ≤ q v ^ (1 / 4 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) q0.le (by norm_num)]; exact le_trans (by norm_num) h256
  obtain ⟨y, hy⟩ : ∃ y, y = q v ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have y4 : q v = y ^ 4 := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]; simp
  rw [← hy] at h4
  have e1 : 4 * (y ^ 2 / (q v + 1)) ≤ y⁻¹ := by
    rw [y4, ← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos (show 0 < y by linarith) 3]
  have e2 : (4 * (y ^ 2 / (q v + 1))) ^ t ≤ q v ^ (-t / 4 : ℝ) := (pow_le_pow_left₀ (by positivity) e1 t).trans_eq (by
    rw [hy, ← Real.rpow_neg q0.le, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]; congr 1; ring)
  have := Layer.main (ε := y ^ 2 / (q v + 1)) hp he hm (by positivity) (fun i c => by
    have := fun x : V => rel hm (S.fix _ x.2) i c
    split_ifs at this ⊢
    · refine fun x hx => Subtype.ext ((this x (congrArg Subtype.val hx)).trans ?_)
      rw [← Complex.coe_smul, ← Complex.ofReal_pow, div_pow, ← pow_mul, ← y4]; rfl
    · exact LinearMap.ext fun x => Subtype.ext (this x))
    (by have : y⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
        linarith) ⟨f, hf⟩ (fun i hi => Subtype.ext (ho i hi)) t
  refine ⟨this.1.trans (mul_le_mul_of_nonneg_right e2 (by positivity)), fun t' h => ?_⟩
  rw [← map_sub]
  exact (this.2 t' h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end Spc

end GeneralLinearForms.Steinberg.Braid
