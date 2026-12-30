import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Defs
import Gln.GaussianModel.AllRanks.Variety.StructureModule
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

namespace FormsAsCovers.Hall

open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety

variable {K R E V ι : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {j : K →ₒ R} {S : Set GaussianFoundations.Site}
  {deg : V → Val E → ℝ} {D : Val E → ℝ} {u v w : V} {s t : X.Lim} {δ ε η : ℝ}

theorem cst_mem (D : Val E → ℝ) (a : K) : cst X a ∈ X.𝒜 (D - D) := by
  rw [sub_self]; exact Set.mem_of_eq_of_mem (emb_mk (F := X.F) fun _ => a).symm (X.const_mem _)

theorem one_mem_sections (D : Val E → ℝ) : 1 ∈ X.𝒜 (D - D) := map_one (cst X) ▸ cst_mem D 1

theorem mul_cst_mem (m : s ∈ X.𝒜 D) (a : K) : s * cst X a ∈ X.𝒜 D := by simpa using X.mul_mem m (cst_mem 0 a)

theorem Pad.norm_of_dvd {x y : R} (h : x ∣ y) : ‖y‖ ≤ ‖x‖ := h.elim fun _ e => e ▸ rank_mul_le_left ..

namespace SecMod

variable (M : SecMod X j S deg) {M' : SecMod X j S deg}

theorem one_act (m : s ∈ X.𝒜 (deg w - deg v)) : M.one w * M.act v w s = M.act v w s := by rw [one, M.act_mul (one_mem_sections _) m, one_mul]

theorem act_one (m : s ∈ X.𝒜 (deg w - deg v)) : M.act v w s * M.one v = M.act v w s := by rw [one, M.act_mul m (one_mem_sections _), mul_one]

theorem one_one (v) : M.one v * M.one v = M.one v := M.one_act (one_mem_sections _)

theorem lies_one (v) : Lies S (M.one v) := (M.lies (T := ∅) (one_mem_sections _) (.of_fixed smul_one)).mono (by simp)

theorem act_sub (m : s ∈ X.𝒜 (deg w - deg v)) (n : t ∈ X.𝒜 (deg w - deg v)) : M.act v w (s - t) = M.act v w s - M.act v w t := by
  rw [eq_sub_iff_add_eq, ← M.act_add (sub_mem m n) n, sub_add_cancel]

theorem act_sum {α : ι → X.Lim} (m : ∀ i, α i ∈ X.𝒜 (deg w - deg v)) (x : ι → K) (I : Finset ι) :
    M.act v w (∑ i ∈ I, α i * cst X (x i)) = ∑ i ∈ I, M.act v w (α i) * ev (j (x i)) := by
  induction I using Finset.cons_induction with
  | empty => simpa using M.act_sub (v := v) (w := w) (zero_mem _) (zero_mem _)
  | cons i I _ h => rw [Finset.sum_cons, Finset.sum_cons, M.act_add (mul_cst_mem (m i) _) (sum_mem fun i _ => mul_cst_mem (m i) _), h,
      ← M.act_mul (m i) (cst_mem _ _), act_cst, ← mul_assoc, ← one, M.act_one (m i)]

variable {M}

theorem SmallJointImageWith.mono (h : M.SmallJointImageWith v w δ ε) (l : η ≤ δ) : M.SmallJointImageWith v w η ε := fun _ _ f y m k => h f y m (k.trans l)

theorem Generates.mono (h : M.Generates v w δ ε) (l : η ≤ δ) : M.Generates v w η ε := fun σ m k => h σ m (by linarith)

theorem SmallJointImageWith.acts (h : M.SmallJointImageWith u w δ ε) (m : s ∈ X.𝒜 (deg w - deg v)) : M.Acts u v w s (M.act v w s) δ ε := fun _ _ α β y a b l d => by
  have k i : s * α i ∈ X.𝒜 (deg w - deg u) := by simpa using X.mul_mem m (a i)
  simpa only [M.act_sub (k _) (b _), M.act_mul m (a _)] using h _ y (fun i => sub_mem (k i) (b i)) l d

theorem SmallJointImageWith.acts_ratio {w' σ β₀} {A : R} (h : M.SmallJointImageWith u w' (δ + ‖β₀ - σ * s‖) ε) (mσ : σ ∈ X.𝒜 (deg w' - deg w)) (mβ : β₀ ∈ X.𝒜 (deg w' - deg v))
    (into : M.one w * A = A) : M.Acts u v w s A δ (ε + ‖M.act w w' σ * A - M.act v w' β₀‖ + (‖M.one w‖ - ‖M.act w w' σ‖)) := by
  intro _ _ α β y a b l d
  have ma i : β₀ * α i ∈ X.𝒜 (deg w' - deg u) := by simpa using X.mul_mem mβ (a i)
  have mb i : σ * β i ∈ X.𝒜 (deg w' - deg u) := by simpa using X.mul_mem mσ (b i)
  obtain ⟨y', y₁, y₂, l'⟩ := exists_gcd (σ * y) (β₀ - σ * s)
  obtain ⟨z, small, dvd⟩ := h _ y' (fun i => sub_mem (ma i) (mb i)) (by grw [l', rank_mul_le_right σ y, l]) fun i => by
    convert dvd_add ((Dvd.intro _ y₁).trans (mul_dvd_mul_left σ (d i))) ((Dvd.intro _ y₂).mul_right (α i)) using 1; noncomm_ring
  obtain ⟨g, e⟩ := OpField.regular (M.act w w' σ)
  obtain ⟨x, all, l⟩ := exists_dvd_all .univ
    ![M.one w * g * z, M.one w * g * (M.act w w' σ * A - M.act v w' β₀), (1 - M.one w * g * M.act w w' σ) * M.one w]
  have q : M.act w w' σ * (M.one w * g) * M.act w w' σ = M.act w w' σ := by rw [← mul_assoc, M.act_one mσ, e]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at l
  rw [rank_one_sub_mul (by rw [mul_assoc (_ * g), ← mul_assoc (M.act ..), q]) (mul_assoc ..).symm, rank_quasi_mul q] at l
  refine ⟨x, by grw [l, rank_mul_le_right _ z, rank_mul_le_right (_ * g), small], fun i => ?_⟩
  convert dvd_add (dvd_add ((all 0 (by simp)).trans (mul_dvd_mul_left _ (dvd i))) ((all 1 (by simp)).mul_right (M.act u v (α i))))
    ((all 2 (by simp)).mul_right (A * M.act u v (α i) - M.act u w (β i))) using 1
  simp only [Matrix.cons_val]
  rw [M.act_sub (ma i) (mb i), ← M.act_mul mβ (a i), ← M.act_mul mσ (b i), mul_assoc (1 - _), mul_sub (M.one w), ← mul_assoc _ A, into, M.one_act (b i)]
  noncomm_ring

theorem ThickAt.generates (h : M.ThickAt v) (calm : M.HasSmallImages) (pos : 0 < ε) : ∃ u, ∃ t > (0 : ℝ), t • X.H ≤ deg v - deg u ∧ ∃ δ > 0, M.Generates u v δ ε := by
  obtain ⟨u, t, t0, le, h⟩ := h _ (half_pos pos)
  obtain ⟨δ, δ0, calm⟩ := calm u v _ (half_pos pos)
  refine ⟨u, t, t0, le, δ, δ0, fun σ m l => ?_⟩
  obtain ⟨c, small, unit⟩ := exists_isUnit_add (UltraPower K late) σ
  have k : emb _ X.Lim c ∈ X.𝒜 (deg v - deg u) := X.𝒜_mono (fun G => (mul_nonneg t0.le (X.H_nonneg G)).trans (le G)) (X.const_mem c)
  obtain ⟨z, small, d⟩ := calm (fun _ : Unit => _) (emb _ X.Lim c) (fun _ => k) (by rw [OpHom.rank_map]; linarith) fun _ => dvd_rfl
  grw [h _ (add_mem m k) unit, M.act_add m k, norm_add_le, Pad.norm_of_dvd (d ())]; linarith

end SecMod

end FormsAsCovers.Hall
