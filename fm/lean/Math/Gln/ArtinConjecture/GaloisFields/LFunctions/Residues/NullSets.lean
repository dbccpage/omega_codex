import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.StepStatement
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit

theorem res_lim {h R g : ℂ → ℂ} {s0 d : ℂ} (hh : HasDerivAt h d s0) (h0 : h s0 = 0) (hd : d ≠ 0)
    (hR : ContinuousAt R s0) (hg : ∀ᶠ s in 𝓝 s0, g s = R s * (h s)⁻¹) :
    limUnder (𝓝[≠] s0) (fun s => (s - s0) * g s) = R s0 * d⁻¹ := by
  apply Filter.Tendsto.limUnder_eq
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hh).inv₀ hd
  have h2 := (hR.tendsto.mono_left nhdsWithin_le_nhds).mul h1
  refine h2.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hg] with s hs
  rw [hs, slope_def_field, h0, sub_zero]
  rw [inv_div]
  ring

def PP {m : ℕ} (F : Finset (Fin m)) (g : Fin m → Fin m → ℂ) : ℂ :=
  ∏ a ∈ F, ∏ b ∈ F, if a < b then g a b else 1

theorem PP_eq_PP_erase_mul_prod {m : ℕ} (F : Finset (Fin m)) (g : Fin m → Fin m → ℂ) (x : Fin m) (hx : x ∈ F)
    (hg : ∀ a ∈ F, g a x = g x a) :
    PP F g = PP (F.erase x) g * ∏ a ∈ F.erase x, g a x := by
  unfold PP
  rw [← Finset.mul_prod_erase F _ hx]
  have e1 : ∀ a ∈ F, (∏ b ∈ F, if a < b then g a b else 1) =
      (if a < x then g a x else 1) * ∏ b ∈ F.erase x, if a < b then g a b else 1 := fun a _ =>
    (Finset.mul_prod_erase F (fun b => if a < b then g a b else 1) hx).symm
  rw [e1 x hx, Finset.prod_congr rfl fun a ha => e1 a (Finset.mem_of_mem_erase ha)]
  rw [Finset.prod_mul_distrib]
  simp only [lt_irrefl, if_false, one_mul]
  have e2 : (∏ b ∈ F.erase x, if x < b then g x b else 1) * (∏ a ∈ F.erase x, if a < x then g a x else 1) =
      ∏ a ∈ F.erase x, g a x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne := Finset.ne_of_mem_erase ha
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt, hg a (Finset.mem_of_mem_erase ha)]
  calc (∏ b ∈ F.erase x, if x < b then g x b else 1) *
        ((∏ a ∈ F.erase x, if a < x then g a x else 1) * ∏ a ∈ F.erase x, ∏ b ∈ F.erase x, if a < b then g a b else 1)
      = ((∏ b ∈ F.erase x, if x < b then g x b else 1) * (∏ a ∈ F.erase x, if a < x then g a x else 1)) *
          ∏ a ∈ F.erase x, ∏ b ∈ F.erase x, if a < b then g a b else 1 := by ring
    _ = _ := by rw [e2]; ring

theorem pairProduct_congr₂ {m : ℕ} (F : Finset (Fin m)) (g g' : Fin m → Fin m → ℂ) (h : ∀ a ∈ F, ∀ b ∈ F, g a b = g' a b) :
    PP F g = PP F g' := by
  unfold PP
  exact Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun b hb => by rw [h a ha b hb]

theorem level_null {ι : Type} [Fintype ι] [DecidableEq ι] (c a0 : ι) (hc : c ≠ a0) (q : ℝ) :
    volume {t : ι → ℝ | t c - t a0 = q} = 0 := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c - LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a0
  have hL : ∀ t, L t = t c - t a0 := fun t => rfl
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : Pi.single c (1 : ℝ) ∈ LinearMap.ker L := by rw [h]; trivial
    rw [LinearMap.mem_ker, hL] at this
    simp [Pi.single_apply, hc.symm] at this
  have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℝ)) (LinearMap.ker L) hk
  let v : ι → ℝ := Pi.single c q
  have hv : L v = q := by rw [hL]; simp [v, Pi.single_apply, hc.symm]
  have hpre : (fun t => t + v) ⁻¹' {t : ι → ℝ | t c - t a0 = q} = (LinearMap.ker L : Set (ι → ℝ)) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_ker]
    rw [← hL, map_add, hv]
    constructor <;> intro h <;> linarith
  rw [← measure_preimage_add_right volume v, hpre, h0]

theorem gen_null {ι : Type} [Fintype ι] [DecidableEq ι] (a0 : ι) (Q : Finset ℝ) :
    volume {t : ι → ℝ | ∃ c, c ≠ a0 ∧ t c - t a0 ∈ Q} = 0 := by
  have : {t : ι → ℝ | ∃ c, c ≠ a0 ∧ t c - t a0 ∈ Q} ⊆
      ⋃ c ∈ (Finset.univ.erase a0 : Finset ι), ⋃ q ∈ Q, {t : ι → ℝ | t c - t a0 = q} := by
    rintro t ⟨c, hc, hq⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨c, Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩, _, hq, rfl⟩
  refine measure_mono_null this ?_
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun c hc => ?_
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun q _ => ?_
  exact level_null c a0 (Finset.ne_of_mem_erase hc) q

end ArtinGaloisProofs.ContourResidueLimit
