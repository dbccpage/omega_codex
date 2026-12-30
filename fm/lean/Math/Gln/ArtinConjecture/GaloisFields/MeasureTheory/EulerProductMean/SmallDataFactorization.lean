import Gln.ArtinConjecture.GaloisFields.MeasureTheory.EulerProductMean.LargePlacesProduct
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Topology ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l6
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AutomorphicHeckeAnalysis.L6

section fin
variable {B : Base} (W : TowerWithFamilies B)

lemma split_tr [∀ v, IsProbabilityMeasure (W.hμ v)] (hq1 : ∀ p : B.P, 1 ≤ nm p)
    (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (i : W.Fam) (l : ℝ) (f : W.K → ℂ)
    (hf : f ∈ W.LenK i l) (a : B.P → ℂ) (t : ℕ) :
    W.meanTr i f t a = W.meanTr i f t (rs {v | (B.q v : ℝ) ≤ l} a) *
      W.meanTr i 1 t (rs {v | (B.q v : ℝ) ≤ l}ᶜ a) := by
  unfold TowerWithFamilies.meanTr
  rw [part_restrict_comm, part_restrict_comm]
  have hbF : ∀ p ∉ (hfinP t).toFinset, part 0 (t : ℝ) a p = 0 := by
    intro p hp; have := part_fin hfinP t Set.univ a p hp; simpa [rs] using this
  generalize hb : part 0 (t : ℝ) a = b at hbF ⊢
  set S : Set B.V := {v | (B.q v : ℝ) ≤ l} with hS
  let Sfin := (finV hfinP l).toFinset
  let Tfin := (finV hfinP (t : ℝ)).toFinset.filter (fun v => ¬ (B.q v : ℝ) ≤ l)
  have hdisj : Disjoint Sfin Tfin := Finset.disjoint_left.mpr fun v h1 h2 => by
    rw [Set.Finite.mem_toFinset] at h1; exact (Finset.mem_filter.mp h2).2 h1
  have hT : rs Sᶜ b = rs ↑Tfin b := by
    funext p
    by_cases hbp : b p = 0
    · simp [rs, hbp]
    · have hp : (nm p : ℝ) ≤ t := by
        by_contra h; apply hbp; rw [← hb]; simp [part, h]
      have hq : (B.q (pl p) : ℝ) ≤ t := le_trans (by exact_mod_cast residueCard_le_norm p) hp
      have hiff : pl p ∈ Sᶜ ↔ pl p ∈ (↑Tfin : Set B.V) := by
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
      unfold rs
      by_cases h : pl p ∈ Sᶜ
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hV : ∀ g, f g * W.NormalizedExponentialFunction i b g = (f g * W.NormalizedExponentialFunction i (rs S b) g) * ((1 : W.K → ℂ) g * W.NormalizedExponentialFunction i (rs Sᶜ b) g) := fun g => by
    rw [Vf_eq_mul_rs_compl W i S b _ hbF g, Pi.one_apply]; ring
  rw [integral_congr_ae (Eventually.of_forall hV)]
  refine indep2 W Sfin Tfin hdisj _ _ ((measurable_of_mem_lengthFiltration W i l f hf).mul (measurable_eulerProduct W i _ (hfinP t).toFinset ?_))
    (measurable_const.mul (measurable_eulerProduct W i _ (hfinP t).toFinset ?_)) ?_ ?_
  · intro p hp; simp [rs, hbF p hp]
  · intro p hp; simp [rs, hbF p hp]
  · intro g g' h
    have hS' : ∀ v ∈ S, g v = g' v := fun v hv => h v (by rw [Set.Finite.mem_toFinset]; exact hv)
    rw [eq_of_mem_lengthFiltration W hq1 i l f hf g g' (fun v hv => hS' v hv), Vf_rs_congr W i S b g g' hS']
  · intro g g' h
    simp only [Pi.one_apply, one_mul]
    rw [hT]; exact Vf_rs_congr W i _ b g g' (fun v hv => h v hv)

lemma fp_lim [∀ v, IsProbabilityMeasure (W.hμ v)] (hq2 : ∀ v, 2 ≤ B.q v)
    (hfinP : ∀ Y : ℝ, {p : B.P | (nm p : ℝ) ≤ Y}.Finite) (i : W.Fam) (l : ℝ) (f : W.K → ℂ) (Kf : ℝ)
    (hfb : ∀ g, ‖f g‖ ≤ Kf) (hfm : Measurable f) (a : B.P → ℂ) (M : ℝ) (hM : ∀ p, ‖a p‖ ≤ M)
    (hA : ∀ v, Summable fun p => ‖rs {v} a p‖) :
    Tendsto (fun t : ℕ => W.meanTr i f t (rs {v | (B.q v : ℝ) ≤ l} a)) atTop (𝓝 (TruncatedProductMean W i l f a)) := by
  have := isProbabilityMeasure_product W
  have hpos : ∀ p : B.P, 0 < nm p := fun p => by
    have := hq2 (pl p); have := residueCard_le_norm p; omega
  set Sfin := (finV hfinP l).toFinset with hSfin
  have hcoe : ({v | (B.q v : ℝ) ≤ l} : Set B.V) = ↑Sfin := (Set.Finite.coe_toFinset _).symm
  have e1 : ∀ t : ℕ, W.meanTr i f t (rs {v | (B.q v : ℝ) ≤ l} a) =
      ∫ g, f g * ∏ v ∈ Sfin, W.NormalizedExponentialFunction i (rs {v} (part 0 (t : ℝ) a)) g ∂W.μK := by
    intro t; unfold TowerWithFamilies.meanTr; rw [part_restrict_comm, hcoe]
    congr 1; funext g
    rw [eulerProduct_restrict_eq_prod W i Sfin _ _ (fun p hp => by
      have := part_fin hfinP t Set.univ a p hp; simpa [rs] using this)]
  have e2 : TruncatedProductMean W i l f a = ∫ g, f g * ∏ v ∈ Sfin, W.NormalizedExponentialFunction i (rs {v} a) g ∂W.μK := by
    unfold TruncatedProductMean; congr 1; funext g; congr 1
    rw [finprod_cond_eq_prod_of_cond_iff _ (t := Sfin) (by intro x _; simp [Sfin, Set.Finite.mem_toFinset])]
    exact Finset.prod_congr rfl fun v _ => Vl_eq_Vf_rs_singleton W i v a g
  simp only [e1]; rw [e2]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => |Kf| * ∏ v ∈ Sfin, Real.exp (((W.N : ℝ) + 1 + M / 2) * ∑' p, ‖rs {v} a p‖))
    (fun t => (hfm.mul (Finset.measurable_prod _ fun v _ =>
      measurable_eulerProduct W i _ _ (part_fin hfinP t {v} a))).aestronglyMeasurable) (integrable_const _)
    (fun t => Eventually.of_forall fun g => ?_)
    (Eventually.of_forall fun g => tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun v _ => tendsto_eulerProduct_part W i v a M hM (hA v) hpos g))
  rw [norm_mul, norm_prod]
  exact mul_le_mul ((hfb g).trans (le_abs_self _))
    (Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => norm_eulerProduct_le_exp W i _ _ M (norm_rs_part_le v t a)
      (fun p => (norm_restrict_le _ _ _).trans (hM p)) (hA v) g)
    (Finset.prod_nonneg fun v _ => norm_nonneg _) (abs_nonneg _)
end fin
end ArtinGaloisProofs.a12_l6
