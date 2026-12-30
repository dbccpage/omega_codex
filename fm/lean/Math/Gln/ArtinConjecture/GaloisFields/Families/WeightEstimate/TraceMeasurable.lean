import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.SmallBallStatement
import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.CrossTerms
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem small_split {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X R : Ω → ℂ)
    (hX : Measurable X) (hR : Measurable R) (hind : IndepFun R X μ) (δ : ℝ) (ε : ENNReal)
    (hb : ∀ w, μ {ω | ‖X ω - w‖ ≤ δ} ≤ ε) (z : ℂ) : μ {ω | ‖X ω + R ω - z‖ ≤ δ} ≤ ε := by
  have hmap := hind.map_prod_eq_prod_map_map hR.aemeasurable hX.aemeasurable
  set S : Set (ℂ × ℂ) := {p | ‖p.2 + p.1 - z‖ ≤ δ} with hS
  have hSm : MeasurableSet S :=
    measurableSet_le ((measurable_snd.add measurable_fst).sub_const z).norm measurable_const
  have e1 : μ {ω | ‖X ω + R ω - z‖ ≤ δ} = μ.map (fun ω => (R ω, X ω)) S := by
    rw [Measure.map_apply (hR.prodMk hX) hSm]; rfl
  rw [e1, hmap, Measure.prod_apply hSm]
  calc ∫⁻ r, (μ.map X) (Prod.mk r ⁻¹' S) ∂(μ.map R) ≤ ∫⁻ _r, ε ∂(μ.map R) := by
        refine lintegral_mono fun r => ?_
        rw [Measure.map_apply hX (measurable_prodMk_left hSm)]
        have : X ⁻¹' (Prod.mk r ⁻¹' S) = {ω | ‖X ω - (z - r)‖ ≤ δ} := by
          ext ω; simp only [Set.mem_preimage, hS, Set.mem_ofPred_eq]
          rw [show X ω + r - z = X ω - (z - r) by ring]
        rw [this]; exact hb _
    _ = ε := by
        rw [lintegral_const, Measure.map_apply hR MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]


theorem trp_eq_sqrt_deg_mul_add_mu {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) :
    W.tracePowerAtPrime i p g = (Real.sqrt (deg p) : ℂ) * W.x i p g + mu p := by
  have hdeg : (Real.sqrt (deg p) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    exact_mod_cast p.1.2.2.pos.ne'
  unfold TowerWithFamilies.x
  field_simp
  ring

theorem trp_eq_local_trace_pow {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (v : B.V) (side : Bool) (m : ℕ+) (h : side = true → B.split v)
    (g : W.K) :
    W.tracePowerAtPrime i ⟨(v, side, m), h⟩ g = if side then conj ((W.ζ i v : ℂ) ^ (m : ℕ)) * conj (((g v).val.val ^ (m : ℕ)).trace)
      else (if B.split v then (W.ζ i v : ℂ) ^ (m : ℕ) else 1) * ((g v).val.val ^ (m : ℕ)).trace := by
  unfold TowerWithFamilies.tracePowerAtPrime
  simp only [pl, deg]
  by_cases hs : B.split v
  · simp only [hs, ↓reduceIte]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
    · simp only [↓reduceIte]
      rw [smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul]
  · simp only [hs, ↓reduceIte]
    cases side
    · simp
    · exact absurd (h rfl) hs

theorem trp_eq_trp_update_one {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) :
    W.tracePowerAtPrime i p g = W.tracePowerAtPrime i p (Function.update 1 (pl p) (g (pl p))) := by
  rw [trp_eq_sqrt_deg_mul_add_mu, trp_eq_sqrt_deg_mul_add_mu, x_eq_xf_apply_place, x_eq_xf_apply_place, Function.update_self]


theorem P_ext {B : Base} (p p' : B.P) (h1 : pl p = pl p') (h2 : p.1.2.1 = p'.1.2.1) (h3 : deg p = deg p') : p = p' := by
  obtain ⟨⟨v, b, m⟩, hp⟩ := p
  obtain ⟨⟨v', b', m'⟩, hp'⟩ := p'
  simp only [pl, deg] at h1 h3
  simp only at h2
  subst h1; subst h2
  have : m = m' := PNat.coe_injective h3
  subst this
  rfl

theorem traceTerm_local {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (s : Finset B.P) (b : B.P → ℂ) (v : B.V) (m : ℕ)
    (hdeg : ∀ p ∈ s, pl p = v → deg p = m) (h : grp W.n (B.split v)) :
    ∑ p ∈ s.filter (fun p => pl p = v), b p * W.tracePowerAtPrime i p (Function.update 1 v h) =
      ((if B.split v then (W.ζ i v : ℂ) ^ m else 1) * ∑ p ∈ s.filter (fun p => pl p = v), (if p.1.2.1 then 0 else b p)) *
          ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace +
        (conj ((W.ζ i v : ℂ) ^ m) * ∑ p ∈ s.filter (fun p => pl p = v), (if p.1.2.1 then b p else 0)) *
          conj ((h.val.val ^ m : Matrix (Fin (2 * W.n + 1)) (Fin (2 * W.n + 1)) ℂ)).trace := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpv := (Finset.mem_filter.1 hp).2
  have hpm := hdeg p (Finset.mem_filter.1 hp).1 hpv
  obtain ⟨⟨v', side, m'⟩, hp'⟩ := p
  simp only [pl] at hpv
  subst hpv
  simp only [deg] at hpm
  subst hpm
  rw [trp_eq_local_trace_pow, Function.update_self]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [↓reduceIte]; ring


theorem trp_eq_trp_update_one_of_eq {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) (u : B.V) (h : pl p = u) :
    W.tracePowerAtPrime i p g = W.tracePowerAtPrime i p (Function.update 1 u (g u)) := by
  subst h; exact trp_eq_trp_update_one W i p g

theorem F_split {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (s : Finset B.P) (b : B.P → ℂ) (g : W.K) (v : B.V)
    (hv : v ∈ s.image pl) :
    ∑ p ∈ s, b p * W.tracePowerAtPrime i p g =
      ∑ p ∈ s.filter (fun p => pl p = v), b p * W.tracePowerAtPrime i p (Function.update 1 v (g v)) +
        ∑ u ∈ (s.image pl).erase v, ∑ p ∈ s.filter (fun p => pl p = u), b p * W.tracePowerAtPrime i p (Function.update 1 u (g u)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := pl) (t := s.image pl) (fun p hp => Finset.mem_image_of_mem _ hp),
    ← Finset.add_sum_erase _ _ hv]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => by rw [trp_eq_trp_update_one_of_eq W i p g v (Finset.mem_filter.1 hp).2]
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p hp => by
      rw [trp_eq_trp_update_one_of_eq W i p g u (Finset.mem_filter.1 hp).2]

theorem measurable_trp_apply {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) : Measurable fun g : W.K => W.tracePowerAtPrime i p g := by
  have : (fun g : W.K => W.tracePowerAtPrime i p g) = fun g => (Real.sqrt (deg p) : ℂ) * xf W i p (g (pl p)) + mu p := by
    funext g; rw [trp_eq_sqrt_deg_mul_add_mu, x_eq_xf_apply_place]
  rw [this]
  exact (measurable_const.mul ((continuous_xf W i p).measurable.comp (measurable_pi_apply (pl p)))).add measurable_const

end ArtinGaloisProofs.TraceWeightEstimate
