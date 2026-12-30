import Gln.ArtinConjecture.GaloisFields.LFunctions.ConvexityBound.Nonvanishing
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.SeriesSplitting
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

theorem asc_eq {B : Base} {W : TowerWithFamilies B} {c : ℤˣ} {π : B.Form} (hG : ∃ G, IsAs W c π G) :
    AnalyticOnNhd ℂ (AsC W c π) {u | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} ∧
      ∀ u : ℂ, 1 / 2 < u.re → AsC W c π u = u * Apm c (sh (W.dat π) u) := by
  have e : AsC W c π = hG.choose := by unfold AsC; rw [dif_pos hG]
  rw [e]; exact hG.choose_spec

set_option maxHeartbeats 800000 in
theorem asc_transfer {B : Base} (hq : ∀ v, 2 ≤ B.q v) (M : ℕ)
    (hM : ∀ m, {p : B.P | nm p = m}.Finite ∧ {p : B.P | nm p = m}.ncard ≤ M)
    {W W' : TowerWithFamilies B} {c c' : ℤˣ} {π π' : B.Form} {θ K : ℝ} (hθ : 0 < θ) (hK0 : 0 ≤ K)
    (hG : ∃ G, IsAs W c π G) (hG' : ∃ G, IsAs W' c' π' G)
    (hr : -1 / ((B.rank π : ℝ) ^ 2 + 1) ≤ -(3 * θ / 4)) (hr' : -1 / ((B.rank π' : ℝ) ^ 2 + 1) ≤ -(3 * θ / 4))
    (ha : ∀ p, ‖W.dat π p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (hb : ∀ p, ‖W'.dat π' p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (F : Finset B.V)
    (hrel : ∀ p, pl p ∉ F → ((c : ℤ) : ℂ) * mu p * W.dat π p = ((c' : ℤ) : ℂ) * mu p * W'.dat π' p ∧
      W.dat π p * W.dat π (bar p) = W'.dat π' p * W'.dat π' (bar p)) :
    ∀ w : ℂ, -(3 * θ / 4) < w.re →
      AsC W c π w = AsC W' c' π' w * exp (FinitePlacesExponent F c c' (W.dat π) (W'.dat π') w) := by
  obtain ⟨hA, hA2⟩ := asc_eq hG
  obtain ⟨hA', hA2'⟩ := asc_eq hG'
  obtain ⟨hEd, -⟩ := series_fin hq hθ hK0 ha hb F c c'
  have hsplit := series_split hq M hM hθ hK0 ha hb F c c' hrel
  set U : Set ℂ := {w : ℂ | -(3 * θ / 4) < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have s1 : U ⊆ {u | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re} := fun u hu => by
    show _ < u.re; have : -(3 * θ / 4) < u.re := hu; linarith
  have s2 : U ⊆ {u | -1 / ((B.rank π' : ℝ) ^ 2 + 1) < u.re} := fun u hu => by
    show _ < u.re; have : -(3 * θ / 4) < u.re := hu; linarith
  have h1 : AnalyticOnNhd ℂ (AsC W c π) U := hA.mono s1
  have h2 : AnalyticOnNhd ℂ (fun w => AsC W' c' π' w * exp (FinitePlacesExponent F c c' (W.dat π) (W'.dat π') w)) U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    exact (hA'.mono s2).differentiableOn.mul hEd.cexp
  have hev : AsC W c π =ᶠ[𝓝 (2 : ℂ)] (fun w => AsC W' c' π' w * exp (FinitePlacesExponent F c c' (W.dat π) (W'.dat π') w)) := by
    have : {u : ℂ | 1 < u.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    apply Filter.eventually_of_mem this
    intro u hu
    have hu' : 1 < u.re := hu
    show AsC W c π u = AsC W' c' π' u * exp (FinitePlacesExponent F c c' (W.dat π) (W'.dat π') u)
    rw [hA2 u (by linarith), hA2' u (by linarith), asaiProduct_shift_eq_exp, asaiProduct_shift_eq_exp, hsplit u hu', Complex.exp_add]; ring
  have h2U : (2 : ℂ) ∈ U := show -(3 * θ / 4) < (2 : ℂ).re by simp; linarith
  exact fun w hw => h1.eqOn_of_preconnected_of_eventuallyEq h2 hUc h2U hev hw

theorem off_bd {B : Base} (S : Finset B.V) (x : B.P → ℂ) {K θ : ℝ} (hK0 : 0 ≤ K)
    (hx : ∀ p, ‖x p‖ ≤ K * (nm p : ℝ) ^ (-θ)) : ∀ p, ‖off S x p‖ ≤ K * (nm p : ℝ) ^ (-θ) := by
  intro p; unfold off; split_ifs
  · simp only [norm_zero]; exact mul_nonneg hK0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact hx p

theorem right : ArtinGaloisProofs.a12_s3a.Right := by
  intro ha r k _ _ k' L K _ _ hS T gc hb
  have hq : ∀ v, 2 ≤ (base T).q v := (ha.pl k).1
  obtain ⟨M, hM⟩ := (ha.pl k).2
  obtain ⟨KB, hKB⟩ := (ha.b41 k k' L K hS T gc hb).1 (r + 1)
  set θ := th (r + 1) with hθdef
  have hθ : 0 < θ := by rw [hθdef, th]; positivity
  set K₀ := max KB 0 with hK₀
  refine ⟨(K₀ + K₀ ^ 2) * ∑' p : (base T).P, (nm p : ℝ) ^ (-(1 + θ / 2)), fun Tw n c π hπ => ?_⟩
  have hx : ∀ p, ‖(base T).dat π p‖ ≤ K₀ * (nm p : ℝ) ^ (-θ) := fun p =>
    (hKB π p (le_of_eq hπ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hd := off_bd (W0 T Tw n gc).S _ (le_max_right _ _) hx
  obtain ⟨hdiff, hbd⟩ := series_right hq M hM hθ (le_max_right _ _) hd c
  obtain ⟨-, hA2⟩ := asc_eq (ha.as k k' L K hS T gc hb Tw n c π).1
  refine ⟨hh c ((W0 T Tw n gc).dat π), hdiff.mono (fun w hw => by
    show 1 - θ / 2 < w.re; have : 1 < w.re := hw; linarith), fun w hw => ⟨?_, hbd w (by linarith)⟩⟩
  rw [hA2 w (by linarith), asaiProduct_shift_eq_exp]

end ArtinGaloisProofs.a12_s3a
