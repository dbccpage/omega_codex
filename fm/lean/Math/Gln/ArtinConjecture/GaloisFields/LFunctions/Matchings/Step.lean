import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Integrability
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ContourIntegrability
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims ArtinGaloisProofs.ContourWeightMass
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {M : Set B.Form}
variable {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

@[reducible] def one (bb : Fr mt) : Unique {a : Fr mt // ¬a ≠ bb} :=
  { default := ⟨bb, by simp⟩, uniq := fun a => Subtype.ext (not_not.1 a.2) }

def split (bb : Fr mt) : (Fr mt → ℝ) ≃ᵐ (OtherUnmatchedIndex bb → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fr mt => ℝ) (fun a => a ≠ bb)).trans
    (letI := one bb
     (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique {a : Fr mt // ¬a ≠ bb} ℝ))

lemma split_mp (bb : Fr mt) : MeasurePreserving (split bb) volume (volume.prod volume) := by
  let := one bb
  refine MeasurePreserving.trans (volume_preserving_piEquivPiSubtypeProd (fun _ : Fr mt => ℝ) (fun a => a ≠ bb)) ?_
  exact (MeasurePreserving.id _).prod (by
    convert volume_preserving_funUnique {a : Fr mt // ¬a ≠ bb} ℝ using 3 <;> rfl)

lemma split_eq (bb : Fr mt) (t : Fr mt → ℝ) : split bb t = (fun a => t a.1, t bb) := rfl

lemma split_box (bb : Fr mt) (hk : kindOf W c i π mt bb = .inl (π bb.1)) :
    split bb ⁻¹' (Box' W c i π bb ×ˢ Set.Icc (-(3 * W.H c i)) (3 * W.H c i)) = Box W c i π mt := by
  ext t
  simp only [Set.mem_preimage, split_eq, Set.mem_prod, Box, Box', Set.mem_univ_pi]
  constructor
  · intro h a
    by_cases e : a = bb
    · subst e; rw [hk]; simpa [rng] using h.2
    · exact h.1 ⟨a, e⟩
  · intro h
    exact ⟨fun a => h a.1, by simpa [rng, hk] using h bb⟩

lemma update_xs_ext_eq_xs (bb : Fr mt) (S' : Finset (Fin m)) (hSS : ∀ a : Fr mt, a ≠ bb → (a.1 ∈ S' ↔ a.1 ∈ S)) (t : Fr mt → ℝ) :
    Function.update (xs W i S mt (ext bb fun a => t a.1)) bb
      (((W.ι i + (if bb.1 ∈ S' then dl W i else 0) : ℝ) : ℂ) + t bb * I) = xs W i S' mt t := by
  funext a
  by_cases e : a = bb
  · subst e; simp [xs]
  · simp [xs, ArtinGalois.ContourResidueClaims.ext, e, hSS a e]

lemma fubini_integral_split_unmatched_variable (Φ : List (KindPoint B) → ℂ) (bb : Fr mt) (S' : Finset (Fin m)) (hSS : ∀ a : Fr mt, a ≠ bb → (a.1 ∈ S' ↔ a.1 ∈ S))
    (hk : kindOf W c i π mt bb = .inl (π bb.1)) (hH : 0 ≤ W.H c i)
    (hint : IntegrableOn (fun t => MatchingStateIntegrand W c i Φ π mt (xs W i S' mt t)) (Box W c i π mt)) :
    IntegrableOn (fun t => ∫ τ in (-(3 * W.H c i))..(3 * W.H c i), gs W c i Φ π S bb t
        (((W.ι i + (if bb.1 ∈ S' then dl W i else 0) : ℝ) : ℂ) + τ * I)) (Box' W c i π bb) ∧
      ∫ t in Box W c i π mt, MatchingStateIntegrand W c i Φ π mt (xs W i S' mt t) =
        ∫ t in Box' W c i π bb, ∫ τ in (-(3 * W.H c i))..(3 * W.H c i), gs W c i Φ π S bb t
          (((W.ι i + (if bb.1 ∈ S' then dl W i else 0) : ℝ) : ℂ) + τ * I) := by
  set F : (OtherUnmatchedIndex bb → ℝ) × ℝ → ℂ := fun x =>
    gs W c i Φ π S bb x.1 (((W.ι i + (if bb.1 ∈ S' then dl W i else 0) : ℝ) : ℂ) + x.2 * I) with hF
  set s := Set.Icc (-(3 * W.H c i)) (3 * W.H c i)
  have e : (fun t => MatchingStateIntegrand W c i Φ π mt (xs W i S' mt t)) = F ∘ split bb := funext fun t => by
    simp only [hF, Function.comp_apply, split_eq, gs]
    rw [update_xs_ext_eq_xs bb S' hSS t]
  have mp := split_mp bb
  rw [e, ← split_box bb hk, mp.integrableOn_comp_preimage (split bb).measurableEmbedding] at hint
  have le : -(3 * W.H c i) ≤ 3 * W.H c i := by linarith
  have inner : ∀ t, ∫ τ in (-(3 * W.H c i))..(3 * W.H c i), F (t, τ) = ∫ τ in s, F (t, τ) := fun t => by
    rw [intervalIntegral.integral_of_le le, integral_Icc_eq_integral_Ioc]
  have h2 : Integrable F ((volume.restrict (Box' W c i π bb)).prod (volume.restrict s)) := by
    rw [Measure.prod_restrict]; exact hint
  refine ⟨?_, ?_⟩
  · show IntegrableOn (fun t => ∫ τ in (-(3 * W.H c i))..(3 * W.H c i), F (t, τ)) _
    simp only [inner]
    exact h2.integral_prod_left
  · rw [e, ← split_box bb hk]
    show ∫ t in split bb ⁻¹' (Box' W c i π bb ×ˢ s), F (split bb t) = _
    rw [mp.setIntegral_preimage_emb (split bb).measurableEmbedding, setIntegral_prod _ hint]
    exact integral_congr_ae (ae_of_all _ fun t => (inner t).symm)

end ArtinGaloisProofs.ContourIntegrability

namespace ArtinGalois.ContourResidueClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGaloisProofs.ContourIntegrability

theorem kInt_holds : StateIntegrandIntegrable := by
  intro B c W hyp
  obtain ⟨hk, ax, ⟨⟨-, -, -, -, -, hnu, -⟩, -, -, -, hS, -, -⟩, -, -⟩ := hyp
  obtain ⟨K, T₀, h⟩ := good_ev hS hnu ax
  refine ⟨1, T₀, one_pos, fun i hi M hM Φ b hΦ m π hπ hr S mt hP => ?_⟩
  obtain ⟨g, hs, hb2⟩ := h i hi
  exact integrableOn_Ig_box g ax hs hb2 hk hnu hM hΦ hπ hr hP

theorem kAsm_holds : LineShiftStepAssembly := by
  intro hI hH hL hR hk B c W ax tools rr ce n
  have hyp : Hyp B c W := ⟨hk, ax, tools, rr, ce⟩
  obtain ⟨⟨-, -, -, -, -, hnu, -⟩, -, -, -, hS, -, -⟩ := id tools
  obtain ⟨_, T₁, -, h1⟩ := hI B c W hyp
  obtain ⟨K, T₂, K0, h2⟩ := hH B c W hyp n
  obtain ⟨_, T₃, -, h3⟩ := hL B c W hyp
  obtain ⟨_, T₄, -, h4⟩ := hR B c W hyp
  obtain ⟨_, T₅, h5⟩ := good_ev hS hnu ax
  refine ⟨K, max T₁ (max T₂ (max T₃ (max T₄ T₅))), K0, fun i hi M hM Φ b hΦ m π hπ hr S mt hP bb hbS hbM hbn => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨i1, i2, i3, i4, i5⟩ := hi
  obtain ⟨g, -, -⟩ := h5 i i5
  have hH0 : 0 ≤ W.H c i := by linarith [g.H1]
  set Ψ : List (KindPoint B) → ℂ := fun l => Φ (l.flatMap kindPointMembers) with hΨ
  set fb : Fr mt := ⟨bb, hbn⟩ with hfb
  have dat : Dat W c i M Φ b π S fb := ⟨hM, hΦ, hπ, hr, hP, hbS, hbM⟩
  have hP' : IsReachedMatchingState W c i M π (insert bb S) mt := by
    obtain ⟨p1, p2, p3⟩ := hP
    exact ⟨p1, fun x hx => (Finset.mem_insert.1 hx).elim (fun e => e ▸ hbM) (p2 x),
      fun a x hx => Finset.mem_insert_of_mem (p3 a x hx)⟩
  have hkb : kindOf W c i π mt fb = .inl (π fb.1) := kind_M hM hP fb hbM
  obtain ⟨iL, eL⟩ := fubini_integral_split_unmatched_variable (S := S) Ψ fb S (fun _ _ => Iff.rfl) hkb hH0 (h1 i i1 M hM Φ b hΦ m π hπ hr S mt hP)
  obtain ⟨iR, eR⟩ := fubini_integral_split_unmatched_variable (S := S) Ψ fb (insert bb S)
    (fun a ha => by
      have : a.1 ≠ bb := fun e => ha (Subtype.ext e)
      simp [this]) hkb hH0 (h1 i i1 M hM Φ b hΦ m π hπ hr (insert bb S) mt hP')
  obtain ⟨iH, bH⟩ := h2 i i2 M Φ b m π S mt fb dat
  have line := h3 i i3 M Φ b m π S mt fb dat
  have res := h4 i i4 M Φ b m π S mt fb dat
  simp only [show fb.1 = bb from rfl, hbS, if_false, add_zero] at iL eL
  simp only [show fb.1 = bb from rfl, Finset.mem_insert_self, if_true] at iR eR
  set P := (Finset.univ : Finset (Fr mt)).filter
    fun a => (∀ b', mt b' ≠ some a.1) ∧ ∃ z, Couple W c i (π a.1) (π bb) z with hPd
  set G : Fr mt → (OtherUnmatchedIndex fb → ℝ) → ℂ := fun a t => if a ∈ CrossedPoleIndices W c i π fb t then CrossedPoleResidue W c i Ψ π S fb t a else 0 with hG
  have iG : ∀ a ∈ P, IntegrableOn (G a) (Box' W c i π fb) := fun a ha => by
    simp only [hPd, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact (res a ha.1 ha.2).1
  have crEq : ∀ t, ∑ a ∈ CrossedPoleIndices W c i π fb t, CrossedPoleResidue W c i Ψ π S fb t a = ∑ a ∈ P, G a t := by
    intro t
    rw [hG, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [hPd, Finset.mem_filter, Finset.mem_univ, true_and, CrossedPoleIndices]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h⟩, fun h => h.2⟩
  have main : (∫ t in Box W c i π mt, MatchingStateIntegrand W c i Ψ π mt (xs W i S mt t)) -
      (∫ t in Box W c i π mt, MatchingStateIntegrand W c i Ψ π mt (xs W i (insert bb S) mt t)) =
      (-(2 * Real.pi : ℂ)) * (∑ a ∈ P, ∫ t in Box' W c i π fb, G a t) +
        ∫ t in Box' W c i π fb, HorizontalSegmentsTerm W c i Ψ π S fb t := by
    rw [eL, eR, ← integral_sub iL iR, ← integral_finsetSum P iG, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum P iG).const_mul _) iH]
    refine integral_congr_ae ?_
    filter_upwards [line] with t ht
    rw [← crEq t]
    exact ht
  have hist : ∀ S' : Finset (Fin m), Ist W c i Ψ π S' mt = ((2 * Real.pi : ℂ) ^ Fintype.card (Fr mt))⁻¹ *
      ∫ t in Box W c i π mt, MatchingStateIntegrand W c i Ψ π mt (xs W i S' mt t) := fun S' => rfl
  have sums : ∑ a ∈ Finset.univ.filter (fun a => mt a = none ∧ (∀ b', mt b' ≠ some a) ∧ ∃ z, Couple W c i (π a) (π bb) z),
        Ist W c i Ψ π (insert bb S) (Function.update mt bb (some a)) =
      ∑ a ∈ P, ((2 * Real.pi : ℂ) ^ Fintype.card (Fr mt))⁻¹ * (-(2 * Real.pi : ℂ)) *
        ∫ t in Box' W c i π fb, G a t := by
    symm
    refine Finset.sum_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ a' _ e => Subtype.ext e) (fun x hx => ?_)
      fun a ha => ?_
    · simp only [hPd, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨a.2, ha⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x, hx.1⟩, by simp [hPd, hx.2], rfl⟩
    · simp only [hPd, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact (res a ha.1 ha.2).2
  rw [hist, hist, ← mul_sub, main, sums, ← Finset.mul_sum, mul_add, mul_assoc, add_sub_cancel_left, norm_mul]
  refine le_trans ?_ bH
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_integral_le_integral_norm _)
  rw [norm_inv, norm_pow]
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.two_le_pi]

end ArtinGalois.ContourResidueClaims
