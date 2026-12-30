import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.ConjugateKernel
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (y' : ℝ)

def ShiftedKernelCopy (u : ℂ) (τ : ℝ) : BracketCopyData B.toPlaces h :=
  ⟨W.φ, fun a => st (off W.S (dt B (ψ a))), η, ((y' + W.ι i : ℝ) : ℂ) + ((u.im + τ : ℝ) : ℂ) * I⟩

def innerLinePoint (z : InnerVariables h) : J h → ℂ :=
  Sum.elim (fun a => ((2 * y' + 2 * W.ι i : ℝ) : ℂ) + z.1 a * I) fun _ => ((3 * y' + W.ι i : ℝ) : ℂ) + z.2 * I

lemma u_lυ (u : ℂ) (t : LineParameters h) : u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t = (ShiftedKernelCopy W i ψ η y' u t.1).u := by
  apply Complex.ext <;> simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ, ShiftedKernelCopy]

lemma Θφ_eq (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (u : ℂ) (t : LineParameters h) :
    ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t = (ShiftedKernelCopy W i ψ η y' u t.1).P true (innerLinePoint W i y' t.2) := by
  funext p
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θφ, u_lυ W i ψ η y' u t, sh_sh hm hB, Pi.sub_apply, BracketCopyData.P, comb]
  simp [Fintype.sum_prod_type, Fintype.sum_option, cfP, sgn, BracketCopyData.w, BracketCopyData.d, qα, innerLinePoint, ShiftedKernelCopy, ArtinGalois.CoefficientwiseIntegralClaims.lα]
  ring

lemma Θψ_eq (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (u : ℂ) (t : LineParameters h) :
    ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t = (ShiftedKernelCopy W i ψ η y' u t.1).P false (innerLinePoint W i y' t.2) := by
  funext p
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θψ, u_lυ W i ψ η y' u t, sh_sh hm hB, Pi.sub_apply, BracketCopyData.P, comb]
  have e : ∀ w : ℂ, sh (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) w p =
      ∑ a, sh (st (off W.S (dt B (ψ a)))) (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t a + w) p := fun w => by
    simp only [← sh_sh hm hB]
    simp [az, sh, Finset.sum_mul]
  rw [e, e, Fintype.sum_prod_type, Fintype.sum_option, ← Finset.sum_sub_distrib]
  have h0 : (∑ b : Bool, cfP (h := h) false (none, b) * sh ((ShiftedKernelCopy W i ψ η y' u t.1).d (none, b))
      ((ShiftedKernelCopy W i ψ η y' u t.1).w (innerLinePoint W i y' t.2) (none, b)) p) = 0 := by simp [cfP]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [cfP, sgn, BracketCopyData.w, BracketCopyData.d, qα, leftCoordinates, innerLinePoint, ShiftedKernelCopy, ArtinGalois.CoefficientwiseIntegralClaims.lα, ArtinGalois.CoefficientwiseIntegralClaims.lz]
  ring_nf

lemma Θ_eq (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (u : ℂ) (t : LineParameters h) : ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t = (ShiftedKernelCopy W i ψ η y' u t.1).A (innerLinePoint W i y' t.2) := by
  rw [ArtinGalois.CoefficientwiseIntegralClaims.Θ, Θφ_eq W i ψ η y' hm hB, Θψ_eq W i ψ η y' hm hB, P_add]

variable (vdm : Bool) (j : ℤ) (e₄ : ℝ) {G : ℂ → ℂ}

lemma weight_eq_mul_uncutKernel (hG : ∀ α : ℂ, 0 < α.re → kk α = G α / α) (hy : 0 < 3 * y' + W.ι i) (u : ℂ) (t : LineParameters h) :
    ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t = ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) *
      ((ShiftedKernelCopy W i ψ η y' u t.1).uncutKernel vdm j (W.T i ^ e₄) (innerLinePoint W i y' t.2) *
        (G (qα (innerLinePoint W i y' t.2)) / qα (innerLinePoint W i y' t.2))) := by
  have ha : ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t = qα (innerLinePoint W i y' t.2) := rfl
  have hz : ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t = leftCoordinates (innerLinePoint W i y' t.2) := rfl
  have hk := hG (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t) (by simpa [ArtinGalois.CoefficientwiseIntegralClaims.lα] using hy)
  have hkz : kz vdm η j (leftCoordinates (innerLinePoint W i y' t.2)) = kz' vdm η (j : ℝ) (leftCoordinates (innerLinePoint W i y' t.2)) := by
    simp [kz, kz']
  have hd : D W.φ (az W ψ (leftCoordinates (innerLinePoint W i y' t.2))) = (ShiftedKernelCopy W i ψ η y' u t.1).dz (leftCoordinates (innerLinePoint W i y' t.2)) := by
    simp only [BracketCopyData.dz, ShiftedKernelCopy]
    congr 1
    funext p; simp [az]
  rw [ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight, hk, ha, hz, hkz, hd, BracketCopyData.uncutKernel]
  simp only [ShiftedKernelCopy]
  ring

lemma qJ_unp_eq_qL_ln (p : ℝ × ℝ) (s : K2 h → ℝ) :
    innerLinePoint W i y' (assembleLineVariables h (p, s)).1.2 = qL (ln (σl (2 * y' + 2 * W.ι i) (3 * y' + W.ι i) (3 * y' + W.ι i)) s) := by
  funext m
  rcases m with a | a
  · rfl
  · obtain rfl := Fin.fin_one_eq_zero a; rfl

lemma conj_coords_unpair_eq_right (p : ℝ × ℝ) (s : K2 h → ℝ) :
    (fun m => conj (innerLinePoint W i y' (assembleLineVariables h (p, s)).2.2 m)) =
      qR (ln (σl (2 * y' + 2 * W.ι i) (3 * y' + W.ι i) (3 * y' + W.ι i)) s) := by
  funext m
  rcases m with a | a
  · simp [map_ofNat, innerLinePoint, assembleLineVariables, prodProdSwap, eK, eJ, negRightCoords, qR, σl, ln, MeasurableEquiv.prodCongr, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi]
  · obtain rfl := Fin.fin_one_eq_zero a
    simp [map_ofNat, innerLinePoint, assembleLineVariables, prodProdSwap, eK, eJ, negRightCoords, qR, σl, ln, MeasurableEquiv.prodCongr, MeasurableEquiv.sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, MeasurableEquiv.funUnique]

variable (c : Consts) (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity)
include hm hB

lemma term_eq_integral_bracket (hG : ∀ α : ℂ, 0 < α.re → kk α = G α / α) (hy : 0 < 3 * y' + W.ι i) (hT : 0 < W.T i) (e₂ e₃ : ℝ)
    (u u' : ℂ) (f : W.Pt i → ℂ) (o₀ : W.Ω i)
    (hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o₀, g)) a) (k k' : ℕ)
    (p : ℝ × ℝ) (s : K2 h → ℝ) :
    ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f 0 k k' (assembleLineVariables h (p, s)) =
      ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ *
        (hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u (assembleLineVariables h (p, s)).1) *
          conj (hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u' (assembleLineVariables h (p, s)).2))) *
        I0 W i (ShiftedKernelCopy W i ψ η y' u p.1) (ShiftedKernelCopy W i ψ η y' u' p.2).cj vdm j (W.T i ^ e₄) (W.T i ^ e₃)
          (fun g => (f * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u (assembleLineVariables h (p, s)).1 ^ k *
            star (ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u' (assembleLineVariables h (p, s)).2) ^ k') (o₀, g)) G
          (ln (σl (2 * y' + 2 * W.ι i) (3 * y' + W.ι i) (3 * y' + W.ι i)) s) := by
  set t := assembleLineVariables h (p, s) with ht
  have t1 : t.1.1 = p.1 := rfl
  have t2 : t.2.1 = p.2 := rfl
  have hD0 : ∀ a : B.P → ℂ, D a 0 = 1 := fun a => by simp [D, pr]
  have hα : 0 < (qα (innerLinePoint W i y' t.2.2)).re := by simpa [qα, innerLinePoint] using hy
  have hR := conj_coords_unpair_eq_right W i y' p s
  rw [← ht] at hR
  have hcj : conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t.2) =
      ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * conj (hat (ηlo W i) (ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u' t.2)) *
        ((ShiftedKernelCopy W i ψ η y' u' p.2).cj.uncutKernel vdm j (W.T i ^ e₄) (fun m => conj (innerLinePoint W i y' t.2.2 m)) *
          (G (qα fun m => conj (innerLinePoint W i y' t.2.2 m)) / qα fun m => conj (innerLinePoint W i y' t.2.2 m))) := by
    have hk : conj (G (qα (innerLinePoint W i y' t.2.2)) / qα (innerLinePoint W i y' t.2.2)) =
        G (qα fun m => conj (innerLinePoint W i y' t.2.2 m)) / qα fun m => conj (innerLinePoint W i y' t.2.2 m) := by
      rw [← hG _ hα, conj_mellinKernel_comm, hG _ (by simpa using hα)]
      rfl
    rw [weight_eq_mul_uncutKernel W i ψ η y' vdm j e₄ hG hy u' t.2, map_mul, map_mul, map_mul, t2,
      conj_ker0 hm hB _ vdm _ (Real.rpow_pos_of_pos hT _), hk]
    simp [Complex.conj_ofReal, map_ofNat]
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm, hcj, ArtinGalois.CoefficientwiseIntegralClaims.FlatPairing, hD0, one_mul, mul_one, zero_add, hmean]
  rw [weight_eq_mul_uncutKernel W i ψ η y' vdm j e₄ hG hy u t.1, Θ_eq W i ψ η y' hm hB, Θ_eq W i ψ η y' hm hB, Θφ_eq W i ψ η y' hm hB, Θφ_eq W i ψ η y' hm hB,
    Θψ_eq W i ψ η y' hm hB, Θψ_eq W i ψ η y' hm hB, t1, t2]
  simp only [← P_add, star_part_eq_conj_part hm hB, show ∀ a b : B.P → ℂ, st (a + b) = st a + st b from fun a b => by funext q; simp [st]]
  rw [qJ_unp_eq_qL_ln W i y' p s] at *
  rw [hR]
  simp only [I0, KernelProduct, Br, Dfl, ← P_add]
  ring

end ArtinGaloisProofs.EmptyConfigurationTerm
