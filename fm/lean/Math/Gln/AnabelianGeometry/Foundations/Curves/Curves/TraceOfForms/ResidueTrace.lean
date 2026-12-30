import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.PartialFractions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.DerivativeUnit
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LinearFactors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.ReducedMinimalPolynomial
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.OrderAtZeros

namespace PadicSections
namespace V

open B Polynomial

theorem traceResidueOfLaurentExpansion_holds : TraceResidueOfLaurentExpansion := by
  intro hB hExp hDI k F _ _ _ _ hF x h hx hxh r hr p q hq0 hpq
  classical
  obtain ⟨-, hunif, hdiv, -, -, -, h1⟩ := hB k F hF
  have hxtr : Transcendental k x := by
    intro halg
    obtain ⟨c, hc⟩ := hF.2.2 x halg
    apply hx
    rw [← hc]
    exact (KaehlerDifferential.D k F).map_algebraMap c
  have hx0 : x ≠ 0 := fun h0 => hxtr (h0 ▸ isAlgebraic_zero)
  obtain ⟨Dx, hDx⟩ := hdiv x hx0
  have hfin : {V : HPlace k F | V.1.valuation x < 1}.Finite := by
    refine (Dx.support.finite_toSet).subset fun V hV => ?_
    obtain ⟨t', ht'⟩ := hunif V
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    have h2 := hDx V t' ht'
    rw [h0, zpow_zero] at h2
    have h3 : V.1.valuation x < 1 := hV
    rw [h2] at h3
    exact lt_irrefl _ h3
  set Z := hfin.toFinset with hZ_def
  have hZ : ∀ V, V ∈ Z ↔ V.1.valuation x < 1 := fun V => by
    rw [hZ_def, Set.Finite.mem_toFinset]; rfl
  choose tV φV hEV hrV using hr
  let c : HPlace k F → k := fun V =>
    if hV : V ∈ Z then Infinite.natEmbedding k (Z.equivFin ⟨V, hV⟩) else 0
  have hcZ : ∀ V ∈ Z, ∀ W ∈ Z, c V = c W → V = W := by
    intro V hV W hW hcw
    simp only [c, dif_pos hV, dif_pos hW] at hcw
    have h2 := (Infinite.natEmbedding k).injective hcw
    have h3 := Z.equivFin.injective (Fin.ext h2)
    exact congrArg Subtype.val h3
  have hc : ∀ V W : HPlace k F, V.1.valuation x < 1 → W.1.valuation x < 1 → c V = c W → V = W :=
    fun V W hV hW => hcZ V ((hZ V).2 hV) W ((hZ W).2 hW)
  set n := Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F with harderNarasimhan_def
  have hM : 2 ≤ n + 2 := by omega
  obtain ⟨-, hfd, θ, hθ, hθadj, hrep⟩ :=
    monogenic_lemma_at_zeros hB hExp hF x hx tV (fun V _ => (hEV V).1) c hc (n + 2)
  have := hfd
  have := separable_of_differential_ne_zero h1 hx
  have hrep' : IsLocalPowerBasis (k := k) x θ := hrep
  obtain ⟨D, hD1, hDd⟩ := exists_derivation_of_differential_ne_zero h1 hx
  have hθreg : ∀ V : HPlace k F, V.1.valuation x < 1 → θ ∈ V.1 := fun V hV =>
    (V.1.valuation_le_one_iff θ).1 (hθ V hV).1
  have hθb : ∀ V ∈ Z, V.1.valuation (θ - algebraMap k F (c V) - tV V) ≤
      V.1.valuation (tV V) ^ (n + 2) := fun V hV => (hθ V ((hZ V).1 hV)).2
  have hDIθ := fun V => hDI k F hF V (tV V) (φV V) (hEV V) θ
  choose uθ huθ hcθ using hDIθ
  have hDIx := fun V => hDI k F hF V (tV V) (φV V) (hEV V) x
  choose ux hux _ using hDIx
  have hdt : ∀ V, O.dd (k := k) (tV V) ≠ 0 := fun V h0 => hx (by rw [hux V, h0, smul_zero])
  have huθ1 : ∀ V ∈ Z, V.1.valuation (uθ V) = 1 := fun V hV =>
    valuation_eq_one_of_sub_one_lt_one₅ (valuation_derivative_sub_one_lt_one (hEV V) hM (hθb V hV) (hcθ V))
  obtain ⟨V0, hV0⟩ := ne_of_isLocalPowerBasis hxtr hθadj hrep'
  have hDθ : D θ ≠ 0 := by
    intro h0
    have hu0 : uθ V0 ≠ 0 := by
      intro hu
      have h2 := huθ1 V0 ((hZ V0).2 hV0)
      rw [hu, map_zero] at h2
      exact zero_ne_one h2
    have h2 : O.dd (k := k) θ = 0 := by rw [hDd θ, h0, zero_smul]
    rw [huθ V0] at h2
    exact smul_ne_zero hu0 (hdt V0) h2
  set g := h / D θ with hg_def
  have hg : g * D θ = h := by rw [hg_def]; field_simp
  have hhg : h • O.dd (k := k) x = g • O.dd (k := k) θ := by rw [hDd θ, smul_smul, hg]
  have hxg : ∀ V : HPlace k F, V.1.valuation x < 1 → x * g ∈ V.1 := by
    intro V hV
    obtain ⟨w, hw, hwv⟩ := hxh V (tV V) (hEV V).1 hV
    refine regular_of_smul_differential_eq (hdt V) (huθ V) (huθ1 V ((hZ V).2 hV))
      ((V.1.valuation_le_one_iff w).1 hwv) ?_
    rw [mul_smul, ← hhg, ← mul_smul, hw]
  obtain ⟨fb, β, S1, hfbm, hfbd, hβdeg, hβc, hS1, hfbθ, hgβ⟩ :=
    aeval_reducedMinpoly_eq_mul_sum hxtr hθadj hrep' hθreg D hD1 hg hxg p q hq0 hpq
  have hxe : ∀ V ∈ Z, V.1.valuation x = V.1.valuation (tV V) ^ (Dx V).toNat := fun V hV =>
    valuation_eq_pow_toNat_of_lt_one (hEV V).1 hx0 (hDx V (tV V) (hEV V).1) ((hZ V).1 hV)
  set G := ∏ V ∈ Z, (X - C (c V)) ^ (Dx V).toNat with hG_def
  have hGv : ∀ W ∈ Z, W.1.valuation (aeval θ G * x⁻¹) = 1 := fun W hW =>
    valuation_aeval_prod_mul_inv_eq_one Z c hcZ tV φV (fun V _ => hEV V) hM hθb (fun V => (Dx V).toNat) hxe hx0 W hW
  have hGmem : ∀ W : HPlace k F, W.1.valuation x < 1 → aeval θ G * x⁻¹ ∈ W.1 := fun W hW =>
    (W.1.valuation_le_one_iff _).1 (hGv W ((hZ W).2 hW)).le
  have hdvd := dvd_of_isLocalPowerBasis hxtr hθadj hrep' hθreg fb G hfbm hfbd S1 hS1 hfbθ hGmem
  have hroots : ∀ a, fb.IsRoot a → ∃ V ∈ Z, c V = a := by
    intro a ha
    obtain ⟨Q, hQ⟩ := hdvd
    have hGa : G.eval a = 0 := by rw [hQ, eval_mul, ha.eq_zero, zero_mul]
    rw [hG_def, eval_prod, Finset.prod_eq_zero_iff] at hGa
    obtain ⟨V, hV, hV0⟩ := hGa
    rw [eval_pow, eval_sub, eval_X, eval_C] at hV0
    refine ⟨V, hV, ?_⟩
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hne)) hV0
  obtain ⟨m, hfbm'⟩ := monicIndexedRoots_factor Z c (fun V hV W hW h => hcZ V hV W hW h) fb hfbm hroots
  have hsum_m : ∑ V ∈ Z, m V = n := by
    rw [harderNarasimhan_def, ← hfbd, hfbm', natDegree_prod_of_monic _ _ (fun V _ => (monic_X_sub_C _).pow _)]
    simp [natDegree_pow]
  obtain ⟨Q, hQ⟩ := hdvd
  have hGθ : aeval θ G = aeval θ fb * aeval θ Q := by rw [hQ, map_mul]
  have hGθ0 : aeval θ G ≠ 0 := by
    intro h0
    have h2 := hGv V0 ((hZ V0).2 hV0)
    rw [h0, zero_mul, map_zero] at h2
    exact zero_ne_one h2
  have hfb0 : aeval θ fb ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hGθ; exact hGθ0 hGθ
  have hx0' : x ≠ 0 := hx0
  have hdiff : ∀ V ∈ Z, g - aeval θ β / aeval θ fb ∈ V.1 := by
    intro V hV
    have hinv : (aeval θ G * x⁻¹)⁻¹ ∈ V.1 := by
      rw [← V.1.valuation_le_one_iff, map_inv₀, hGv V hV, inv_one]
    have hQ0 : aeval θ Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hGθ; exact hGθ0 hGθ
    have e : g - aeval θ β / aeval θ fb =
        ((g * aeval θ fb - aeval θ β) * x⁻¹) * (aeval θ Q * (aeval θ G * x⁻¹)⁻¹) := by
      rw [hGθ]; field_simp
    rw [e]
    exact V.1.mul_mem _ _ (hgβ V ((hZ V).1 hV))
      (V.1.mul_mem _ _ (aeval_mem_place₇ (hθreg V ((hZ V).1 hV)) Q) hinv)
  let R : HPlace k F → F →ₗ[k] k := fun V =>
    { toFun := fun y => r V (y • O.dd (k := k) θ)
      map_add' := fun y z => by rw [add_smul, map_add]
      map_smul' := fun a y => by rw [smul_assoc, map_smul]; rfl }
  have hres := sum_residues_partial_fractions Z c hcZ m θ (fun V => V.1.toSubring) R
    (fun V hV W hW hWV => inv_sub_const_mem_of_approx (hEV V) hM (hθb V hV)
      (fun h => hWV (hcZ V hV W hW h).symm))
    (fun V hV y hy => residue_regular_smul_differential (hEV V) (hrV V) (huθ V) (hcθ V)
      (hθreg V ((hZ V).1 hV)) hy)
    (fun V hV l hl1 hlm => residue_pow_smul_differential (hEV V) (hrV V) hM (hθb V hV) (huθ V) (hcθ V) hl1
      (by
        have : m V ≤ ∑ W ∈ Z, m W := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hV
        omega))
    (fun V hV h0 => by
      have h2 := valuation_sub_const_eq_uniformizer (hEV V) hM (hθb V hV)
      rw [h0, map_zero] at h2
      exact uniformizer_ne_zero_of_expansion (hEV V) (by simpa using h2.symm))
    β (by rw [hsum_m]; exact hβdeg)
  rw [← hfbm', hsum_m] at hres
  refine ⟨hfin, ?_⟩
  have hfs : (∑ᶠ (V : HPlace k F) (_ : V.1.valuation x < 1), r V (h • O.dd (k := k) x)) =
      ∑ V ∈ Z, r V (h • O.dd (k := k) x) := finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [hfs, ← hβc, ← harderNarasimhan_def, ← hres]
  refine Finset.sum_congr rfl fun V hV => ?_
  show r V (h • O.dd (k := k) x) = r V ((aeval θ β / aeval θ fb) • O.dd (k := k) θ)
  rw [hhg, show g = aeval θ β / aeval θ fb + (g - aeval θ β / aeval θ fb) by ring, add_smul,
    map_add, residue_regular_smul_differential (hEV V) (hrV V) (huθ V) (hcθ V) (hθreg V ((hZ V).1 hV))
      (hdiff V hV), add_zero]

end V
end PadicSections
