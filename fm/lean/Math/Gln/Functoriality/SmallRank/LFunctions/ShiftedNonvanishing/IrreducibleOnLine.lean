import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.LaurentPolynomialOrder
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.GoodPlaceRelation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryWhittaker.ShiftedLocalZetaOrder
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalCoefficientsStatement.LocalCoefficientFormulas UnitaryLift UnitaryLift.Pk UnitaryLift.HermitianLaurentSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
def tw (s : ℂ) : FnL n v →ₗ[ℂ] FnL n v where
  toFun W := fun a => (abA a : ℂ) ^ s * W a
  map_add' W W' := funext fun a => by simp [mul_add]
  map_smul' c W := funext fun a => by simp; ring
theorem tw_apply (s : ℂ) (W : FnL n v) (a) : tw s W a = (abA a : ℂ) ^ s * W a := rfl
theorem tw_cancel (s : ℂ) (W : FnL n v) : tw s (tw (-s) W) = W := funext fun a => by
  simp only [tw_apply]
  have : ((abA a : ℝ) : ℂ) ^ s * (abA a : ℂ) ^ (-s) = 1 := by
    rw [mul_comm]; exact cpow_cancel (UnitaryLift.absDet_pos₃ a) s
  linear_combination W a * this
theorem tw_cancel' (s : ℂ) (W : FnL n v) : tw (-s) (tw s W) = W := by
  have := tw_cancel (-s) W; rwa [neg_neg] at this
theorem twist_rightTranslate (s : ℂ) (g : LocalSiegelLevi n v) (W : FnL n v) : tw s (rt g W) = ((abA g : ℂ) ^ (-s)) • rt g (tw s W) := funext fun a => by
  simp only [tw_apply, rightTranslate_apply₂, Pi.smul_apply, smul_eq_mul]
  have h1 : ((abA (a * g) : ℝ) : ℂ) ^ s = (abA a : ℂ) ^ s * (abA g : ℂ) ^ s := by
    rw [absDet_mul₂, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (UnitaryLift.absDet_pos₃ a).le (UnitaryLift.absDet_pos₃ g).le]
  have h2 : ((abA g : ℝ) : ℂ) ^ (-s) * (abA g : ℂ) ^ s = 1 := cpow_cancel (UnitaryLift.absDet_pos₃ g) s
  rw [h1]
  linear_combination (-((abA a : ℂ) ^ s * W (a * g))) * h2
theorem tw_mem (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ false) {z : ZZ 𝔉} (s : ℂ) {W} (hW : W ∈ WhittakerModelOverPlaces 𝔉 ψ false z) :
    tw s W ∈ WhittakerModelOverPlaces 𝔉 ψ false (fun j => z j + s) := by
  obtain ⟨F, hF', rfl⟩ := hF.surj z W hW
  have h := hF.mem F hF' (fun j => z j + s)
  have e : F (fun j => z j + s) = tw s (F z) := funext fun a => by
    rw [tw_apply, hF.line F hF' z s a]; simp [boolSignComplex]
  rwa [← e]
theorem whittakerModelOverPlaces_irrS (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} {x : ℝ} (hy : ∀ j, (y j).re = x)
    (Q : Submodule ℂ (FnL n v)) (hQ : Q ≤ WhittakerModelOverPlaces 𝔉 ψ false y) (hR : IsRightInvariantSpace Q) : Q = ⊥ ∨ Q = WhittakerModelOverPlaces 𝔉 ψ false y := by
  set y0 : ZZ 𝔉 := fun j => y j + (-(x : ℂ)) with hy0d
  have hy0 : ∀ j, (y0 j).re = 0 := fun j => by simp [y0, hy]
  have back : (fun j => y0 j + (x : ℂ)) = y := by funext j; simp [y0]
  set Q0 : Submodule ℂ (FnL n v) := Q.comap (tw (x : ℂ))
  have h1 : Q0 ≤ WhittakerModelOverPlaces 𝔉 ψ false y0 := fun W hW => by
    have := tw_mem hF (-(x : ℂ)) (hQ hW)
    rwa [tw_cancel'] at this
  have h2 : IsRightInvariantSpace Q0 := fun g W hW => by
    show tw (x : ℂ) (rt g W) ∈ Q
    rw [twist_rightTranslate]; exact Q.smul_mem _ (hR g _ hW)
  rcases whittakerModelOverPlaces_irr hJ hy0 Q0 h1 h2 with e | e
  · left
    refine eq_bot_iff.2 fun W hW => ?_
    have h3 : tw (-(x : ℂ)) W ∈ Q0 := by
      show tw (x : ℂ) (tw (-(x : ℂ)) W) ∈ Q
      rwa [tw_cancel]
    rw [e, Submodule.mem_bot] at h3
    have h4 := congrArg (tw (x : ℂ)) h3
    rw [tw_cancel, map_zero] at h4
    simpa using h4
  · right
    refine hQ.antisymm fun W hW => ?_
    have h3 := tw_mem hF (-(x : ℂ)) hW
    have h3' : tw (-(x : ℂ)) W ∈ Q0 := by rw [e]; exact h3
    have h4 : tw (x : ℂ) (tw (-(x : ℂ)) W) ∈ Q := h3'
    rwa [tw_cancel] at h4
theorem eq_whittakerModelOverPlaces_of_re_eq (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {x : ℝ}
    (hy : ∀ j, (y j).re = x) : P0 Λ y = WhittakerModelOverPlaces 𝔉 ψ false y := by
  have hB : ∀ j, |(y j).re| ≤ |x| := fun j => by rw [hy j]
  exact (whittakerModelOverPlaces_irrS hJ (hA false).1 hy _ (P0_le hI (hA false).2) (rInv_P0 hI hA hRat hB)).resolve_left
    (P0_ne hI hJ hA hRat hB)
theorem nakayama_shifted (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {x : ℝ} (hy : ∀ j, (y j).re = x)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) : ∃ b ∈ Sat Λ y, ∃ d : RR v, d.1 0 ≠ 0 ∧ ∀ s, b s 1 = d.1 s • F fun j => y j + s := by
  classical
  have hFa := (hA false).1
  have hB : ∀ j, |(y j).re| ≤ |x| := fun j => by rw [hy j]
  let J : Subgroup (LocalSiegelLevi n v) := stZ F ⊓ SemilocalIntegralGL (Fin n) v
  have Jo : IsOpen (J : Set (LocalSiegelLevi n v)) := (isOpen_whittakerFamilyStabilizer hFa hF).inter isOpen_semilocalIntegralGL
  have Jc : IsCompact (J : Set (LocalSiegelLevi n v)) :=
    isCompact_semilocalIntegralGL.of_isClosed_subset (Subgroup.isClosed_of_isOpen J Jo) inf_le_right
  obtain ⟨X, X1, X2⟩ := hFa.adm J Jo
  have : FiniteDimensional ℂ (FixedFlatWhittaker 𝔉 Λ J) := Submodule.finiteDimensional_of_le (S₂ := X) fun f hf => X2 f hf.1 hf.2
  let ε : FixedFlatWhittaker 𝔉 Λ J →ₗ[ℂ] FnL n v := LinearMap.proj y ∘ₗ (FixedFlatWhittaker 𝔉 Λ J).subtype
  let bs := Module.finBasis ℂ (LinearMap.range ε)
  set d := Module.finrank ℂ (LinearMap.range ε)
  choose Ft hFt using fun t => (bs t).2
  have hFt' : ∀ t, (Ft t).1 y = (bs t).1 := hFt
  have hline : ∀ (F' : FixedFlatWhittaker 𝔉 Λ J) (a : Fin d → ℂ), F'.1 y = ∑ t, a t • (Ft t).1 y → ∀ s,
      F'.1 (fun j => y j + s) = ∑ t, a t • (Ft t).1 fun j => y j + s := fun F' a e s => by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hFa.line _ F'.2.1 y s g, e]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hFa.line _ (Ft t).2.1 y s g]; ring
  have hexp : ∀ F' : FixedFlatWhittaker 𝔉 Λ J, ∃ a : Fin d → ℂ, ∀ s,
      F'.1 (fun j => y j + s) = ∑ t, a t • (Ft t).1 fun j => y j + s := fun F' => by
    let e : LinearMap.range ε := ⟨ε F', F', rfl⟩
    refine ⟨bs.repr e, hline F' _ ?_⟩
    have := congrArg Subtype.val (bs.sum_repr e)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp only [hFt']
    exact this.symm
  have hP : ∀ t, (bs t).1 ∈ P0 Λ y := fun t => by
    rw [eq_whittakerModelOverPlaces_of_re_eq hI hJ hA hRat hy, ← hFt']
    exact hFa.mem _ (Ft t).2.1 y
  choose b0 hb0 eb0 using hP
  have hav := fun t => avg_step hI hA hRat hB Jc inf_le_right (hb0 t) (fun j hj => by
    rw [eb0, ← hFt']; exact (Ft t).2.2 y j hj)
  choose b1 hb1 N N0 eN m c G hG eG using hav
  have hexp2 := fun t i => hexp ⟨G t i, hG t i⟩
  choose a ha using hexp2
  have ha' : ∀ t i s, G t i (fun j => y j + s) = ∑ u, a t i u • (Ft u).1 fun j => y j + s := ha
  let Mf : Fin d → Fin d → RR v := fun t u => ∑ i, c t i * cR (a t i u)
  have hM : ∀ t s, b1 t s 1 = ∑ u, (Mf t u).1 s • (Ft u).1 fun j => y j + s := fun t s => by
    rw [eG]
    simp only [ha', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul, laurent_sum_apply]
    rfl
  have M0 : ∀ t u, (Mf t u).1 0 = if t = u then (N t : ℂ) else 0 := fun t => by
    have e1 := hM t 0
    rw [eN, eb0, familyParameter_add_zero] at e1
    simp only [hFt'] at e1
    have key : ∑ u, ((Mf t u).1 0 - if t = u then (N t : ℂ) else 0) • (bs u).1 = 0 := by
      have e2 : ∑ u, (if t = u then (N t : ℂ) else 0) • (bs u).1 = (N t : ℂ) • (bs t).1 := by
        rw [Finset.sum_eq_single t (fun u _ hu => by rw [if_neg (Ne.symm hu), zero_smul]) (by simp), if_pos rfl]
      have e3 : ∑ u, ((Mf t u).1 0 - if t = u then (N t : ℂ) else 0) • (bs u).1 =
          ∑ u, (Mf t u).1 0 • (bs u).1 - ∑ u, (if t = u then (N t : ℂ) else 0) • (bs u).1 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => sub_smul _ _ _
      rw [e3, ← e1, e2, sub_self]
    intro u
    have li : LinearIndependent ℂ fun t => (bs t).1 :=
      bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li _ key u)
  let M : Matrix (Fin d) (Fin d) (RR v) := Matrix.of Mf
  let ev : RR v →+* ℂ := (Pi.evalRingHom (fun _ : ℂ => ℂ) 0).comp (RR v).subtype
  have d0 : (M.det).1 0 ≠ 0 := by
    have e : ev M.det = ∏ t, (N t : ℂ) := by
      rw [RingHom.map_det]
      have : ev.mapMatrix M = diagonal fun t => (N t : ℂ) := by
        ext t u
        show (Mf t u).1 0 = _
        rw [M0, diagonal_apply]
      rw [this, det_diagonal]
    have e' : (M.det).1 0 = ev M.det := rfl
    rw [e', e]
    exact Finset.prod_ne_zero_iff.2 fun t _ => Nat.cast_ne_zero.2 (N0 t)
  let b2 : Fin d → ℂ → EvenUnitarySectionSpace n v := fun u => ∑ t, M.adjugate u t • b1 t
  have hb2 : ∀ u, b2 u ∈ Sat Λ y := fun u => Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hb1 t)
  have v2 : ∀ u s, b2 u s 1 = (M.det).1 s • (Ft u).1 fun j => y j + s := fun u s => by
    simp only [b2, val_sum, hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have e : ∀ w, ∑ t, (M.adjugate u t).1 s * (Mf t w).1 s = ((M.adjugate * M) u w).1 s := fun w => by
      rw [Matrix.mul_apply, laurent_sum_apply]; rfl
    simp only [← Finset.sum_smul, e, adjugate_mul, Matrix.smul_apply, one_apply]
    rw [Finset.sum_eq_single u (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  obtain ⟨aF, haF⟩ := hexp ⟨F, hF, fun z j hj => mem_whittakerFamilyStabilizer_iff.1 hj.1 z⟩
  refine ⟨∑ u, cR (aF u) • b2 u, Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hb2 u), M.det, d0, fun s => ?_⟩
  rw [val_sum]
  simp only [v2]
  show _ = (M.det).1 s • F fun j => y j + s
  rw [show F (fun j => y j + s) = _ from haF s, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => smul_comm _ _ _
theorem exists_section_combination_on_line (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} {x : ℝ} (hy : ∀ j, (y j).re = x)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) :
    ∃ (D : ZZ 𝔉 → ℂ) (K : ℕ) (m : Fin K → ℕ) (f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ)
      (f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (r : Fin K → ℂ → ℂ) (p e : ℂ → ℂ) (J : ℕ) (c : Fin J → ℂ → ℂ)
      (h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (r k)) ∧
      LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) e ∧ e 0 ≠ 0 ∧ (∀ j, LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j)) ∧
      ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
        e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
          p s • ∑ j, c j s • h j (fun j' => y j' + s) := by
  classical
  obtain ⟨b, hb, d, d0, hd⟩ := nakayama_shifted hI hJ hA hRat hy hF
  obtain ⟨hbV, p1, p0, hp⟩ := hb
  obtain ⟨K, r, g, eg⟩ := Submodule.mem_span_set'.1 hp
  have hgen : ∀ k, IsGen Λ y (g k).1 := fun k => (g k).2
  choose f' Dk m ρ f hf' hM eA using hgen
  obtain ⟨J, c, h, hh, eb⟩ := exists_eq_sum_flatSec_of_mem_VV hbV hI (hA false).2
  have lD : ∀ k, LocalFactorsTheory.Laurent (residueCardAbove v) (Dk k) := fun k => (hM k).1
  have nD : ∀ k, NonzeroOnDiagonalLines (Dk k) := fun k => (hM k).2.1
  let eK : Fin K → ZZ 𝔉 → ℂ := fun k z => ∏ k' ∈ Finset.univ.erase k, Dk k' z
  let D : ZZ 𝔉 → ℂ := fun z => ∏ k, Dk k z
  have lE : ∀ k, LocalFactorsTheory.Laurent (residueCardAbove v) (eK k) := fun k => LC.laurent_finset_prod₂ _ fun i _ => lD i
  have lDD : LocalFactorsTheory.Laurent (residueCardAbove v) D := LC.laurent_finset_prod₂ _ fun i _ => lD i
  have nDD : NonzeroOnDiagonalLines D := nonzeroOnDiagonalLines_prod₂ _ lD nD
  have hM' : ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (fun l z => eK k z * ρ k l z) (f k) := fun k => by
    have := isIntertwiningExpansion_laurent_mul (hM k) (lE k) (nonzeroOnDiagonalLines_prod₂ _ lD nD)
    have e : (fun z => eK k z * Dk k z) = D := funext fun z => Finset.prod_erase_mul _ _ (Finset.mem_univ k)
    rwa [e] at this
  let DL : RR v := laurentRestrictToLine y lDD
  let r' : Fin K → RR v := fun k => r k * laurentRestrictToLine y (lD k)
  have key : ∀ s, ∑ k, (r' k).1 s • ∑ l, (eK k (fun j => y j + s) * ρ k l (fun j => y j + s)) •
      f k l (fun j => y j + s) = (DL.1 s * p1.1 s) • b s := fun s => by
    have e1 := congrFun eg s
    simp only [Finset.sum_apply, smul_at] at e1
    rw [mul_smul, ← e1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eA k]
    simp only [aM, mul_smul, ← Finset.smul_sum]
    rw [smul_smul, smul_smul]
    congr 1
    show (r k).1 s * Dk k (fun j => y j + s) * eK k (fun j => y j + s) =
      D (fun j => y j + s) * (r k).1 s
    rw [show D (fun j => y j + s) = eK k (fun j => y j + s) * Dk k (fun j => y j + s) from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm]
    ring
  refine ⟨D, K, fun k => m k, f', fun k l z => eK k z * ρ k l z, f, fun k => (r' k).1, (DL * p1 * d).1, d.1, J,
    fun j => (c j).1, h, fun k => ⟨hf' k, hM' k, (r' k).2⟩, (DL * p1 * d).2, fun e => ?_, d.2, d0,
    fun j => ⟨(c j).2, hh j⟩, fun s => ⟨?_, ?_⟩⟩
  · have d1 : d ≠ 0 := fun z => d0 (by rw [z]; rfl)
    exact mul_ne_zero (mul_ne_zero (laurentRestrictToLine_ne_zero y lDD nDD) p0) d1 (Subtype.ext e)
  · rw [key s, Pi.smul_apply, hd s, smul_smul]
    rfl
  · rw [key s, smul_smul]
    conv_lhs => rw [eb]
    show _ = ((DL.1 s * p1.1 s) * d.1 s) • _
    rw [mul_comm (d.1 s)]
theorem l1_shift {q : ℝ} (hq : 0 < q) (c : ℂ) {r : ℂ → ℂ} (h : LocalFactorsTheory.IsLaurentPolynomialInPower q r) : LocalFactorsTheory.IsLaurentPolynomialInPower q fun s => r (s - c) := by
  obtain ⟨P, N, h⟩ := h
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set a : ℂ := (q : ℂ) ^ (-c)
  have a0 : a ≠ 0 := by simp [a, Complex.cpow_eq_zero_iff, hq0]
  refine ⟨Polynomial.C (a⁻¹ ^ N) * P.comp (Polynomial.C a * Polynomial.X), N, fun s => ?_⟩
  have e : (q : ℂ) ^ (s - c) = (q : ℂ) ^ s * a := by rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0]
  have := h (s - c)
  rw [e, mul_pow] at this
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  rw [mul_comm a, ← this, inv_pow]
  field_simp
theorem eq_smul_sum_on_shifted_line (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {y : ZZ 𝔉} (hy : ∀ j, (y j).re = 0)
    {F} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) (s0 : ℝ) :
    ∃ (D : ZZ 𝔉 → ℂ) (K : ℕ) (m : Fin K → ℕ) (f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ)
      (f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (r : Fin K → ℂ → ℂ) (p e : ℂ → ℂ) (J : ℕ) (c : Fin J → ℂ → ℂ)
      (h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (r k)) ∧
      LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) e ∧ e s0 ≠ 0 ∧ (∀ j, LocalFactorsTheory.IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j)) ∧
      ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
        e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
          p s • ∑ j, c j s • h j (fun j' => y j' + s) := by
  obtain ⟨D, K, m, f', ρ, f, r, p, e, J, c, h, h1, lp, p0, le, e0, hc, H⟩ := exists_section_combination_on_line hI hJ hA hRat
    (y := fun j => y j + (s0 : ℂ)) (x := s0) (fun j => by simp [hy]) hF
  have q := residueCardAbove_pos₂ v
  have ee : ∀ s : ℂ, (fun j => (fun j => y j + (s0 : ℂ)) j + (s - (s0 : ℂ))) = fun j => y j + s := fun s => by
    funext j; ring
  refine ⟨D, K, m, f', ρ, f, fun k s => r k (s - s0), fun s => p (s - s0), fun s => e (s - s0), J, fun j s => c j (s - s0), h,
    fun k => ⟨(h1 k).1, (h1 k).2.1, l1_shift q _ (h1 k).2.2⟩, l1_shift q _ lp, fun e' => p0 (funext fun s => ?_),
    l1_shift q _ le, by simpa using e0, fun j => ⟨l1_shift q _ (hc j).1, (hc j).2⟩, fun s => ?_⟩
  · simpa using congrFun e' (s + s0)
  · have := H (s - s0)
    rw [ee] at this
    exact this
end UnitaryWhittaker.ShiftedLocalZetaOrder
