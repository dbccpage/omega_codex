import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.NumberFieldValues
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Norm
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.IntegralRoots

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem coordinateEval_C (x : K) : yK Φ K (MvPolynomial.C x) = cst Φ (x : ℂ) := by
  show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x) = _
  rw [MvPolynomial.eval₂Hom_C]; rfl

theorem polynomialSubring_le_range_coordinateEval₂ : Pol Φ K ≤ (yK Φ K).range :=
  pol_ind (fun c hc => ⟨MvPolynomial.C ⟨c, (mem_localizedIntegers_one_iff.1 hc).1⟩, coordinateEval_C _⟩)
    fun i => ⟨MvPolynomial.X i, by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = _
      rw [MvPolynomial.eval₂Hom_X']⟩

theorem coordinateEval_apply₂ (P : MvPolynomial (Fin n) K) (τ : Φ.T) : yK Φ K P τ = MvPolynomial.aeval (Φ.y τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [coordinateEval_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, Pi.add_apply, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, Pi.mul_apply, hp, MvPolynomial.aeval_X]
    congr 1
    have : yK Φ K (MvPolynomial.X j) = yy Φ j := by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j) = _
      rw [MvPolynomial.eval₂Hom_X']
    rw [this]; rfl

theorem exists_ringHom_extension_scalars (h : Std Φ K l) (X : Tow Φ K N) {io : K →+* ℂ_[p]} {φ : X.S →+* ℂ_[p]} (c : ExtendsOnConstants X io φ) :
    ∃ E : TowerCoordinateSubring X →+* ℂ_[p], (∀ f : X.S, E ⟨f.1, Subring.subset_closure (.inl f.2)⟩ = φ f) ∧
      ∀ r : K, E ⟨_, const_mem_baseChange_towerRing X r.2⟩ = io r := by
  obtain ⟨T, hT, -⟩ := exists_extendsTaylorMap_X_eq h X c (U := Empty) (fun _ => 0)
  refine ⟨(MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) ℂ_[p] →+* ℂ_[p]).comp (T.comp MvPolynomial.C),
    fun f => ?_, fun r => ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, (hT _).1 f rfl, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      X.coeff_residueDiscTaylorSeries, X.D_zero h.fam]
    simp
  · rw [RingHom.comp_apply, RingHom.comp_apply, (hT _).2 r rfl, MvPowerSeries.constantCoeff_C]

theorem exists_branch_ringHom_of_root (h : Std Φ K l) (X : Tow Φ K N) {δ : ℕ} (b : Bas Φ K δ) {io : K →+* ℂ_[p]}
    {φ : X.S →+* ℂ_[p]} (c : ExtendsOnConstants X io φ) (i : ∀ f, ‖φ f‖ ≤ 1) (k : ℕ) (B : Polynomial (Pol Φ K))
    (e0 : Polynomial.aeval (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) B = 0) :
    ∃ P : Polynomial ℂ_[p], P.Monic ∧ P.natDegree = δ ∧ P.eval (φ ⟨_, X.le a_mem⟩) = 0 ∧
      P ∣ (B.map (φ.comp (Subring.inclusion (fun x hx => X.le (pol_le hx))))).comp
        (Polynomial.C ((Φ.b : ℂ_[p]) ^ k) * Polynomial.X) ∧
      ∀ α, P.eval α = 0 → ∃ ψ : X.S →+* ℂ_[p], ψ ⟨_, X.le a_mem⟩ = α ∧ RelatedPadicPoints X φ ψ ∧ ExtendsOnConstants X io ψ := by
  classical
  haveI := sk_dom h X
  have hSK : X.S ≤ TowerCoordinateSubring X := fun x hx => Subring.subset_closure (.inl hx)
  obtain ⟨E, hE1, hE2⟩ := exists_ringHom_extension_scalars h X c
  let yS : MvPolynomial (Fin n) K →+* TowerCoordinateSubring X := (yK Φ K).codRestrict (TowerCoordinateSubring X) (coordinateEval_mem_baseChange_towerRing X)
  obtain ⟨q, hq⟩ := MumfordTateTateForms.LU.bd_pol (K := K) h
  have hyq : (yS q).1 = bd Φ := funext fun τ => by rw [hq τ]; exact coordinateEval_apply₂ q τ
  let bdi : TowerCoordinateSubring X := ⟨(bd Φ)⁻¹, hSK (X.le inv_mem_regularFunctions)⟩
  have hbb : bd Φ * (bd Φ)⁻¹ = 1 := funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ)
  have hqinv : yS q * bdi = 1 := Subtype.ext (by rw [Subring.coe_mul, hyq]; exact hbb)
  have hqu : IsUnit (yS q) := IsUnit.of_mul_eq_one bdi hqinv
  have hq0 : yS q ≠ 0 := hqu.ne_zero
  let Loc := Localization.Away q
  let l0 : Loc →+* TowerCoordinateSubring X := IsLocalization.Away.lift q hqu
  have hl0 : ∀ P, l0 (algebraMap _ Loc P) = yS P := IsLocalization.Away.lift_eq q hqu
  haveI : Nontrivial Loc := l0.domain_nontrivial
  let e1 : Loc →+* ℂ_[p] := E.comp l0
  let aF : BaseFunction Φ := fun τ => Φ.a τ
  let aS : TowerCoordinateSubring X := ⟨aF, hSK (X.le a_mem)⟩
  have haa : ∀ j, aa Φ j = aF ^ j := fun j => funext fun τ => by simp [aa, aF]
  obtain ⟨u, Pv, hPv⟩ := b.2 (aa Φ δ) (by rw [haa]; exact pow_mem a_mem δ)
  let m : Fin δ → Loc := fun j => IsLocalization.mk' Loc (Pv j) (⟨q ^ u, u, rfl⟩ : Submonoid.powers q)
  let M : Polynomial Loc := Polynomial.X ^ δ - ∑ j : Fin δ, Polynomial.C (m j) * Polynomial.X ^ (j : ℕ)
  have hMm : M.Monic := Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt m)
  have hMd : M.degree = δ := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt m
  have hm : ∀ j, yS q ^ u * l0 (m j) = yS (Pv j) := fun j => by
    rw [← map_pow, ← hl0, ← map_mul, mul_comm]
    exact (congrArg l0 (IsLocalization.mk'_spec Loc (Pv j) (⟨q ^ u, u, rfl⟩ : Submonoid.powers q))).trans (hl0 _)
  have hMa : M.eval₂ l0 aS = 0 := by
    refine ((hqu.pow u).mul_right_eq_zero).1 ?_
    simp only [M, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, mul_sub, Finset.mul_sum, ← mul_assoc, hm]
    rw [sub_eq_zero]
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, hyq, AddSubmonoidClass.coe_finset_sum]
    rw [← haa, hPv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [haa]; rfl
  have hdiv : ∀ G : Polynomial Loc, G.eval₂ l0 aS = 0 → M ∣ G := by
    intro G hG
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hMm]
    set r := G %ₘ M with hr
    have hr0 : r.eval₂ l0 aS = 0 := by
      have e := Polynomial.modByMonic_add_div G M
      rw [← e, Polynomial.eval₂_add, Polynomial.eval₂_mul, hMa, zero_mul, add_zero] at hG
      exact hG
    have hrd : r.degree < δ := hMd ▸ Polynomial.degree_modByMonic_lt G hMm
    by_contra hrne
    have hnd : r.natDegree < δ := (Polynomial.natDegree_lt_iff_degree_lt hrne).2 hrd
    obtain ⟨⟨_, t, rfl⟩, ht⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers q)
      (Finset.univ : Finset (Fin δ)) (fun j => r.coeff j)
    choose P hP using fun j => ht j (Finset.mem_univ j)
    have hsum : ∑ j : Fin δ, yS (P j) * aS ^ (j : ℕ) = 0 := by
      have e2 : r.eval₂ l0 aS = ∑ j : Fin δ, l0 (r.coeff j) * aS ^ (j : ℕ) := by
        rw [Polynomial.eval₂_eq_sum_range' l0 hnd, Finset.sum_range]
      calc ∑ j : Fin δ, yS (P j) * aS ^ (j : ℕ) = yS (q ^ t) * r.eval₂ l0 aS := by
            rw [e2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hl0, hP j, Algebra.smul_def, map_mul, hl0, mul_assoc]
        _ = 0 := by rw [hr0, mul_zero]
    have hsum' : ∑ j : Fin δ, yK Φ K (P j) * aa Φ j = 0 := by
      have := congrArg Subtype.val hsum
      simp only [AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, SubmonoidClass.coe_pow] at this
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [haa]; rfl
    have hP0 := b.1 P hsum'
    apply hrne
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < δ
    · have e3 := hP ⟨j, hj⟩
      rw [hP0, Pi.zero_apply, map_zero, Algebra.smul_def] at e3
      exact ((IsLocalization.map_units Loc (⟨q ^ t, t, rfl⟩ : Submonoid.powers q)).mul_right_eq_zero).1 e3.symm
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have pol : ∀ x (hx : x ∈ Pol Φ K), ∃ y, l0 y = ⟨x, hSK (X.le (pol_le hx))⟩ := fun x hx =>
    let ⟨y, e⟩ := polynomialSubring_le_range_coordinateEval₂ hx; ⟨_, (hl0 y).trans (Subtype.ext e)⟩
  have cs : ∀ r : K, l0 (algebraMap _ Loc (MvPolynomial.C r : MvPolynomial (Fin n) K)) = ⟨_, const_mem_baseChange_towerRing X r.2⟩ := fun r => (hl0 _).trans (Subtype.ext (coordinateEval_C r))
  let ι : Pol Φ K →+* TowerCoordinateSubring X := Subring.inclusion fun x hx => hSK (X.le (pol_le hx))
  refine ⟨M.map e1, hMm.map _, (hMm.natDegree_map _).trans (Polynomial.natDegree_eq_of_degree_eq_some hMd), ?_, ?_, fun α hα => ?_⟩
  · rw [Polynomial.eval_map, ← hE1, ← Polynomial.hom_eval₂]; exact (congrArg E hMa).trans (map_zero E)
  · obtain ⟨G, hG⟩ := (Polynomial.mem_lifts (f := l0) (B.map ι)).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => by
      rw [Polynomial.coeff_map]; exact pol _ (B.coeff j).2)
    have := Polynomial.map_dvd e1 (hdiv (G.comp (Polynomial.C ((Φ.b : Loc) ^ k) * Polynomial.X)) (by
      rw [Polynomial.eval₂_comp, ← Polynomial.eval_map, hG, Polynomial.eval_map]
      refine Subtype.ext ((Polynomial.hom_eval₂ _ _ (TowerCoordinateSubring X).subtype _).trans (Eq.trans ?_ e0))
      congr 1
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, map_pow, map_natCast]; rfl))
    rw [Polynomial.map_comp, ← Polynomial.map_map l0 E G, hG, Polynomial.map_map, show E.comp ι = φ.comp (Subring.inclusion fun x hx => X.le (pol_le hx)) from
      RingHom.ext fun x => hE1 ⟨_, X.le (pol_le x.2)⟩] at this
    simpa using this
  · let L := Polynomial.eval₂RingHom l0 aS
    have lr : ∀ y, l0 y ∈ L.range := fun y => ⟨.C y, Polynomial.eval₂_C _ _⟩
    have reg : RegK Φ K ≤ L.range.map (TowerCoordinateSubring X).subtype := reg_le (fun x hx => let ⟨y, e⟩ := pol x hx; ⟨_, e ▸ lr y, rfl⟩) ⟨aS, ⟨.X, Polynomial.eval₂_X _ _⟩, rfl⟩
      ⟨bdi, by
        have : l0 (IsLocalization.Away.invSelf q) = bdi := hqu.mul_left_cancel (by rw [hqinv, ← hl0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one])
        exact this ▸ lr _, rfl⟩ ⟨_, cs (Φ.b : K)⁻¹ ▸ lr _, by simp⟩
    have int : ∀ x ∈ TowerCoordinateSubring X, ((TowerCoordinateSubring X).subtype.comp L).IsIntegralElem x := fun x hx => Subring.closure_induction (fun x hx => hx.elim (fun hx =>
      let ⟨Q, m, e⟩ := X.int x hx; isIntegralElem_of_le_range _ _ (reg.trans (RingHom.map_range _ _).le) Q m e) fun ⟨r, e⟩ => let ⟨y, e'⟩ := lr (algebraMap _ Loc (MvPolynomial.C r : MvPolynomial (Fin n) K))
        (show ((TowerCoordinateSubring X).subtype.comp L) y = x from (congrArg Subtype.val (e'.trans (cs r))).trans e) ▸ RingHom.isIntegralElem_map _)
      (RingHom.isIntegralElem_zero _) (RingHom.isIntegralElem_one _) (fun _ _ _ _ a b => a.add _ b) (fun _ _ a => a.neg _) (fun _ _ _ _ a b => a.mul _ b) hx
    obtain ⟨ψ, hψ⟩ := exists_ringHom_lift_of_isIntegral L (Polynomial.eval₂RingHom e1 α) (fun G hG => by
      obtain ⟨R, rfl⟩ := hdiv G hG
      rw [map_mul, show Polynomial.eval₂RingHom e1 α M = 0 from (Polynomial.eval_map _ _).symm.trans hα, zero_mul]) fun x =>
        let ⟨Q, m, e⟩ := int x.1 x.2; ⟨Q, m, Subtype.ext ((Polynomial.hom_eval₂ _ _ (TowerCoordinateSubring X).subtype _).trans e)⟩
    have v : ∀ y, ψ (l0 y) = E (l0 y) := fun y => by simpa [L, e1] using hψ (.C y)
    refine ⟨ψ.comp (Subring.inclusion hSK), show ψ aS = α by simpa [L] using hψ .X, fun f hf => ?_, fun f r e => ?_⟩
    · obtain ⟨y, e⟩ := pol _ hf
      exact (e ▸ v y :).trans (hE1 f)
    · exact (congrArg ψ (Subtype.ext e)).trans ((cs r ▸ v _ :).trans (hE2 r))

end MumfordTateTateForms.LU
