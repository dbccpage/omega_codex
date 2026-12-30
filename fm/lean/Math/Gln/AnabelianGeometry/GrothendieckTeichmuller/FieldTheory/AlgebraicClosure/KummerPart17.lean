import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem ex_div_pow (s : ℝ) {N : ℕ} (hN : 0 < N) : ex (s / N) ^ N = ex s := by
  have h : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold ex
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem circleExp_one : ex 1 = 1 := by
  simp [ex]

private theorem continuous_ex_div (N : ℕ) : Continuous fun s : unitInterval => ex (s / N) := by
  unfold ex
  fun_prop

private theorem kummer_cover_monodromy (c1 : C1) {S : Set ℂ} (g : ℂ[X][X]) (b c : ℂ) {N : ℕ} (hN : 0 < N)
    (hg : ∀ u v, g.evalEval u v = v ^ N - c * (u - b))
    (p : C({w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0}, Lf S)) (hp : ∀ w, p w = w.1.1)
    (hc : IsFiniteCovering p) {z : Lf S} (γ : Path z z) (hγ : Circ b γ) (r) (ε) (hε : ε ∈ P z (p r)) :
    ∃ s, p s = p r ∧ s.1.2 = ex (1 / N) * r.1.2 ∧ MovesInCover p (ε * cls γ * ε⁻¹) r s := by
  have hz : ex (1 / N) ^ N = 1 := by rw [ex_div_pow 1 hN, circleExp_one]
  let D : C({w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0},
      {w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0}) :=
    ⟨fun w => ⟨(w.1.1, ex (1 / N) * w.1.2), by
      have := w.2
      rw [hg] at this ⊢
      rw [mul_pow, hz, one_mul]
      exact this⟩, by fun_prop⟩
  have hD : p.comp D = p := ContinuousMap.ext fun w => by
    rw [ContinuousMap.comp_apply, hp, hp]; rfl
  obtain ⟨r1, ⟨h1, a, ha, e⟩, -⟩ := c1 _ _ p hc r z ε⁻¹ (P.inv hε)
  rw [hp] at h1
  have hl : ∀ s : unitInterval, g.evalEval (γ s).1 (ex (s / N) * r1.1.2) = 0 := fun s => by
    have := r1.2
    rw [hg, h1] at this
    rw [hg, mul_pow, ex_div_pow _ hN, hγ.2.2]
    linear_combination ex s * this
  let l : Path r1 (D r1) :=
    { toFun := fun s => ⟨(γ s, ex (s / N) * r1.1.2), hl s⟩
      continuous_toFun := Continuous.subtype_mk
        (γ.continuous.prodMk ((continuous_ex_div N).mul continuous_const)) _
      source' := Subtype.ext (Prod.ext (γ.source.trans h1.symm) (by simp [ex]))
      target' := Subtype.ext (Prod.ext (γ.target.trans h1.symm) rfl) }
  have el : profinitePathMap p (cls l) = cls γ := by
    rw [gmap_cls_eq_cls_map]
    exact cls_congr _ _ fun s => hp _
  refine ⟨D r, DFunLike.congr_fun hD r, rfl, (profinitePathMap D a)⁻¹ * cls l * a,
    P.mul (P.mul (P.inv (P.map D ha)) (cls_mem l)) ha, ?_⟩
  rw [map_mul, map_mul, map_inv, ← profinitePathMap_comp, hD, e, el, inv_inv]

theorem kummerOfInputs_holds : kummerOfInputs := by
  intro c1 rtc av J S x π b c z γ a N r hπ hγ hc hN hr ε hε he
  obtain ⟨hS, hx, hA⟩ := hπ
  let j : Qb →+* ℂ := J.comp (algebraMap Qb RatFuncClosure₂)
  have hj : ∀ d : Qb, j d = J d := fun _ => rfl
  have hk := (av.2.2.2.2.2.1 j).1
  obtain ⟨g, hg⟩ : ∃ g : ℂ[X][X], g = X ^ N - C (C (J c) * (X - C (J b))) := ⟨_, rfl⟩
  have hm : g.Monic := hg ▸ monic_X_pow_sub_C _ hN.ne'
  have hg0 : g = (X ^ N - C (C c * (X - C b)) : Qb[X][X]).map (mapRingHom j) := by
    simp [hg, hj]
  have hcf : BivariateSubfieldCondition kk g := fun i k => by
    rw [hg0, coeff_map, coe_mapRingHom, coeff_map, ← SetLike.mem_coe, ← hk]
    exact ⟨_, rfl⟩
  have hev : ∀ u v, g.evalEval u v = v ^ N - J c * (u - J b) := fun u v => by
    simp [hg, evalEval]
  have hsep : ∀ u ∉ S, (g.map (evalRingHom u)).Separable := fun u hu => by
    have : g.map (evalRingHom u) = X ^ N - C (J c * (u - J b)) := by simp [hg]
    rw [this]
    refine separable_X_pow_sub_C _ (Nat.cast_ne_zero.2 hN.ne') (mul_ne_zero ?_ ?_)
    · exact (map_ne_zero j).2 hc
    · exact sub_ne_zero.2 fun h => hu (h ▸ hγ.1)
  let p : C({w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0}, Lf S) :=
    ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  let f : C({w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0}, ℂ) :=
    ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
  have hp : IsFiniteCovering p := rtc S g hS.1 hm hsep p fun _ => rfl
  have h0 : g.evalEval x.1 (J r) = 0 := by
    rw [hev, ← map_pow, hr, hx, map_mul, map_sub, sub_self]
  have hri : r ∈ IntegralOverRatPolynomial := by
    have ht : IsIntegral (Algebra.adjoin ℚ {tt}) tt :=
      isIntegral_algebraMap (R := Algebra.adjoin ℚ {tt}) (x := ⟨tt, Algebra.subset_adjoin rfl⟩)
    refine IsIntegral.of_pow hN ?_
    rw [hr]
    exact IsIntegral.mul (av.2.1 c) (ht.sub (av.2.1 b))
  obtain ⟨s, h1, h2, h3⟩ := kummer_cover_monodromy c1 g (J b) (J c) hN hev p (fun _ => rfl) hp γ hγ
    ⟨(x, J r), h0⟩ ε hε
  rw [← he] at h3
  exact ((hA a).2 _ p hp f ⟨g, hm, hcf, fun y => y.2⟩ _ s rfl h1 h3 r hri rfl).trans h2

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
