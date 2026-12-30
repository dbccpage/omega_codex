import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.LocalPowers
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology Classical

namespace ArtinGaloisProofs.GrunwaldWangClassField
open IsDedekindDomain WeilDeligneTheory

section ClassGroup
variable {k : Type} [Field k] [NumberField k] {S : Set (HeightOneSpectrum (𝓞 k))}
  {l : HeightOneSpectrum (𝓞 k)} {m : ℕ}

abbrev gl (v : HeightOneSpectrum (𝓞 k)) : kˣ →* (v.adicCompletion k)ˣ :=
  Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom

theorem v_gl (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) :
    Valued.v ((gl v y : (v.adicCompletion k)ˣ) : v.adicCompletion k) = v.valuation k y :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (y : k)

theorem ideleEval_principal_eq_local (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) : evI v (principalIdele₄ k y) = gl v y := ideleComponent_principalIdele₂ v y

def IsGenAt (S : Set (HeightOneSpectrum (𝓞 k))) (q : HeightOneSpectrum (𝓞 k)) (y : kˣ) : Prop :=
  q.valuation k y = WithZero.exp (-1) ∧ ∀ v, v ∉ S → v ≠ q → v.valuation k y = 1

theorem gen_rel {q : HeightOneSpectrum (𝓞 k)} (hq : q ∉ S) (hql : q ≠ l) {y : kˣ}
    (hy : IsGenAt S q y) : F.atI q (gl q y) * F.atI l (gl l y) ∈ SplitRayClassExponentSubgroup S l m := by
  have hw : principalIdele₄ k y * (F.atI q (gl q y) * F.atI l (gl l y))⁻¹ ∈ W0 S l m := by
    refine mem_unitCompletionPowerIdeles_iff.2 ⟨fun v hv hvl => ?_, ?_⟩
    · rw [map_mul, map_inv, map_mul, ideleEval_principal_eq_local]
      by_cases e : v = q
      · subst e
        rw [ClassFieldsTheory.B.finiteComponent_localIdele, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvl]
        simp
      · rw [ClassFieldsTheory.B.finiteComponent_localIdele_of_ne e, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvl, one_mul, inv_one, mul_one, v_gl, hy.2 v hv e]
    · rw [map_mul, map_inv, map_mul, ideleEval_principal_eq_local, ClassFieldsTheory.B.finiteComponent_localIdele, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hql.symm, one_mul,
        mul_inv_cancel]
      exact one_mem _
  have := mul_mem (inv_mem (mem_splitRayClassExponentSubgroup_of_unitPower hw)) (principal_mem_splitRayClassExponentSubgroup (S := S) (l := l) (m := m) y)
  simpa using this

theorem finite_nonunit (a : IdeleGroup₄ k) :
    {v : HeightOneSpectrum (𝓞 k) | Valued.v (evI v a : v.adicCompletion k) ≠ 1}.Finite := by
  have h1 := a.2.val.2
  have h2 := (a.2⁻¹).val.2
  refine Filter.eventually_cofinite.1 ((h1.and h2).mono fun v hv => ?_)
  have e1 : Valued.v (evI v a : v.adicCompletion k) ≤ 1 := hv.1
  have e2 : Valued.v (evI v a⁻¹ : v.adicCompletion k) ≤ 1 := hv.2
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at e2
  exact le_antisymm e1 ((inv_le_one₀ ((Valuation.pos_iff _).2 (evI v a).ne_zero)).1 e2)

theorem ord_local_eq_one_of_isGenAt {q : HeightOneSpectrum (𝓞 k)} {y : kˣ} (hy : IsGenAt S q y) : F.od (gl q y) = 1 :=
  F.completion_ord_eq_iff.2 (by rw [v_gl, hy.1])

theorem exists_principal_mul_mem_sUnitIdeles_of_isGenAt (hgen : ∀ q, q ∉ S → ∃ y, IsGenAt S q y) (a : IdeleGroup₄ k) :
    ∃ c : kˣ, principalIdele₄ k c * a ∈ IdelesUnitOutside₂ S := by
  have key : ∀ (T : Finset (HeightOneSpectrum (𝓞 k))) (a : IdeleGroup₄ k),
      (∀ v, v ∉ S → v ∉ T → Valued.v (evI v a : v.adicCompletion k) = 1) → ∃ c : kˣ, principalIdele₄ k c * a ∈ IdelesUnitOutside₂ S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro a ha
      exact ⟨1, by rw [map_one, one_mul]; exact mem_idelesUnitOutside₂.2 fun v hv => ha v hv (Finset.notMem_empty v)⟩
    | insert q T hqT ih =>
      intro a ha
      by_cases hq : q ∈ S
      · exact ih a fun v hv hvT => ha v hv (by
          rw [Finset.mem_insert, not_or]; exact ⟨fun e => hv (e ▸ hq), hvT⟩)
      · obtain ⟨y, hy⟩ := hgen q hq
        obtain ⟨c, hc⟩ := ih (principalIdele₄ k (y ^ (-F.od (evI q a))) * a) fun v hv hvT => by
          rw [map_mul, ideleEval_principal_eq_local, map_zpow]
          by_cases e : v = q
          · subst e
            refine F.mem_completionUnits_iff_valued.1 ?_
            rw [F.mem_completionUnits_iff_ord, F.completion_ord_mul, F.completion_ord_zpow, ord_local_eq_one_of_isGenAt hy]; ring
          · rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, v_gl, hy.2 v hv e, one_zpow,
              one_mul]
            exact ha v hv (by rw [Finset.mem_insert, not_or]; exact ⟨e, hvT⟩)
        exact ⟨c * y ^ (-F.od (evI q a)), by rw [map_mul, mul_assoc]; exact hc⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 k)),
      ∀ v, Valued.v (evI v a : v.adicCompletion k) ≠ 1 → v ∈ T :=
    ⟨(finite_nonunit a).toFinset, fun v hv => (finite_nonunit a).mem_toFinset.2 hv⟩
  exact key T a fun v _ hvT => by_contra fun h => hvT (hT v h)

theorem exists_zpow_mem_splitRayClassExponentSubgroup (hl : l ∉ S) (hgen : ∀ q, q ∉ S → ∃ y, IsGenAt S q y) (t : (l.adicCompletion k)ˣ)
    (hstr : ∀ w : (l.adicCompletion k)ˣ, Valued.v (w : l.adicCompletion k) = 1 → ∃ j : ℤ, w * t ^ (-j) ∈ CompletionPowers l m)
    (a : IdeleGroup₄ k) : ∃ j : ℤ, a * F.atI l t ^ (-j) ∈ SplitRayClassExponentSubgroup S l m := by
  obtain ⟨c, hc⟩ := exists_principal_mul_mem_sUnitIdeles_of_isGenAt hgen a
  obtain ⟨j, hj⟩ := hstr (evI l (principalIdele₄ k c * a)) (mem_idelesUnitOutside₂.1 hc l hl)
  have hw : principalIdele₄ k c * a * F.atI l t ^ (-j) ∈ W0 S l m := by
    refine mem_unitCompletionPowerIdeles_iff.2 ⟨fun v hv hvl => ?_, ?_⟩
    · rw [map_mul, map_zpow, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvl, one_zpow, mul_one]
      exact mem_idelesUnitOutside₂.1 hc v hv
    · rw [map_mul, map_zpow, ClassFieldsTheory.B.finiteComponent_localIdele]
      exact hj
  refine ⟨j, ?_⟩
  have := mul_mem (inv_mem (principal_mem_splitRayClassExponentSubgroup (S := S) (l := l) (m := m) c)) (mem_splitRayClassExponentSubgroup_of_unitPower hw)
  simpa [mul_assoc] using this

theorem not_mem_splitRayClassExponentSubgroup (hl : l ∉ S) {yl : kˣ} (hyl : IsGenAt S l yl)
    (hSu : ∀ c : kˣ, (∀ v, v ∉ S → v.valuation k c = 1) → gl l c ∈ CompletionPowers l m)
    {x : kˣ} (hxl : l.valuation k x = 1) {e : ℕ} (hord : gl l x ^ e ∉ CompletionPowers l m) :
    F.atI l (gl l x) ^ e ∉ SplitRayClassExponentSubgroup S l m := by
  intro hmem
  obtain ⟨w, hw, _, ⟨c, rfl⟩, hwc⟩ := Subgroup.mem_sup.1 hmem
  obtain ⟨hw1, hw2⟩ := mem_unitCompletionPowerIdeles_iff.1 hw
  have ev := fun v => congrArg (evI v) hwc
  simp only [map_mul, map_pow, ideleEval_principal_eq_local] at ev
  have hcv : ∀ v, v ∉ S → v ≠ l → v.valuation k c = 1 := fun v hv hvl => by
    have h := congrArg (fun t : (v.adicCompletion k)ˣ => Valued.v (t : v.adicCompletion k)) (ev v)
    simp only [Units.val_mul, map_mul, ClassFieldsTheory.B.finiteComponent_localIdele_of_ne hvl, one_pow, Units.val_one, map_one, hw1 v hv hvl,
      one_mul, v_gl] at h
    exact h
  obtain ⟨z, hz⟩ := hw2
  have hx0 : F.od (gl l x) = 0 := F.completion_ord_eq_iff.2 (by rw [v_gl, hxl]; rfl)
  have hodc : F.od (gl l c) = (m : ℤ) * (-F.od z) := by
    have h := congrArg F.od (ev l)
    rw [ClassFieldsTheory.B.finiteComponent_localIdele, F.completion_ord_mul, ← hz, show (powMonoidHom m) z = z ^ (m : ℤ) by simp,
      show gl l x ^ e = gl l x ^ (e : ℤ) by simp, F.completion_ord_zpow, F.completion_ord_zpow, hx0] at h
    linarith
  set r : ℤ := -F.od z
  let c' : kˣ := c * yl ^ (-((m : ℤ) * r))
  have hc' : ∀ v, v ∉ S → v.valuation k c' = 1 := fun v hv => by
    by_cases hvl : v = l
    · subst hvl
      have h0 : F.od (gl v c') = 0 := by
        simp only [c', map_mul, map_zpow, F.completion_ord_mul, F.completion_ord_zpow, hodc, ord_local_eq_one_of_isGenAt hyl]; ring
      rw [← v_gl]
      exact (F.completion_ord_eq_iff.1 h0).trans (by simp)
    · simp only [c', Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hcv v hv hvl,
        hyl.2 v hv hvl, one_zpow, one_mul]
  have h1 : gl l c ∈ CompletionPowers l m := by
    have : gl l c = gl l c' * (gl l yl ^ r) ^ m := by
      simp only [c', map_mul, map_zpow, ← zpow_natCast, ← zpow_mul]
      rw [mul_assoc, ← zpow_add, mul_comm r (m : ℤ)]; simp
    rw [this]
    exact mul_mem (hSu c' hc') (pow_mem_completionPowers l m _)
  apply hord
  have h2 := ev l
  rw [ClassFieldsTheory.B.finiteComponent_localIdele, ← hz] at h2
  rw [← h2]
  exact mul_mem (pow_mem_completionPowers l m z) h1

end ClassGroup
end ArtinGaloisProofs.GrunwaldWangClassField
