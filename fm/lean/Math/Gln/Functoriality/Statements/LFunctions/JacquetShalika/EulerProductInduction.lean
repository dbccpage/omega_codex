import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.EulerProductRegrouping₂

theorem eulerPolynomial_add_eq_mul₂ (a b : Multiset ℂ) (X : ℂ) : inverseEulerFactor (a + b) X = inverseEulerFactor a X * inverseEulerFactor b X := by
  simp [inverseEulerFactor, Multiset.map_add, Multiset.prod_add]

theorem eulerPolynomial_bind (t : Multiset ℂ) (g : ℂ → Multiset ℂ) (X : ℂ) :
    inverseEulerFactor (t.bind g) X = (t.map fun z => inverseEulerFactor (g z) X).prod := by
  induction t using Multiset.induction_on with
  | empty => simp [inverseEulerFactor]
  | cons a t ih => rw [Multiset.cons_bind, eulerPolynomial_add_eq_mul₂, ih]; simp

theorem eulerPolynomial_sum {ι : Type} (s : Finset ι) (g : ι → Multiset ℂ) (X : ℂ) :
    inverseEulerFactor (∑ i ∈ s, g i) X = ∏ i ∈ s, inverseEulerFactor (g i) X := by
  induction s using Finset.induction_on with
  | empty => simp [inverseEulerFactor]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eulerPolynomial_add_eq_mul₂, ih]

theorem prod_rev (m : Multiset ℂ) (X : ℂ) (hX : X ≠ 0) :
    (m.map fun r => 1 - r * X).prod = X ^ Multiset.card m * (m.map fun r => X⁻¹ - r).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    field_simp

theorem eulerPolynomial_nthRoots (f : ℕ) (hf : 0 < f) (z X : ℂ) :
    inverseEulerFactor (Polynomial.nthRoots f z) X = 1 - z * X ^ f := by
  by_cases hX : X = 0
  · subst hX
    simp [inverseEulerFactor, hf.ne']
  · have hm := Polynomial.monic_X_pow_sub_C z hf.ne'
    have hs := IsAlgClosed.splits (Polynomial.X ^ f - Polynomial.C z : Polynomial ℂ)
    have he := hs.eval_eq_prod_roots_of_monic hm X⁻¹
    have hc : Multiset.card (Polynomial.nthRoots f z) = f := by
      have := hs.natDegree_eq_card_roots
      rw [Polynomial.natDegree_X_pow_sub_C] at this
      exact this.symm
    have he' : (X⁻¹) ^ f - z = ((Polynomial.nthRoots f z).map fun r => X⁻¹ - r).prod := by
      simpa [Polynomial.nthRoots] using he
    unfold inverseEulerFactor
    rw [prod_rev _ _ hX, hc, ← he', mul_sub, ← mul_pow, mul_inv_cancel₀ hX, one_pow, mul_comm z]

theorem cpow_pow (r : ℝ) (hr : 0 ≤ r) (f : ℕ) (t : ℂ) :
    (((r ^ f : ℝ)) : ℂ) ^ t = ((r : ℂ) ^ t) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ r, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (pow_nonneg hr f) hr, ih, pow_succ]

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem fib_det (h : BaseChangeSatakeIdentities F K) (x : Fam K) (v : Pl F) (X : ℂ) :
    inverseEulerFactor (automorphicInductionSatake F x v) X = ∏ w ∈ (h.fin v).toFinset, inverseEulerFactor (x w) (X ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
  unfold automorphicInductionSatake
  rw [finsum_mem_eq_finite_toFinset_sum _ (h.fin v), eulerPolynomial_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [eulerPolynomial_bind]
  simp only [eulerPolynomial_nthRoots _ (h.deg w).1]
  rfl

theorem q_nonneg (v : Pl F) : 0 ≤ q v := by
  unfold q
  positivity

theorem euler_automorphicInduction (h : BaseChangeSatakeIdentities F K) (x : Fam K) (S : Finset (Pl F)) (S' : Finset (Pl K))
    (hS : ∀ w : Pl K, w ∈ S' ↔ w.under (𝓞 F) ∈ S) (y : ℝ) (L : ℂ → ℂ)
    (hE : Euler (fun w => inverseEulerFactor (x w)) S' y L) : Euler (fun v => inverseEulerFactor (automorphicInductionSatake F x v)) S y L := by
  intro s hs
  have h1 := hE s hs
  let e : (Σ v : {v : Pl F // v ∉ S}, {w : Pl K // w.under (𝓞 F) = v.1}) ≃ {w : Pl K // w ∉ S'} :=
    { toFun := fun p => ⟨p.2.1, by rw [hS, p.2.2]; exact p.1.2⟩
      invFun := fun w => ⟨⟨w.1.under (𝓞 F), fun hh => w.2 ((hS _).2 hh)⟩, ⟨w.1, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
        exact Sigma.subtype_ext (Subtype.ext hw) rfl
      right_inv := fun w => rfl }
  have h2 := e.hasProd_iff.2 h1
  refine h2.sigma fun v => ?_
  have : Finite {w : Pl K // w.under (𝓞 F) = v.1} := (h.fin v.1).to_subtype
  let _ : Fintype {w : Pl K // w.under (𝓞 F) = v.1} := Fintype.ofFinite _
  have key : (inverseEulerFactor (automorphicInductionSatake F x v.1) ((q v.1 : ℂ) ^ (-s)))⁻¹ =
      ∏ c : {w : Pl K // w.under (𝓞 F) = v.1}, (inverseEulerFactor (x c.1) ((q c.1 : ℂ) ^ (-s)))⁻¹ := by
    rw [Finset.prod_inv_distrib, fib_det h]
    congr 1
    rw [Finset.prod_subtype (h.fin v.1).toFinset (p := fun w : Pl K => w.under (𝓞 F) = v.1) (by simp)]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hq := (h.deg c.1).2.2
    rw [c.2] at hq
    rw [hq, cpow_pow _ (q_nonneg _)]
  show HasProd _ ((inverseEulerFactor (automorphicInductionSatake F x v.1) ((q v.1 : ℂ) ^ (-s)))⁻¹)
  rw [key]
  exact hasProd_fintype _

end
end TransferCuspidality.EulerProductRegrouping₂

namespace TransferCuspidality

theorem grp : Ext BaseChangeSatakeIdentities → EulerProductRegrouping₃ := by
  intro H F K _ _ _ _ _ x m hx
  have h := H F K
  obtain ⟨S0, hS0⟩ := eventually_atTop.1 hx
  refine eventually_atTop.2 ⟨S0.image (fun w : Pl K => w.under (𝓞 F)), fun S hS => ?_⟩
  let S' : Finset (Pl K) := S.biUnion fun v => (h.fin v).toFinset
  have hS' : ∀ w : Pl K, w ∈ S' ↔ w.under (𝓞 F) ∈ S := by
    intro w
    simp [S']
  have hle : S0 ≤ S' := fun w hw => (hS' w).2 (hS (Finset.mem_image_of_mem _ hw))
  obtain ⟨L, ⟨hm, y, hE⟩, h1, h2⟩ := hS0 S' hle
  exact ⟨L, ⟨hm, y, EulerProductRegrouping₂.euler_automorphicInduction h x S S' hS' y L hE⟩, h1, h2⟩

end TransferCuspidality
