import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

noncomputable section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal ENNReal

namespace GeneralLinearForms.Proofs₂.EulerFactorRules
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

variable {k : Type} [Field k] [NumberField k]

theorem eul_add (a b : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (a + b) X = eulerFactorPolynomial a X * eulerFactorPolynomial b X := by
  unfold eulerFactorPolynomial; rw [Multiset.map_add, Multiset.prod_add]

theorem rpow_mul_residueCard_cpow_neg (v : Pl k) (hv : 0 < q v) (y : ℝ) (s : ℂ) : ((q v ^ y : ℝ) : ℂ) * qs v s = qs v (s - y) := by
  unfold qs
  rw [Complex.ofReal_cpow hv.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hv.ne')]
  congr 1
  ring

theorem eul_bind (v : Pl k) (hv : 0 < q v) (m : Multiset (ℝ × Sys k)) (s : ℂ) :
    eulerFactorPolynomial (m.bind fun x => (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))) (qs v s) =
      (m.map fun x => eulerFactorPolynomial (x.2 v) (qs v (s - x.1))).prod := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_bind, Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp]
  rw [mul_assoc, rpow_mul_residueCard_cpow_neg v hv]

theorem main : NumberFieldPlaces.St_q1 → AllFieldsEulerProductRules := by
  intro hq1 k _ _
  have hqpos : ∀ v : Pl k, 0 < q v := fun v => by
    have := (hq1 k).1 v
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S E E' L L' hE hL h s hs
    have e : (fun v : {v // v ∉ S} => (E' v (qs v.1 s))⁻¹) = fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹ :=
      funext fun v => by rw [hE v.1 v.2]
    show HasProd (fun v : {v // v ∉ S} => (E' v (qs v.1 s))⁻¹) (L' s)
    rw [e, ← hL s hs]
    exact h s hs
  · intro S γ γ' L L' h h' s hs
    show HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v + γ' v) (qs v.1 s))⁻¹) (L s * L' s)
    have e : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v + γ' v) (qs v.1 s))⁻¹) =
        fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹ * (eulerFactorPolynomial (γ' v) (qs v.1 s))⁻¹ :=
      funext fun v => by rw [eul_add, mul_inv]
    rw [e]
    exact (h s hs).mul (h' s hs)
  · intro S S' E L hSS h s hs
    show HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹) (L s * ∏ v ∈ S' \ S, (E v (qs v s))⁻¹)
    have ha : HasProd ((fun v => (E v (qs v s))⁻¹) ∘ (↑) : ({v | v ∉ S'} : Set (Pl k)) → ℂ) (L s) := h s hs
    have hb := Finset.hasProd (S' \ S) (fun v => (E v (qs v s))⁻¹)
    have hd : Disjoint ({v | v ∉ S'} : Set (Pl k)) (↑(S' \ S)) := by
      rw [Set.disjoint_left]
      intro v hv hv'
      rw [Finset.mem_coe, Finset.mem_sdiff] at hv'
      exact hv hv'.1
    have hu := ha.mul_disjoint hd hb
    have hst : ({v | v ∉ S'} ∪ ↑(S' \ S) : Set (Pl k)) = {v | v ∉ S} := by
      ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
      constructor
      · rintro (h1 | ⟨_, h2⟩)
        · exact fun h' => h1 (hSS h')
        · exact h2
      · intro h1
        by_cases h' : v ∈ S'
        · exact Or.inr ⟨h', h1⟩
        · exact Or.inl h'
    rw [hst] at hu
    exact hu
  · intro S γ m L s hγ hm
    have key : ∀ m' : Multiset (ℝ × Sys k),
        (∀ x ∈ m', IsEuler S (fun v => eulerFactorPolynomial (x.2 v)) (L x) ∧ 2 + x.1 < s.re) →
        HasProd (fun v : {v // v ∉ S} => ((m'.map fun x => eulerFactorPolynomial (x.2 v) (qs v.1 (s - x.1))).prod)⁻¹)
          (m'.map fun x => L x (s - x.1)).prod := by
      intro m'
      induction m' using Multiset.induction_on with
      | empty => intro _; simp
      | cons x m' ih =>
        intro hm'
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
        have hx := hm' x (Multiset.mem_cons_self x m')
        have hre : 2 < (s - (x.1 : ℂ)).re := by
          rw [Complex.sub_re, Complex.ofReal_re]
          linarith [hx.2]
        exact (hx.1 (s - x.1) hre).mul (ih (fun y hy => hm' y (Multiset.mem_cons_of_mem hy)))
    have e : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) =
        fun v : {v // v ∉ S} => ((m.map fun x => eulerFactorPolynomial (x.2 v) (qs v.1 (s - x.1))).prod)⁻¹ :=
      funext fun v => by rw [hγ v.1 v.2, eul_bind v.1 (hqpos v.1)]
    rw [e]
    exact key m hm

end GeneralLinearForms.Proofs₂.EulerFactorRules
